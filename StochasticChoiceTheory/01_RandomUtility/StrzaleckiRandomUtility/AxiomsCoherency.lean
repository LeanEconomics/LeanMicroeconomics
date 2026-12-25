/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRandomUtility.AxiomsBlockMarschak

/-!
# Coherency, revealed stochastic preference, and the characterization of random utility

Strzalecki, *Stochastic Choice Theory*, Section 2.3 (pp. 25-26): Axiom 2.10 (ARSP), Axiom 2.11
(Coherency) and Theorem 2.12, that random utility, the Block-Marschak axiom, Coherency and ARSP are
equivalent on a finite set `X`, and that random utility, Coherency and ARSP are equivalent for data
on an arbitrary family `D` of menus.

The equivalences with the Block-Marschak axiom and with ARSP are results of Chambers and Echenique,
`theorem_7_2_I_III` and `remark_7_5`, used by import. Coherency is new here: the sufficiency proof
applies Farkas' lemma (`equation_7_8_7_9`), where the constant in the alternative is a bet on all
choices from one observed menu.

Data on a family `D` of menus are a `BudgetData X D`. Random utility for such data means, as in
Definition 1.8, a random utility function whose maximum probabilities are the data for all menus in
`D`; ties are then excluded only at the maximum over menus in `D`.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory
open CE.StochasticChoice (StrictUtility BudgetData IsPreferenceDistribution Rationalizes)

universe u

variable {X : Type u}

/-! ### The two axioms -/

open Classical in
/-- The number `p_≽(x, A)`: one if the strict preference `o` chooses `x` from `A` and zero
otherwise. For given `o` this is the vector `p_≽` of the book, and for given `(x, A)` the vector
`p_{(x, A)}` (Strzalecki, p. 25). -/
noncomputable def choiceIndicator [Fintype X] (o : StrictUtility X) (A : Finset X) (x : X) : ℝ :=
  if ∀ y ∈ A, o y ≤ o x then 1 else 0

/-- **Axiom 2.10, the axiom of revealed stochastic preference (ARSP)** (Strzalecki, p. 25), for data
on the menus in `D`. This is the axiom of Chambers and Echenique. -/
abbrev ARSP [Fintype X] [DecidableEq X] (D : Set (Finset X)) (P : Finset X → X → ℝ) : Prop :=
  CE.StochasticChoice.RevealedStochasticPreference D P

/-- Axiom 2.10 as it is printed (Strzalecki, p. 25), with the numbers `p_≽(x, A)`. -/
theorem arsp_iff [Fintype X] [DecidableEq X] (D : Set (Finset X)) (P : Finset X → X → ℝ) :
    ARSP D P ↔ ∀ (k : ℕ) (x : Fin k → X) (A : Fin k → Finset X), (∀ i, A i ∈ D ∧ x i ∈ A i) →
      ∃ m, IsGreatest (Set.range fun o : StrictUtility X => ∑ i, choiceIndicator o (A i) (x i)) m ∧
        ∑ i, P (A i) (x i) ≤ m := by
  refine forall₃_congr fun k x A => forall_congr' fun _ => ?_
  have h : ∀ o : StrictUtility X, ∑ i, choiceIndicator o (A i) (x i) =
      ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0 := fun o =>
    Finset.sum_congr rfl fun i _ => by simp only [choiceIndicator]; congr
  simp only [h]
  have hg : IsGreatest (Set.range fun o : StrictUtility X =>
      ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0)
      (Finset.univ.sup' (Finset.univ_nonempty_iff.2 CE.StochasticChoice.strictUtility_nonempty)
        fun o : StrictUtility X => ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0) := by
    constructor
    · obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty_iff.2 CE.StochasticChoice.strictUtility_nonempty)
        fun o : StrictUtility X => ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0
      exact ⟨o, ho.symm⟩
    · rintro _ ⟨o, rfl⟩
      exact Finset.le_sup' (fun o : StrictUtility X =>
        ∑ i, if ∀ y ∈ A i, o y ≤ o (x i) then (1 : ℝ) else 0) (Finset.mem_univ o)
  exact ⟨fun h => ⟨_, hg, h⟩, fun ⟨m, hm, hle⟩ => hle.trans (hm.unique hg).le⟩

/-- **Axiom 2.11, Coherency** (Strzalecki, p. 25; Clark), for data on the menus in `D`: for all
finite sequences of pairs `(xᵢ, Aᵢ)` with `xᵢ ∈ Aᵢ` and of real numbers `λᵢ`, if
`∑ λᵢ p_≽(xᵢ, Aᵢ) ≥ 0` for every strict preference, then `∑ λᵢ ρ(xᵢ, Aᵢ) ≥ 0`. -/
def Coherency [Fintype X] (D : Set (Finset X)) (P : Finset X → X → ℝ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → X) (A : Fin k → Finset X) (l : Fin k → ℝ),
    (∀ i, A i ∈ D ∧ x i ∈ A i) →
      (∀ o : StrictUtility X, 0 ≤ ∑ i, l i * choiceIndicator o (A i) (x i)) →
        0 ≤ ∑ i, l i * P (A i) (x i)

/-- Coherency for a family of pairs indexed by any finite type. -/
theorem Coherency.of_fintype [Fintype X] {D : Set (Finset X)} {P : Finset X → X → ℝ}
    (h : Coherency D P) {ι : Type*} [Fintype ι] (x : ι → X) (A : ι → Finset X) (l : ι → ℝ)
    (hA : ∀ i, A i ∈ D ∧ x i ∈ A i)
    (hl : ∀ o : StrictUtility X, 0 ≤ ∑ i, l i * choiceIndicator o (A i) (x i)) :
    0 ≤ ∑ i, l i * P (A i) (x i) := by
  let e := (Fintype.equivFin ι).symm
  have h1 := h _ (fun i => x (e i)) (fun i => A (e i)) (fun i => l (e i)) (fun i => hA _)
    fun o => by
      rw [e.sum_comp fun i => l i * choiceIndicator o (A i) (x i)]
      exact hl o
  rwa [e.sum_comp fun i => l i * P (A i) (x i)] at h1

/-- **Coherency implies the Block-Marschak axiom** (Strzalecki, p. 25): take the pairs `(x, B)` with
`B ⊇ A` and the numbers `λ = (-1)^{|B \ A|}`. -/
theorem claim_2_3_coherency_blockMarschak [Fintype X] [DecidableEq X] {ρ : SCF X}
    (h : Coherency Set.univ ρ.P) : BlockMarschakAxiom ρ := by
  intro A x hx
  let ι := {B : Finset X // A ⊆ B}
  have hsum : ∀ f : Finset X → ℝ, ∑ B : ι, (-1) ^ (B.1 \ A).card * f B.1 =
      ∑ B with A ⊆ B, (-1) ^ (B \ A).card * f B := fun f =>
    (Finset.sum_subtype (Finset.univ.filter fun B => A ⊆ B) (by simp)
      fun B => (-1) ^ (B \ A).card * f B).symm
  have h1 := h.of_fintype (ι := ι) (fun _ => x) (fun B => B.1) (fun B => (-1) ^ (B.1 \ A).card)
    (fun B => ⟨trivial, B.2 hx⟩) fun o => ?_
  · rw [hsum fun B => ρ.P B x] at h1
    exact h1
  · rw [hsum fun B => choiceIndicator o B x]
    have h2 : ∀ B : Finset X, choiceIndicator o B x =
        ∑ C with B ⊆ C, if o ∈ starEvent C x then (1 : ℝ) else 0 := by
      intro B
      have h3 : ∀ C : Finset X, o ∈ starEvent C x ↔
          (CE.StochasticChoice.strictlyAbove o x)ᶜ = C := fun C => by
        rw [mem_starEvent]
        exact ⟨fun h => by rw [h, compl_compl], fun h => by rw [← h, compl_compl]⟩
      simp only [h3]
      rw [Finset.sum_ite_eq]
      have h4 : (∀ y ∈ B, o y ≤ o x) ↔ B ⊆ (CE.StochasticChoice.strictlyAbove o x)ᶜ := by
        rw [Finset.subset_compl_comm, ← CE.StochasticChoice.best_compl_iff, compl_compl]
      by_cases hp : ∀ y ∈ B, o y ≤ o x
      · rw [choiceIndicator, ite_eq_left hp, ite_eq_left (by simpa using h4.1 hp)]
      · rw [choiceIndicator, ite_eq_right hp, ite_eq_right (by simpa using fun h => hp (h4.2 h))]
    rw [← (claim_2_3_moebius _ _).1 h2 A]
    split_ifs <;> norm_num

/-! ### Random utility on a family of menus -/

/-- **Random utility for data on the menus in `D`** (Definition 1.8 with an arbitrary domain,
Strzalecki, p. 26): the data are the maximum probabilities of a random utility function. -/
def HasRUOn (D : Set (Finset X)) (P : Finset X → X → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (U : Ω → X → ℝ), IsProbabilityMeasure Q ∧
    Measurable U ∧ ∀ A ∈ D, ∀ x ∈ A, P A x = Q.real (argmaxEvent U A x)

/-- Every utility function on a finite set is refined by a strict preference. -/
theorem exists_strictUtility_refining [Fintype X] (u : X → ℝ) :
    ∃ o : StrictUtility X, ∀ x y, u y < u x → o y < o x := by
  let f : X → ℝ ×ₗ Fin (Fintype.card X) := fun x => toLex (u x, Fintype.equivFin X x)
  have hf : Function.Injective f := fun x y h =>
    (Fintype.equivFin X).injective (congrArg (fun p => (ofLex p).2) h)
  obtain ⟨o, ho, -⟩ := CE.StochasticChoice.strictUtility_existsUnique_of_injective hf
  exact ⟨o, fun x y h => (ho y x).2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))⟩

/-- If the maximum probabilities on `A` sum to one, then the maximizer is unique with probability
one. -/
theorem ae_unique_of_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {U : Ω → X → ℝ} (hU : Measurable U) {A : Finset X}
    (h : ∑ x ∈ A, Q.real (argmaxEvent U A x) = 1) :
    ∀ᵐ ω ∂Q, ∀ x ∈ A, ∀ y ∈ A, ω ∈ argmaxEvent U A x → ω ∈ argmaxEvent U A y → x = y := by
  classical
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at h
  let f : Ω → ℝ := fun ω => ∑ x ∈ A, (argmaxEvent U A x).indicator 1 ω
  have hint : ∀ x, Integrable ((argmaxEvent U A x).indicator (1 : Ω → ℝ)) Q := fun x =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_argmaxEvent hU A x)
  have hfi : Integrable f Q := integrable_finsetSum A fun x _ => hint x
  have hf1 : ∀ ω, 1 ≤ f ω := by
    intro ω
    obtain ⟨x, hx, hmax⟩ := A.exists_max_image (U ω) hA
    have h1 : (argmaxEvent U A x).indicator (1 : Ω → ℝ) ω = 1 := 
      Set.indicator_of_mem (show ω ∈ argmaxEvent U A x from hmax) _
    rw [← h1]
    exact Finset.single_le_sum (f := fun x => (argmaxEvent U A x).indicator (1 : Ω → ℝ) ω)
      (fun y _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) hx
  have hf2 : ∫ ω, f ω ∂Q = 1 := by
    rw [← h, integral_finsetSum A fun x _ => hint x]
    exact Finset.sum_congr rfl fun x _ =>
      integral_indicator_one (measurableSet_argmaxEvent hU A x)
  have h2 : ∫ ω, (f ω - 1) ∂Q = 0 := by
    rw [integral_sub hfi (integrable_const 1), hf2]
    simp
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hf1 ω))
    (hfi.sub (integrable_const 1))).1 h2
  filter_upwards [h3] with ω hω x hx y hy hxω hyω
  by_contra hne
  have h4 : f ω = 1 := sub_eq_zero.1 hω
  have h5 : ∑ z ∈ ({x, y} : Finset X), (argmaxEvent U A z).indicator (1 : Ω → ℝ) ω ≤ f ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · exact Finset.mem_singleton.1 hz ▸ hy)
      fun z _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  rw [Finset.sum_pair hne, Set.indicator_of_mem hxω, Set.indicator_of_mem hyω, h4] at h5
  norm_num at h5

/-- **Random utility implies Coherency**, for data on an arbitrary family of menus. -/
theorem HasRUOn.coherency [Fintype X] {D : Set (Finset X)} (d : BudgetData X D)
    (h : HasRUOn D d.P) : Coherency D d.P := by
  classical
  obtain ⟨Ω, m, Q, U, hQ, hU, h⟩ := h
  intro k x A l hA hl
  have hu : ∀ᵐ ω ∂Q, ∀ i, ∀ x' ∈ A i, ∀ y ∈ A i,
      ω ∈ argmaxEvent U (A i) x' → ω ∈ argmaxEvent U (A i) y → x' = y := by
    refine ae_all_iff.2 fun i => ae_unique_of_sum_eq_one hU ?_
    rw [← d.sum_eq_one (A i) (hA i).1 ⟨x i, (hA i).2⟩]
    exact Finset.sum_congr rfl fun y hy => (h (A i) (hA i).1 y hy).symm
  have hint : ∀ i, Integrable
      (fun ω => l i * (argmaxEvent U (A i) (x i)).indicator (1 : Ω → ℝ) ω) Q := fun i =>
    ((integrable_const (1 : ℝ)).indicator (measurableSet_argmaxEvent hU _ _)).const_mul _
  have h1 : ∑ i, l i * d.P (A i) (x i) =
      ∫ ω, ∑ i, l i * (argmaxEvent U (A i) (x i)).indicator (1 : Ω → ℝ) ω ∂Q := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one (measurableSet_argmaxEvent hU _ _),
      h (A i) (hA i).1 _ (hA i).2]
  rw [h1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with ω hω
  obtain ⟨o, ho⟩ := exists_strictUtility_refining (U ω)
  refine (hl o).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  obtain ⟨z, hz, hmax⟩ := (A i).exists_max_image (U ω) ⟨x i, (hA i).2⟩
  by_cases hp : ω ∈ argmaxEvent U (A i) (x i)
  · rw [Set.indicator_of_mem hp, choiceIndicator, ite_eq_left]
    · rfl
    · intro y hy
      by_contra hlt
      have h2 : ¬ U ω y < U ω (x i) := fun h3 => hlt (ho _ _ h3).le
      have h3 : ω ∈ argmaxEvent U (A i) y := fun w hw => (hp w hw).trans (not_lt.1 h2)
      exact hlt (hω i _ (hA i).2 y hy hp h3 ▸ le_rfl)
  · rw [Set.indicator_of_notMem hp, choiceIndicator, ite_eq_right]
    intro h2
    have h3 : U ω (x i) < U ω z := by
      by_contra h4
      exact hp fun w hw => (hmax w hw).trans (not_lt.1 h4)
    exact absurd (h2 z hz) (not_le.2 (ho _ _ h3))

/-- **Coherency implies random utility**, for data on an arbitrary family of menus: Farkas'
lemma. -/
theorem Coherency.rationalizable [Fintype X] [DecidableEq X] {D : Set (Finset X)}
    {d : BudgetData X D} (h : Coherency D d.P) : d.Rationalizable := by
  classical
  by_contra hn
  obtain ⟨η, θ, h1, h2⟩ := (CE.StochasticChoice.equation_7_8_7_9 d).1 hn
  by_cases hD : ∃ A₀ ∈ D, A₀.Nonempty
  · obtain ⟨A₀, hA₀, hne⟩ := hD
    let ι := {r : Finset X × X // r.1 ∈ D ∧ r.2 ∈ r.1}
    have key : ∀ f : Finset X × X → ℝ, (∀ r, ¬ (r.1 ∈ D ∧ r.2 ∈ r.1) → f r = 0) →
        (∑ x ∈ A₀, f (A₀, x) = 1) →
        ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) * f r.1 = -(∑ r, η r * f r + θ) := by
      intro f hf hs
      have h3 : ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) * f r.1 =
          ∑ r : Finset X × X, -(η r + if r.1 = A₀ then θ else 0) * f r := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun r : Finset X × X => r.1 ∈ D ∧ r.2 ∈ r.1)
          (by simp) fun r => -(η r + if r.1 = A₀ then θ else 0) * f r]
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        rw [hf r (by simpa using hr), mul_zero]
      have h4 : ∑ r : Finset X × X, (if r.1 = A₀ then θ else 0) * f r = θ := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single A₀]
        · simp only [ite_true]
          rw [← Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ A₀), hs, mul_one]
          exact fun x _ hx => hf _ fun h => hx h.2
        · intro A _ hA
          simp [hA]
        · simp
      rw [h3]
      simp only [neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [h4]
    have h3 := h.of_fintype (ι := ι) (fun r => r.1.2) (fun r => r.1.1)
      (fun r => -(η r.1 + if r.1.1 = A₀ then θ else 0)) (fun r => r.2) fun o => ?_
    · have h4 := key (CE.StochasticChoice.choiceVector D d.P)
        (fun r hr => ite_eq_right hr) (by
          rw [← d.sum_eq_one A₀ hA₀ hne]
          exact Finset.sum_congr rfl fun x hx => ite_eq_left ⟨hA₀, hx⟩)
      have h5 : ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) * d.P r.1.1 r.1.2 =
          ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) *
            CE.StochasticChoice.choiceVector D d.P r.1 :=
        Finset.sum_congr rfl fun r _ => by
          rw [CE.StochasticChoice.choiceVector, ite_eq_left r.2]
      rw [h5, h4] at h3
      linarith
    · have h4 := key (fun r => CE.StochasticChoice.choiceMatrix D r o)
        (fun r hr => ite_eq_right fun h => hr h.1) (by
          rw [← CE.StochasticChoice.sum_best_indicator o hne]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [CE.StochasticChoice.choiceMatrix, hA₀, hx, true_and])
      have h5 : ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) *
          choiceIndicator o r.1.1 r.1.2 =
          ∑ r : ι, -(η r.1 + if r.1.1 = A₀ then θ else 0) *
            CE.StochasticChoice.choiceMatrix D r.1 o :=
        Finset.sum_congr rfl fun r _ => by
          simp only [CE.StochasticChoice.choiceMatrix, choiceIndicator, r.2, true_and]
          congr!
      rw [h5, h4]
      linarith [h1 o]
  · refine hn ⟨_, CE.StochasticChoice.uniform_isPreferenceDistribution, fun A hA x hx => ?_⟩
    exact absurd ⟨A, hA, x, hx⟩ hD

/-- Data on a family of menus are rationalizable iff they are the restriction of a random utility
stochastic choice function on all menus. -/
theorem rationalizable_iff_extension [Fintype X] [DecidableEq X] {D : Set (Finset X)}
    (d : BudgetData X D) :
    d.Rationalizable ↔ ∃ ρ : SCF X, HasRU ρ ∧ ∀ A ∈ D, ∀ x ∈ A, d.P A x = ρ.P A x := by
  constructor
  · rintro ⟨μ, hμ, h⟩
    have h1 := CE.StochasticChoice.inducedSystem_rationalizes μ hμ
    exact ⟨CE.StochasticChoice.inducedSystem μ hμ, (hasPreferenceRep_iff_hasRU _).1 ⟨μ, h1⟩,
      fun A hA x hx => (h A hA x hx).trans (h1.2 A trivial x hx).symm⟩
  · rintro ⟨ρ, hρ, h⟩
    obtain ⟨μ, hμ, h1⟩ := (hasPreferenceRep_iff_hasRU ρ).2 hρ
    exact ⟨μ, hμ, fun A hA x hx => (h A hA x hx).trans (h1 A trivial x hx)⟩

/-- A random utility stochastic choice function gives random utility for its restriction. -/
theorem HasRU.hasRUOn {ρ : SCF X} (h : HasRU ρ) {D : Set (Finset X)} {P : Finset X → X → ℝ}
    (hP : ∀ A ∈ D, ∀ x ∈ A, P A x = ρ.P A x) : HasRUOn D P := by
  obtain ⟨Ω, m, Q, U, h⟩ := h
  exact ⟨Ω, m, Q, U, h.isProb, h.measurable,
    fun A hA x hx => (hP A hA x hx).trans (h.prob_eq A x hx)⟩

/-! ### Theorem 2.12 -/

/-- **Theorem 2.12, (i), (iii) and (iv) on an arbitrary domain** (Strzalecki, p. 26; Clark, McFadden
and Richter). For choice probabilities on an arbitrary family `D` of menus of a finite set `X` the
following are equivalent: random utility; a distribution over strict preferences; a random utility
stochastic choice function on all menus that extends the data; Coherency; ARSP. -/
theorem theorem_2_12_domain [Fintype X] [DecidableEq X] {D : Set (Finset X)}
    (d : BudgetData X D) :
    List.TFAE [HasRUOn D d.P, d.Rationalizable,
      ∃ ρ : SCF X, HasRU ρ ∧ ∀ A ∈ D, ∀ x ∈ A, d.P A x = ρ.P A x,
      Coherency D d.P, ARSP D d.P] := by
  tfae_have 2 ↔ 3 := rationalizable_iff_extension d
  tfae_have 3 → 1 := fun ⟨_, h1, h2⟩ => h1.hasRUOn h2
  tfae_have 1 → 4 := HasRUOn.coherency d
  tfae_have 4 → 2 := Coherency.rationalizable
  tfae_have 2 ↔ 5 := CE.StochasticChoice.remark_7_5 d
  tfae_finish

/-- For an SCF on all menus `HasRUOn` is `HasRU`. -/
theorem hasRUOn_univ [Finite X] (ρ : SCF X) : HasRUOn Set.univ ρ.P ↔ HasRU ρ :=
  ⟨fun ⟨Ω, m, Q, U, h1, h2, h3⟩ => ⟨Ω, m, Q, U, h1, h2, fun A x hx => h3 A trivial x hx⟩,
    fun h => h.hasRUOn fun _ _ _ _ => rfl⟩

/-- **Theorem 2.12** (Strzalecki, p. 26). For a stochastic choice function `ρ` on a finite set `X`
the following are equivalent: (i) `ρ ∼ RU`; (ii) the Block-Marschak axiom; (iii) Coherency; (iv)
ARSP. -/
theorem theorem_2_12 [Fintype X] [DecidableEq X] (ρ : SCF X) :
    List.TFAE [HasRU ρ, BlockMarschakAxiom ρ, Coherency Set.univ ρ.P, ARSP Set.univ ρ.P] := by
  have h := theorem_2_12_domain (ρ.restrict Set.univ)
  tfae_have 1 ↔ 2 := (blockMarschakAxiom_iff_hasRU ρ).symm
  tfae_have 1 ↔ 3 := (hasRUOn_univ ρ).symm.trans (h.out 1 4)
  tfae_have 1 ↔ 4 := (hasRUOn_univ ρ).symm.trans (h.out 1 5)
  tfae_finish

/-- **Data on an incomplete domain**: the hypotheses of `theorem_2_12_domain` hold for the cycle
where `0` is chosen from `{0, 1}`, `1` from `{1, 2}` and `2` from `{0, 2}` with probability `t`; for
`t = 1/2` it is random utility and for `t = 1` it is not. -/
theorem theorem_2_12_domain_instance (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ d : BudgetData (Fin 3) {{0, 1}, {1, 2}, {0, 2}},
      d.P {0, 1} 0 = t ∧ d.P {1, 2} 1 = t ∧ d.P {0, 2} 2 = t ∧
        (t = 1 / 2 → HasRUOn {{0, 1}, {1, 2}, {0, 2}} d.P) ∧
        (t = 1 → ¬ HasRUOn {{0, 1}, {1, 2}, {0, 2}} d.P) := by
  let r : Finset (Fin 3) → Fin 3 → ℝ := fun A x =>
    if (A = {0, 1} ∧ x = 0) ∨ (A = {1, 2} ∧ x = 1) ∨ (A = {0, 2} ∧ x = 2) then t else 1 - t
  have e1 : r {0, 1} 0 = t := ite_eq_left (by decide)
  have e2 : r {0, 1} 1 = 1 - t := ite_eq_right (by decide)
  have e3 : r {1, 2} 1 = t := ite_eq_left (by decide)
  have e4 : r {1, 2} 2 = 1 - t := ite_eq_right (by decide)
  have e5 : r {0, 2} 2 = t := ite_eq_left (by decide)
  have e6 : r {0, 2} 0 = 1 - t := ite_eq_right (by decide)
  let d : BudgetData (Fin 3) {{0, 1}, {1, 2}, {0, 2}} :=
    { P := r
      nonneg := fun A _ x _ => by
        simp only [r]
        split_ifs <;> linarith
      sum_eq_one := by
        rintro A (rfl | rfl | rfl) -
        · rw [Finset.sum_pair (by decide), e1, e2]
          ring
        · rw [Finset.sum_pair (by decide), e3, e4]
          ring
        · rw [Finset.sum_pair (by decide), e6, e5]
          ring }
  refine ⟨d, e1, e3, e5, fun ht => ?_, fun ht hu => ?_⟩
  · refine ((theorem_2_12_domain d).out 1 5).2 ((theorem_2_12_domain d).out 2 5 |>.1 ?_)
    refine ⟨mixPreference (fun _ : Fin 2 => 1 / 2) ![Equiv.refl _, Equiv.swap 0 2],
      isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _, ?_⟩
    have h2 : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Set (Finset (Fin 3))), ∀ x ∈ A,
        r A x = 1 / 2 := by
      intro A _ x _
      simp only [r, ht]
      split_ifs <;> norm_num
    intro A hA x hx
    refine (h2 A hA x hx).trans ?_
    rw [sum_mixPreference, Finset.sum_const]
    have h3 : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))), ∀ x ∈ A,
        (Finset.univ.filter fun i : Fin 2 => ∀ y ∈ A,
          (![Equiv.refl _, Equiv.swap 0 2] : Fin 2 → Equiv.Perm (Fin 3)) i y ≤
            (![Equiv.refl _, Equiv.swap 0 2] : Fin 2 → Equiv.Perm (Fin 3)) i x).card = 1 := by
      decide
    have h4 := h3 A (by simpa using hA) x hx
    refine Eq.trans ?_ (congrArg (fun n : ℕ => n • (1 / 2 : ℝ)) (Eq.trans ?_ h4)).symm
    · norm_num
    · congr!
  · have h2 : ARSP _ d.P := ((theorem_2_12_domain d).out 1 5).1 hu
    obtain ⟨o, ho⟩ := h2.exists_preference (ι := Fin 3) ![0, 1, 2] ![{0, 1}, {1, 2}, {0, 2}]
      fun i => by fin_cases i <;> simp
    have h3 : ∀ o : StrictUtility (Fin 3), ¬ ((∀ y ∈ ({0, 1} : Finset (Fin 3)), o y ≤ o 0) ∧
        (∀ y ∈ ({1, 2} : Finset (Fin 3)), o y ≤ o 1) ∧
        ∀ y ∈ ({0, 2} : Finset (Fin 3)), o y ≤ o 2) := by decide
    have h4 : d.P {0, 1} 0 + d.P {1, 2} 1 + d.P {0, 2} 2 ≤
        (if ∀ y ∈ ({0, 1} : Finset (Fin 3)), o y ≤ o 0 then (1 : ℝ) else 0) +
          (if ∀ y ∈ ({1, 2} : Finset (Fin 3)), o y ≤ o 1 then (1 : ℝ) else 0) +
          (if ∀ y ∈ ({0, 2} : Finset (Fin 3)), o y ≤ o 2 then (1 : ℝ) else 0) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at ho
      convert ho <;> rfl
    have h5 : d.P {0, 1} 0 + d.P {1, 2} 1 + d.P {0, 2} 2 = 3 := by
      have h6 : d.P {0, 1} 0 + d.P {1, 2} 1 + d.P {0, 2} 2 = t + t + t := by
        rw [← e1.trans rfl]
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (e3.trans e1.symm)) (e5.trans e1.symm)
      rw [h6, ht]
      norm_num
    rw [h5] at h4
    by_cases p1 : ∀ y ∈ ({0, 1} : Finset (Fin 3)), o y ≤ o 0
    · by_cases p2 : ∀ y ∈ ({1, 2} : Finset (Fin 3)), o y ≤ o 1
      · by_cases p3 : ∀ y ∈ ({0, 2} : Finset (Fin 3)), o y ≤ o 2
        · exact h3 o ⟨p1, p2, p3⟩
        · rw [ite_eq_left p1, ite_eq_left p2, ite_eq_right p3] at h4
          norm_num at h4
      · rw [ite_eq_left p1, ite_eq_right p2] at h4
        split_ifs at h4 <;> norm_num at h4
    · rw [ite_eq_right p1] at h4
      split_ifs at h4 <;> norm_num at h4

/-! ### ARSP as a convex hull -/

/-- The pairs of a menu in `D` and one of its elements. -/
abbrev ItemMenu (D : Set (Finset X)) := {r : Finset X × X // r.1 ∈ D ∧ r.2 ∈ r.1}

/-- **Random utility means that `ρ` is in the convex hull of the vectors `p_≽`** (Strzalecki, p. 25;
Stoye), for data on an arbitrary family of menus. -/
theorem claim_2_3_convex_hull [Fintype X] {D : Set (Finset X)}
    (d : BudgetData X D) : HasRUOn D d.P ↔ (fun r : ItemMenu D => d.P r.1.1 r.1.2) ∈
      convexHull ℝ (Set.range fun (o : StrictUtility X) (r : ItemMenu D) =>
        choiceIndicator o r.1.1 r.1.2) := by
  classical
  refine ((theorem_2_12_domain d).out 1 2 : HasRUOn D d.P ↔ d.Rationalizable).trans ?_
  have key : ∀ μ : StrictUtility X → ℝ, IsPreferenceDistribution μ →
      (Rationalizes D d.P μ ↔ (fun r : ItemMenu D => d.P r.1.1 r.1.2) =
        ∑ o, μ o • fun r : ItemMenu D => choiceIndicator o r.1.1 r.1.2) := by
    intro μ hμ
    rw [CE.StochasticChoice.rationalizes_iff_indicator]
    simp only [hμ, true_and]
    constructor
    · intro h
      funext r
      rw [h r.1.1 r.2.1 r.1.2 r.2.2, Finset.sum_apply]
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, choiceIndicator]
    · intro h A hA x hx
      have h1 := congrFun h ⟨(A, x), hA, hx⟩
      rw [Finset.sum_apply] at h1
      refine h1.trans (Finset.sum_congr rfl fun o _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, choiceIndicator]
  constructor
  · rintro ⟨μ, hμ⟩
    rw [(key μ hμ.1).1 hμ]
    exact (convex_convexHull ℝ _).sum_mem (fun o _ => hμ.1.1 o) hμ.1.2
      fun o _ => subset_convexHull ℝ _ ⟨o, rfl⟩
  · intro h
    obtain ⟨μ, h0, h1, h2⟩ : ∃ μ : StrictUtility X → ℝ, (∀ o, 0 ≤ μ o) ∧ ∑ o, μ o = 1 ∧
        ∑ o, μ o • (fun r : ItemMenu D => choiceIndicator o r.1.1 r.1.2) =
          fun r : ItemMenu D => d.P r.1.1 r.1.2 := by
      refine convexHull_min (t := {v | ∃ μ : StrictUtility X → ℝ, (∀ o, 0 ≤ μ o) ∧
        ∑ o, μ o = 1 ∧ ∑ o, μ o • (fun r : ItemMenu D => choiceIndicator o r.1.1 r.1.2) = v})
        ?_ ?_ h
      · rintro _ ⟨o, rfl⟩
        refine ⟨fun τ => if τ = o then 1 else 0, fun τ => ?_, by simp, by simp⟩
        dsimp only
        split_ifs <;> norm_num
      · rintro _ ⟨μ, h0, h1, rfl⟩ _ ⟨ν, k0, k1, rfl⟩ a b ha hb hab
        refine ⟨fun o => a * μ o + b * ν o, fun o => add_nonneg (mul_nonneg ha (h0 o))
          (mul_nonneg hb (k0 o)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, k1, mul_one,
            mul_one, hab]
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    exact ⟨μ, (key μ ⟨h0, h1⟩).2 h2.symm⟩

/-- **It is enough to check natural numbers** (Strzalecki, p. 25): `ρ` is random utility iff
`⟨ρ, λ⟩ ≤ max_≽ ⟨p_≽, λ⟩` for all vectors `λ` of natural numbers. -/
theorem claim_2_3_natural_weights [Fintype X] {D : Set (Finset X)}
    [Fintype (ItemMenu D)] (d : BudgetData X D) :
    HasRUOn D d.P ↔ ∀ l : ItemMenu D → ℕ, ∃ m,
      IsGreatest (Set.range fun o : StrictUtility X =>
        ∑ r, choiceIndicator o r.1.1 r.1.2 * (l r : ℝ)) m ∧
        ∑ r : ItemMenu D, d.P r.1.1 r.1.2 * (l r : ℝ) ≤ m := by
  classical
  constructor
  · intro h l
    let c : StrictUtility X → ℝ := fun o => ∑ r, choiceIndicator o r.1.1 r.1.2 * (l r : ℝ)
    have : Nonempty (StrictUtility X) := CE.StochasticChoice.strictUtility_nonempty
    obtain ⟨o₀, h₀⟩ := Finite.exists_max c
    refine ⟨c o₀, ⟨⟨o₀, rfl⟩, by rintro _ ⟨o, rfl⟩; exact h₀ o⟩, ?_⟩
    have h1 := (claim_2_3_convex_hull d).1 h
    have h2 : convexHull ℝ (Set.range fun (o : StrictUtility X) (r : ItemMenu D) =>
        choiceIndicator o r.1.1 r.1.2) ⊆ {v | ∑ r, v r * (l r : ℝ) ≤ c o₀} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨o, rfl⟩
        exact h₀ o
      · intro v hv w hw a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hv hw ⊢
        have h3 : ∑ r, (a • v + b • w) r * (l r : ℝ) =
            a * ∑ r, v r * (l r : ℝ) + b * ∑ r, w r * (l r : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h3]
        calc _ ≤ a * c o₀ + b * c o₀ := add_le_add (mul_le_mul_of_nonneg_left hv ha)
              (mul_le_mul_of_nonneg_left hw hb)
          _ = c o₀ := by rw [← add_mul, hab, one_mul]
    exact h2 h1
  · intro h
    refine ((theorem_2_12_domain d).out 1 2).2 ?_
    by_contra hn
    obtain ⟨η, hη⟩ := (CE.StochasticChoice.equation_7_8_7_9 d).1 hn
    obtain ⟨m, hm⟩ := CE.StochasticChoice.claim_7_1_natural_weights d
      ((CE.StochasticChoice.equation_7_10 D d.P η).1 hη)
    obtain ⟨_, ⟨⟨o, rfl⟩, -⟩, hle⟩ := h fun r => m r.1
    refine absurd hle (not_le.2 ?_)
    have h3 : ∀ f : Finset X × X → ℝ, (∀ r, ¬ (r.1 ∈ D ∧ r.2 ∈ r.1) → f r = 0) →
        ∑ r : ItemMenu D, f r.1 * (m r.1 : ℝ) = ∑ r, (m r : ℝ) * f r := by
      intro f hf
      rw [← Finset.sum_subtype (Finset.univ.filter fun r : Finset X × X => r.1 ∈ D ∧ r.2 ∈ r.1)
        (by simp) fun r => f r * (m r : ℝ)]
      rw [Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by
        rw [hf r (by simpa using hr), zero_mul]]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    have h4 := h3 (CE.StochasticChoice.choiceVector D d.P) fun r hr => ite_eq_right hr
    have h5 := h3 (fun r => CE.StochasticChoice.choiceMatrix D r o)
      fun r hr => ite_eq_right fun h => hr h.1
    have h6 : ∑ r : ItemMenu D, d.P r.1.1 r.1.2 * (m r.1 : ℝ) =
        ∑ r : ItemMenu D, CE.StochasticChoice.choiceVector D d.P r.1 * (m r.1 : ℝ) :=
      Finset.sum_congr rfl fun r _ => by rw [CE.StochasticChoice.choiceVector, ite_eq_left r.2]
    have h7 : ∑ r : ItemMenu D, choiceIndicator o r.1.1 r.1.2 * (m r.1 : ℝ) =
        ∑ r : ItemMenu D, CE.StochasticChoice.choiceMatrix D r.1 o * (m r.1 : ℝ) :=
      Finset.sum_congr rfl fun r _ => by
        simp only [CE.StochasticChoice.choiceMatrix, choiceIndicator, r.2, true_and]
    refine (h7.trans h5).trans_lt ?_
    rw [h6, h4]
    exact hm o

end Strzalecki.RandomUtility
