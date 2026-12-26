/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.SavageTheorem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Adding coin tosses to the state space

Gilboa, Section 11.3.8, pp. 149-150, with footnote 81.

* `claim_11_3_coin_extension`: every finitely additive probability on `S`, with or without atoms,
  extends to a non-atomic one on `S × T`, where `T` describes the tosses of a coin; nothing is
  assumed about the coin except that beliefs about it are non-atomic.
* `claim_11_3_preference_extension`: then an expected utility relation on acts on `S`, which need
  not satisfy P6, extends to a relation on acts on `S × T` that satisfies P1-P7.
* `footnote_81`: if the tosses are independent with the same unknown bias, then in consecutive
  pairs the patterns (Head, Tail) and (Tail, Head) are equally likely, one of them occurs with
  probability one, and each is the first to occur with probability one half.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations MeasureTheory

variable {S X : Type*}

/-! ### The product state space -/

/-- The product of two finitely additive probabilities: integrate the probability of the
sections. -/
noncomputable def coinProduct {T : Type*} (μ : Set S → ℝ) (ρ : Set T → ℝ) (C : Set (S × T)) : ℝ :=
  faIntegral μ fun s => ρ {t | (s, t) ∈ C}

theorem coinProduct_isFiniteProb {T : Type*} {μ : Set S → ℝ} {ρ : Set T → ℝ}
    (h : IsFiniteProb Set.univ μ) (h' : IsFiniteProb Set.univ ρ) :
    IsFiniteProb Set.univ (coinProduct μ ρ) := by
  have hb : ∀ C : Set (S × T), IsBoundedFn fun s => ρ {t | (s, t) ∈ C} := fun C =>
    ⟨1, fun s => abs_le.2 ⟨by linarith [prob_nonneg h' {t | (s, t) ∈ C}], prob_le_one h' _⟩⟩
  refine ⟨fun C _ => ?_, fun C _ D _ hd => ?_, ?_⟩
  · have := faIntegral_mono h (bounded_const 0) (hb C) fun s => prob_nonneg h' _
    rwa [faIntegral_const h] at this
  · unfold coinProduct
    rw [← faIntegral_add h (hb C) (hb D)]
    congr 1
    funext s
    exact prob_add h' (A := {t | (s, t) ∈ C}) (B := {t | (s, t) ∈ D})
      (Set.disjoint_left.2 fun t h1 h2 => Set.disjoint_left.1 hd h1 h2)
  · unfold coinProduct
    simp only [Set.mem_univ, Set.ofPred_true, h'.univ_eq]
    exact faIntegral_const h 1

/-- **Adding a coin removes the atoms** (Gilboa, p. 149): for every probability `μ` on `S` and every
non-atomic probability `ρ` on the tosses there is a non-atomic probability on the product space with
these two marginals. -/
theorem claim_11_3_coin_extension {T : Type*} {μ : Set S → ℝ} {ρ : Set T → ℝ}
    (h : IsFiniteProb Set.univ μ) (h' : IsFiniteProb Set.univ ρ) (hn : IsNonAtomic Set.univ ρ) :
    ∃ ν : Set (S × T) → ℝ, IsFiniteProb Set.univ ν ∧ IsNonAtomic Set.univ ν ∧
      (∀ A : Set S, ν (Prod.fst ⁻¹' A) = μ A) ∧ ∀ B : Set T, ν (Prod.snd ⁻¹' B) = ρ B := by
  classical
  have hsnd : ∀ B : Set T, coinProduct μ ρ (Prod.snd ⁻¹' B) = ρ B := fun B =>
    faIntegral_const h (ρ B)
  refine ⟨coinProduct μ ρ, coinProduct_isFiniteProb h h', ?_, fun A => ?_, hsnd⟩
  · rw [nonAtomic_iff_smallPartitions (coinProduct_isFiniteProb h h') isSigmaAlgebra_univ]
    intro ε hε
    obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions h' isSetAlgebra_univ ε hε
    refine ⟨n, fun i => Prod.snd ⁻¹' P i, fun _ => trivial, ⟨fun i j hij =>
      (hP.disjoint hij).preimage _, ?_⟩, fun i => ?_⟩
    · rw [← Set.preimage_iUnion, hP.iUnion_eq, Set.preimage_univ]
    · rw [hsnd]
      exact hs i
  · rw [← faIntegral_indicator h A]
    unfold coinProduct
    congr 1
    funext s
    by_cases hs : s ∈ A
    · simp [hs, h'.univ_eq]
    · simp [hs, prob_empty h']

/-- There are non-atomic beliefs about infinitely many tosses of a coin. -/
theorem coin_beliefs_exist : ∃ ρ : Set (ℕ → Bool) → ℝ, IsFiniteProb Set.univ ρ ∧
    IsNonAtomic Set.univ ρ := exists_nonAtomic_iff_infinite.2 inferInstance

/-- **Extending the preference** (Gilboa, pp. 149-150): a relation on acts on `S` given by expected
utility for any finitely additive probability, for example on a finite `S`, is the restriction to
acts that ignore the coin of a relation on acts on `S × {H, T}^ℕ` that satisfies P1-P7. -/
theorem claim_11_3_preference_extension {μ : Set S → ℝ} {u : X → ℝ}
    {r : (S → X) → (S → X) → Prop} (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) :
    ∃ r' : (S × (ℕ → Bool) → X) → (S × (ℕ → Bool) → X) → Prop,
      (AxiomP1 r' ∧ AxiomP2 r' ∧ AxiomP3 r' ∧ AxiomP4 r' ∧ AxiomP5 r' ∧ AxiomP6 r' ∧
        AxiomP7 r') ∧ ∀ f g : S → X, r' (fun p => f p.1) (fun p => g p.1) ↔ r f g := by
  obtain ⟨ρ, h', hn⟩ := coin_beliefs_exist
  obtain ⟨ν, hν, hνn, hfst, -⟩ := claim_11_3_coin_extension h h' hn
  refine ⟨euPref ν u, theorem_6.2 ⟨ν, u, hν, hνn, hc, hb, fun _ _ => Iff.rfl⟩, fun f g => ?_⟩
  have e : ∀ f : S → X, faIntegral ν (fun p => u (f p.1)) = faIntegral μ fun s => u (f s) := by
    intro f
    rw [faIntegral_comp hν Prod.fst (u := fun s => u (f s)) (bounded_act hb f)]
    congr 1
    funext A
    exact hfst A
  rw [hr, ← e f, ← e g]
  rfl

/-! ### Footnote 81 -/

/-- The first of the pairs of tosses that shows two different sides shows `(a, b)`: all earlier
pairs show equal sides. -/
def firstUnequalPair (a b : Bool) : Set (ℕ → Bool × Bool) :=
  {ω | ∃ n, ω n = (a, b) ∧ ∀ m < n, (ω m).1 = (ω m).2}

/-- **A fair coin from an unknown one** (Gilboa, p. 149, footnote 81). Let the pairs of tosses be
independent, each with two independent tosses of a coin that shows both sides with positive
probability. Then (Head, Tail) and (Tail, Head) have the same probability in each pair, and each of
them comes first with probability `1 / 2`. By `footnote_81_sure` one of the two occurs with
probability one, so `1 / 2` is also the conditional probability given that one occurs. -/
theorem footnote_81 (β : Measure Bool) [IsProbabilityMeasure β] (h1 : β {true} ≠ 0)
    (h0 : β {false} ≠ 0) :
    (β.prod β) {(true, false)} = (β.prod β) {(false, true)} ∧
      Measure.infinitePi (fun _ : ℕ => β.prod β) (firstUnequalPair true false) = 1 / 2 ∧
      Measure.infinitePi (fun _ : ℕ => β.prod β) (firstUnequalPair false true) = 1 / 2 := by
  classical
  have hpair : ∀ a b : Bool, (β.prod β) {(a, b)} = β {a} * β {b} := by
    intro a b
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hsum : β {true} + β {false} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton _), ← measure_univ (μ := β)]
    congr 1
    ext b
    cases b <;> simp
  let E : Set (Bool × Bool) := {p | p.1 = p.2}
  have hE : (β.prod β) E = β {true} * β {true} + β {false} * β {false} := by
    rw [← hpair, ← hpair, ← measure_union (by simp) (measurableSet_singleton _)]
    congr 1
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [E]
  have key : ∀ a b : Bool, a ≠ b → β {a} * β {b} = β {true} * β {false} →
      Measure.infinitePi (fun _ : ℕ => β.prod β) (firstUnequalPair a b) = 1 / 2 := by
    intro a b hab hprod
    let t : ℕ → ℕ → Set (Bool × Bool) := fun n m => if m = n then {(a, b)} else E
    let B : ℕ → Set (ℕ → Bool × Bool) := fun n => Set.pi (Finset.range (n + 1)) (t n)
    have hB : ∀ n ω, ω ∈ B n ↔ ω n = (a, b) ∧ ∀ m < n, (ω m).1 = (ω m).2 := by
      intro n ω
      constructor
      · intro h
        refine ⟨?_, fun m hm => ?_⟩
        · have := h n (by simp)
          simpa [t] using this
        · have := h m (by simp; omega)
          simpa [t, hm.ne, E] using this
      · rintro ⟨h1, h2⟩ m hm
        have hm' : m < n + 1 := by simpa using hm
        by_cases hmn : m = n
        · subst hmn
          simp [t, h1]
        · have := h2 m (by omega)
          simpa [t, hmn, E] using this
    have hU : firstUnequalPair a b = ⋃ n, B n := by
      ext ω
      simp only [Set.mem_iUnion, hB]
      rfl
    have hd : Pairwise (Function.onFun Disjoint B) := by
      have aux : ∀ n m, n < m → Disjoint (B n) (B m) := by
        intro n m hnm
        refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
        have h3 := ((hB m ω).1 h2).2 n hnm
        rw [((hB n ω).1 h1).1] at h3
        exact h3
      intro n m hnm
      rcases lt_or_gt_of_ne hnm with h | h
      exacts [aux n m h, (aux m n h).symm]
    have hmt : ∀ n m, MeasurableSet (t n m) := fun n m => (Set.toFinite _).measurableSet
    have hBm : ∀ n, Measure.infinitePi (fun _ : ℕ => β.prod β) (B n) =
        ((β.prod β) E) ^ n * (β {true} * β {false}) := by
      intro n
      rw [Measure.infinitePi_pi _ fun m _ => hmt n m, Finset.prod_range_succ]
      congr 1
      · rw [Finset.prod_congr rfl fun m hm => by
          rw [show t n m = E by simp [t, (Finset.mem_range.1 hm).ne]]]
        simp
      · rw [show t n n = {(a, b)} by simp [t], hpair, hprod]
    rw [hU, measure_iUnion hd fun n => MeasurableSet.pi (Finset.countable_toSet _)
      fun m _ => hmt n m]
    simp only [hBm]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hE]
    -- the geometric series
    have hf : ∀ c : Bool, β {c} ≠ ⊤ := fun c => measure_ne_top _ _
    lift β {true} to NNReal using hf true with p
    lift β {false} to NNReal using hf false with q
    have hp : p ≠ 0 := by simpa using h1
    have hq : q ≠ 0 := by simpa using h0
    have hpq : p + q = 1 := by exact_mod_cast hsum
    have e : (1 : ENNReal) - (p * p + q * q) = 2 * (p * q) := by
      refine ENNReal.sub_eq_of_eq_add (by finiteness) ?_
      have : (1 : NNReal) = 2 * (p * q) + (p * p + q * q) := by
        have h2 : (1 : NNReal) = (p + q) * (p + q) := by rw [hpq, one_mul]
        rw [h2]
        ring
      exact_mod_cast this
    have hpq0 : (p : ENNReal) * q ≠ 0 := by simp [hp, hq]
    rw [e, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel hpq0 (by finiteness), mul_one, one_div]
  exact ⟨by rw [hpair, hpair, mul_comm], key true false (by simp) rfl,
    key false true (by simp) (mul_comm _ _)⟩

theorem measurableSet_firstUnequalPair (a b : Bool) : MeasurableSet (firstUnequalPair a b) := by
  have e : firstUnequalPair a b = ⋃ n : ℕ, ((fun ω : ℕ → Bool × Bool => ω n) ⁻¹' {(a, b)} ∩
      ⋂ m : ℕ, ⋂ _ : m < n, (fun ω : ℕ → Bool × Bool => ω m) ⁻¹' {p | p.1 = p.2}) := by
    ext ω
    simp [firstUnequalPair]
  rw [e]
  refine MeasurableSet.iUnion fun n =>
    ((measurable_pi_apply n) (Set.toFinite _).measurableSet).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply m) (Set.toFinite _).measurableSet)

/-- The event on which footnote 81 conditions has probability one: some pair of tosses shows two
different sides. -/
theorem footnote_81_sure (β : Measure Bool) [IsProbabilityMeasure β] (h1 : β {true} ≠ 0)
    (h0 : β {false} ≠ 0) : Measure.infinitePi (fun _ : ℕ => β.prod β)
      (firstUnequalPair true false ∪ firstUnequalPair false true) = 1 := by
  rw [measure_union ?_ (measurableSet_firstUnequalPair _ _), (footnote_81 β h1 h0).2.1,
    (footnote_81 β h1 h0).2.2, ENNReal.add_halves]
  refine Set.disjoint_left.2 ?_
  rintro ω ⟨n, hn, hn'⟩ ⟨m, hm, hm'⟩
  rcases lt_trichotomy n m with h | h | h
  · have := hm' n h
    simp [hn] at this
  · subst h
    simp [hn] at hm
  · have := hn' m h
    simp [hm] at this

end Gilboa.Savage
