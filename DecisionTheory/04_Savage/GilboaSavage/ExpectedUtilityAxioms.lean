/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.EventIntegral

/-!
# Expected utility satisfies Savage's axioms

Gilboa, Section 11.4.3 and Section 11.5, pp. 154-156: the "only if" parts of Theorems 5 and 6. If a
relation on acts is represented by the expectation of a bounded utility for a finitely additive
probability, then P1, P2, P3, P4 and P7 hold; P5 holds if the utility is not constant, and P6 if the
probability is non-atomic. An event is null if and only if its probability is zero.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- Representation (19) by expected utility (Gilboa, pp. 155-156): `f ≿ g` iff
`∫ u(f) dμ ≥ ∫ u(g) dμ`. -/
def RepresentsEU (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f g, r f g ↔ faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s))

/-- The relation given by expected utility. -/
def euPref (μ : Set S → ℝ) (u : X → ℝ) (f g : S → X) : Prop :=
  faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s))

theorem euPref_represents (μ : Set S → ℝ) (u : X → ℝ) : RepresentsEU μ u (euPref μ u) :=
  fun _ _ => Iff.rfl

theorem bounded_act (hb : IsBoundedFn u) (f : S → X) : IsBoundedFn fun s => u (f s) := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun s => hC (f s)⟩

theorem RepresentsEU.strict (hr : RepresentsEU μ u r) {f g : S → X} : StrictPart r f g ↔
    faIntegral μ (fun s => u (g s)) < faIntegral μ (fun s => u (f s)) := by
  unfold StrictPart
  rw [hr, hr, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The ranking of constant acts is the ranking of their utilities. -/
theorem RepresentsEU.const (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ) (x y : X) :
    r (constAct S x) (constAct S y) ↔ u y ≤ u x := by
  have h1 : ∀ x, faIntegral μ (fun s => u (constAct S x s)) = u x := fun x =>
    faIntegral_const h (u x)
  rw [hr, h1, h1]

theorem RepresentsEU.const_strict (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (x y : X) : StrictPart r (constAct S x) (constAct S y) ↔ u y < u x := by
  unfold StrictPart
  rw [hr.const h, hr.const h, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Acts that agree off an event are compared by the integrals over the event. -/
theorem RepresentsEU.splice_iff (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) (k f g : S → X) (A : Set S) : r (splice k f A) (splice k g A) ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A := by
  rw [hr, faIntegral_splice h u (bounded_act hb k) (bounded_act hb f),
    faIntegral_splice h u (bounded_act hb k) (bounded_act hb g), add_le_add_iff_left]

/-- Conditional preference is the comparison of the integrals over the event. -/
theorem RepresentsEU.condPref_iff (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) (f g : S → X) (A : Set S) : CondPref r A f g ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A :=
  ⟨fun hc => (hr.splice_iff h hb f f g A).1 (hc f), fun hc k => (hr.splice_iff h hb k f g A).2 hc⟩

/-- P1 holds for expected utility. -/
theorem RepresentsEU.p1 (hr : RepresentsEU μ u r) : AxiomP1 r := by
  refine ⟨fun f g => ?_, fun f g k => ?_⟩
  · rw [hr, hr]
    exact le_total _ _
  · rw [hr, hr, hr]
    exact fun h1 h2 => h2.trans h1

/-- P2 holds for expected utility. -/
theorem RepresentsEU.p2 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) : AxiomP2 r := by
  have key : ∀ (f g k : S → X) (A : Set S), r (splice f k Aᶜ) (splice g k Aᶜ) ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A := by
    intro f g k A
    rw [hr, faIntegral_splice h u (bounded_act hb f) (bounded_act hb k),
      faIntegral_splice h u (bounded_act hb g) (bounded_act hb k), add_le_add_iff_right,
      compl_compl]
  exact fun f g k k' A => by rw [key, key]

/-- **Null events have probability zero** (Gilboa, p. 156): under expected utility with a bounded
utility that is not constant, an event is null iff its probability is zero. -/
theorem RepresentsEU.null_iff (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) (hc : ∃ x y, u x ≠ u y) (A : Set S) : IsNullEvent r A ↔ μ A = 0 := by
  have e : ∀ x, evInt μ (fun s => u (constAct S x s)) A = u x * μ A := fun x =>
    evInt_const h (u x) A
  constructor
  · intro hA
    obtain ⟨x, y, hxy⟩ := hc
    have h1 := (hr.condPref_iff h hb _ _ A).1 (hA (constAct S x) (constAct S y)).1
    have h2 := (hr.condPref_iff h hb _ _ A).1 (hA (constAct S x) (constAct S y)).2
    rw [e, e] at h1 h2
    have h3 : (u x - u y) * μ A = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hxy)
  · intro hA f g
    rw [hr.condPref_iff h hb, hr.condPref_iff h hb, evInt_null h (bounded_act hb f) hA,
      evInt_null h (bounded_act hb g) hA]
    exact ⟨le_rfl, le_rfl⟩

/-- An event of probability zero is null; here the utility may be constant. -/
theorem RepresentsEU.null_of_zero (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) {A : Set S} (hA : μ A = 0) : IsNullEvent r A := by
  intro f g
  rw [hr.condPref_iff h hb, hr.condPref_iff h hb, evInt_null h (bounded_act hb f) hA,
    evInt_null h (bounded_act hb g) hA]
  exact ⟨le_rfl, le_rfl⟩

/-- P3 holds for expected utility. -/
theorem RepresentsEU.p3 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) : AxiomP3 r := by
  intro f A hA x y
  have hp : 0 < μ A := (prob_nonneg h A).lt_of_ne fun h0 => hA (hr.null_of_zero h hb h0.symm)
  have e : ∀ x, evInt μ (fun s => u (constAct S x s)) A = u x * μ A := fun x =>
    evInt_const h (u x) A
  rw [hr.const h, hr.splice_iff h hb, e, e, mul_le_mul_iff_left₀ hp]

/-- P4 holds for expected utility. -/
theorem RepresentsEU.p4 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ) : AxiomP4 r := by
  have key : ∀ (A B : Set S) (x y : X), StrictPart r (constAct S x) (constAct S y) →
      (r (bet x y A) (bet x y B) ↔ μ B ≤ μ A) := by
    intro A B x y hxy
    rw [hr, faIntegral_bet h, faIntegral_bet h, add_le_add_iff_left,
      mul_le_mul_iff_right₀ (sub_pos.2 ((hr.const_strict h x y).1 hxy))]
  exact fun A B x y z w hxy hzw => (key A B x y hxy).trans (key A B z w hzw).symm

/-- P5 holds if the utility is not constant. -/
theorem RepresentsEU.p5 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hc : ∃ x y, u x ≠ u y) : AxiomP5 r := by
  obtain ⟨x, y, hxy⟩ := hc
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨_, _, (hr.const_strict h y x).2 hlt⟩
  · exact ⟨_, _, (hr.const_strict h x y).2 hlt⟩

/-- P6 holds if the probability is non-atomic. -/
theorem RepresentsEU.p6 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) (hb : IsBoundedFn u) : AxiomP6 r := by
  intro f g k hfg
  obtain ⟨C, hC⟩ := id hb
  have hlt := hr.strict.1 hfg
  have hC0 : 0 ≤ C := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
    · have := h.univ_eq
      rw [Set.univ_eq_empty_iff.2 hS, prob_empty h] at this
      norm_num at this
    · exact (abs_nonneg _).trans (hC (f s))
  obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions h isSetAlgebra_univ
    ((faIntegral μ (fun s => u (f s)) - faIntegral μ (fun s => u (g s))) / (2 * C + 1))
    (div_pos (sub_pos.2 hlt) (by positivity))
  have key : ∀ (a : S → X) (i : Fin n),
      |faIntegral μ (fun s => u (splice a k (P i) s)) - faIntegral μ (fun s => u (a s))| <
        faIntegral μ (fun s => u (f s)) - faIntegral μ (fun s => u (g s)) := by
    intro a i
    rw [faIntegral_splice h u (bounded_act hb a) (bounded_act hb k),
      ← evInt_compl h (bounded_act hb a) (P i)]
    have h1 := abs_le.1 (abs_evInt_le h (fun s => hC (a s)) (P i))
    have h2 := abs_le.1 (abs_evInt_le h (fun s => hC (k s)) (P i))
    have h3 := (lt_div_iff₀ (by positivity)).1 (hs i)
    have h4 := prob_nonneg h (P i)
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨n, P, hP, fun i => ⟨hr.strict.2 ?_, hr.strict.2 ?_⟩⟩
  · linarith [(abs_lt.1 (key f i)).1]
  · linarith [(abs_lt.1 (key g i)).2]

/-- P7 holds for expected utility with a bounded utility. -/
theorem RepresentsEU.p7 (hr : RepresentsEU μ u r) (h : IsFiniteProb Set.univ μ)
    (hb : IsBoundedFn u) : AxiomP7 r := by
  intro f g A
  have e : ∀ x, evInt μ (fun s => u (constAct S x s)) A = u x * μ A := fun x =>
    evInt_const h (u x) A
  simp only [hr.condPref_iff h hb, e]
  rcases (prob_nonneg h A).eq_or_lt with h0 | hp
  · rw [evInt_null h (bounded_act hb f) h0.symm, evInt_null h (bounded_act hb g) h0.symm]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · constructor
    · intro hs
      have := evInt_le h (bounded_act hb g) (A := A) fun s hsA => (le_div_iff₀ hp).2 (hs s hsA)
      rwa [div_mul_cancel₀ _ hp.ne'] at this
    · intro hs
      have := le_evInt h (bounded_act hb g) (A := A) fun s hsA => (div_le_iff₀ hp).2 (hs s hsA)
      rwa [div_mul_cancel₀ _ hp.ne'] at this

/-- **The axioms are consistent**: on every infinite set of states, and for every set with at least
two outcomes, there is a relation on acts that satisfies P1-P7. -/
theorem savage_axioms_satisfiable [Infinite S] [Nontrivial X] :
    ∃ r : (S → X) → (S → X) → Prop, AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      AxiomP6 r ∧ AxiomP7 r := by
  classical
  obtain ⟨μ, h, hn⟩ := exists_nonAtomic_iff_infinite.2 ‹Infinite S›
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let u : X → ℝ := fun z => if z = x then 1 else 0
  have hb : IsBoundedFn u := ⟨1, fun z => by by_cases hz : z = x <;> simp [u, hz]⟩
  have hc : ∃ x y, u x ≠ u y := ⟨x, y, by simp [u, hxy.symm]⟩
  have hr := euPref_represents μ u
  exact ⟨_, hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, hr.p5 h hc, hr.p6 h hn hb, hr.p7 h hb⟩

end Gilboa.Savage
