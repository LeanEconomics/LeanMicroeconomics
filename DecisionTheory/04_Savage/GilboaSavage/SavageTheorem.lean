/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.GeneralActs

/-!
# Savage's theorem

Gilboa, Sections 11.4.3 and 11.5, pp. 154-156, and the remarks on P5 and P7, pp. 146-150.

* `theorem_5`: for a finite set of outcomes, P1-P6 hold if and only if the relation is given by
  expected utility for a non-atomic finitely additive probability and a utility that is not
  constant. `theorem_5_unique` is the uniqueness statement.
* `theorem_6` and `theorem_6_unique`: for any set of outcomes, with P7 and a bounded utility.
* `claim_11_5_null_events`: null events are the events of probability zero.
* `claim_11_5_utility_bounded`: under P1-P7 every utility is bounded.
* `claim_11_3_without_P5`: the version without P5.
* `claim_11_3_P7_finite`: for finitely many outcomes P7 follows from the other axioms.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ ν : Set S → ℝ} {u v : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-! ### Two outcomes that are not equivalent -/

/-- If all outcomes are equivalent, P3 makes every act with finitely many values equivalent to an
outcome. -/
theorem finite_act_indiff (h1 : AxiomP1 r) (h3 : AxiomP3 r) (hall : ∀ x y : X, OutPref r x y)
    {f : S → X} (hf : (Set.range f).Finite) (y : X) : IndiffPart r f (constAct S y) := by
  classical
  have key : ∀ F : Finset X,
      IndiffPart r (splice (constAct S y) f (f ⁻¹' F)) (constAct S y) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have e : splice (constAct S y) f (f ⁻¹' (∅ : Finset X)) = constAct S y :=
        funext fun s => splice_notMem _ _ (by simp)
      rw [e]
      exact indiff_refl h1 _
    | insert a F ha ih =>
      set m := splice (constAct S y) f (f ⁻¹' F) with hm
      have e1 : splice (constAct S y) f (f ⁻¹' (insert a F : Finset X)) =
          splice m (constAct S a) (f ⁻¹' {a}) := by
        funext s
        by_cases hs : f s = a
        · rw [splice_mem _ _ (show s ∈ f ⁻¹' {a} from hs), splice_mem _ _ (by simp [hs]), hs]
          rfl
        · rw [splice_notMem _ _ (show s ∉ f ⁻¹' {a} from hs), hm]
          by_cases hF : f s ∈ F
          · rw [splice_mem _ _ (show s ∈ f ⁻¹' (F : Set X) from hF),
              splice_mem _ _ (by simp [hF])]
          · rw [splice_notMem _ _ (show s ∉ f ⁻¹' (F : Set X) from hF),
              splice_notMem _ _ (by simp [hF, hs])]
      have e2 : splice m (constAct S y) (f ⁻¹' {a}) = m := by
        funext s
        by_cases hs : f s = a
        · rw [splice_mem _ _ (show s ∈ f ⁻¹' {a} from hs), hm,
            splice_notMem _ _ (show s ∉ f ⁻¹' (F : Set X) from fun h => ha (by
              have h' : f s ∈ F := h
              rwa [hs] at h'))]
        · rw [splice_notMem _ _ (show s ∉ f ⁻¹' {a} from hs)]
      have h4 : IndiffPart r (splice m (constAct S a) (f ⁻¹' {a})) m := by
        have h5 := splice_const_mono h3 (hall a y) m (f ⁻¹' {a})
        have h6 := splice_const_mono h3 (hall y a) m (f ⁻¹' {a})
        rw [e2] at h5 h6
        exact ⟨h5, h6⟩
      rw [e1]
      exact indiff_trans h1 h4 ih
  have h2 := key hf.toFinset
  rwa [show splice (constAct S y) f (f ⁻¹' hf.toFinset) = f from
    funext fun s => splice_mem _ _ (by simp)] at h2

theorem outcomes_of_acts (h1 : AxiomP1 r) (h5 : AxiomP5 r)
    (h : (∀ x y : X, OutPref r x y) → ∀ (f : S → X) (y : X), IndiffPart r f (constAct S y)) :
    ∃ x y, StrictPart r (constAct S x) (constAct S y) := by
  by_contra hn
  simp only [not_exists] at hn
  have hall : ∀ x y : X, OutPref r x y := by
    intro x y
    by_contra hxy
    exact hn y x (strict_of_not h1 hxy)
  obtain ⟨f, g, hfg⟩ := h5
  have hne : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    have : f = g := funext fun s => (hS.false s).elim
    exact hfg.2 (this ▸ hfg.1)
  obtain ⟨s⟩ := hne
  exact hfg.2 (h1.trans _ _ _ (h hall g (f s)).1 (h hall f (f s)).2)

/-- With finitely many outcomes, P5 gives two outcomes `x ≻ y`. -/
theorem exists_better_outcome_finite [Finite X] (h1 : AxiomP1 r) (h3 : AxiomP3 r)
    (h5 : AxiomP5 r) : ∃ x y, StrictPart r (constAct S x) (constAct S y) :=
  outcomes_of_acts h1 h5 fun hall _ y => finite_act_indiff h1 h3 hall (Set.toFinite _) y

/-- With P7, P5 gives two outcomes `x ≻ y`, for every set of outcomes. -/
theorem exists_better_outcome (h1 : AxiomP1 r) (h5 : AxiomP5 r) (h7 : AxiomP7 r)
    (h3 : AxiomP3 r) : ∃ x y, StrictPart r (constAct S x) (constAct S y) := by
  refine outcomes_of_acts h1 h5 fun hall f y => ?_
  have hc : ∀ a b, CondPref r Set.univ (constAct S a) (constAct S b) := fun a b k =>
    splice_const_mono h3 (hall a b) k _
  have h8 := (h7 (constAct S y) f Set.univ).1 (fun s _ => hc _ _) f
  have h9 := (h7 (constAct S y) f Set.univ).2 (fun s _ => hc _ _) f
  rw [splice_univ, splice_univ] at h8 h9
  exact ⟨h9, h8⟩

theorem RepresentsEU.simple (hr : RepresentsEU μ u r) : SimpleRep μ u r := fun f g _ _ => hr f g

/-! ### Theorem 5 -/

/-- **Theorem 5** (Savage; Gilboa, p. 155). Let the set of outcomes be finite. The relation
satisfies P1-P6 if and only if there are a non-atomic finitely additive probability on all subsets
of `S` and a utility that is not constant whose expectation represents it. -/
theorem theorem_5 [Finite X] : (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      AxiomP6 r) ↔
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      (∃ x y, u x ≠ u y) ∧ ∀ f g, r f g ↔
        faIntegral μ (fun s => u (f s)) ≥ faIntegral μ (fun s => u (g s)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome_finite h1 h3 h5
    obtain ⟨μ, u, h, hn, hx, hy, hr⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
    exact ⟨μ, u, h, hn, ⟨x, y, by rw [hx, hy]; norm_num⟩, fun f g =>
      hr f g (Set.toFinite _) (Set.toFinite _)⟩
  · rintro ⟨μ, u, h, hn, hc, hr'⟩
    have hb : IsBoundedFn u := IsBoundedFn.of_finite (Set.toFinite _)
    have hr : RepresentsEU μ u r := hr'
    exact ⟨hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, hr.p5 h hc, hr.p6 h hn hb⟩

/-- A finitely additive probability and a utility represent the relation exactly if the probability
is the given one and the utility is a positive affine transformation of the given one. -/
theorem representsEU_unique (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : IsBoundedFn u) (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) (ν : Set S → ℝ)
    (v : X → ℝ) : (IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r) ↔
      ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b := by
  constructor
  · rintro ⟨h', hr'⟩
    exact simpleRep_unique hr.simple h hn hc hr'.simple h'
  · rintro ⟨rfl, a, ha, b, hv⟩
    refine ⟨h, fun f g => ?_⟩
    simp only [hv]
    rw [faIntegral_affine h (bounded_act hb f), faIntegral_affine h (bounded_act hb g),
      add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
    exact hr f g

/-- **Theorem 5, uniqueness** (Gilboa, p. 155): the probability is unique, and the utility is unique
up to positive affine transformations (the book's "positive linear"), all of which represent the
relation. -/
theorem theorem_5_unique [Finite X] (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) (ν : Set S → ℝ) (v : X → ℝ) :
    (IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r) ↔
      ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b :=
  representsEU_unique h hn (IsBoundedFn.of_finite (Set.toFinite _)) hc hr ν v

/-! ### Theorem 6 -/

/-- **Theorem 6** (Savage; Gilboa, p. 156). For every set of outcomes, the relation satisfies P1-P7
if and only if there are a non-atomic finitely additive probability on all subsets of `S` and a
bounded utility that is not constant whose expectation represents it. -/
theorem theorem_6 : (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r ∧
      AxiomP7 r) ↔
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      (∃ x y, u x ≠ u y) ∧ IsBoundedFn u ∧ ∀ f g, r f g ↔
        faIntegral μ (fun s => u (f s)) ≥ faIntegral μ (fun s => u (g s)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h1 h5 h7 h3
    obtain ⟨μ, u, h, hn, hx, hy, hr⟩ := simple_acts_utility h1 h2 h3 h4 h6 hxy
    have M : SimpleModel μ u r := ⟨h, hn, h1, h2, h6, h7, hr⟩
    exact ⟨μ, u, h, hn, ⟨x, y, by rw [hx, hy]; norm_num⟩, M.bounded,
      M.represents ⟨x, y, by rw [hx, hy]; norm_num⟩⟩
  · rintro ⟨μ, u, h, hn, hc, hb, hr'⟩
    have hr : RepresentsEU μ u r := hr'
    exact ⟨hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, hr.p5 h hc, hr.p6 h hn hb, hr.p7 h hb⟩

/-- **Theorem 6, uniqueness** (Gilboa, p. 156): the probability is unique, and the utility is unique
up to positive affine transformations, all of which represent the relation. -/
theorem theorem_6_unique (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : IsBoundedFn u) (hc : ∃ x y, u x ≠ u y) (hr : RepresentsEU μ u r) (ν : Set S → ℝ)
    (v : X → ℝ) : (IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r) ↔
      ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b :=
  representsEU_unique h hn hb hc hr ν v

/-! ### Corollaries -/

/-- **Null events** (Gilboa, p. 156): under P1-P7 there is exactly one probability `μ` that, with
some bounded utility, represents the relation, and an event is null iff `μ A = 0`. -/
theorem claim_11_5_null_events (h : AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧
      AxiomP6 r ∧ AxiomP7 r) :
    (∃! μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ ∃ u : X → ℝ, IsBoundedFn u ∧
      RepresentsEU μ u r) ∧
    ∀ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ → IsBoundedFn u →
      RepresentsEU μ u r → ∀ A, IsNullEvent r A ↔ μ A = 0 := by
  obtain ⟨μ, u, hμ, hn, hc, hb, hr'⟩ := theorem_6.1 h
  have hr : RepresentsEU μ u r := hr'
  refine ⟨⟨μ, ⟨hμ, u, hb, hr⟩, fun ν ⟨hν, v, _, hrv⟩ =>
    ((theorem_6_unique hμ hn hb hc hr ν v).1 ⟨hν, hrv⟩).1⟩, fun ν v hν _ hrv A => ?_⟩
  rw [((theorem_6_unique hμ hn hb hc hr ν v).1 ⟨hν, hrv⟩).1]
  exact hr.null_iff hμ hb hc A

/-- **The utility is bounded** (Gilboa, p. 156): under P1-P7, a utility that represents the relation
for some finitely additive probability, if only on the acts with finitely many values, is bounded.
P7 cannot be dropped, see `claim_11_5_bounded_printed_false`. -/
theorem claim_11_5_utility_bounded (h : AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧
      AxiomP5 r ∧ AxiomP6 r ∧ AxiomP7 r) (hν : IsFiniteProb Set.univ ν) (hv : SimpleRep ν v r) :
    IsBoundedFn v := by
  obtain ⟨μ, u, hμ, hn, hc, hb, hr'⟩ := theorem_6.1 h
  have hr : RepresentsEU μ u r := hr'
  obtain ⟨-, a, -, b, he⟩ := simpleRep_unique hr.simple hμ hn hc hv hν
  obtain ⟨C, hC⟩ := bounded_affine hb a b
  exact ⟨C, fun x => by rw [he]; exact hC x⟩

/-- With finitely many outcomes every utility is bounded, so Theorem 5 need not say so (Gilboa,
p. 156). -/
theorem claim_11_5_finite_bounded [Finite X] (u : X → ℝ) : IsBoundedFn u :=
  IsBoundedFn.of_finite (Set.toFinite _)

/-! ### Without P5 -/

/-- Without P5 (and with P1) the relation is `F × F` (Gilboa, p. 146). -/
theorem claim_11_3_not_P5 (h1 : AxiomP1 r) : ¬ AxiomP5 r ↔ ∀ f g, r f g := by
  constructor
  · intro h5 f g
    by_contra hn
    exact h5 ⟨g, f, strict_of_not h1 hn⟩
  · rintro h ⟨f, g, hfg⟩
    exact hfg.2 (h g f)

/-- **The trivial relation** (Gilboa, pp. 146-147): it is represented by a probability and a bounded
utility exactly if the utility is constant, whatever the probability. So the utility is unique up to
a shift, and the probability is arbitrary. -/
theorem claim_11_3_trivial_relation (h : IsFiniteProb Set.univ μ) (hr : ∀ f g, r f g) :
    RepresentsEU μ u r ↔ ∃ c, ∀ x, u x = c := by
  constructor
  · intro hrep
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => hX.elim x⟩
    · exact ⟨u x₀, fun x => le_antisymm ((hrep.const h _ _).1 (hr _ _))
        ((hrep.const h _ _).1 (hr _ _))⟩
  · rintro ⟨c, hc⟩ f g
    simp only [hc, le_refl, hr]

/-- The probability is far from unique for the trivial relation: on a set with two states there are
two different probabilities, each of which represents it. -/
theorem claim_11_3_trivial_not_unique [Nontrivial S] (hr : ∀ f g, r f g) :
    ∃ μ ν : Set S → ℝ, IsFiniteProb Set.univ μ ∧ IsFiniteProb Set.univ ν ∧ μ ≠ ν ∧
      RepresentsEU μ (fun _ => 0) r ∧ RepresentsEU ν (fun _ => 0) r := by
  classical
  obtain ⟨s, t, hst⟩ := exists_pair_ne S
  have hd : ∀ s : S, IsFiniteProb Set.univ fun A : Set S => if s ∈ A then (1 : ℝ) else 0 := by
    intro s
    refine ⟨fun A _ => by positivity, fun A _ B _ hAB => ?_, by simp⟩
    by_cases hA : s ∈ A
    · have hB := Set.disjoint_left.1 hAB hA
      simp [hA, hB]
    · simp [hA]
  refine ⟨_, _, hd s, hd t, fun he => ?_,
    (claim_11_3_trivial_relation (hd s) hr).2 ⟨0, fun _ => rfl⟩,
    (claim_11_3_trivial_relation (hd t) hr).2 ⟨0, fun _ => rfl⟩⟩
  have := congrFun he {s}
  simp [hst.symm] at this

/-- **Savage's theorem without P5** (Gilboa, p. 147): if there is a state, then P1-P4, P6 and P7
hold iff the relation is given by expected utility with a bounded utility, where the probability is
non-atomic unless the utility is constant; and the probability is unique unless the relation is
`F × F`. The exception for non-atomicity is needed, because the trivial relation satisfies the
axioms on finite sets of states too. -/
theorem claim_11_3_without_P5 [Nonempty S] : ((AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧
      AxiomP6 r ∧ AxiomP7 r) ↔
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧
      ((∃ x y, u x ≠ u y) → IsNonAtomic Set.univ μ) ∧ IsBoundedFn u ∧ RepresentsEU μ u r) ∧
    ∀ (μ ν : Set S → ℝ) (u v : X → ℝ), IsFiniteProb Set.univ μ → IsFiniteProb Set.univ ν →
      ((∃ x y, u x ≠ u y) → IsNonAtomic Set.univ μ) → RepresentsEU μ u r → RepresentsEU ν v r →
      (∃ f g, ¬ r f g) → ν = μ := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h6, h7⟩
    by_cases h5 : AxiomP5 r
    · obtain ⟨μ, u, h, hn, -, hb, hr⟩ := theorem_6.1 ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨μ, u, h, fun _ => hn, hb, hr⟩
    · obtain ⟨s⟩ := ‹Nonempty S›
      have h : IsFiniteProb Set.univ fun A : Set S => if s ∈ A then (1 : ℝ) else 0 := by
        refine ⟨fun A _ => by positivity, fun A _ B _ hAB => ?_, by simp⟩
        by_cases hA : s ∈ A
        · have hB := Set.disjoint_left.1 hAB hA
          simp [hA, hB]
        · simp [hA]
      exact ⟨_, fun _ => 0, h, fun ⟨_, _, h⟩ => (h rfl).elim, bounded_const 0,
        (claim_11_3_trivial_relation h ((claim_11_3_not_P5 h1).1 h5)).2 ⟨0, fun _ => rfl⟩⟩
  · rintro ⟨μ, u, h, hn, hb, hr⟩
    refine ⟨hr.p1, hr.p2 h hb, hr.p3 h hb, hr.p4 h, ?_, hr.p7 h hb⟩
    by_cases hc : ∃ x y, u x ≠ u y
    · exact hr.p6 h (hn hc) hb
    · simp only [not_exists, not_not] at hc
      intro f g k hfg
      have := hr.strict.1 hfg
      obtain ⟨s⟩ := ‹Nonempty S›
      have e : ∀ f : S → X, (fun t => u (f t)) = fun _ => u (g s) := fun f => funext fun t => hc _ _
      rw [e f, e g] at this
      exact (lt_irrefl _ this).elim
  · rintro μ ν u v h h' hn hr hr' ⟨f, g, hfg⟩
    have hc : ∃ x y, u x ≠ u y := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      obtain ⟨s⟩ := ‹Nonempty S›
      have ht := (claim_11_3_trivial_relation (u := u) (r := fun _ _ => True) h
        fun _ _ => trivial).2 ⟨u (g s), fun x => hc _ _⟩
      exact hfg ((hr f g).2 ((ht f g).1 trivial))
    exact (simpleRep_unique hr.simple h (hn hc) hc hr'.simple h').1

/-- **P7 is not needed for finitely many outcomes** (Gilboa, p. 150): there it follows from P1-P4
and P6. -/
theorem claim_11_3_P7_finite [Finite X] (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r)
    (h4 : AxiomP4 r) (h6 : AxiomP6 r) : AxiomP7 r := by
  by_cases h5 : AxiomP5 r
  · obtain ⟨μ, u, h, -, -, hr'⟩ := theorem_5.1 ⟨h1, h2, h3, h4, h5, h6⟩
    have hr : RepresentsEU μ u r := hr'
    exact hr.p7 h (claim_11_5_finite_bounded u)
  · have hall := (claim_11_3_not_P5 h1).1 h5
    exact fun f g A => ⟨fun _ _ => hall _ _, fun _ _ => hall _ _⟩

/-- An instance of the structure `SimpleModel` used in the proof: every relation as in Theorem 6 is
one, and by `savage_axioms_satisfiable` there are such relations on every infinite set of states. -/
theorem simpleModel_instance [Infinite S] [Nontrivial X] :
    ∃ (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop), SimpleModel μ u r ∧
      ∃ x y, u x ≠ u y := by
  obtain ⟨r, hr⟩ := savage_axioms_satisfiable (S := S) (X := X)
  obtain ⟨μ, u, h, hn, hc, -, hrep⟩ := theorem_6.1 hr
  exact ⟨μ, u, r, ⟨h, hn, hr.1, hr.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2,
    fun f g _ _ => hrep f g⟩, hc⟩

end Gilboa.Savage
