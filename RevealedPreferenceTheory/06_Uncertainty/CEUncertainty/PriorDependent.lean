/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.CompleteClass
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Act-dependent priors

Chambers and Echenique, *Revealed Preference Theory*, Section 8.4, p. 126: expected utility with a
prior that may depend on the act, maxmin expected utility as the leading case, uniform
monotonicity, and Proposition 8.9.

Proposition 8.9 is proved with a finite set of acts, as in the book, and in the general form in
which the preference is only assumed to have some utility function. It needs a state
(`proposition_8_9_no_states`), and finiteness cannot simply be dropped
(`proposition_8_9_finite_needed`).
-/

namespace CE.Uncertainty

open CE.Foundations

variable {Ω X : Type*}

/-- **Uniform monotonicity** (p. 126): `f ≽ g` whenever every payoff of `f` is at least as good as
every payoff of `g`. -/
def UniformlyMonotone (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∀ f g : Ω → X, (∀ ω ω', constRank R (f ω) (g ω')) → R f g

/-- `R` has an **act-dependent probability representation** (p. 126): expected utility for a fixed
utility function and a prior that may depend on the act. -/
def IsActDependent [Fintype Ω] (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∃ (u : X → ℝ) (p : (Ω → X) → Ω → ℝ), (∀ f, p f ∈ probSimplex Ω) ∧
    Represents (fun f => seuValue u (p f) f) R

variable {R : (Ω → X) → (Ω → X) → Prop}

/-- Monotonicity (p. 124) implies uniform monotonicity. -/
theorem claim_8_4_monotone_uniform [DecidableEq Ω] (h : MonotoneActs R) : UniformlyMonotone R :=
  fun f g hfg => (h f g fun ω => hfg ω ω).1

/-- Not every preference is uniformly monotone, so Proposition 8.9 has content: an act that pays
`1` in one state and `0` in the other cannot be strictly better than both constant acts. -/
theorem claim_8_4_uniform_violation (h : UniformlyMonotone R) (hR : IsPreference R) (x y : X)
    (f : Ω → X) (hf : ∀ ω, f ω = x ∨ f ω = y) :
    ¬ (StrictPart R f (constAct Ω x) ∧ StrictPart R f (constAct Ω y)) := by
  rintro ⟨h1, h2⟩
  have hc := constRank_isPreference hR
  rcases hc.complete x y with hxy | hxy
  · refine h1.2 (h _ _ fun ω ω' => ?_)
    rcases hf ω' with h3 | h3 <;> rw [h3]
    · exact hc.refl x
    · exact hxy
  · refine h2.2 (h _ _ fun ω ω' => ?_)
    rcases hf ω' with h3 | h3 <;> rw [h3]
    · exact hxy
    · exact hc.refl y

/-! ### Expected values lie between the worst and the best payoff -/

variable [Fintype Ω] {u : X → ℝ} {p : Ω → ℝ}

theorem seuValue_le (hp : p ∈ probSimplex Ω) {f : Ω → X} {a : ℝ} (h : ∀ ω, u (f ω) ≤ a) :
    seuValue u p f ≤ a := by
  calc seuValue u p f ≤ ∑ ω, a * p ω :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (h ω) (hp.1 ω)
    _ = a := by rw [← Finset.mul_sum, hp.2, mul_one]

theorem le_seuValue (hp : p ∈ probSimplex Ω) {f : Ω → X} {a : ℝ} (h : ∀ ω, a ≤ u (f ω)) :
    a ≤ seuValue u p f := by
  calc a = ∑ ω, a * p ω := by rw [← Finset.mul_sum, hp.2, mul_one]
    _ ≤ seuValue u p f :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (h ω) (hp.1 ω)

theorem seuValue_single [DecidableEq Ω] (f : Ω → X) (ω : Ω) :
    seuValue u (Pi.single ω 1) f = u (f ω) := by
  simp [seuValue, Pi.single_apply]

/-- Every number between the utilities of two payoffs of an act is the expected utility of the act
for some prior (the convex combination in the proof of Proposition 8.9). -/
theorem claim_8_4_convex_combination (u : X → ℝ) (f : Ω → X) {ω₁ ω₂ : Ω} {a : ℝ}
    (h1 : u (f ω₁) ≤ a) (h2 : a ≤ u (f ω₂)) : ∃ p ∈ probSimplex Ω, seuValue u p f = a := by
  classical
  rcases h1.eq_or_lt with h1 | h1
  · exact ⟨_, single_mem_probSimplex ω₁, by rw [seuValue_single, h1]⟩
  · have hd : 0 < u (f ω₂) - u (f ω₁) := by linarith
    set t := (a - u (f ω₁)) / (u (f ω₂) - u (f ω₁)) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    have hs1 := single_mem_probSimplex ω₁
    have hs2 := single_mem_probSimplex ω₂
    refine ⟨fun ω => (1 - t) * (Pi.single ω₁ 1 : Ω → ℝ) ω + t * (Pi.single ω₂ 1 : Ω → ℝ) ω,
      ⟨fun ω => add_nonneg (mul_nonneg (by linarith) (hs1.1 ω)) (mul_nonneg ht0 (hs2.1 ω)), ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1.2, hs2.2]
      ring
    · have h3 : seuValue u (fun ω => (1 - t) * (Pi.single ω₁ 1 : Ω → ℝ) ω +
          t * (Pi.single ω₂ 1 : Ω → ℝ) ω) f =
          (1 - t) * seuValue u (Pi.single ω₁ 1) f + t * seuValue u (Pi.single ω₂ 1) f := by
        simp only [seuValue, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [h3, seuValue_single, seuValue_single]
      have h4 : t * (u (f ω₂) - u (f ω₁)) = a - u (f ω₁) := div_mul_cancel₀ _ hd.ne'
      linarith

/-! ### Proposition 8.9 -/

/-- One direction of Proposition 8.9, for arbitrary payoffs. -/
theorem IsActDependent.uniformlyMonotone (h : IsActDependent R) : UniformlyMonotone R := by
  obtain ⟨u, p, hp, hu⟩ := h
  intro f g hfg
  refine (hu f g).2 (seuValue_le (hp g) fun ω' => le_seuValue (hp f) fun ω => ?_)
  have h1 := (hu _ _).1 (hfg ω ω')
  simpa only [seuValue_constAct (hp _)] using h1

theorem IsActDependent.isPreference (h : IsActDependent R) : IsPreference R := by
  obtain ⟨u, p, -, hu⟩ := h
  exact hu.isPreference

/-- **Proposition 8.9** in general form: with an arbitrary set of payoffs, a relation on acts has an
act-dependent probability representation iff it is uniformly monotone and has a utility. -/
theorem proposition_8_9_general [Nonempty Ω] :
    IsActDependent R ↔ UniformlyMonotone R ∧ ∃ U : (Ω → X) → ℝ, Represents U R := by
  constructor
  · exact fun h => ⟨h.uniformlyMonotone, let ⟨_, _, _, hu⟩ := h; ⟨_, hu⟩⟩
  · rintro ⟨hm, U, hU⟩
    have hR := hU.isPreference
    have key : ∀ f : Ω → X, ∃ p ∈ probSimplex Ω, seuValue (fun x => U (constAct Ω x)) p f = U f :=
      by
      intro f
      obtain ⟨ω₁, h1⟩ := Finite.exists_min fun ω => U (constAct Ω (f ω))
      obtain ⟨ω₂, h2⟩ := Finite.exists_max fun ω => U (constAct Ω (f ω))
      refine claim_8_4_convex_combination (fun x => U (constAct Ω x)) f (ω₁ := ω₁) (ω₂ := ω₂) ?_ ?_
      · exact (hU _ _).1 (hm f (constAct Ω (f ω₁)) fun ω _ => (hU _ _).2 (h1 ω))
      · exact (hU _ _).1 (hm (constAct Ω (f ω₂)) f fun _ ω => (hU _ _).2 (h2 ω))
    choose p hp hpU using key
    refine ⟨fun x => U (constAct Ω x), p, hp, fun f g => ?_⟩
    simp only [hpU]
    exact hU f g

/-- **Proposition 8.9** (Chambers-Echenique, p. 126). If there are finitely many acts, a preference
relation has an act-dependent probability representation iff it is uniformly monotone. -/
theorem proposition_8_9 [Nonempty Ω] [Finite (Ω → X)] (hR : IsPreference R) :
    IsActDependent R ↔ UniformlyMonotone R := by
  rw [proposition_8_9_general, and_iff_left (theorem_1_1_countable hR)]

/-- Proposition 8.9 needs a state: without states the only relation that is a preference is
uniformly monotone, but there is no prior. -/
theorem proposition_8_9_no_states : ∃ R : (Empty → Bool) → (Empty → Bool) → Prop,
    IsPreference R ∧ UniformlyMonotone R ∧ ¬ IsActDependent R := by
  refine ⟨fun _ _ => True, isPreference_true _, fun _ _ _ => trivial, ?_⟩
  rintro ⟨u, p, hp, -⟩
  simpa using (hp fun e => e.elim).2

/-- Proposition 8.9 fails for infinite sets of acts: lexicographic payoffs and one state. -/
theorem proposition_8_9_finite_needed :
    IsPreference lexActs ∧ UniformlyMonotone lexActs ∧ ¬ IsActDependent lexActs := by
  refine ⟨lexActs_isPreference, fun _ _ h => h () (), ?_⟩
  rintro ⟨u, p, -, hu⟩
  exact lexOrder_no_utility ⟨fun x => seuValue u (p (constAct Unit x)) (constAct Unit x),
    fun x y => hu (constAct Unit x) (constAct Unit y)⟩

/-! ### Maxmin expected utility -/

/-- `sel f` is a prior in `C` that minimises the expected utility of `f` over `C`, for every act
`f` (p. 126). -/
def IsMaxminSelection (u : X → ℝ) (C : Set (Ω → ℝ)) (sel : (Ω → X) → Ω → ℝ) : Prop :=
  ∀ f, sel f ∈ C ∧ ∀ q ∈ C, seuValue u (sel f) f ≤ seuValue u q f

/-- `R` is a **maxmin expected utility** preference (p. 126) for a set `C` of priors. -/
def IsMaxmin (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∃ (u : X → ℝ) (C : Set (Ω → ℝ)) (sel : (Ω → X) → Ω → ℝ), C ⊆ probSimplex Ω ∧
    IsMaxminSelection u C sel ∧ Represents (fun f => seuValue u (sel f) f) R

/-- The maxmin value of an act is its least expected utility over `C`, whatever the selection. -/
theorem claim_8_4_maxmin_value {C : Set (Ω → ℝ)} {sel : (Ω → X) → Ω → ℝ}
    (h : IsMaxminSelection u C sel) (f : Ω → X) :
    IsLeast ((fun q => seuValue u q f) '' C) (seuValue u (sel f) f) := by
  refine ⟨⟨sel f, (h f).1, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (h f).2 q hq

/-- Maxmin expected utility is a case of an act-dependent prior (p. 126). -/
theorem claim_8_4_maxmin_act_dependent (h : IsMaxmin R) : IsActDependent R := by
  obtain ⟨u, C, sel, hC, hs, hu⟩ := h
  exact ⟨u, sel, fun f => hC (hs f).1, hu⟩

/-- Subjective expected utility is the case of maxmin with one prior. -/
theorem claim_8_4_seu_maxmin (h : IsSEUPreference R) : IsMaxmin R := by
  obtain ⟨u, p, hp, h⟩ := h
  refine ⟨u, {p}, fun _ => p, by simpa using hp, fun f => ⟨rfl, ?_⟩, h⟩
  rintro _ rfl
  exact le_rfl

/-- Minimising priors exist when the set of priors is nonempty and compact. -/
theorem claim_8_4_maxmin_selection_exists (u : X → ℝ) {C : Set (Ω → ℝ)} (hC : IsCompact C)
    (hne : C.Nonempty) : ∃ sel, IsMaxminSelection u C sel := by
  have key : ∀ f : Ω → X, ∃ q ∈ C, ∀ q' ∈ C, seuValue u q f ≤ seuValue u q' f := by
    intro f
    have hcont : Continuous fun q : Ω → ℝ => seuValue u q f := by
      unfold seuValue
      fun_prop
    obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn hne hcont.continuousOn
    exact ⟨q, hq, fun q' hq' => hmin hq'⟩
  choose sel h1 h2 using key
  exact ⟨sel, fun f => ⟨h1 f, h2 f⟩⟩

/-- For an arbitrary set of priors, as the book allows, the `arg min` can be empty: two states, all
priors that give the first state positive probability, and a bet on the first state. -/
theorem claim_8_4_maxmin_needs_closed : ∃ C ⊆ probSimplex Bool, C.Nonempty ∧
    ¬ ∃ sel, IsMaxminSelection (fun x : ℝ => x) C sel := by
  refine ⟨{p | p ∈ probSimplex Bool ∧ 0 < p true}, fun p hp => hp.1,
    ⟨Pi.single true 1, single_mem_probSimplex true, by simp⟩, ?_⟩
  rintro ⟨sel, h⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h fun b => if b then 1 else 0
  set q := sel fun b => if b then 1 else 0
  rw [Fintype.sum_bool] at h2
  have h5 := h4 (fun b => if b then q true / 2 else 1 - q true / 2)
    ⟨⟨fun b => by
      have := h1 false
      cases b <;> simp <;> linarith, by simp⟩, by simpa using h3⟩
  simp [seuValue] at h5
  linarith

/-- The number of good outcomes guaranteed by an act on two states. -/
def worstOutcome (f : Bool → Bool) : ℕ := (f true && f false).toNat

/-- Maxmin with all priors on two states: acts are ranked by their worst payoff. The preference is a
maxmin preference, hence act-dependent and uniformly monotone, but it is neither monotonic in the
sense of p. 124 nor a subjective expected utility preference. So uniform monotonicity is strictly
weaker than monotonicity. -/
theorem claim_8_4_maxmin_example :
    let R : (Bool → Bool) → (Bool → Bool) → Prop := fun f g => worstOutcome g ≤ worstOutcome f
    IsMaxmin R ∧ IsActDependent R ∧ UniformlyMonotone R ∧ ¬ MonotoneActs R ∧
      ¬ IsSEUPreference R := by
  intro R
  have hv : ∀ f : Bool → Bool, seuValue (fun x : Bool => (x.toNat : ℝ))
      (if f true then Pi.single false 1 else Pi.single true 1) f = worstOutcome f := by
    intro f
    cases h : f true <;> simp [seuValue_single, worstOutcome, h]
  have hM : IsMaxmin R := by
    refine ⟨fun x : Bool => (x.toNat : ℝ), probSimplex Bool,
      fun f => if f true then Pi.single false 1 else Pi.single true 1, subset_rfl,
      fun f => ⟨?_, fun q hq => ?_⟩, fun f g => ?_⟩
    · by_cases h : f true <;> simp only [h, ite_true] <;> exact single_mem_probSimplex _
    · rw [hv]
      refine le_seuValue hq fun ω => Nat.cast_le.2 ?_
      revert ω f
      decide
    · simp only [hv, Nat.cast_le, R]
  have hn : ¬ MonotoneActs R := by
    intro h
    have h1 := (h (fun b => b) (fun _ => false) fun ω => by
      cases ω <;> simp [constRank, constAct, R, worstOutcome]).2
      ⟨true, fun h0 => ?_, by unfold StrictPart; simp [constRank, constAct, R, worstOutcome]⟩
    · exact h1.2 (by simp [R, worstOutcome])
    · have h2 := (h0 false true fun _ => true).1
      revert h2
      simp [R, worstOutcome]
  have hA := claim_8_4_maxmin_act_dependent hM
  exact ⟨hM, hA, hA.uniformlyMonotone, hn, fun h => hn (claim_8_3_seu_monotone h)⟩

end CE.Uncertainty
