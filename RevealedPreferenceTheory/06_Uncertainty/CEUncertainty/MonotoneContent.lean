/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.CompleteClass
import CEAbstractChoice.Definitions

/-!
# The empirical content of monotonicity

Chambers and Echenique, *Revealed Preference Theory*, Section 8.3, p. 125: with one observation
monotonicity and subjective expected utility have the same empirical content, with two they do not;
Proposition 8.8.

An observation is a set of acts `F` with a chosen act `f*`, read as `f* ≻ g` for all other `g` in
`F` (footnote 3, p. 123). In Proposition 8.8 the preference is defined on *all* acts, and it is
monotonic in the sense of p. 124; the book's proof constructs it on `F` only. `F` need not be
finite.
-/

namespace CE.Uncertainty

open CE.Foundations Relation

variable {Ω X : Type*}

/-! ### One observation as a choice function -/

/-- A single observation of choice gives a strictly best act (p. 123): `{f*}` is the set of best
acts of `F` for a preference relation iff `f*` is strictly better than every other act of `F`. -/
theorem claim_8_3_single_observation {R : (Ω → X) → (Ω → X) → Prop} (hR : IsPreference R)
    {F : Set (Ω → X)} {fs : Ω → X} (hfs : fs ∈ F) :
    {f | f ∈ F ∧ ∀ g ∈ F, R f g} = {fs} ↔ ∀ g ∈ F \ {fs}, StrictPart R fs g := by
  constructor
  · intro h g hg
    have h1 : ∀ g ∈ F, R fs g := by
      have : fs ∈ {f | f ∈ F ∧ ∀ g ∈ F, R f g} := by rw [h]; rfl
      exact this.2
    refine ⟨h1 g hg.1, fun hn => hg.2 ?_⟩
    rw [← h]
    exact ⟨hg.1, fun g' hg' => hR.trans _ _ _ hn (h1 g' hg')⟩
  · intro h
    ext f
    constructor
    · intro hf
      by_contra hne
      exact (h f ⟨hf.1, hne⟩).2 (hf.2 fs hfs)
    · rintro rfl
      refine ⟨hfs, fun g hg => ?_⟩
      by_cases hgf : g = f
      · exact hgf ▸ hR.refl g
      · exact (h g ⟨hg, hgf⟩).1

/-- After Theorem 8.7 (p. 125): with one observation the empirical content of monotonicity is that
of subjective expected utility. -/
theorem claim_8_3_same_content [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (F : Set (Ω → X))
    (fs : Ω → X) :
    (∃ R, IsPreference R ∧ MonotoneActs R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ R, IsSEUPreference R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g :=
  ⟨fun ⟨_, hR, hm, h⟩ => theorem_8_7_infinite hR hm h,
    fun ⟨_, hs, h⟩ => ⟨_, hs.isPreference, claim_8_3_seu_monotone hs, h⟩⟩

/-- The utility of the example with two observations: four times the number of good states, plus one
for `(1, 0, 0)` and for `(0, 1, 1)`. -/
def twoObsUtility (f : Fin 3 → Bool) : ℕ :=
  4 * ((f 0).toNat + (f 1).toNat + (f 2).toNat) + (if f = ![true, false, false] then 1 else 0) +
    if f = ![false, true, true] then 1 else 0

/-- With more than one observation the contents differ (p. 125). There are three states and two
payoffs. From `{(1,0,0), (0,1,0)}` the first act is chosen, from `{(0,1,1), (1,0,1)}` also the first
one. A monotonic preference explains both choices, but no subjective expected utility preference
does, although each single choice is consistent with expected utility. -/
theorem claim_8_3_two_observations :
    (∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsPreference R ∧ MonotoneActs R ∧
      StrictPart R ![true, false, false] ![false, true, false] ∧
      StrictPart R ![false, true, true] ![true, false, true]) ∧
    (¬ ∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsSEUPreference R ∧
      StrictPart R ![true, false, false] ![false, true, false] ∧
      StrictPart R ![false, true, true] ![true, false, true]) ∧
    (∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsSEUPreference R ∧
      StrictPart R ![true, false, false] ![false, true, false]) ∧
    ∃ R : (Fin 3 → Bool) → (Fin 3 → Bool) → Prop, IsSEUPreference R ∧
      StrictPart R ![false, true, true] ![true, false, true] := by
  have hU : ∀ f g : Fin 3 → Bool,
      (∀ ω, twoObsUtility (constAct (Fin 3) (g ω)) ≤ twoObsUtility (constAct (Fin 3) (f ω))) →
      twoObsUtility g ≤ twoObsUtility f ∧
      ((∃ ω, twoObsUtility (constAct (Fin 3) (g ω)) < twoObsUtility (constAct (Fin 3) (f ω))) →
        twoObsUtility g < twoObsUtility f) := by
    decide
  have hR : IsPreference fun f g => twoObsUtility g ≤ twoObsUtility f :=
    ⟨fun f g => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩
  have hm : MonotoneActs fun f g => twoObsUtility g ≤ twoObsUtility f := by
    intro f g h
    obtain ⟨h1, h2⟩ := hU f g h
    refine ⟨h1, fun ⟨ω, _, hs⟩ => ?_⟩
    have := h2 ⟨ω, not_le.1 hs.2⟩
    exact ⟨this.le, not_le.2 this⟩
  have h1 : StrictPart (fun f g => twoObsUtility g ≤ twoObsUtility f)
      ![true, false, false] ![false, true, false] := ⟨by decide, by decide⟩
  have h2 : StrictPart (fun f g => twoObsUtility g ≤ twoObsUtility f)
      ![false, true, true] ![true, false, true] := ⟨by decide, by decide⟩
  refine ⟨⟨_, hR, hm, h1, h2⟩, ?_, ?_, ?_⟩
  · rintro ⟨R, ⟨u, p, -, h⟩, h3, h4⟩
    have h5 : seuValue u p ![false, true, false] < seuValue u p ![true, false, false] :=
      not_le.1 fun hn => h3.2 ((h _ _).2 hn)
    have h6 : seuValue u p ![true, false, true] < seuValue u p ![false, true, true] :=
      not_le.1 fun hn => h4.2 ((h _ _).2 hn)
    simp only [seuValue, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h5 h6
    linarith
  · obtain ⟨R, hs, h⟩ := theorem_8_7_infinite hR hm
      (F := {![true, false, false], ![false, true, false]}) (fs := ![true, false, false]) (by
        rintro g ⟨rfl | rfl, hg⟩
        · exact absurd rfl hg
        · exact h1)
    exact ⟨R, hs, h _ ⟨Or.inr rfl, fun h => absurd (congrFun h 0) (by decide)⟩⟩
  · obtain ⟨R, hs, h⟩ := theorem_8_7_infinite hR hm
      (F := {![false, true, true], ![true, false, true]}) (fs := ![false, true, true]) (by
        rintro g ⟨rfl | rfl, hg⟩
        · exact absurd rfl hg
        · exact h2)
    exact ⟨R, hs, h _ ⟨Or.inr rfl, fun h => absurd (congrFun h 0) (by decide)⟩⟩

/-! ### Proposition 8.8 -/

/-- The binary relation `{(f*(ω_g), g(ω_g))}` of Proposition 8.8, for a choice `s` of states. -/
def selectionRel (F : Set (Ω → X)) (fs : Ω → X) (s : ↥(F \ {fs}) → Ω) (x y : X) : Prop :=
  ∃ g : ↥(F \ {fs}), x = fs (s g) ∧ y = g.1 (s g)

/-- Extension step of Proposition 8.8. Let `Q` be a linear order on payoffs, and let every act of
`F` other than `f*` be `Q`-worse than `f*` in some state. Then some preference on all acts ranks
constant acts as `Q` does, is strictly monotonic in every state, and has `f*` as the unique best
act of `F`. The sets of states, payoffs and acts are arbitrary. -/
theorem exists_monotone_extension {Q : X → X → Prop} (hQ : IsStrictPreference Q)
    {F : Set (Ω → X)} {fs : Ω → X}
    (h : ∀ g ∈ F \ {fs}, ∃ ω, StrictPart Q (fs ω) (g ω)) :
    ∃ R : (Ω → X) → (Ω → X) → Prop, IsPreference R ∧
      (∀ f g : Ω → X, (∀ ω, Q (f ω) (g ω)) → R f g ∧ (f ≠ g → StrictPart R f g)) ∧
      ∀ g ∈ F \ {fs}, StrictPart R fs g := by
  let D : (Ω → X) → (Ω → X) → Prop := fun f g => ∀ ω, Q (f ω) (g ω)
  let R₀ : (Ω → X) → (Ω → X) → Prop := fun f g => D f g ∨ (f = fs ∧ g ∈ F \ {fs})
  let P₀ : (Ω → X) → (Ω → X) → Prop := fun f g => (D f g ∧ f ≠ g) ∨ (f = fs ∧ g ∈ F \ {fs})
  have hDt : ∀ f g k, D f g → D g k → D f k := fun _ _ _ h1 h2 ω => hQ.trans _ _ _ (h1 ω) (h2 ω)
  have hDr : ∀ f, D f f := fun f ω => hQ.isPreference.refl _
  have hDa : ∀ f g, D f g → D g f → f = g := by
    intro f g h1 h2
    funext ω
    by_contra hne
    exact hQ.antisymm _ _ hne (h1 ω) (h2 ω)
  have hno : ∀ g ∈ F \ {fs}, ¬ D g fs := by
    intro g hg hD
    obtain ⟨ω, hω⟩ := h g hg
    exact hω.2 (hD ω)
  have hchain : ∀ f g, ReflTransGen R₀ f g → D f g ∨ (D f fs ∧ ∃ k ∈ F \ {fs}, D k g) := by
    intro f g hfg
    induction hfg with
    | refl => exact Or.inl (hDr f)
    | tail _ hbc ih =>
      rcases hbc with hbc | ⟨rfl, hc⟩
      · rcases ih with ih | ⟨h1, k, hk, h2⟩
        · exact Or.inl (hDt _ _ _ ih hbc)
        · exact Or.inr ⟨h1, k, hk, hDt _ _ _ h2 hbc⟩
      · rcases ih with ih | ⟨_, k, hk, h2⟩
        · exact Or.inr ⟨ih, _, hc, hDr _⟩
        · exact absurd h2 (hno k hk)
  have hacyc : AcyclicPair R₀ P₀ := by
    rintro f g hfg (⟨hgf, hne⟩ | ⟨rfl, hf⟩)
    · rcases hchain f g hfg with h1 | ⟨h1, k, hk, h2⟩
      · exact hne (hDa _ _ hgf h1)
      · exact hno k hk (hDt _ _ _ h2 (hDt _ _ _ hgf h1))
    · rcases hchain f g hfg with h1 | ⟨h1, -⟩
      · exact hno f hf h1
      · exact hno f hf h1
  have hop : IsOrderPair R₀ P₀ := fun f g hfg => hfg.imp And.left id
  obtain ⟨R, hR, h1, h2⟩ := (theorem_1_5 hop).2 hacyc
  exact ⟨R, hR, fun f g hD => ⟨h1 f g (Or.inl hD), fun hne => h2 f g (Or.inl ⟨hD, hne⟩)⟩,
    fun g hg => h2 fs g (Or.inr ⟨rfl, hg⟩)⟩

/-- **Proposition 8.8** (Chambers-Echenique, p. 125). There is a monotonic preference relation on
the set of all acts for which `f*` is strictly better than every other act of `F` iff states `ω_g`
can be chosen such that the relation `{(f*(ω_g), g(ω_g))}` on payoffs is acyclic. The set `F` need
not be finite. -/
theorem proposition_8_8_infinite [Finite Ω] [DecidableEq Ω] (F : Set (Ω → X)) (fs : Ω → X) :
    (∃ R, IsPreference R ∧ MonotoneActs R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ s : ↥(F \ {fs}) → Ω, AcyclicRel (selectionRel F fs s) := by
  constructor
  · rintro ⟨R, hR, hm, h⟩
    choose s _ hs using fun g : ↥(F \ {fs}) => claim_8_3_exists_better_state hR hm (h g.1 g.2)
    refine ⟨s, AcyclicPair.of_extends (constRank_isPreference hR).trans.acyclicPair ⟨?_, ?_⟩⟩
    · rintro _ _ ⟨g, rfl, rfl⟩
      exact (hs g).1
    · rintro _ _ ⟨g, rfl, rfl⟩
      exact hs g
  · rintro ⟨s, hs⟩
    obtain ⟨Q, hQ, hQs⟩ := exists_strictPreference_of_acyclicRel hs
    obtain ⟨R, hR, hD, hb⟩ := exists_monotone_extension hQ (F := F) (fs := fs)
      fun g hg => ⟨s ⟨g, hg⟩, hQs _ _ ⟨⟨g, hg⟩, rfl, rfl⟩⟩
    refine ⟨R, hR, fun f g hfg => ?_, hb⟩
    have hQR : ∀ ω, Q (f ω) (g ω) := by
      intro ω
      rcases hQ.complete (f ω) (g ω) with h1 | h1
      · exact h1
      · by_cases he : f ω = g ω
        · exact he ▸ h1
        · have h2 := (hD (constAct Ω (g ω)) (constAct Ω (f ω)) fun _ => h1).2
            fun h3 => he (congrFun h3 ω).symm
          exact absurd (hfg ω) h2.2
    refine ⟨(hD f g hQR).1, fun ⟨ω, _, hω⟩ => (hD f g hQR).2 ?_⟩
    intro h3
    rw [h3] at hω
    exact strictPart_irrefl _ hω

/-- **Proposition 8.8** as printed, with `F` finite and `f* ∈ F`. -/
theorem proposition_8_8 [Finite Ω] [DecidableEq Ω] {F : Set (Ω → X)} (_hF : F.Finite) {fs : Ω → X}
    (_hfs : fs ∈ F) :
    (∃ R, IsPreference R ∧ MonotoneActs R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ s : ↥(F \ {fs}) → Ω, AcyclicRel (selectionRel F fs s) :=
  proposition_8_8_infinite F fs

/-- Theorem 8.7 and Proposition 8.8 together: the same test characterizes a single choice by a
subjective expected utility maximizer. -/
theorem claim_8_3_seu_test [Fintype Ω] [Nonempty Ω] (F : Set (Ω → X)) (fs : Ω → X) :
    (∃ R, IsSEUPreference R ∧ ∀ g ∈ F \ {fs}, StrictPart R fs g) ↔
      ∃ s : ↥(F \ {fs}) → Ω, AcyclicRel (selectionRel F fs s) := by
  classical
  exact (claim_8_3_same_content F fs).symm.trans (proposition_8_8_infinite F fs)

/-- A choice that passes the test of Proposition 8.8: `(1, 1)` from `{(1, 1), (2, 0), (0, 2)}`. -/
theorem proposition_8_8_instance :
    ∃ s : ↥(({![1, 1], ![2, 0], ![0, 2]} : Set (Fin 2 → ℕ)) \ {![1, 1]}) → Fin 2,
      AcyclicRel (selectionRel _ ![1, 1] s) := by
  rw [← proposition_8_8 (Set.toFinite _) (Or.inl rfl)]
  have hp : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ probSimplex (Fin 2) :=
    ⟨fun ω => by fin_cases ω <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hs : IsSEUPreference (seuRel (fun n : ℕ => if n = 0 then (0 : ℝ) else if n = 1 then 2 else 3)
      (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := ⟨_, _, hp, fun _ _ => Iff.rfl⟩
  refine ⟨_, hs.isPreference, claim_8_3_seu_monotone hs, ?_⟩
  rintro g ⟨rfl | rfl | rfl, hg⟩
  · exact absurd rfl hg
  all_goals
    refine (seuRel_represents _ _).strict_iff.2 ?_
    norm_num [seuValue, Fin.sum_univ_two]

/-- A choice that fails the test: `(0, 1)` from `{(0, 1), (0, 0), (1, 1)}`. Each of the two
comparisons alone passes it, but the first needs `1 ≻ 0` and the second `0 ≻ 1`. -/
theorem proposition_8_8_violation :
    ¬ ∃ R : (Fin 2 → ℕ) → (Fin 2 → ℕ) → Prop, IsPreference R ∧ MonotoneActs R ∧
      ∀ g ∈ ({![0, 1], ![0, 0], ![1, 1]} : Set (Fin 2 → ℕ)) \ {![0, 1]},
        StrictPart R ![0, 1] g := by
  rintro ⟨R, hR, hm, h⟩
  have hQ := constRank_isPreference hR
  have h0 := h ![0, 0] ⟨Or.inr (Or.inl rfl), fun h => absurd (congrFun h 1) (by decide)⟩
  have h1 := h ![1, 1] ⟨Or.inr (Or.inr rfl), fun h => absurd (congrFun h 0) (by decide)⟩
  obtain ⟨ω, -, h2⟩ := claim_8_3_exists_better_state hR hm h0
  obtain ⟨ω', -, h3⟩ := claim_8_3_exists_better_state hR hm h1
  have h4 : StrictPart (constRank R) 1 0 := by
    fin_cases ω
    · exact absurd h2 (strictPart_irrefl _)
    · exact h2
  have h5 : StrictPart (constRank R) 0 1 := by
    fin_cases ω'
    · exact h3
    · exact absurd h3 (strictPart_irrefl _)
  exact strictPart_asymm _ _ h4 h5

end CE.Uncertainty
