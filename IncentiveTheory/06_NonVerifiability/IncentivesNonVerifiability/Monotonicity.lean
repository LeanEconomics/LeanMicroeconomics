/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.NashFirstBest
import ORImplementation.NashImplementation

/-!
# Monotonicity and unique Nash implementation

Laffont and Martimort, Section 6.4 (pp. 244-246): Definition 6.6, footnote 5, Proposition 6.3 and
(6.17)-(6.20).

* `stateProfile`, `toForm`, `isNash_iff_nashSet`, `FullyImplements.sImplements`: the games of this
  chapter are two-player strategic game forms of Osborne and Rubinstein's Chapter 10
  (`ORImplementation`), and unique Nash implementation is a case of their Definition 179.1.
* `Monotonic`: Definition 6.6, for allocations in a set `F` of feasible ones. The printed text
  quantifies the second state as "for some `θ'`"; the definition must hold for **every** pair of
  states with different allocations. With the other reading (`WeaklyMonotonic`) the example of
  Section 6.5 would be monotonic (`claim_6_weak_reading` in `BidimensionalExample`).
* `footnote_6_5`: the equivalent definition in terms of lower contour sets.
* `proposition_6_3`: unique, or only full, Nash implementation implies monotonicity, derived from
  Osborne and Rubinstein's Proposition 186.2 (Maskin). The punishment is an outcome of the
  mechanism.
* `claim_6_firstBest_monotonic`: the first best of the standard model is monotonic.
* `claim_6_worse_for_both_printed_false`: the reading of Proposition 6.3 on p. 245, that the
  mechanism contains an allocation worse for *both* parties in state `θ`, is wrong. It need only be
  worse for the party whose preferences are reversed.

Sufficiency: Maskin's theorem for three or more agents is Proposition 23.BB.3 of
`MWGMechanismDesign` and Proposition 187.2 of `ORImplementation`. It does not apply to two parties,
and the two-agent conditions of Dutta and Sen (1991) and Moore and Repullo (1990) are only cited in
the book. -/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

universe w

variable {Θ A : Type*} {Ma Mp : Type w}

/-! ### Bridge to Osborne and Rubinstein, Chapter 10 -/

/-- The utility of party `i`: the agent is `true`, the principal is `false`. -/
def Env.pay (E : Env Θ A) (θ : Θ) : Bool → A → ℝ
  | true => E.U θ
  | false => E.V θ

/-- The preference profile of the two parties in state `θ`. -/
def stateProfile (E : Env Θ A) (θ : Θ) : OR.Implementation.PrefProfile Bool A :=
  fun i x y => E.pay θ i y ≤ E.pay θ i x

theorem stateProfile_isPref (E : Env Θ A) (θ : Θ) :
    OR.Implementation.IsPrefProfile (stateProfile E θ) :=
  OR.Implementation.isPrefProfile_typeProfile (Θ := fun _ : Bool => Θ) (fun i x θ => E.pay θ i x)
    fun _ => θ

/-- The message spaces as a family over the two parties. -/
abbrev Msgs (Ma Mp : Type w) : Bool → Type w := fun b => bif b then Ma else Mp

/-- A mechanism as a strategic game form with players `Bool`. -/
def toForm (g : TwoPartyMechanism Ma Mp A) : OR.Implementation.StrategicGameForm (Msgs Ma Mp) A :=
  ⟨fun σ => g (σ true) (σ false)⟩

/-- `IsNash` is Nash equilibrium of the induced strategic game in Osborne and Rubinstein's sense. -/
theorem isNash_iff_nashSet {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {θ : Θ}
    {σ : (b : Bool) → Msgs Ma Mp b} :
    IsNash E g θ (σ true) (σ false) ↔
      σ ∈ OR.Implementation.nashSet (toForm g) (stateProfile E θ) := by
  rw [OR.Implementation.mem_nashSet_iff_update]
  constructor
  · rintro ⟨h1, h2⟩ i x
    cases i
    · simpa [stateProfile, Env.pay, toForm] using h1 x
    · simpa [stateProfile, Env.pay, toForm] using h2 x
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simpa [stateProfile, Env.pay, toForm] using h false x
    · simpa [stateProfile, Env.pay, toForm] using h true x

/-- The choice rule on preference profiles that corresponds to an allocation rule. -/
def ruleOf (E : Env Θ A) (a : Θ → A) : OR.Implementation.ChoiceRule Bool A :=
  fun p => {x | ∃ θ, stateProfile E θ = p ∧ a θ = x}

/-- Full Nash implementation of `a` is Nash implementation of the corresponding choice rule in the
sense of Osborne and Rubinstein's Definition 179.1. -/
theorem FullyImplements.sImplements {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {a : Θ → A}
    (h : FullyImplements E g a) :
    OR.Implementation.SImplements OR.Implementation.nash (Set.range (stateProfile E)) (toForm g)
      (ruleOf E a) := by
  rintro _ ⟨θ, rfl⟩
  ext x
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨θ, rfl, ((h θ).2 _ _ (isNash_iff_nashSet.2 hσ)).symm⟩
  · rintro ⟨θ', h1, rfl⟩
    obtain ⟨ma, mp, h2⟩ := (h θ').1
    let σ : (b : Bool) → Msgs Ma Mp b := fun b => match b with
      | true => ma
      | false => mp
    have h3 : σ ∈ OR.Implementation.nashSet (toForm g) (stateProfile E θ') :=
      isNash_iff_nashSet.1 h2
    rw [h1] at h3
    exact ⟨σ, h3, (h θ').2 _ _ h2⟩

/-! ### Definition 6.6 -/

/-- Condition (P) of Definition 6.6 for the states `θ`, `θ'` and the allocation `x`: the principal
weakly prefers `a θ` to `x` in state `θ`, and strictly prefers `x` in state `θ'`. -/
def CondP (E : Env Θ A) (a : Θ → A) (θ θ' : Θ) (x : A) : Prop :=
  E.V θ x ≤ E.V θ (a θ) ∧ E.V θ' (a θ) < E.V θ' x

/-- Condition (A) of Definition 6.6: the same for the agent. -/
def CondA (E : Env Θ A) (a : Θ → A) (θ θ' : Θ) (x : A) : Prop :=
  E.U θ x ≤ E.U θ (a θ) ∧ E.U θ' (a θ) < E.U θ' x

/-- **Definition 6.6** (Laffont-Martimort, p. 244). The rule `a` is monotonic, with feasible
allocations `F`: whenever `a θ ≠ a θ'` some `x ∈ F` satisfies (P) or (A). -/
def Monotonic (F : Set A) (E : Env Θ A) (a : Θ → A) : Prop :=
  ∀ θ θ', a θ ≠ a θ' → ∃ x ∈ F, CondP E a θ θ' x ∨ CondA E a θ θ' x

/-- The other reading of Definition 6.6: for each `θ` with `a θ ≠ a θ'` for some `θ'`, the condition
is asked only for one such `θ'`. It is too weak. -/
def WeaklyMonotonic (F : Set A) (E : Env Θ A) (a : Θ → A) : Prop :=
  ∀ θ, (∃ θ', a θ ≠ a θ') → ∃ θ', a θ ≠ a θ' ∧ ∃ x ∈ F, CondP E a θ θ' x ∨ CondA E a θ θ' x

theorem Monotonic.weakly {F : Set A} {E : Env Θ A} {a : Θ → A} (h : Monotonic F E a) :
    WeaklyMonotonic F E a := fun θ ⟨θ', hne⟩ => ⟨θ', hne, h θ θ' hne⟩

/-- **Footnote 5** (Laffont-Martimort, p. 244). Monotonicity in terms of preferences: if `a θ` does
not fall relative to any feasible allocation in the ranking of either party when the state changes
from `θ` to `θ'`, then `a θ` is also chosen in state `θ'`. -/
theorem footnote_6_5 {F : Set A} {E : Env Θ A} {a : Θ → A} :
    Monotonic F E a ↔ ∀ θ θ',
      (∀ x ∈ F, E.V θ x ≤ E.V θ (a θ) → E.V θ' x ≤ E.V θ' (a θ)) →
      (∀ x ∈ F, E.U θ x ≤ E.U θ (a θ) → E.U θ' x ≤ E.U θ' (a θ)) → a θ' = a θ := by
  constructor
  · intro h θ θ' h1 h2
    by_contra hne
    obtain ⟨x, hx, h3 | h3⟩ := h θ θ' (Ne.symm hne)
    · exact absurd (h1 x hx h3.1) (not_le.2 h3.2)
    · exact absurd (h2 x hx h3.1) (not_le.2 h3.2)
  · intro h θ θ' hne
    by_contra hc
    refine hne (h θ θ' (fun x hx h1 => ?_) fun x hx h1 => ?_).symm
    · exact not_lt.1 fun h2 => hc ⟨x, hx, Or.inl ⟨h1, h2⟩⟩
    · exact not_lt.1 fun h2 => hc ⟨x, hx, Or.inr ⟨h1, h2⟩⟩

/-- Monotonicity of an allocation rule from the monotonicity of its choice rule in the sense of
Osborne and Rubinstein's Definition 186.1. -/
theorem monotonic_of_isMonotonic {E : Env Θ A} {a : Θ → A}
    (h : OR.Implementation.IsMonotonic (Set.range (stateProfile E)) (ruleOf E a))
    (hw : ∀ θ θ', stateProfile E θ = stateProfile E θ' → a θ = a θ') :
    Monotonic Set.univ E a := by
  intro θ θ' hne
  obtain ⟨i, x, h1, -, h2⟩ := h _ ⟨θ, rfl⟩ _ ⟨θ', rfl⟩ (a θ) ⟨θ, rfl, rfl⟩ (by
    rintro ⟨θ'', h1, h2⟩
    exact hne (h2.symm.trans (hw _ _ h1)))
  refine ⟨x, Set.mem_univ _, ?_⟩
  cases i
  · exact Or.inl ⟨h1, not_le.1 h2⟩
  · exact Or.inr ⟨h1, not_le.1 h2⟩

/-- Proposition 6.3 with all allocations of the type `A` feasible. -/
theorem FullyImplements.monotonic_univ {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {a : Θ → A}
    (h : FullyImplements E g a) : Monotonic Set.univ E a := by
  refine monotonic_of_isMonotonic (OR.Implementation.proposition_186_2 _ ?_ _
    ⟨_, toForm g, Set.mem_univ _, h.sImplements⟩) fun θ θ' he => ?_
  · rintro _ ⟨θ, rfl⟩
    exact stateProfile_isPref E θ
  · have h1 : a θ ∈
        (toForm g).outcome '' OR.Implementation.nash _ (toForm g) (stateProfile E θ) := by
      rw [h.sImplements _ ⟨θ, rfl⟩]; exact ⟨θ, rfl, rfl⟩
    rw [he] at h1
    obtain ⟨σ, hσ, h2⟩ := h1
    exact h2.symm.trans ((h θ').2 _ _ (isNash_iff_nashSet.2 hσ))

/-- **Proposition 6.3** (Laffont-Martimort, p. 244), (6.17)-(6.20). If some mechanism implements `a`
fully in Nash equilibrium, then `a` is monotonic; the allocation `x` of Definition 6.6 can be taken
among the outcomes of the mechanism. -/
theorem proposition_6_3_full {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {a : Θ → A}
    (h : FullyImplements E g a) : Monotonic {x | ∃ ma mp, g ma mp = x} E a := by
  set F : Set A := {x | ∃ ma mp, g ma mp = x}
  have ha : ∀ θ, a θ ∈ F := fun θ => by
    obtain ⟨⟨ma, mp, h1⟩, h2⟩ := h θ
    exact ⟨ma, mp, h2 ma mp h1⟩
  have h' : FullyImplements (⟨fun θ x => E.V θ x.1, fun θ x => E.U θ x.1⟩ : Env Θ F)
      (fun ma mp => ⟨g ma mp, ma, mp, rfl⟩) (fun θ => ⟨a θ, ha θ⟩) :=
    fun θ => ⟨(h θ).1, fun ma mp hN => Subtype.ext ((h θ).2 ma mp hN)⟩
  intro θ θ' hne
  obtain ⟨x, -, hx⟩ := h'.monotonic_univ θ θ' fun e => hne (congrArg Subtype.val e)
  exact ⟨x.1, x.2, hx⟩

theorem Monotonic.mono {F F' : Set A} (hF : F ⊆ F') {E : Env Θ A} {a : Θ → A}
    (h : Monotonic F E a) : Monotonic F' E a := fun θ θ' hne =>
  let ⟨x, hx, h1⟩ := h θ θ' hne
  ⟨x, hF hx, h1⟩

/-- **Proposition 6.3** (Laffont-Martimort, p. 244), as stated, with unique implementation in the
sense of Definition 6.5 by a mechanism with outcomes in the feasible set `F`. -/
theorem proposition_6_3 {F : Set A} {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {a : Θ → A}
    (hF : ∀ ma mp, g ma mp ∈ F) (h : UniquelyImplements E g a) : Monotonic F E a :=
  (proposition_6_3_full h.fully).mono (by rintro _ ⟨ma, mp, rfl⟩; exact hF ma mp)

/-- **p. 244** (Laffont-Martimort). Condition (P) never holds if the principal's utility does not
depend on the state. -/
theorem claim_6_no_condP {E : Env Θ A} {a : Θ → A} {θ θ' : Θ} (hV : E.V θ = E.V θ') (x : A) :
    ¬ CondP E a θ θ' x := by
  rintro ⟨h1, h2⟩
  rw [hV] at h1
  exact absurd h1 (not_le.2 h2)

/-- Allocations with a nonnegative output. -/
def nonnegOutput : Set (ℝ × ℝ) := {x | 0 ≤ x.1}

/-- **p. 244** (Laffont-Martimort). Under the assumptions of Proposition 6.2 the first-best rule is
monotonic. The two allocations differ; condition (P) never holds; and (A) holds on the regions `C`
(from `θL` to `θH`) and `D` (from `θH` to `θL`) of Figure 6.6. -/
theorem claim_6_firstBest_monotonic {M : BasicModel} (hH : 0 < M.qH) :
    Monotonic nonnegOutput (basicEnv M) (firstBestRule M) ∧
      firstBestRule M true ≠ firstBestRule M false ∧
      (∀ θ θ' x, ¬ CondP (basicEnv M) (firstBestRule M) θ θ' x) ∧
      (∀ x ∈ regionC M, CondA (basicEnv M) (firstBestRule M) true false x) ∧
      ∀ x ∈ regionD M, CondA (basicEnv M) (firstBestRule M) false true x := by
  obtain ⟨h1, h2, ⟨a1, -⟩, ⟨a2, -⟩, -, -, hU⟩ := proposition_6_2 hH
  refine ⟨proposition_6_3 (fun ma mp => ?_) hU, fun h => ?_, fun θ θ' x => claim_6_no_condP rfl x,
    fun x hx => ?_, fun x hx => ?_⟩
  · cases ma <;> cases mp
    exacts [M.qH_nonneg, a1.le, a2.le, M.qL_nonneg]
  · exact (BasicModel.qH_lt_qL hH).ne' (congrArg Prod.fst h)
  · obtain ⟨-, b1, b2⟩ := hx
    constructor <;> simp only [basicEnv, quasi, costOf, firstBestRule, twoStateRule] <;> linarith
  · obtain ⟨-, b1, b2⟩ := hx
    constructor <;> simp only [basicEnv, quasi, costOf, firstBestRule, twoStateRule] <;> linarith

/-- **p. 245** (Laffont-Martimort), as printed: a mechanism that uniquely implements `a` "must
include an allocation which is worse than `a θ` for both agents in state `θ`, but better for at
least one in state `θ'`". This is false in every standard model with valuable trade: a box
satisfying (6.11)-(6.16) uniquely implements the first best, but for `θ = θH`, `θ' = θL` none of its
four allocations is weakly worse for both parties in state `θH` and better for one of them in state
`θL`. (The punishment `h2` is worse only for the agent. By `proposition_6_3_full` that is what is
needed.) -/
theorem claim_6_worse_for_both_printed_false {M : BasicModel} (hH : 0 < M.qH) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧
      UniquelyImplements (basicEnv M) (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2)
        (firstBestRule M) ∧
      ¬ ∃ ma mp, let x := boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2 ma mp
        (basicEnv M).V false x ≤ (basicEnv M).V false (firstBestRule M false) ∧
        (basicEnv M).U false x ≤ (basicEnv M).U false (firstBestRule M false) ∧
        ((basicEnv M).V true (firstBestRule M false) < (basicEnv M).V true x ∨
          (basicEnv M).U true (firstBestRule M false) < (basicEnv M).U true x) := by
  obtain ⟨h1, hE, hq1, -⟩ := regionE_exists hH
  have hlt := BasicModel.qH_lt_qL hH
  have b1 := (M.surplus.net M.θH).max_strict M.qH_spec M.qL_nonneg hlt.ne'
  have b2 := (M.surplus.net M.θL).max_strict M.qL_spec M.qH_nonneg hlt.ne
  have b3 := bestSurplus_lt hH
  have b4 := mul_lt_mul_of_pos_right M.θ_lt hH
  obtain ⟨t, c1, c2⟩ := exists_between (show M.θL * M.qL + (M.θH * M.qH - M.θL * M.qH) <
    M.S M.qL - (M.S M.qH - M.θH * M.qH) by linarith)
  have hD : (M.qL, t) ∈ regionD M :=
    ⟨M.qL_nonneg, by simp only; linarith, by simp only; linarith⟩
  have hB := (box_basic_iff hq1.le M.qL_nonneg).2 ⟨hE, hD⟩
  refine ⟨h1, (M.qL, t), hq1.le, M.qL_nonneg, hB.unique.2, ?_⟩
  obtain ⟨⟨-, d1, -⟩, d2⟩ := hE
  rintro ⟨ma, mp, e1, e2, e3⟩
  cases ma <;> cases mp <;>
    simp only [basicEnv, quasi, costOf, firstBestRule, twoStateRule, boxMech] at e1 e2 e3 <;>
    rcases e3 with e3 | e3 <;> linarith

end Incentives.NonVerifiability
