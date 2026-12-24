import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import IncentivesRentExtraction.ExAnte
import IncentivesRentExtraction.NonResponsiveness
import IncentivesRentExtraction.RiskAverseAgent
import ORImplementation.NashImplementation
import ORPerfectInformation.SubgamePerfect
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mechanisms played by the principal and the agent

Laffont and Martimort, Section 6.4 (pp. 236-239): Definitions 6.1-6.5, (6.7)-(6.10) and
Proposition 6.1, with footnote 3 on mixed strategies.

Both parties know the state `θ`, the Court does not. A mechanism maps a message of the agent and a
message of the principal to an allocation. The definitions are given for arbitrary utilities
`V θ a`, `U θ a` over an arbitrary set of allocations (`Env`); `quasi S C` is the book's case
`V = S(q, θ) - t`, `U = t - C(q, θ)`, with allocations written `(q, t)`.

* `IsNash`, `Implements`, `Truthful`, `ImplementsDirect`, `UniquelyImplements`,
  `FullyImplements`: the solution concepts. The first argument of a mechanism is always the agent's
  message, the second the principal's.
* `proposition_6_1`: the revelation principle for Nash implementation.
* `claim_6_implementable_iff`: which allocation rules are Nash implementable when utilities are
  quasi-linear. Only one inequality for each ordered pair of states is needed; this makes precise
  the remark on p. 239 that incentive compatibility imposes very few restrictions.
* `IsMixedNash` and `footnote_6_3`: an allocation rule implemented by a mixed equilibrium of a
  finite mechanism is also implemented by a pure truthful one, so that the restriction to pure
  strategies is without loss of generality for Proposition 6.1. For *unique* implementation it is
  not: `footnote_6_3_unique_printed_false`.
* `dominant_unique_nash`, `dominant_unique_mixedNash`: the criterion used for unique implementation.
-/

namespace Incentives.NonVerifiability

/-- The utilities of the two parties over allocations of type `A`, in each state `θ`: `V` for the
principal, `U` for the agent. -/
structure Env (Θ A : Type*) where
  V : Θ → A → ℝ
  U : Θ → A → ℝ

/-- The quasi-linear utilities `V = S(q, θ) - t`, `U = t - C(q, θ)` over allocations `(q, t)`
(p. 237). -/
def quasi {Θ : Type*} (S C : ℝ → Θ → ℝ) : Env Θ (ℝ × ℝ) where
  V θ a := S a.1 θ - a.2
  U θ a := a.2 - C a.1 θ

/-- **Definition 6.1** (Laffont-Martimort, p. 236). A mechanism: message spaces `Ma` of the agent
and `Mp` of the principal, and a map `g̃(ma, mp)` to allocations. -/
abbrev TwoPartyMechanism (Ma Mp A : Type*) := Ma → Mp → A

/-- **Definition 6.2** (Laffont-Martimort, p. 237). A direct revelation mechanism: both parties
report a state. -/
abbrev TwoPartyDirect (Θ A : Type*) := TwoPartyMechanism Θ Θ A

variable {Θ A Ma Mp : Type*}

/-- `(ma, mp)` is a Nash equilibrium in state `θ` of the game induced by `g`, (6.7) and (6.8). -/
def IsNash (E : Env Θ A) (g : TwoPartyMechanism Ma Mp A) (θ : Θ) (ma : Ma) (mp : Mp) : Prop :=
  (∀ mp', E.V θ (g ma mp') ≤ E.V θ (g ma mp)) ∧ ∀ ma', E.U θ (g ma' mp) ≤ E.U θ (g ma mp)

/-- **p. 237** (Laffont-Martimort). The mechanism `g` implements the allocation rule `a` in Nash
equilibrium: in each state some Nash equilibrium yields `a θ`. -/
def Implements (E : Env Θ A) (g : TwoPartyMechanism Ma Mp A) (a : Θ → A) : Prop :=
  ∃ (sa : Θ → Ma) (sp : Θ → Mp), ∀ θ, IsNash E g θ (sa θ) (sp θ) ∧ g (sa θ) (sp θ) = a θ

/-- **Definition 6.3** (Laffont-Martimort, p. 237). A direct revelation mechanism is truthful if
reporting the true state is a Nash equilibrium in every state. -/
def Truthful (E : Env Θ A) (g : TwoPartyDirect Θ A) : Prop := ∀ θ, IsNash E g θ θ θ

/-- **Definition 6.4** (Laffont-Martimort, p. 238). The direct mechanism `g` implements `a`:
truthful reports are a Nash equilibrium and yield `a θ`. -/
def ImplementsDirect (E : Env Θ A) (g : TwoPartyDirect Θ A) (a : Θ → A) : Prop :=
  Truthful E g ∧ ∀ θ, g θ θ = a θ

/-- **Definition 6.5** (Laffont-Martimort, p. 241). Unique Nash implementation: in every state the
mechanism has exactly one Nash equilibrium, and it yields `a θ`. -/
def UniquelyImplements (E : Env Θ A) (g : TwoPartyMechanism Ma Mp A) (a : Θ → A) : Prop :=
  ∀ θ, ∃ ma mp, IsNash E g θ ma mp ∧ g ma mp = a θ ∧
    ∀ ma' mp', IsNash E g θ ma' mp' → ma' = ma ∧ mp' = mp

/-- Full implementation: in every state there is a Nash equilibrium, and all of them yield `a θ`.
It is weaker than Definition 6.5, which also asks for uniqueness of the messages. -/
def FullyImplements (E : Env Θ A) (g : TwoPartyMechanism Ma Mp A) (a : Θ → A) : Prop :=
  ∀ θ, (∃ ma mp, IsNash E g θ ma mp) ∧ ∀ ma mp, IsNash E g θ ma mp → g ma mp = a θ

theorem UniquelyImplements.fully {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {a : Θ → A}
    (h : UniquelyImplements E g a) : FullyImplements E g a := by
  intro θ
  obtain ⟨ma, mp, h1, h2, h3⟩ := h θ
  refine ⟨⟨ma, mp, h1⟩, fun ma' mp' h' => ?_⟩
  obtain ⟨rfl, rfl⟩ := h3 ma' mp' h'
  exact h2

theorem FullyImplements.implements {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {a : Θ → A}
    (h : FullyImplements E g a) : Implements E g a := by
  choose sa sp hs using fun θ => (h θ).1
  exact ⟨sa, sp, fun θ => ⟨hs θ, (h θ).2 _ _ (hs θ)⟩⟩

/-- **(6.7), (6.8)** (Laffont-Martimort, p. 237). The Nash conditions for quasi-linear utilities and
a mechanism `(q̃, t̃)`. -/
theorem equation_6_7_8 {S C : ℝ → Θ → ℝ} {qt tt : Ma → Mp → ℝ} {sa : Θ → Ma} {sp : Θ → Mp} :
    (∀ θ, IsNash (quasi S C) (fun ma mp => (qt ma mp, tt ma mp)) θ (sa θ) (sp θ)) ↔
      (∀ θ mp, S (qt (sa θ) (sp θ)) θ - tt (sa θ) (sp θ) ≥ S (qt (sa θ) mp) θ - tt (sa θ) mp) ∧
        ∀ θ ma, tt (sa θ) (sp θ) - C (qt (sa θ) (sp θ)) θ ≥ tt ma (sp θ) - C (qt ma (sp θ)) θ :=
  ⟨fun h => ⟨fun θ => (h θ).1, fun θ => (h θ).2⟩, fun h θ => ⟨h.1 θ, h.2 θ⟩⟩

/-- **(6.9), (6.10)** (Laffont-Martimort, p. 238). The Nash incentive constraints of a truthful
direct mechanism. -/
theorem equation_6_9_10 {S C : ℝ → Θ → ℝ} {q t : Θ → Θ → ℝ} :
    Truthful (quasi S C) (fun θa θp => (q θa θp, t θa θp)) ↔
      (∀ θ θp, S (q θ θ) θ - t θ θ ≥ S (q θ θp) θ - t θ θp) ∧
        ∀ θa θ, t θ θ - C (q θ θ) θ ≥ t θa θ - C (q θa θ) θ :=
  ⟨fun h => ⟨fun θ => (h θ).1, fun θa θ => (h θ).2 θa⟩, fun h θ => ⟨h.1 θ, fun θa => h.2 θa θ⟩⟩

/-- **Proposition 6.1** (Laffont-Martimort, p. 238), the revelation principle for Nash
implementation. If a mechanism `g̃` implements `a`, then a truthful direct revelation mechanism
implements `a` too; it uses only allocations of `g̃`. States, messages, allocations and utilities
are arbitrary. -/
theorem proposition_6_1 {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {a : Θ → A}
    (h : Implements E g a) :
    ∃ d : TwoPartyDirect Θ A, ImplementsDirect E d a ∧ ∀ θa θp, ∃ ma mp, d θa θp = g ma mp := by
  obtain ⟨sa, sp, hs⟩ := h
  exact ⟨fun θa θp => g (sa θa) (sp θp),
    ⟨fun θ => ⟨fun θ' => (hs θ).1.1 _, fun θ' => (hs θ).1.2 _⟩, fun θ => (hs θ).2⟩,
    fun θa θp => ⟨_, _, rfl⟩⟩

/-- Conversely a truthful direct mechanism is a mechanism in the sense of Definition 6.1. -/
theorem ImplementsDirect.implements {E : Env Θ A} {g : TwoPartyDirect Θ A} {a : Θ → A}
    (h : ImplementsDirect E g a) : Implements E g a := ⟨id, id, fun θ => ⟨h.1 θ, h.2 θ⟩⟩

/-- **p. 239** (Laffont-Martimort), "very few restrictions". With quasi-linear utilities, outputs in
`Q` and arbitrary real transfers, the rule `a` is implemented by some mechanism iff its outputs are
in `Q` and for any two states `θa ≠ θp` some output `q ∈ Q` satisfies
`S(q, θa) - C(q, θp) ≤ V(θa) + U(θp)`, where `V`, `U` are the utilities from `a`. -/
theorem claim_6_implementable_iff {S C : ℝ → Θ → ℝ} {Q : Set ℝ} {a : Θ → ℝ × ℝ} :
    (∃ g : TwoPartyDirect Θ (ℝ × ℝ), ImplementsDirect (quasi S C) g a ∧
      ∀ θa θp, (g θa θp).1 ∈ Q) ↔
    (∀ θ, (a θ).1 ∈ Q) ∧ ∀ θa θp, θa ≠ θp → ∃ q ∈ Q,
      S q θa - C q θp ≤ (quasi S C).V θa (a θa) + (quasi S C).U θp (a θp) := by
  classical
  constructor
  · rintro ⟨g, ⟨h1, h2⟩, h3⟩
    refine ⟨fun θ => h2 θ ▸ h3 θ θ, fun θa θp _ => ⟨(g θa θp).1, h3 _ _, ?_⟩⟩
    have e1 := (h1 θa).1 θp
    have e2 := (h1 θp).2 θa
    rw [h2] at e1 e2
    simp only [quasi] at e1 e2 ⊢
    linarith
  · rintro ⟨h1, h2⟩
    choose! q hq hle using h2
    refine ⟨fun θa θp => if θa = θp then a θa else
      (q θa θp, (quasi S C).U θp (a θp) + C (q θa θp) θp), ⟨fun θ => ⟨fun θ' => ?_, fun θ' => ?_⟩,
        fun θ => by simp⟩, fun θa θp => ?_⟩
    · by_cases h : θ = θ'
      · subst h; exact le_rfl
      · have := hle θ θ' h
        simp only [h, ↓reduceIte]
        simp only [quasi] at this ⊢
        linarith
    · by_cases h : θ' = θ
      · subst h; exact le_rfl
      · simp only [h, ↓reduceIte]
        simp only [quasi]
        linarith
    · by_cases h : θa = θp
      · subst h; simpa using h1 θa
      · simpa [h] using hq θa θp h

/-! ### Dominance -/

/-- If in state `θ` the message `ma` is strictly dominant for the agent, and `mp` is the principal's
only best reply to it, then `(ma, mp)` is the only Nash equilibrium in state `θ`. -/
theorem dominant_unique_nash {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {θ : Θ} {ma : Ma}
    {mp : Mp} (hd : ∀ ma', ma' ≠ ma → ∀ mp', E.U θ (g ma' mp') < E.U θ (g ma mp'))
    (hb : ∀ mp', mp' ≠ mp → E.V θ (g ma mp') < E.V θ (g ma mp)) {ma' : Ma} {mp' : Mp} :
    IsNash E g θ ma' mp' ↔ ma' = ma ∧ mp' = mp := by
  constructor
  · intro h
    have e1 : ma' = ma := by
      by_contra hne
      exact absurd (h.2 ma) (not_le.2 (hd ma' hne mp'))
    subst e1
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact absurd (h.1 mp) (not_le.2 (hb mp' hne))
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun m => ?_, fun m => ?_⟩
    · rcases eq_or_ne m mp' with rfl | hne
      · exact le_rfl
      · exact (hb m hne).le
    · rcases eq_or_ne m ma' with rfl | hne
      · exact le_rfl
      · exact (hd m hne mp').le

/-! ### Mixed strategies -/

/-- The probability vectors on a finite set: nonnegative weights with sum one. -/
def weights (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem weights_exists_pos {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ weights ι) :
    ∃ i, 0 < w i := by
  by_contra hc
  have hz : ∀ i, w i = 0 := fun i => le_antisymm (not_lt.1 fun h => hc ⟨i, h⟩) (hw.1 i)
  have := hw.2
  simp [hz] at this

theorem single_mem_weights {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Pi.single i 1 : ι → ℝ) ∈ weights ι := by
  refine ⟨fun j => ?_, by simp⟩
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simp [hne]

variable [Fintype Ma] [Fintype Mp]

/-- Expected value of `f(ma, mp)` when the messages are drawn independently from `σa` and `σp`. -/
def mixedValue (σa : Ma → ℝ) (σp : Mp → ℝ) (f : Ma → Mp → ℝ) : ℝ :=
  ∑ ma, ∑ mp, σa ma * σp mp * f ma mp

/-- `(σa, σp)` is a Nash equilibrium in mixed strategies in state `θ` of the finite mechanism `g`,
where `E` gives von Neumann-Morgenstern utilities. Deviations are pure; this is equivalent to
allowing mixed deviations (`IsMixedNash.mixed_deviation`). -/
def IsMixedNash (E : Env Θ A) (g : TwoPartyMechanism Ma Mp A) (θ : Θ) (σa : Ma → ℝ) (σp : Mp → ℝ) :
    Prop :=
  σa ∈ weights Ma ∧ σp ∈ weights Mp ∧
    (∀ mp', ∑ ma, σa ma * E.V θ (g ma mp') ≤ mixedValue σa σp fun ma mp => E.V θ (g ma mp)) ∧
    ∀ ma', ∑ mp, σp mp * E.U θ (g ma' mp) ≤ mixedValue σa σp fun ma mp => E.U θ (g ma mp)

theorem mixedValue_eq_principal (σa : Ma → ℝ) (σp : Mp → ℝ) (f : Ma → Mp → ℝ) :
    mixedValue σa σp f = ∑ mp, σp mp * ∑ ma, σa ma * f ma mp := by
  unfold mixedValue
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mp _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ma _ => by ring

theorem mixedValue_eq_agent (σa : Ma → ℝ) (σp : Mp → ℝ) (f : Ma → Mp → ℝ) :
    mixedValue σa σp f = ∑ ma, σa ma * ∑ mp, σp mp * f ma mp := by
  unfold mixedValue
  refine Finset.sum_congr rfl fun ma _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun mp _ => by ring

/-- A weighted average with weights in the simplex is at most any common upper bound. -/
theorem simplex_sum_le {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw : w ∈ weights ι) {c : ℝ}
    (h : ∀ i, f i ≤ c) : ∑ i, w i * f i ≤ c := by
  calc ∑ i, w i * f i ≤ ∑ i, w i * c :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i)
    _ = c := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- No mixed deviation is profitable in a mixed Nash equilibrium. -/
theorem IsMixedNash.mixed_deviation {E : Env Θ A} {g : TwoPartyMechanism Ma Mp A} {θ : Θ}
    {σa : Ma → ℝ} {σp : Mp → ℝ} (h : IsMixedNash E g θ σa σp) :
    (∀ τ ∈ weights Mp, mixedValue σa τ (fun ma mp => E.V θ (g ma mp)) ≤
        mixedValue σa σp fun ma mp => E.V θ (g ma mp)) ∧
      ∀ τ ∈ weights Ma, mixedValue τ σp (fun ma mp => E.U θ (g ma mp)) ≤
        mixedValue σa σp fun ma mp => E.U θ (g ma mp) := by
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [mixedValue_eq_principal]
    exact simplex_sum_le hτ h.2.2.1
  · rw [mixedValue_eq_agent]
    exact simplex_sum_le hτ h.2.2.2

/-- If all weight-carrying terms of an average are below its value `c`, strictly for one of them,
the average is below `c`: hence weights in the simplex whose average reaches the unique maximum of
`f` are concentrated there. -/
theorem simplex_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι] {w f : ι → ℝ}
    (hw : w ∈ weights ι) {i₀ : ι} (hs : ∀ i, i ≠ i₀ → f i < f i₀)
    (h : f i₀ ≤ ∑ i, w i * f i) : w = Pi.single i₀ 1 := by
  have hle : ∀ i, f i ≤ f i₀ := fun i => by
    rcases eq_or_ne i i₀ with rfl | hne
    · exact le_rfl
    · exact (hs i hne).le
  have h0 : ∑ i, w i * (f i₀ - f i) = 0 := by
    refine le_antisymm ?_
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (sub_nonneg.2 (hle i)))
    have : ∑ i, w i * (f i₀ - f i) = f i₀ - ∑ i, w i * f i := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hw.2, one_mul]
    linarith
  have hz : ∀ i, i ≠ i₀ → w i = 0 := fun i hne => by
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw.1 i) (sub_nonneg.2 (hle i)))).1 h0 i (Finset.mem_univ _)
    exact (mul_eq_zero.1 this).resolve_right (sub_pos.2 (hs i hne)).ne'
  have h1 : w i₀ = 1 := by
    rw [← hw.2]
    exact (Finset.sum_eq_single i₀ (fun i _ hne => hz i hne)
      (fun h => absurd (Finset.mem_univ _) h)).symm
  funext i
  rcases eq_or_ne i i₀ with rfl | hne
  · simp [h1]
  · simp [hz i hne, hne]

/-- Under the hypotheses of `dominant_unique_nash` the equilibrium is also the only one in mixed
strategies. -/
theorem dominant_unique_mixedNash [DecidableEq Ma] [DecidableEq Mp] {E : Env Θ A}
    {g : TwoPartyMechanism Ma Mp A} {θ : Θ} {ma : Ma} {mp : Mp}
    (hd : ∀ ma', ma' ≠ ma → ∀ mp', E.U θ (g ma' mp') < E.U θ (g ma mp'))
    (hb : ∀ mp', mp' ≠ mp → E.V θ (g ma mp') < E.V θ (g ma mp)) {σa : Ma → ℝ} {σp : Mp → ℝ} :
    IsMixedNash E g θ σa σp ↔ σa = Pi.single ma 1 ∧ σp = Pi.single mp 1 := by
  constructor
  · rintro ⟨ha, hp, h1, h2⟩
    have e1 : σa = Pi.single ma 1 := by
      refine simplex_eq_single (f := fun m => ∑ mp, σp mp * E.U θ (g m mp)) ha (fun m hm => ?_) ?_
      · refine Finset.sum_lt_sum
          (fun i _ => mul_le_mul_of_nonneg_left (hd m hm i).le (hp.1 i)) ?_
        obtain ⟨i, hi⟩ := weights_exists_pos hp
        exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hd m hm i) hi⟩
      · rw [← mixedValue_eq_agent]
        exact h2 ma
    subst e1
    refine ⟨rfl, simplex_eq_single (f := fun m => E.V θ (g ma m)) hp hb ?_⟩
    have := h1 mp
    rw [mixedValue_eq_principal] at this
    simpa [Pi.single_apply] using this
  · rintro ⟨rfl, rfl⟩
    have hN := (dominant_unique_nash hd hb).2 ⟨rfl, rfl⟩
    refine ⟨single_mem_weights ma, single_mem_weights mp, fun m => ?_, fun m => ?_⟩
    · rw [mixedValue_eq_principal]
      simpa [Pi.single_apply] using hN.1 m
    · rw [mixedValue_eq_agent]
      simpa [Pi.single_apply] using hN.2 m

/-- **Footnote 3** (Laffont-Martimort, p. 237), the restriction to pure strategies in
Proposition 6.1. Let the utilities be quasi-linear, and let a finite mechanism with outputs in `Q`
have in each state `θ` a mixed equilibrium all of whose possible outcomes are `a θ`. Then a truthful
direct mechanism with outputs in `Q` implements `a` in pure strategies. -/
theorem footnote_6_3 {S C : ℝ → Θ → ℝ} {Q : Set ℝ} {g : TwoPartyMechanism Ma Mp (ℝ × ℝ)}
    (hQ : ∀ ma mp, (g ma mp).1 ∈ Q) {a : Θ → ℝ × ℝ} {σa : Θ → Ma → ℝ} {σp : Θ → Mp → ℝ}
    (hN : ∀ θ, IsMixedNash (quasi S C) g θ (σa θ) (σp θ))
    (ho : ∀ θ ma mp, 0 < σa θ ma → 0 < σp θ mp → g ma mp = a θ) :
    ∃ d : TwoPartyDirect Θ (ℝ × ℝ), ImplementsDirect (quasi S C) d a ∧
      ∀ θa θp, (d θa θp).1 ∈ Q := by
  have htot : ∀ {w : Ma → ℝ} {v : Mp → ℝ}, w ∈ weights Ma → v ∈ weights Mp →
      ∀ c : ℝ, mixedValue w v (fun _ _ => c) = c := by
    intro w v hw hv c
    rw [mixedValue_eq_agent]
    simp only [← Finset.sum_mul, hv.2, hw.2, one_mul]
  have hval : ∀ θ (f : ℝ × ℝ → ℝ), mixedValue (σa θ) (σp θ) (fun ma mp => f (g ma mp)) =
      f (a θ) := by
    intro θ f
    rw [← htot (hN θ).1 (hN θ).2.1 (f (a θ))]
    refine Finset.sum_congr rfl fun ma _ => Finset.sum_congr rfl fun mp _ => ?_
    rcases ((hN θ).1.1 ma).eq_or_lt with h | h
    · simp [← h]
    · rcases ((hN θ).2.1.1 mp).eq_or_lt with h' | h'
      · simp [← h']
      · simp only [ho θ ma mp h h']
  refine claim_6_implementable_iff.2 ⟨fun θ => ?_, fun θa θp _ => ?_⟩
  · obtain ⟨ma, h⟩ := weights_exists_pos (hN θ).1
    obtain ⟨mp, h'⟩ := weights_exists_pos (hN θ).2.1
    rw [← ho θ ma mp h h']
    exact hQ ma mp
  · have e1 := (hN θa).mixed_deviation.1 _ (hN θp).2.1
    have e2 := (hN θp).mixed_deviation.2 _ (hN θa).1
    rw [hval θa ((quasi S C).V θa)] at e1
    rw [hval θp ((quasi S C).U θp)] at e2
    by_contra hc
    have hlt : ∀ ma mp, (quasi S C).V θa (a θa) + (quasi S C).U θp (a θp) <
        (quasi S C).V θa (g ma mp) + (quasi S C).U θp (g ma mp) := fun ma mp => by
      by_contra h
      refine hc ⟨(g ma mp).1, hQ ma mp, ?_⟩
      simp only [quasi] at h ⊢
      linarith
    have hs : mixedValue (σa θa) (σp θp) (fun ma mp => (quasi S C).V θa (g ma mp) +
        (quasi S C).U θp (g ma mp)) = mixedValue (σa θa) (σp θp)
          (fun ma mp => (quasi S C).V θa (g ma mp)) + mixedValue (σa θa) (σp θp)
          (fun ma mp => (quasi S C).U θp (g ma mp)) := by
      simp only [mixedValue, mul_add, Finset.sum_add_distrib]
    have hgt : (quasi S C).V θa (a θa) + (quasi S C).U θp (a θp) < mixedValue (σa θa) (σp θp)
        (fun ma mp => (quasi S C).V θa (g ma mp) + (quasi S C).U θp (g ma mp)) := by
      rw [← htot (hN θa).1 (hN θp).2.1 ((quasi S C).V θa (a θa) + (quasi S C).U θp (a θp))]
      obtain ⟨ma, h⟩ := weights_exists_pos (hN θa).1
      obtain ⟨mp, h'⟩ := weights_exists_pos (hN θp).2.1
      have hnn : ∀ i j, 0 ≤ σa θa i * σp θp j := fun i j =>
        mul_nonneg ((hN θa).1.1 i) ((hN θp).2.1.1 j)
      refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hlt i j).le (hnn i j)) ⟨ma, Finset.mem_univ _, ?_⟩
      exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt ma j).le (hnn ma j))
        ⟨mp, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt ma mp) (mul_pos h h')⟩
    linarith

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Pure and mixed equilibria: an example

Laffont and Martimort, footnote 3 (p. 237): "We focus on pure-strategy equilibria for the sake of
simplicity, but without loss of generality."

For the revelation principle this is correct (`footnote_6_3` in `Mechanisms`). For unique
implementation, Definition 6.5, it is not: a mechanism can have exactly one pure equilibrium, with
the first-best outcome, and also a mixed equilibrium with other outcomes. The example has surplus
`S(q) = 2√q`, cost `q` and three messages for each party. If both use one of the first two messages,
nothing is produced and one party pays 1 to the other, as in matching pennies.

The mechanisms that the book constructs do not have this defect
(`proposition_6_2_mixed` in `NashFirstBest`).
-/

namespace Incentives.NonVerifiability

/-- The mechanism of the example, in the order (output, transfer). The message `none` asks for the
first-best allocation `(1, 1)`; the messages `some b` play matching pennies. -/
noncomputable def penniesMech : TwoPartyMechanism (Option Bool) (Option Bool) (ℝ × ℝ)
  | none, none => (1, 1)
  | none, some _ => (0, -1 / 2)
  | some _, none => (0, 0)
  | some a, some b => (0, if a = b then 1 else -1)

/-- The mixed strategy that uses the two messages `some b` with probability one half each. -/
noncomputable def penniesMix : Option Bool → ℝ
  | none => 0
  | some _ => 1 / 2

/-- The utilities of the example: `S(q) = 2√q`, `C(q) = q`, one state. -/
noncomputable def penniesEnv : Env Unit (ℝ × ℝ) := quasi (fun q _ => 2 * √q) (fun q _ => q)

theorem pennies_nash_iff (i j : Option Bool) :
    IsNash penniesEnv penniesMech () i j ↔ i = none ∧ j = none := by
  constructor
  · rintro ⟨h1, h2⟩
    have a0 := h1 none
    have a1 := h1 (some true)
    have a2 := h1 (some false)
    have b1 := h2 (some true)
    have b2 := h2 (some false)
    rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;>
      simp [penniesEnv, penniesMech, quasi] at a0 a1 a2 b1 b2 ⊢ <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> rcases k with _ | _ | _ <;>
      simp [penniesEnv, penniesMech, quasi] <;> linarith

theorem pennies_mixedNash : IsMixedNash penniesEnv penniesMech () penniesMix penniesMix := by
  have hw : penniesMix ∈ weights (Option Bool) := by
    refine ⟨fun i => ?_, ?_⟩
    · rcases i with _ | _ <;> simp [penniesMix]
    · simp [penniesMix, Fintype.sum_option]
  refine ⟨hw, hw, fun k => ?_, fun k => ?_⟩ <;> rcases k with _ | _ | _ <;>
    (simp [mixedValue, penniesMix, penniesEnv, penniesMech, quasi, Fintype.sum_option]
     try linarith)

/-- **Footnote 3** (Laffont-Martimort, p. 237): for unique implementation the restriction to pure
strategies is not without loss of generality. The mechanism `penniesMech` uniquely implements the
first-best allocation `q = 1`, `t = 1` in the sense of Definition 6.5, but it also has a mixed
equilibrium in which nothing is ever produced. -/
theorem footnote_6_3_unique_printed_false :
    (∀ q, 0 ≤ q → 2 * √q - q ≤ 2 * √1 - 1) ∧
      UniquelyImplements penniesEnv penniesMech (fun _ => (1, 1)) ∧
      IsMixedNash penniesEnv penniesMech () penniesMix penniesMix ∧
      ∀ i j, 0 < penniesMix i → 0 < penniesMix j → (penniesMech i j).1 = 0 := by
  refine ⟨fun q hq => ?_, fun _ => ⟨none, none, (pennies_nash_iff _ _).2 ⟨rfl, rfl⟩, rfl,
    fun i j h => (pennies_nash_iff i j).1 h⟩, pennies_mixedNash, fun i j hi hj => ?_⟩
  · rw [Real.sqrt_one]
    linarith [Real.sq_sqrt hq, sq_nonneg (√q - 1)]
  · rcases i with _ | _ <;> rcases j with _ | _ <;> simp [penniesMix, penniesMech] at hi hj ⊢

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# No contract at date 0: ex post offers and ex post bargaining

Laffont and Martimort, Section 6.2 (pp. 233-234): the take-it-or-leave-it offer of Figure 6.1, the
Nash bargaining solution (6.1)-(6.3) of Figure 6.2, and the remark on other ways of sharing the
surplus.

The model is `BasicModel` of Chapter 2. The state is one of the marginal costs `θL`, `θH`; all
results hold for every `θ ≥ θL`, and `output M.S θ` is the first-best output, `qL` or `qH`.

* `IsOfferSPE`, `claim_6_offer_spe`: the ex post game "offer, then accept or reject" and its subgame
  perfect equilibrium outcome.
* `equation_6_1_2`, `equation_6_3`: the maximisation of the Nash product **over individually
  rational agreements**. Without individual rationality program (P) of p. 234 has no solution
  (`equation_6_1_printed_false`): the product is also positive when both parties lose, and it is
  then unbounded.
* `claim_6_efficient_bargaining`: every Pareto efficient individually rational agreement has the
  first-best output, whatever the division of the surplus.
* `claim_6_waiting_detrimental`: if the principal gets only a share of the ex post surplus he
  prefers a contract at the ex ante stage.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- The first-best surplus `W*(θ) = S(q*(θ)) - θ q*(θ)`. -/
noncomputable def bestSurplus (M : BasicModel) (θ : ℝ) : ℝ :=
  M.S (output M.S θ) - θ * output M.S θ

variable {M : BasicModel} {θ : ℝ}

theorem firstBest_spec (hθ : M.θL ≤ θ) : OutputMax (fun x => M.S x - θ * x) (output M.S θ) :=
  M.surplus.output_spec (M.attain_of_le hθ)

theorem bestSurplus_nonneg (hθ : M.θL ≤ θ) : 0 ≤ bestSurplus M θ := by
  have := (firstBest_spec hθ).2 0 le_rfl
  simpa [M.surplus.zero, bestSurplus] using this

theorem surplus_le_best (hθ : M.θL ≤ θ) {q : ℝ} (hq : 0 ≤ q) :
    M.S q - θ * q ≤ bestSurplus M θ := (firstBest_spec hθ).2 q hq

theorem surplus_eq_best_iff (hθ : M.θL ≤ θ) {q : ℝ} (hq : 0 ≤ q) :
    M.S q - θ * q = bestSurplus M θ ↔ q = output M.S θ := by
  refine ⟨fun h => ?_, fun h => by rw [h, bestSurplus]⟩
  by_contra hne
  exact absurd h ((M.surplus.net θ).max_strict (firstBest_spec hθ) hq hne).ne

/-! ### The take-it-or-leave-it offer (Figure 6.1) -/

/-- The principal's payoff from the offer `(q, t)` when the agent accepts exactly the offers in
`acc`; without agreement both parties get zero. -/
noncomputable def offerPayoff (M : BasicModel) (acc : Set (ℝ × ℝ)) (o : ℝ × ℝ) : ℝ :=
  open Classical in if o ∈ acc then M.S o.1 - o.2 else 0

/-- Subgame perfect equilibrium of the ex post game of Figure 6.1 in state `θ`: the agent's
acceptance rule `acc` is optimal after every offer `(q, t)` with `q ≥ 0`, and the principal's offer
`o` is optimal given `acc`. -/
def IsOfferSPE (M : BasicModel) (θ : ℝ) (o : ℝ × ℝ) (acc : Set (ℝ × ℝ)) : Prop :=
  0 ≤ o.1 ∧ (∀ x : ℝ × ℝ, 0 ≤ x.1 → (x ∈ acc → 0 ≤ x.2 - θ * x.1) ∧
    (x ∉ acc → x.2 - θ * x.1 ≤ 0)) ∧
    ∀ x : ℝ × ℝ, 0 ≤ x.1 → offerPayoff M acc x ≤ offerPayoff M acc o

/-- **Section 6.2** (Laffont-Martimort, p. 233). Suppose trade is valuable in state `θ`. The ex post
game has a subgame perfect equilibrium, and in each of them the principal offers the first-best
output with the transfer `θ q*(θ)`, the agent accepts, his rent is zero, and the principal obtains
the whole surplus. -/
theorem claim_6_offer_spe (hθ : M.θL ≤ θ) (hW : 0 < bestSurplus M θ) :
    (∃ o acc, IsOfferSPE M θ o acc) ∧ ∀ o acc, IsOfferSPE M θ o acc →
      o = (output M.S θ, θ * output M.S θ) ∧ o ∈ acc ∧ o.2 - θ * o.1 = 0 ∧
        offerPayoff M acc o = bestSurplus M θ := by
  have hm := firstBest_spec hθ
  constructor
  · refine ⟨(output M.S θ, θ * output M.S θ), {x | 0 ≤ x.2 - θ * x.1}, hm.1, fun x _ =>
      ⟨fun h => h, fun h => (not_le.1 h).le⟩, fun x hx => ?_⟩
    have hin : (output M.S θ, θ * output M.S θ) ∈ {x : ℝ × ℝ | 0 ≤ x.2 - θ * x.1} := by simp
    have h2 : offerPayoff M {x : ℝ × ℝ | 0 ≤ x.2 - θ * x.1} (output M.S θ, θ * output M.S θ) =
        bestSurplus M θ := by simp only [offerPayoff, hin, ↓reduceIte, bestSurplus]
    rw [h2]
    unfold offerPayoff
    split_ifs with h
    · have h3 := surplus_le_best hθ hx
      have h4 : 0 ≤ x.2 - θ * x.1 := h
      linarith
    · exact hW.le
  · rintro o acc ⟨h0, h1, h2⟩
    have hge : bestSurplus M θ ≤ offerPayoff M acc o := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h3 := h2 (output M.S θ, θ * output M.S θ + ε) hm.1
      have h4 : (output M.S θ, θ * output M.S θ + ε) ∈ acc := by
        by_contra hc
        have := (h1 _ hm.1).2 hc
        simp only at this
        linarith
      simp only [offerPayoff, h4, ↓reduceIte] at h3
      unfold offerPayoff bestSurplus
      linarith
    have hacc : o ∈ acc := by
      by_contra hc
      simp only [offerPayoff, hc, ↓reduceIte] at hge
      linarith
    have hpay : offerPayoff M acc o = M.S o.1 - o.2 := by simp only [offerPayoff, hacc, ↓reduceIte]
    rw [hpay] at hge ⊢
    have h5 := (h1 o h0).1 hacc
    have h6 := surplus_le_best hθ h0
    have h7 := (surplus_eq_best_iff hθ h0).1 (by linarith)
    have h8 : o.2 = θ * o.1 := by linarith
    refine ⟨Prod.ext h7 (by rw [h8, h7]), hacc, by linarith, by linarith⟩

/-! ### Ex post bargaining (Figure 6.2) -/

/-- An agreement `(q, t)` is individually rational in state `θ`: `q ≥ 0`, and both parties do at
least as well as without agreement. -/
def IsRational (M : BasicModel) (θ q t : ℝ) : Prop := 0 ≤ q ∧ 0 ≤ M.S q - t ∧ 0 ≤ t - θ * q

/-- **(6.1), (6.2)** (Laffont-Martimort, p. 234), the Nash bargaining solution. Among individually
rational agreements the product `(S(q) - t)(t - θ q)` has exactly one maximiser: the first-best
output with the transfer `(S(q*) + θ q*)/2`. -/
theorem equation_6_1_2 (hθ : M.θL ≤ θ) {q t : ℝ} :
    (IsRational M θ q t ∧ ∀ q' t', IsRational M θ q' t' →
      (M.S q' - t') * (t' - θ * q') ≤ (M.S q - t) * (t - θ * q)) ↔
    q = output M.S θ ∧ t = (M.S (output M.S θ) + θ * output M.S θ) / 2 := by
  have hm := firstBest_spec hθ
  have hW := bestSurplus_nonneg hθ
  have hpq : ∀ q' t', IsRational M θ q' t' →
      (M.S q' - t') * (t' - θ * q') ≤ (bestSurplus M θ / 2) ^ 2 := by
    rintro q' t' ⟨h0, h1, h2⟩
    have h3 := surplus_le_best hθ h0
    nlinarith [sq_nonneg ((M.S q' - t') - (t' - θ * q')),
      mul_self_le_mul_self (add_nonneg h1 h2)
        (show (M.S q' - t') + (t' - θ * q') ≤ bestSurplus M θ by linarith)]
  have hfb : IsRational M θ (output M.S θ) ((M.S (output M.S θ) + θ * output M.S θ) / 2) := by
    unfold bestSurplus at hW
    exact ⟨hm.1, by linarith, by linarith⟩
  have hval : (M.S (output M.S θ) - (M.S (output M.S θ) + θ * output M.S θ) / 2) *
      ((M.S (output M.S θ) + θ * output M.S θ) / 2 - θ * output M.S θ) =
        (bestSurplus M θ / 2) ^ 2 := by
    unfold bestSurplus; ring
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    have h4 := h3 _ _ hfb
    rw [hval] at h4
    have h5 := surplus_le_best hθ h0
    have h6 : (M.S q - t) + (t - θ * q) = bestSurplus M θ := by
      refine le_antisymm (by linarith) ?_
      by_contra hc
      have := mul_self_lt_mul_self (add_nonneg h1 h2) (not_le.1 hc)
      nlinarith [sq_nonneg ((M.S q - t) - (t - θ * q))]
    have h7 : (M.S q - t) - (t - θ * q) = 0 := by
      have : ((M.S q - t) - (t - θ * q)) ^ 2 ≤ 0 := by
        have h8 : (bestSurplus M θ / 2) ^ 2 = ((M.S q - t) + (t - θ * q)) ^ 2 / 4 := by
          rw [h6]; ring
        nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have h8 := (surplus_eq_best_iff hθ h0).1 (by linarith)
    subst h8
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hfb, fun q' t' h => (hpq q' t' h).trans hval.ge⟩

/-- **(6.3)** (Laffont-Martimort, p. 234). At the Nash bargaining solution each party receives half
of the first-best surplus. -/
theorem equation_6_3 :
    let t := (M.S (output M.S θ) + θ * output M.S θ) / 2
    M.S (output M.S θ) - t = bestSurplus M θ / 2 ∧
      t - θ * output M.S θ = bestSurplus M θ / 2 := by
  simp only [bestSurplus]
  constructor <;> ring

/-- **Program (P), p. 234** (Laffont-Martimort), as printed. If the product is maximised over all
outputs `q ≥ 0` and all transfers, without individual rationality, it is unbounded: for large `q`
both parties can lose a lot. So the printed program has no solution. -/
theorem equation_6_1_printed_false (hθ : M.θL ≤ θ) :
    (∀ B : ℝ, ∃ q t, 0 ≤ q ∧ B < (M.S q - t) * (t - θ * q)) ∧
      ¬ ∃ q t, 0 ≤ q ∧ ∀ q' t', 0 ≤ q' →
        (M.S q' - t') * (t' - θ * q') ≤ (M.S q - t) * (t - θ * q) := by
  have key : ∀ B : ℝ, ∃ q t, 0 ≤ q ∧ B < (M.S q - t) * (t - θ * q) := by
    intro B
    obtain ⟨b, hb, hb'⟩ := M.attain_of_le hθ
    set d := θ - M.S' b with hd
    have hd0 : 0 < d := sub_pos.2 hb'
    set D := 2 * (|B| + 1)
    have hD : 0 < D := by positivity
    set q := b + (D + |M.S b - θ * b|) / d with hq
    have hqb : 0 ≤ (D + |M.S b - θ * b|) / d := by positivity
    have hq0 : 0 ≤ q := by linarith
    have h1 := M.surplus.concaveFn.le_tangent hb hq0
    have h2 : d * (q - b) = D + |M.S b - θ * b| := by
      rw [hq, add_sub_cancel_left, mul_div_cancel₀ _ hd0.ne']
    have h3 : M.S q - θ * q ≤ -D := by
      have h4 := le_abs_self (M.S b - θ * b)
      have h5 : M.S' b * (q - b) = θ * (q - b) - d * (q - b) := by rw [hd]; ring
      nlinarith
    refine ⟨q, (M.S q + θ * q) / 2, hq0, ?_⟩
    have h6 : (M.S q - (M.S q + θ * q) / 2) * ((M.S q + θ * q) / 2 - θ * q) =
        (M.S q - θ * q) ^ 2 / 4 := by ring
    rw [h6]
    have h7 : D ^ 2 ≤ (M.S q - θ * q) ^ 2 := by nlinarith
    have h8 : D ^ 2 / 4 = (|B| + 1) ^ 2 := by simp only [D]; ring
    nlinarith [le_abs_self B, abs_nonneg B]
  refine ⟨key, ?_⟩
  rintro ⟨q, t, -, h⟩
  obtain ⟨q', t', h0, h1⟩ := key ((M.S q - t) * (t - θ * q))
  exact absurd (h q' t' h0) (not_le.2 h1)

/-- **Remark, p. 234** (Laffont-Martimort). Any bargaining solution that selects an efficient
agreement gives the first-best volume of trade: an agreement `(q, t)` with `q ≥ 0` is Pareto
efficient (no other agreement is at least as good for both and better for one) iff `q = q*(θ)`. The
transfer is then arbitrary, and it only divides `W*(θ)`. This covers the generalised Nash solution
and the limit of alternating offers, as far as they are efficient. -/
theorem claim_6_efficient_bargaining (hθ : M.θL ≤ θ) {q t : ℝ} (hq : 0 ≤ q) :
    ((¬ ∃ q' t', 0 ≤ q' ∧ M.S q - t ≤ M.S q' - t' ∧ t - θ * q ≤ t' - θ * q' ∧
      (M.S q - t < M.S q' - t' ∨ t - θ * q < t' - θ * q')) ↔ q = output M.S θ) ∧
      (q = output M.S θ → (M.S q - t) + (t - θ * q) = bestSurplus M θ) := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => by rw [h, bestSurplus]; ring⟩
  · by_contra hne
    have h1 := (M.surplus.net θ).max_strict (firstBest_spec hθ) hq hne
    exact h ⟨output M.S θ, t - θ * q + θ * output M.S θ, (firstBest_spec hθ).1, by linarith,
      by linarith, Or.inl (by linarith)⟩
  · rintro rfl ⟨q', t', h0, h1, h2, h3⟩
    have h4 := surplus_le_best hθ h0
    unfold bestSurplus at h4
    rcases h3 with h3 | h3 <;> linarith

theorem firstBestValue_eq :
    M.firstBestValue = M.ν * bestSurplus M M.θL + (1 - M.ν) * bestSurplus M M.θH := rfl

/-- **p. 234** (Laffont-Martimort). Waiting until date 2 is detrimental to the principal if he then
gets only the share `s < 1` of the surplus (`s = 1/2` in (6.3)): a contract signed ex ante with a
risk-neutral agent gives him strictly more. Trade is assumed valuable in the efficient state. -/
theorem claim_6_waiting_detrimental (hL : 0 < M.qL) {s : ℝ} (hs : s < 1) :
    ∃ m, IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ∧
      M.ν * (s * bestSurplus M M.θL) + (1 - M.ν) * (s * bestSurplus M M.θH) < M.payoff m := by
  refine ⟨_, BasicModel.equation_2_61.1, ?_⟩
  rw [(BasicModel.claim_2_exAnte_optimal_iff.2) BasicModel.equation_2_61.1, firstBestValue_eq]
  have h1 := bestSurplus_nonneg (M := M) M.θ_lt.le
  have h2 : 0 < bestSurplus M M.θL := by
    have h3 := (M.surplus.net M.θL).max_strict M.qL_spec le_rfl hL.ne
    change 0 < M.S M.qL - M.θL * M.qL
    simpa [M.surplus.zero] using h3
  have h3 := mul_pos M.ν_pos h2
  have h4 := mul_nonneg M.one_sub_ν_pos.le h1
  nlinarith

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Incentive compatible contracts signed ex ante

Laffont and Martimort, Section 6.3 (pp. 234-236).

* `equation_6_4`: a nonlinear price `t(q)` and a menu describe the same contracts.
* `claim_6_exAnte_firstBest`, `footnote_6_2`: with a risk-neutral agent the first best is attained
  ex ante (bridge to Section 2.12.1), but not with the transfers offered ex post.
* `claim_6_residual_claimant`: any number of types and any cost function `C(q, θ)`. If the
  principal's surplus `S(q)` does not depend on the state, selling the firm to the agent implements
  the first best. **No Spence-Mirrlees condition is needed.** The statement on p. 236 that the
  result generalises only if `C_θq > 0` is therefore false as printed
  (`claim_6_spenceMirrlees_printed_false`).
* `claim_6_implementable_two_types`: what matters is whether the first-best outputs are
  implementable; with two types this is one inequality. It can fail when the principal's surplus
  depends on the state (`claim_6_nonresponsive`, bridge to Section 2.11).
* `claim_6_riskAverse_inefficient`: with a risk-averse agent every incentive compatible contract
  loses surplus.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- **(6.4)** (Laffont-Martimort, p. 235). Outputs `q(θ)` and transfers `t(θ)` can be obtained from
a nonlinear price `τ`, defined on some set `D` of outputs, from which each type chooses his best
output, iff the menu `{(t(θ), q(θ))}` is incentive compatible (the revelation principle in this
setting). -/
theorem equation_6_4 {Θ : Set ℝ} {q t : Θ → ℝ} :
    (∃ (D : Set ℝ) (τ : ℝ → ℝ), (∀ θ, q θ ∈ D ∧ τ (q θ) = t θ) ∧
      ∀ θ : Θ, ∀ x ∈ D, τ (q θ) - θ * q θ ≥ τ x - θ * x) ↔
    ∀ θ θ' : Θ, t θ - θ * q θ ≥ t θ' - θ * q θ' := by
  constructor
  · rintro ⟨D, τ, h1, h2⟩ θ θ'
    have := h2 θ (q θ') (h1 θ').1
    rwa [(h1 θ).2, (h1 θ').2] at this
  · intro h
    have hw : ∀ θ θ', q θ = q θ' → t θ = t θ' := fun θ θ' e => by
      have h1 := h θ θ'
      have h2 := h θ' θ
      rw [e] at h1 h2
      linarith
    classical
    refine ⟨Set.range q, fun x => if hx : ∃ θ, q θ = x then t hx.choose else 0, fun θ => ?_, ?_⟩
    · have hx : ∃ θ', q θ' = q θ := ⟨θ, rfl⟩
      refine ⟨⟨θ, rfl⟩, ?_⟩
      simp only [hx, ↓reduceDIte]
      exact hw _ _ hx.choose_spec
    · rintro θ _ ⟨θ', rfl⟩
      have hx : ∀ θ, ∃ θ', q θ' = q θ := fun θ => ⟨θ, rfl⟩
      simp only [hx, ↓reduceDIte]
      rw [hw _ _ (hx θ).choose_spec, hw _ _ (hx θ').choose_spec]
      exact h θ θ'

/-- **p. 235** (Laffont-Martimort), from Section 2.12.1: with a risk-neutral agent and two types
there is an incentive compatible menu, signed ex ante, that has the first-best outputs, is optimal
for the principal, and gives him the whole first-best expected surplus. -/
theorem claim_6_exAnte_firstBest (M : BasicModel) :
    ∃ m : Menu ℝ, m.qe = M.qL ∧ m.qi = M.qH ∧ IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ∧
      M.payoff m = M.firstBestValue :=
  ⟨_, rfl, rfl, BasicModel.equation_2_61.1,
    BasicModel.claim_2_exAnte_optimal_iff.2 BasicModel.equation_2_61.1⟩

/-- **Footnote 2 and pp. 235-236** (Laffont-Martimort). The transfers offered when there is no ex
ante contract, `θ q*(θ)`, are not incentive compatible: the efficient type gets
`0 = θL qL - θL qL < θH qH - θL qH = Δθ qH`. So they are not those of any optimal ex ante menu. -/
theorem footnote_6_2 {M : BasicModel} (h : 0 < M.qH) :
    M.θL * M.qL - M.θL * M.qL = 0 ∧ 0 < M.θH * M.qH - M.θL * M.qH ∧
      M.θH * M.qH - M.θL * M.qH = M.Δθ * M.qH ∧
      ¬ IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff M.firstBestMenu := by
  have h1 := mul_pos M.Δθ_pos h
  have h2 : M.θH * M.qH - M.θL * M.qH = M.Δθ * M.qH := by unfold BasicModel.Δθ; ring
  refine ⟨sub_self _, h2 ▸ h1, h2, fun hb => ?_⟩
  have h3 := hb.1.2.1.1
  have h4 := (BasicModel.claim_2_firstBest_not_IC h).2.1
  linarith

/-! ### Selling the firm, with any number of types and any costs -/

/-- **Section 6.3** (Laffont-Martimort, p. 236), corrected. Finitely many types with probabilities
`p`, an arbitrary cost function `C(q, θ)`, and a surplus `S(q)` that does not depend on the type.
Let `qs θ` maximise `S(q) - C(q, θ)` over `q ≥ 0` and let `F` be the first-best expected surplus.
The nonlinear price `S(q) - F` makes every type choose `qs θ`, leaves no expected rent, gives the
principal `F` in every state, and `F` is the most he can get from any contract, incentive compatible
or not, that satisfies the ex ante participation constraint. -/
theorem claim_6_residual_claimant {Θ : Type*} [Fintype Θ] {p : Θ → ℝ} (hp : ∀ θ, 0 ≤ p θ)
    (hp1 : ∑ θ, p θ = 1) {S : ℝ → ℝ} {C : ℝ → Θ → ℝ} {qs : Θ → ℝ}
    (hq : ∀ θ, OutputMax (fun q => S q - C q θ) (qs θ)) :
    let F := ∑ θ, p θ * (S (qs θ) - C (qs θ) θ)
    (∀ θ x, 0 ≤ x → S (qs θ) - F - C (qs θ) θ ≥ S x - F - C x θ) ∧
      ∑ θ, p θ * (S (qs θ) - F - C (qs θ) θ) = 0 ∧
      (∀ θ, S (qs θ) - (S (qs θ) - F) = F) ∧
      ∀ q t : Θ → ℝ, (∀ θ, 0 ≤ q θ) → 0 ≤ ∑ θ, p θ * (t θ - C (q θ) θ) →
        ∑ θ, p θ * (S (q θ) - t θ) ≤ F := by
  intro F
  refine ⟨fun θ x hx => ?_, ?_, fun θ => by ring, fun q t h0 h1 => ?_⟩
  · have := (hq θ).2 x hx
    simp only at this
    linarith
  · have : ∀ θ, p θ * (S (qs θ) - F - C (qs θ) θ) =
        p θ * (S (qs θ) - C (qs θ) θ) - p θ * F := fun θ => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    exact sub_self F
  · calc ∑ θ, p θ * (S (q θ) - t θ)
        ≤ ∑ θ, p θ * (S (q θ) - t θ) + ∑ θ, p θ * (t θ - C (q θ) θ) := by linarith
      _ = ∑ θ, p θ * (S (q θ) - C (q θ) θ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun θ _ => by ring
      _ ≤ F := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ((hq θ).2 _ (h0 θ)) (hp θ)

/-- **p. 236** (Laffont-Martimort), as printed: "this result generalizes to several types and more
general utility functions `U = t - C(q, θ)` for the agent only if the Spence-Mirrlees condition
`C_θq > 0` is satisfied." Counterexample: `S(q) = 2√q`, `C(q, θ) = (3 - θ) q`, types 1 and 2. Here
`C_θq = -1` everywhere, but a nonlinear price implements the first-best outputs with zero expected
rent. -/
theorem claim_6_spenceMirrlees_printed_false {ν : ℝ} :
    ∃ (S S' : ℝ → ℝ) (C Cq : ℝ → ℝ → ℝ) (q1 q2 : ℝ) (τ : ℝ → ℝ), SurplusFn S S' ∧
      (∀ q θ, HasDerivAt (fun x => C x θ) (Cq q θ) q) ∧ (∀ q θ, HasDerivAt (Cq q) (-1) θ) ∧
      OutputMax (fun q => S q - C q 1) q1 ∧ OutputMax (fun q => S q - C q 2) q2 ∧ q1 ≠ q2 ∧
      (∀ x, 0 ≤ x → τ q1 - C q1 1 ≥ τ x - C x 1) ∧ (∀ x, 0 ≤ x → τ q2 - C q2 2 ≥ τ x - C x 2) ∧
      ν * (τ q1 - C q1 1) + (1 - ν) * (τ q2 - C q2 2) = 0 := by
  have hS := sqrtSurplus.1
  have h1 : OutputMax (fun q => 2 * √q - (3 - 1) * q) (1 / 4) := by
    refine (hS.output_iff_foc (by norm_num)).2 ?_
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h2 : OutputMax (fun q => 2 * √q - (3 - 2) * q) 1 := by
    refine (hS.output_iff_foc (by norm_num)).2 ?_
    norm_num
  set F := ν * (2 * √(1 / 4) - (3 - 1) * (1 / 4)) + (1 - ν) * (2 * √1 - (3 - 2) * 1) with hF
  refine ⟨_, _, fun q θ => (3 - θ) * q, fun _ θ => 3 - θ, 1 / 4, 1, fun q => 2 * √q - F, hS,
    fun q θ => ?_, fun q θ => ?_, h1, h2, by norm_num, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simpa using (hasDerivAt_id q).const_mul (3 - θ)
  · simpa using (hasDerivAt_id θ).const_sub 3
  · have := h1.2 x hx
    simp only at this ⊢
    linarith
  · have := h2.2 x hx
    simp only at this ⊢
    linarith
  · simp only
    rw [hF]
    ring

/-- **pp. 235-236** (Laffont-Martimort). With two types, costs `Ce`, `Ci`, and outputs `x` of the
first and `y` of the second type, transfers that make the pair incentive compatible exist iff
`Ci(y) - Ce(y) ≤ Ci(x) - Ce(x)`. The principal's objective plays no role. -/
theorem claim_6_implementable_two_types {Ce Ci : ℝ → ℝ} {x y : ℝ} :
    (∃ te ti, Menu.IncentiveCompatible Ce Ci ⟨te, x, ti, y⟩) ↔ Ci y - Ce y ≤ Ci x - Ce x := by
  constructor
  · rintro ⟨te, ti, h1, h2⟩
    simp only at h1 h2
    linarith
  · intro h
    exact ⟨Ce x + (Ci y - Ce y), Ci y, by simp only; linarith, by simp only; linarith⟩

/-- **p. 236** (Laffont-Martimort), from Section 2.11: when the principal's surplus depends on the
state and `S_qθ > 1` (non-responsiveness), no incentive compatible menu has the first-best outputs,
and with ex ante contracting each one gives the principal strictly less than the first-best expected
surplus. -/
theorem claim_6_nonresponsive {M : CommonModel} (hs : M.Steep) {qs qbs : ℝ}
    (h1 : OutputMax M.WL qs) (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) :
    (¬ ∃ te ti, Menu.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q)
      ⟨te, qs, ti, qbs⟩) ∧
      ∀ m : Menu ℝ, m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q)
        (exAnte M.ν 0) → M.payoff m < M.ν * M.WL qs + (1 - M.ν) * M.WH qbs :=
  ⟨(CommonModel.claim_2_firstBest_reversed hs h1 h2 h0).2,
    fun _ hm => CommonModel.claim_2_exAnte_nonresponsive hs h1 h2 h0 hm⟩

/-- **pp. 236, 251** (Laffont-Martimort), from Section 2.12.2: with a risk-averse agent and valuable
trade in the inefficient state, every incentive compatible menu that the agent accepts ex ante gives
the principal strictly less than the first-best expected surplus. -/
theorem claim_6_riskAverse_inefficient {M : BasicModel} {u u' : ℝ → ℝ} (hu : UtilityFn u u')
    (hH : 0 < M.qH) {m : Menu ℝ} (hm : M.ExAnteFeasible (BasicModel.exAnteU M.ν u) m) :
    M.payoff m < M.firstBestValue := by
  obtain ⟨b, hb, -⟩ := BasicModel.proposition_2_4_existsUnique (M := M) hu
  refine (hb.2 m hm).trans_lt ?_
  obtain ⟨e1, -, e3, -, -, e6, -, e8, e9⟩ := BasicModel.proposition_2_4 hu hb hH
  have hj := (hu.jensen M.ν_pos M.ν_lt (b.te - M.θL * b.qe) (b.ti - M.θH * b.qi)).2
    (by linarith)
  rw [e6, ← hu.zero] at hj
  have h1 := hu.strictMono.lt_iff_lt.1 hj
  have h2 := M.qH_spec.2 b.qi hb.1.1.2
  simp only at h2
  have h3 := mul_le_mul_of_nonneg_left h2 M.one_sub_ν_pos.le
  rw [BasicModel.equation_2_19, e1, BasicModel.firstBestValue]
  rw [e1] at h1
  linarith

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nash implementation of the first best

Laffont and Martimort, Section 6.4 (pp. 239-244): Figure 6.4, (6.11)-(6.16), Proposition 6.2 and
Figure 6.6.

There are two states, indexed by `Bool`: `true` is `θL` and `false` is `θH`, as in Chapter 2.
Allocations are pairs `(q, t)`. A direct mechanism is a box with four cells (Figure 6.5): `aL`, `aH`
on the diagonal, `h1` if the agent reports `θH` and the principal `θL`, and `h2` if the agent
reports `θL` and the principal `θH`.

* `BoxConditions` is the list (6.11)-(6.16) for arbitrary utilities. It makes the truth a strictly
  dominant strategy for the agent in both states, so the truthful equilibrium is unique
  (`BoxConditions.unique`), also in mixed strategies (`BoxConditions.unique_mixed`), and remains so
  if the utilities are transformed by increasing functions (`BoxConditions.transform`), that is, for
  risk-averse parties.
* `box_exists_iff`: for quasi-linear utilities, exactly when punishments `h1`, `h2` with
  (6.11)-(6.16) exist.
* `claim_6_figure_6_4`: all equilibria of the mechanism with no trade off the diagonal.
* `proposition_6_2`: the analytic proof that replaces Figure 6.6. The punishments have positive
  outputs and nonnegative transfers. `claim_6_E_nonempty_iff`, `claim_6_D_subset`,
  `claim_6_D_above`: the claims read off the figure.
* `proposition_6_2_general`, `proposition_6_2_reverse`: the same for `S(q, θ)`, `C(q, θ)` under the
  Spence-Mirrlees condition or its reverse, in particular under non-responsiveness
  (`proposition_6_2_nonresponsive`).
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

variable {A : Type*}

/-- The allocation rule with value `aL` in state `θL` and `aH` in state `θH`. -/
def twoStateRule (aL aH : A) : Bool → A
  | true => aL
  | false => aH

/-- The mechanism of Figure 6.5 (Laffont-Martimort, p. 241); the first argument is the agent's
report. -/
def boxMech (aL aH h1 h2 : A) : TwoPartyDirect Bool A
  | true, true => aL
  | true, false => h2
  | false, true => h1
  | false, false => aH

/-- **(6.11)-(6.16)** (Laffont-Martimort, pp. 241-242), for arbitrary utilities. -/
structure BoxConditions (E : Env Bool A) (aL aH h1 h2 : A) : Prop where
  eq11 : E.V true h2 < E.V true aL
  eq12 : E.U true h1 < E.U true aL
  eq13 : E.V false h1 < E.V false aH
  eq14 : E.U false h2 < E.U false aH
  eq15 : E.U true aH < E.U true h2
  eq16 : E.U false aL < E.U false h1

/-- Utilities `v(V)`, `u(U)`: the parties evaluate their gains by von Neumann-Morgenstern functions.
-/
def Env.transform {Θ : Type*} (E : Env Θ A) (v u : ℝ → ℝ) : Env Θ A where
  V θ a := v (E.V θ a)
  U θ a := u (E.U θ a)

namespace BoxConditions

variable {E : Env Bool A} {aL aH h1 h2 : A}

theorem transform (h : BoxConditions E aL aH h1 h2) {v u : ℝ → ℝ} (hv : StrictMono v)
    (hu : StrictMono u) : BoxConditions (E.transform v u) aL aH h1 h2 :=
  ⟨hv h.eq11, hu h.eq12, hv h.eq13, hu h.eq14, hu h.eq15, hu h.eq16⟩

/-- Under (6.12), (6.14)-(6.16) the truth is strictly dominant for the agent in each state. -/
theorem dominant (h : BoxConditions E aL aH h1 h2) (θ : Bool) :
    ∀ ma, ma ≠ θ → ∀ mp, E.U θ (boxMech aL aH h1 h2 ma mp) < E.U θ (boxMech aL aH h1 h2 θ mp) := by
  intro ma hne mp
  cases θ <;> cases ma <;> cases mp <;> first
    | exact absurd rfl hne
    | exact h.eq12
    | exact h.eq14
    | exact h.eq15
    | exact h.eq16

/-- Under (6.11), (6.13) the truth is the principal's only best reply to the truth. -/
theorem bestReply (h : BoxConditions E aL aH h1 h2) (θ : Bool) :
    ∀ mp, mp ≠ θ → E.V θ (boxMech aL aH h1 h2 θ mp) < E.V θ (boxMech aL aH h1 h2 θ θ) := by
  intro mp hne
  cases θ <;> cases mp <;> first
    | exact absurd rfl hne
    | exact h.eq11
    | exact h.eq13

theorem nash_iff (h : BoxConditions E aL aH h1 h2) {θ ma mp : Bool} :
    IsNash E (boxMech aL aH h1 h2) θ ma mp ↔ ma = θ ∧ mp = θ :=
  dominant_unique_nash (h.dominant θ) (h.bestReply θ)

/-- **p. 242** (Laffont-Martimort). If (6.11)-(6.16) hold, the box is a truthful direct mechanism
that uniquely implements the rule `(aL, aH)`. In particular the two reports never differ in
equilibrium, a case the book does not mention. -/
theorem unique (h : BoxConditions E aL aH h1 h2) :
    ImplementsDirect E (boxMech aL aH h1 h2) (twoStateRule aL aH) ∧
      UniquelyImplements E (boxMech aL aH h1 h2) (twoStateRule aL aH) := by
  have hd : ∀ θ, boxMech aL aH h1 h2 θ θ = twoStateRule aL aH θ := fun θ => by cases θ <;> rfl
  exact ⟨⟨fun θ => h.nash_iff.2 ⟨rfl, rfl⟩, hd⟩,
    fun θ => ⟨θ, θ, h.nash_iff.2 ⟨rfl, rfl⟩, hd θ, fun _ _ hN => h.nash_iff.1 hN⟩⟩

/-- Under (6.11)-(6.16) the truthful equilibrium is also the only one in mixed strategies. -/
theorem unique_mixed (h : BoxConditions E aL aH h1 h2) (θ : Bool) {σa σp : Bool → ℝ} :
    IsMixedNash E (boxMech aL aH h1 h2) θ σa σp ↔ σa = Pi.single θ 1 ∧ σp = Pi.single θ 1 :=
  dominant_unique_mixedNash (h.dominant θ) (h.bestReply θ)

end BoxConditions

/-- **(6.15)** (Laffont-Martimort, p. 242), "the only way to break the possible equilibrium". If the
principal's utility does not depend on the state and (6.13) holds, then `(θH, θH)` fails to be an
equilibrium in state `θL` iff (6.15) holds. -/
theorem equation_6_15_iff {E : Env Bool A} {aL aH h1 h2 : A} (hV : E.V true = E.V false)
    (h13 : E.V false h1 < E.V false aH) :
    ¬ IsNash E (boxMech aL aH h1 h2) true false false ↔ E.U true aH < E.U true h2 := by
  constructor
  · intro h
    by_contra hc
    refine h ⟨fun mp => ?_, fun ma => ?_⟩
    · rw [hV]
      cases mp
      · exact le_rfl
      · exact h13.le
    · cases ma
      · exact le_rfl
      · exact not_lt.1 hc
  · intro h hN
    exact absurd (hN.2 true) (not_le.2 h)

/-- **(6.16)** (Laffont-Martimort, p. 242). Likewise, given (6.11), `(θL, θL)` fails to be an
equilibrium in state `θH` iff (6.16) holds. -/
theorem equation_6_16_iff {E : Env Bool A} {aL aH h1 h2 : A} (hV : E.V true = E.V false)
    (h11 : E.V true h2 < E.V true aL) :
    ¬ IsNash E (boxMech aL aH h1 h2) false true true ↔ E.U false aL < E.U false h1 := by
  constructor
  · intro h
    by_contra hc
    refine h ⟨fun mp => ?_, fun ma => ?_⟩
    · rw [← hV]
      cases mp
      · exact h11.le
      · exact le_rfl
    · cases ma
      · exact not_lt.1 hc
      · exact le_rfl
  · intro h hN
    exact absurd (hN.2 false) (not_le.2 h)

/-- **Existence of the punishments, general form.** For utilities `S(q, θ) - t`, `t - C(q, θ)`, any
allocations `aL`, `aH` and any set `Q` of possible outputs, punishments with (6.11)-(6.16) exist iff
there are two outputs with the properties below. The first inequality of each pair says on which
side of the equilibrium output the punishment lies when preferences satisfy single crossing. -/
theorem box_exists_iff {S C : ℝ → Bool → ℝ} {Q : Set ℝ} {aL aH : ℝ × ℝ} :
    (∃ h1 h2 : ℝ × ℝ, h1.1 ∈ Q ∧ h2.1 ∈ Q ∧ BoxConditions (quasi S C) aL aH h1 h2) ↔
      (∃ q ∈ Q, C q false - C q true < C aL.1 false - C aL.1 true ∧
        S q false - C q true < (S aH.1 false - aH.2) + (aL.2 - C aL.1 true)) ∧
      ∃ q ∈ Q, C aH.1 false - C aH.1 true < C q false - C q true ∧
        S q true - C q false < (S aL.1 true - aL.2) + (aH.2 - C aH.1 false) := by
  constructor
  · rintro ⟨h1, h2, hq1, hq2, h⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
    simp only [quasi] at e1 e2 e3 e4 e5 e6
    exact ⟨⟨h1.1, hq1, by linarith, by linarith⟩, h2.1, hq2, by linarith, by linarith⟩
  · rintro ⟨⟨q1, hq1, a1, a2⟩, q2, hq2, b1, b2⟩
    obtain ⟨t1, c1, c2⟩ := exists_between (show max (C q1 false + aL.2 - C aL.1 false)
      (S q1 false - (S aH.1 false - aH.2)) < C q1 true + (aL.2 - C aL.1 true) from
        max_lt (by linarith) (by linarith))
    obtain ⟨t2, d1, d2⟩ := exists_between (show max (C q2 true + aH.2 - C aH.1 true)
      (S q2 true - (S aL.1 true - aL.2)) < C q2 false + (aH.2 - C aH.1 false) from
        max_lt (by linarith) (by linarith))
    obtain ⟨c3, c4⟩ := max_lt_iff.1 c1
    obtain ⟨d3, d4⟩ := max_lt_iff.1 d1
    refine ⟨(q1, t1), (q2, t2), hq1, hq2, ?_⟩
    constructor <;> simp only [quasi] <;> linarith

/-! ### The basic model -/

/-- The marginal cost in state `b`: `θL` for `true`, `θH` for `false`. -/
def costOf (M : BasicModel) : Bool → ℝ
  | true => M.θL
  | false => M.θH

/-- The utilities `V = S(q) - t`, `U = t - θ q` of the standard model (p. 239). -/
def basicEnv (M : BasicModel) : Env Bool (ℝ × ℝ) :=
  quasi (fun q _ => M.S q) fun q b => costOf M b * q

/-- The first-best allocation rule `a*(θ) = (q*(θ), θ q*(θ))` (p. 239). -/
noncomputable def firstBestRule (M : BasicModel) : Bool → ℝ × ℝ :=
  twoStateRule (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH)

variable {M : BasicModel}

theorem bestSurplus_low : bestSurplus M M.θL = M.S M.qL - M.θL * M.qL := rfl

theorem bestSurplus_high : bestSurplus M M.θH = M.S M.qH - M.θH * M.qH := rfl

theorem bestSurplus_high_pos (hH : 0 < M.qH) : 0 < M.S M.qH - M.θH * M.qH :=
  BasicModel.equation_2_6.2 hH

theorem bestSurplus_lt (hH : 0 < M.qH) : M.S M.qH - M.θH * M.qH < M.S M.qL - M.θL * M.qL := by
  have := (BasicModel.claim_2_W_order (M := M) 0).2.1 hH
  linarith

/-- **p. 239** (Laffont-Martimort). The first best is Nash implementable: for any set of states and
any quasi-linear utilities with `S(0, θ) ≤ 0 ≤ C(0, θ)`, every rule that gives both parties
nonnegative utility, in particular the first best, is implemented by the mechanism that enforces no
trade whenever the reports differ. -/
theorem claim_6_noTrade_implements {Θ : Type*} [DecidableEq Θ] {S C : ℝ → Θ → ℝ}
    (hS : ∀ θ, S 0 θ ≤ 0) (hC : ∀ θ, 0 ≤ C 0 θ) {a : Θ → ℝ × ℝ}
    (hV : ∀ θ, 0 ≤ (quasi S C).V θ (a θ)) (hU : ∀ θ, 0 ≤ (quasi S C).U θ (a θ)) :
    ImplementsDirect (quasi S C) (fun θa θp => if θa = θp then a θa else (0, 0)) a := by
  refine ⟨fun θ => ⟨fun θ' => ?_, fun θ' => ?_⟩, fun θ => by simp⟩
  · by_cases h : θ = θ'
    · subst h; exact le_rfl
    · simp only [h, ↓reduceIte]
      refine le_trans ?_ (hV θ)
      simpa [quasi] using hS θ
  · by_cases h : θ' = θ
    · subst h; exact le_rfl
    · simp only [h, ↓reduceIte]
      refine le_trans ?_ (hU θ)
      simpa [quasi] using hC θ

/-- The mechanism of Figure 6.4 (p. 239): the first-best allocations on the diagonal, no trade if
the reports differ. -/
noncomputable def noTradeMech (M : BasicModel) : TwoPartyDirect Bool (ℝ × ℝ) :=
  boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) (0, 0) (0, 0)

/-- **Figure 6.4 and p. 240** (Laffont-Martimort). The mechanism with no trade off the diagonal,
when trade is valuable in both states. In state `θL` it has exactly two equilibria, the truthful one
and `(θH, θH)`; in state `θH` only the truthful one. -/
theorem claim_6_figure_6_4 (hH : 0 < M.qH) {ma mp : Bool} :
    (IsNash (basicEnv M) (noTradeMech M) true ma mp ↔ ma = mp) ∧
      (IsNash (basicEnv M) (noTradeMech M) false ma mp ↔ ma = false ∧ mp = false) := by
  have h1 := bestSurplus_high_pos hH
  have h2 := bestSurplus_lt hH
  have h3 := mul_lt_mul_of_pos_right M.θ_lt hH
  have h4 := mul_lt_mul_of_pos_right M.θ_lt (hH.trans (BasicModel.qH_lt_qL hH))
  have h0 := M.surplus.zero
  constructor <;> cases ma <;> cases mp <;>
    simp only [IsNash, Bool.forall_bool, basicEnv, quasi, boxMech, noTradeMech, costOf, h0] <;>
    refine ⟨fun ⟨⟨a, b⟩, c, d⟩ => ?_, fun h => ?_⟩ <;>
    first
      | trivial
      | exact ⟨rfl, rfl⟩
      | exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      | (exfalso; linarith)

/-- **p. 240** (Laffont-Martimort). In state `θL` the two equilibria of Figure 6.4 are not Pareto
ranked: the agent prefers the non-truthful one, by `Δθ qH > 0`, and the principal the truthful one.
-/
theorem claim_6_not_pareto_ranked (hH : 0 < M.qH) :
    (basicEnv M).U true (M.qL, M.θL * M.qL) = 0 ∧
      (basicEnv M).U true (M.qH, M.θH * M.qH) = M.Δθ * M.qH ∧ 0 < M.Δθ * M.qH ∧
      0 < (basicEnv M).V true (M.qH, M.θH * M.qH) ∧
      (basicEnv M).V true (M.qH, M.θH * M.qH) < (basicEnv M).V true (M.qL, M.θL * M.qL) := by
  refine ⟨?_, ?_, mul_pos M.Δθ_pos hH, bestSurplus_high_pos hH, bestSurplus_lt hH⟩
  · simp [basicEnv, quasi, costOf]
  · simp only [basicEnv, quasi, costOf, BasicModel.Δθ]; ring

/-! ### Figure 6.6 -/

/-- The region `C` of Figure 6.6: punishments `(q, t)`, `q ≥ 0`, with (6.12) and (6.16). -/
def regionC (M : BasicModel) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.2 - M.θL * x.1 < 0 ∧ M.θL * M.qL - M.θH * M.qL < x.2 - M.θH * x.1}

/-- The region `E` of Figure 6.6: the points of `C` with (6.13). -/
def regionE (M : BasicModel) : Set (ℝ × ℝ) :=
  {x | x ∈ regionC M ∧ M.S x.1 - x.2 < M.S M.qH - M.θH * M.qH}

/-- The region `D` of Figure 6.6: punishments `(q, t)`, `q ≥ 0`, with (6.14) and (6.15). -/
def regionD (M : BasicModel) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.2 - M.θH * x.1 < 0 ∧ M.θH * M.qH - M.θL * M.qH < x.2 - M.θL * x.1}

/-- **p. 243** (Laffont-Martimort). All of `D`, not only in the case drawn, satisfies the
principal's constraint (6.11); outputs in `D` exceed `qH`. -/
theorem claim_6_D_subset {x : ℝ × ℝ} (hx : x ∈ regionD M) :
    M.S x.1 - x.2 < M.S M.qL - M.θL * M.qL ∧ M.qH < x.1 := by
  obtain ⟨h0, h1, h2⟩ := hx
  have h3 := M.qL_spec.2 x.1 h0
  have h4 := mul_nonneg M.Δθ_pos.le M.qH_nonneg
  simp only at h3
  unfold BasicModel.Δθ at h4
  refine ⟨by linarith, ?_⟩
  by_contra hc
  nlinarith [M.θ_lt, not_lt.1 hc]

/-- Outputs in `C`, hence in `E`, are below `qL`. -/
theorem claim_6_C_output {x : ℝ × ℝ} (hx : x ∈ regionC M) : x.1 < M.qL := by
  obtain ⟨-, h1, h2⟩ := hx
  by_contra hc
  nlinarith [M.θ_lt, not_lt.1 hc]

/-- **p. 243** (Laffont-Martimort). Some points of `D` lie strictly above the principal's
indifference curve through `B* = (θH qH, qH)`; they then lie above the one through `A*`. -/
theorem claim_6_D_above (hH : 0 < M.qH) :
    ∃ x ∈ regionD M, M.S x.1 - x.2 < M.S M.qH - M.θH * M.qH ∧
      M.S x.1 - x.2 < M.S M.qL - M.θL * M.qL := by
  have hlt := BasicModel.qH_lt_qL hH
  have h1 := (M.surplus.net M.θH).max_strict M.qH_spec M.qL_nonneg hlt.ne'
  have h2 := mul_lt_mul_of_pos_left hlt M.Δθ_pos
  unfold BasicModel.Δθ at h2
  obtain ⟨t, a1, a2⟩ := exists_between (show max (M.θL * M.qL + (M.θH * M.qH - M.θL * M.qH))
    (M.S M.qL - (M.S M.qH - M.θH * M.qH)) < M.θH * M.qL from
      max_lt (by linarith) (by linarith))
  obtain ⟨a3, a4⟩ := max_lt_iff.1 a1
  have hx : (M.qL, t) ∈ regionD M :=
    ⟨M.qL_nonneg, by simp only; linarith, by simp only; linarith⟩
  exact ⟨_, hx, by simp only; linarith, (claim_6_D_subset hx).1⟩

/-- The set `E` contains a point with positive output and nonnegative transfer. -/
theorem regionE_exists (hH : 0 < M.qH) : ∃ x ∈ regionE M, 0 < x.1 ∧ 0 ≤ x.2 := by
  have hL := hH.trans (BasicModel.qH_lt_qL hH)
  have hW := bestSurplus_high_pos hH
  have hc : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), M.S q < M.S M.qH - M.θH * M.qH := by
    have h1 := (M.surplus.cont 0 (Set.mem_Ici.2 le_rfl)).mono_left
      (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    rw [M.surplus.zero] at h1
    exact h1.eventually (gt_mem_nhds hW)
  have hb : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), q < M.qL :=
    nhdsWithin_le_nhds (gt_mem_nhds hL)
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((hc.and hb).and self_mem_nhdsWithin).exists
  have h3 : 0 < q := h3
  have h4 := mul_pos M.θL_pos h3
  have h5 := mul_lt_mul_of_pos_left h2 M.Δθ_pos
  unfold BasicModel.Δθ at h5
  obtain ⟨t, a1, a2⟩ := exists_between (show max (max 0 (M.θH * q + (M.θL * M.qL - M.θH * M.qL)))
    (M.S q - (M.S M.qH - M.θH * M.qH)) < M.θL * q from
      max_lt (max_lt h4 (by linarith)) (by linarith))
  obtain ⟨a3, a4⟩ := max_lt_iff.1 a1
  obtain ⟨a5, a6⟩ := max_lt_iff.1 a3
  exact ⟨(q, t), ⟨⟨h3.le, by simp only; linarith, by simp only; linarith⟩, by simp only; linarith⟩,
    h3, a5.le⟩

/-- **p. 243** (Laffont-Martimort). The set `E` of punishments with (6.12), (6.13), (6.16) is
nonempty iff trade is valuable in state `θH`. So this assumption cannot be dropped from the
construction. -/
theorem claim_6_E_nonempty_iff : (regionE M).Nonempty ↔ 0 < M.qH := by
  refine ⟨?_, fun h => (regionE_exists h).imp fun _ h => h.1⟩
  rintro ⟨x, hx, h1⟩
  have hlt := claim_6_C_output hx
  obtain ⟨h0, h2, h3⟩ := hx
  have h4 : 0 ≤ M.S x.1 - M.θL * x.1 := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, M.surplus.zero]; simp
    · have a1 := M.surplus.sub_deriv_mul_pos h
      have a2 := M.surplus.anti h (h.trans hlt) hlt
      rw [(BasicModel.equation_2_4 (h.trans hlt)).1 rfl] at a2
      nlinarith
  refine M.qH_nonneg.lt_of_ne fun h => ?_
  rw [← h, M.surplus.zero] at h1
  linarith

/-- The punishments of Figure 6.6: `h1 ∈ E` and `h2 ∈ D` are exactly what (6.11)-(6.16) ask for. -/
theorem box_basic_iff {h1 h2 : ℝ × ℝ} (hq1 : 0 ≤ h1.1) (hq2 : 0 ≤ h2.1) :
    BoxConditions (basicEnv M) (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2 ↔
      h1 ∈ regionE M ∧ h2 ∈ regionD M := by
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩
    simp only [basicEnv, quasi, costOf] at e1 e2 e3 e4 e5 e6
    exact ⟨⟨⟨hq1, by linarith, by linarith⟩, by linarith⟩, hq2, by linarith, by linarith⟩
  · rintro ⟨⟨⟨-, a1, a2⟩, a3⟩, hD⟩
    have b1 := (claim_6_D_subset hD).1
    obtain ⟨-, b2, b3⟩ := hD
    constructor <;> simp only [basicEnv, quasi, costOf] <;> linarith

/-- **Proposition 6.2** (Laffont-Martimort, p. 242). In the standard model with valuable trade in
both states (`qH > 0`) there is a truthful direct revelation mechanism that uniquely implements the
first-best allocation rule in Nash equilibrium. The off-equilibrium allocations `h1`, `h2` satisfy
(6.11)-(6.16), and they can be chosen with positive outputs and nonnegative transfers. -/
theorem proposition_6_2 (hH : 0 < M.qH) :
    ∃ h1 h2 : ℝ × ℝ, (0 < h1.1 ∧ 0 ≤ h1.2) ∧ (0 < h2.1 ∧ 0 ≤ h2.2) ∧
      BoxConditions (basicEnv M) (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2 ∧
      ImplementsDirect (basicEnv M) (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2)
        (firstBestRule M) ∧
      UniquelyImplements (basicEnv M) (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2)
        (firstBestRule M) := by
  obtain ⟨h1, hE, hq1, ht1⟩ := regionE_exists hH
  obtain ⟨h2, hD, -, -⟩ := claim_6_D_above hH
  have hq2 := hH.trans (claim_6_D_subset hD).2
  have hB := (box_basic_iff hq1.le hq2.le).2 ⟨hE, hD⟩
  refine ⟨h1, h2, ⟨hq1, ht1⟩, ⟨hq2, ?_⟩, hB, hB.unique.1, hB.unique.2⟩
  have a1 := mul_pos M.θL_pos hq2
  have a2 := mul_pos M.Δθ_pos hH
  have a3 := hD.2.2
  unfold BasicModel.Δθ at a2
  linarith

/-- **Proposition 6.2** (Laffont-Martimort, p. 242) with mixed strategies and risk aversion. The
mechanism of Proposition 6.2 has no other equilibrium even in mixed strategies, for all strictly
increasing utility functions `v`, `u` of the two parties over their gains. -/
theorem proposition_6_2_mixed (hH : 0 < M.qH) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
      ∀ θ (σa σp : Bool → ℝ), IsMixedNash ((basicEnv M).transform v u)
        (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2) θ σa σp ↔
          σa = Pi.single θ 1 ∧ σp = Pi.single θ 1 := by
  obtain ⟨h1, h2, ⟨a1, -⟩, ⟨a2, -⟩, hB, -⟩ := proposition_6_2 hH
  exact ⟨h1, h2, a1.le, a2.le, fun v u hv hu θ σa σp => (hB.transform hv hu).unique_mixed θ⟩

/-- An instance of Proposition 6.2: `S(q) = 2√q` and marginal costs 1 and 2. -/
theorem proposition_6_2_instance {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    0 < (BasicModel.sqrtModel ν h0 h1).qH := by
  have h2 := sqrtSurplus_output (c := 2) (by norm_num)
  have := (BasicModel.equation_2_5 (M := BasicModel.sqrtModel ν h0 h1) h2.1).2 h2.2
  exact this ▸ h2.1

/-! ### General utilities -/

/-- **Proposition 6.2 for general utilities** `V = S(q, θ) - t`, `U = t - C(q, θ)`, under the
Spence-Mirrlees condition: `C(q, θH) - C(q, θL)` is strictly increasing in `q ≥ 0`. Let `qL > 0` and
`qH` be first-best outputs, `C(0, θ) = 0 = S(0, θH)`, and let the first-best surplus in state `θH`
be positive. Then punishments with (6.11)-(6.16) exist. The surplus may depend on the state in any
way. -/
theorem proposition_6_2_general {S C : ℝ → Bool → ℝ} {qL qH : ℝ} (hC : ∀ b, C 0 b = 0)
    (hS : S 0 false = 0) (hSM : StrictMonoOn (fun q => C q false - C q true) (Set.Ici 0))
    (hL : OutputMax (fun q => S q true - C q true) qL)
    (hH : OutputMax (fun q => S q false - C q false) qH) (hL0 : 0 < qL)
    (hW : 0 < S qH false - C qH false) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧
      BoxConditions (quasi S C) (qL, C qL true) (qH, C qH false) h1 h2 := by
  refine (box_exists_iff (Q := Set.Ici 0)).2 ⟨⟨0, Set.mem_Ici.2 le_rfl, ?_, ?_⟩, qH + 1,
    Set.mem_Ici.2 (by linarith [hH.1]), ?_, ?_⟩
  · exact hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hL.1) hL0
  · simp only [hC, hS]
    linarith
  · exact hSM (Set.mem_Ici.2 hH.1) (Set.mem_Ici.2 (by linarith [hH.1])) (by linarith)
  · have h1 := hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith [hH.1] : (0 : ℝ) ≤ qH + 1))
      (by linarith [hH.1])
    have h2 := hL.2 (qH + 1) (by linarith [hH.1])
    simp only [hC] at h1 h2 ⊢
    linarith

/-- **Proposition 6.2 under the reverse Spence-Mirrlees condition**: `C(q, θH) - C(q, θL)` strictly
decreasing. The two punishments change sides: `h1` has more output than `qL`, and `h2` less than
`qH`. -/
theorem proposition_6_2_reverse {S C : ℝ → Bool → ℝ} {qL qH : ℝ} (hC : ∀ b, C 0 b = 0)
    (hS : S 0 true = 0) (hSM : StrictAntiOn (fun q => C q false - C q true) (Set.Ici 0))
    (hL : OutputMax (fun q => S q true - C q true) qL)
    (hH : OutputMax (fun q => S q false - C q false) qH) (hH0 : 0 < qH)
    (hW : 0 < S qL true - C qL true) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧
      BoxConditions (quasi S C) (qL, C qL true) (qH, C qH false) h1 h2 := by
  refine (box_exists_iff (Q := Set.Ici 0)).2 ⟨⟨qL + 1, Set.mem_Ici.2 (by linarith [hL.1]), ?_, ?_⟩,
    0, Set.mem_Ici.2 le_rfl, ?_, ?_⟩
  · exact hSM (Set.mem_Ici.2 hL.1) (Set.mem_Ici.2 (by linarith [hL.1])) (by linarith)
  · have h1 := hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith [hL.1] : (0 : ℝ) ≤ qL + 1))
      (by linarith [hL.1])
    have h2 := hH.2 (qL + 1) (by linarith [hL.1])
    simp only [hC] at h1 h2 ⊢
    linarith
  · exact hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hH.1) hH0
  · simp only [hC, hS]
    linarith

/-- The utilities of the common value model of Section 2.11.2: `V = S(q, θ) - t`, `U = t - θ q`. -/
def commonEnv (M : CommonModel) : Env Bool (ℝ × ℝ) :=
  quasi (fun q b => M.S q (bif b then M.θL else M.θH)) fun q b => (bif b then M.θL else M.θH) * q

/-- **pp. 232, 236** (Laffont-Martimort). Nash implementation attains the first best also under
non-responsiveness, where no incentive compatible contract does: with first-best outputs `qs`,
`qbs`, some box uniquely implements the first-best rule. -/
theorem proposition_6_2_nonresponsive {M : CommonModel} (hs : M.Steep) {qs qbs : ℝ}
    (h1 : OutputMax M.WL qs) (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) :
    (¬ ∃ te ti, Menu.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q)
      ⟨te, qs, ti, qbs⟩) ∧
      ∃ x1 x2 : ℝ × ℝ, 0 ≤ x1.1 ∧ 0 ≤ x2.1 ∧
        UniquelyImplements (commonEnv M) (boxMech (qs, M.θL * qs) (qbs, M.θH * qbs) x1 x2)
          (twoStateRule (qs, M.θL * qs) (qbs, M.θH * qbs)) := by
  obtain ⟨hlt, hn⟩ := CommonModel.claim_2_firstBest_reversed hs h1 h2 h0
  refine ⟨hn, ?_⟩
  have hW : 0 < M.WH qbs := by
    have := M.WH_concaveFn.max_strict h2 le_rfl (h0.trans hlt).ne
    simpa [CommonModel.WH, M.surplusH.zero] using this
  obtain ⟨x1, x2, a1, a2, hB⟩ := proposition_6_2_general
    (S := fun q b => M.S q (bif b then M.θL else M.θH))
    (C := fun q b => (bif b then M.θL else M.θH) * q) (fun b => by simp)
    (by simpa using M.surplusH.zero)
    (fun x _ y _ hxy => by simp only [Bool.cond_true, Bool.cond_false]; nlinarith [M.θ_lt])
    h1 h2 h0 hW
  exact ⟨x1, x2, a1, a2, by simpa [commonEnv] using hB.unique.2⟩

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Three-stage challenge games

Laffont and Martimort, Section 6.5 (pp. 246-249): subgame perfect implementation and the extensive
form of Figure 6.8.

* `speProfile`, `SPEUniquelyImplements`: a mechanism is an extensive game form in the sense of
  Osborne and Rubinstein (`ORImplementation`), and an allocation rule is uniquely implemented in
  subgame perfect equilibrium if in every state there is one subgame perfect equilibrium, with the
  right allocation.
* `challengeForm`: the agent announces some `φ`. For some announcements the game ends with
  allocation `a φ`. For the others the principal agrees, which gives `a φ`, or challenges; then the
  agent chooses `x φ` or `y φ`. Figure 6.8 has two announcements, one of which ends the game.
* `challenge_spe_iff`: the subgame perfect equilibria are given by backward induction. This is
  proved from the definition with the one deviation property of `ORPerfectInformation`.
* `challenge_unique`: strict inequalities at the three stages give a unique subgame perfect
  equilibrium.
-/

namespace Incentives.NonVerifiability

open OR.StrategicGames OR.PerfectInformation OR.Implementation

/-! ### Unique implementation in subgame perfect equilibrium -/

/-- `s` is a subgame perfect equilibrium of the game that the extensive form `Γ` induces in state
`θ`. -/
def IsSPE {Θ A X : Type*} (E : Env Θ A) (Γ : ExtGameForm Bool X A) (θ : Θ)
    (s : Profile Γ.form.Strategy) : Prop :=
  (inducedExtGame Γ (stateProfile E θ) (stateProfile_isPref E θ)).IsSubgamePerfect s

/-- **Section 6.5** (Laffont-Martimort, p. 246). The extensive form `Γ` implements `a` uniquely in
subgame perfect equilibrium: in every state `θ` it has a unique subgame perfect equilibrium, and
this yields `a θ`. -/
def SPEUniquelyImplements {Θ A X : Type*} (E : Env Θ A) (Γ : ExtGameForm Bool X A) (a : Θ → A) :
    Prop :=
  ∀ θ, ∃ s, IsSPE E Γ θ s ∧ Γ.outcome (Γ.form.outcome s) = a θ ∧ ∀ s', IsSPE E Γ θ s' → s' = s

/-- Unique implementation in subgame perfect equilibrium is implementation of the corresponding
choice rule in the sense of Osborne and Rubinstein (Definition 179.1 with the concept of Section
10.5). -/
theorem SPEUniquelyImplements.extSImplements {Θ A X : Type*} {E : Env Θ A}
    {Γ : ExtGameForm Bool X A} {a : Θ → A} (h : SPEUniquelyImplements E Γ a) :
    ExtSImplements spe (Set.range (stateProfile E)) Γ (ruleOf E a) := by
  rintro _ ⟨θ, rfl⟩
  ext c
  constructor
  · rintro ⟨z, ⟨_, s, hs, rfl⟩, rfl⟩
    obtain ⟨t, -, h2, h3⟩ := h θ
    exact ⟨θ, rfl, by rw [h3 s hs, h2]⟩
  · rintro ⟨θ', h1, rfl⟩
    obtain ⟨t, h0, h2, -⟩ := h θ'
    have h3 : ∀ p hp, stateProfile E θ' = p → (inducedExtGame Γ p hp).IsSubgamePerfect t := by
      rintro p hp rfl
      exact h0
    exact ⟨Γ.form.outcome t, ⟨stateProfile_isPref E θ, t, h3 _ _ h1, rfl⟩, h2⟩

/-! ### The game form -/

variable {Ann : Type*}

/-- The histories: announcement `inl φ`; then, unless `φ` ends the game, the principal agrees
(`inr false`) or challenges (`inr true`); after a challenge the agent chooses. -/
def challengeHist (final : Ann → Bool) : List (Ann ⊕ Bool) → Prop
  | [] => True
  | [Sum.inl _] => True
  | [Sum.inl φ, Sum.inr _] => final φ = false
  | [Sum.inl φ, Sum.inr true, Sum.inr _] => final φ = false
  | _ => False

theorem challengeHist_of_append {final : Ann → Bool} {h : List (Ann ⊕ Bool)} {b : Ann ⊕ Bool}
    (hh : challengeHist final (h ++ [b])) : challengeHist final h := by
  rcases h with _ | ⟨a1 | a1, _ | ⟨a2 | a2 | a2, _ | ⟨a3 | a3, _ | ⟨a4, t⟩⟩⟩⟩ <;>
    rcases b with b | b <;> first
      | exact trivial
      | exact hh
      | exact hh.elim

/-- The player who moves: agent, principal, agent. -/
def challengeMover : List (Ann ⊕ Bool) → Bool
  | [_] => false
  | _ => true

/-- The histories, with the agent moving at stages 1 and 3 and the principal at stage 2. -/
def challengeForm (final : Ann → Bool) : ExtensiveGameForm Bool (Ann ⊕ Bool) where
  H := {h | challengeHist final h}
  nil_mem := trivial
  mem_of_append_mem h h' hh := by
    induction h' using List.reverseRecOn with
    | nil => simpa using hh
    | append_singleton t b ih =>
      rw [← List.append_assoc] at hh
      exact ih (challengeHist_of_append hh)
  player := challengeMover

/-- The allocation at a terminal history. -/
def challengeOutcome {A : Type*} [Inhabited A] (a x y : Ann → A) : ActionSeq (Ann ⊕ Bool) → A
  | Sum.inl [Sum.inl φ] => a φ
  | Sum.inl [Sum.inl φ, Sum.inr false] => a φ
  | Sum.inl [Sum.inl φ, Sum.inr true, Sum.inr true] => x φ
  | Sum.inl [Sum.inl φ, Sum.inr true, Sum.inr false] => y φ
  | _ => default

/-- The three-stage mechanism. -/
def challengeGame {A : Type*} [Inhabited A] (final : Ann → Bool) (a x y : Ann → A) :
    ExtGameForm Bool (Ann ⊕ Bool) A :=
  ⟨challengeForm final, fun z => challengeOutcome a x y z.1⟩

namespace Challenge

variable {final : Ann → Bool}

theorem mem_H {h : List (Ann ⊕ Bool)} : h ∈ (challengeForm final).H ↔ challengeHist final h :=
  Iff.rfl

theorem nt_nil (φ : Ann) : (challengeForm final).IsNonterminal [] :=
  ⟨trivial, Sum.inl φ, trivial⟩

theorem nt_one {φ : Ann} (h : final φ = false) : (challengeForm final).IsNonterminal [Sum.inl φ] :=
  ⟨trivial, Sum.inr true, h⟩

theorem nt_two {φ : Ann} (h : final φ = false) :
    (challengeForm final).IsNonterminal [Sum.inl φ, Sum.inr true] :=
  ⟨h, Sum.inr true, h⟩

theorem t_final {φ : Ann} (h : final φ = true) :
    (challengeForm final).IsFiniteTerminal [Sum.inl φ] := by
  refine ⟨trivial, ?_⟩
  rintro (b | b) hb <;> simp [mem_H, challengeHist, h] at hb

theorem t_agree {φ : Ann} (h : final φ = false) :
    (challengeForm final).IsFiniteTerminal [Sum.inl φ, Sum.inr false] := by
  refine ⟨h, ?_⟩
  rintro (b | b) hb <;> simp [mem_H, challengeHist] at hb

theorem t_choice {φ : Ann} (h : final φ = false) (b : Bool) :
    (challengeForm final).IsFiniteTerminal [Sum.inl φ, Sum.inr true, Sum.inr b] := by
  refine ⟨h, ?_⟩
  rintro (b | b) hb <;> simp [mem_H, challengeHist] at hb

theorem nt_cases {h : List (Ann ⊕ Bool)} (hh : (challengeForm final).IsNonterminal h) :
    h = [] ∨ ∃ φ, final φ = false ∧ (h = [Sum.inl φ] ∨ h = [Sum.inl φ, Sum.inr true]) := by
  obtain ⟨-, a, ha⟩ := hh
  rcases h with _ | ⟨a1 | a1, _ | ⟨a2 | a2 | a2, _ | ⟨a3 | a3, _ | ⟨a4, t⟩⟩⟩⟩ <;>
    rcases a with a | a <;> first
      | exact Or.inl rfl
      | exact ha.elim
      | exact Or.inr ⟨a1, ha, Or.inl rfl⟩
      | exact Or.inr ⟨a1, ha, Or.inr rfl⟩

theorem finiteHorizon : (challengeForm final).HasFiniteHorizon := by
  refine ⟨3, fun h hh => ?_⟩
  rw [mem_H] at hh
  rcases h with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, t⟩⟩⟩⟩
  · exact Nat.zero_le 3
  · exact Nat.le_add_left 1 2
  · exact Nat.le_add_left 2 1
  · exact le_refl 3
  · rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 | a2 <;> rcases a3 with a3 | a3 <;>
      exact hh.elim

/-- The strategy profiles of the game form. -/
abbrev Strategies (final : Ann → Bool) : Type _ := Profile (challengeForm final).Strategy

/-- `s` announces `m`, challenges the announcement `φ` iff `p φ`, and after a challenge chooses `x
φ` iff `c φ`. -/
structure Plays (s : Strategies final) (m : Ann) (p c : Ann → Bool) : Prop where
  ann : ∀ h, (challengeForm final).act s [] h = Sum.inl m
  chal : ∀ φ h, (challengeForm final).act s [Sum.inl φ] h = Sum.inr (p φ)
  choice : ∀ φ h, (challengeForm final).act s [Sum.inl φ, Sum.inr true] h = Sum.inr (c φ)

/-- Every profile is described by `m`, `p`, `c`. -/
theorem exists_plays [Nonempty Ann] (s : Profile (challengeForm final).Strategy) :
    ∃ m p c, Plays s m p c := by
  classical
  obtain ⟨φ0⟩ := ‹Nonempty Ann›
  have h0 := (challengeForm final).act_mem s [] (nt_nil φ0)
  have h1 : ∀ φ, ∃ b, ∀ h, (challengeForm final).act s [Sum.inl φ] h = Sum.inr b := by
    intro φ
    by_cases hf : (challengeForm final).IsNonterminal [Sum.inl φ]
    · have h := (challengeForm final).act_mem s _ hf
      cases e : (challengeForm final).act s [Sum.inl φ] hf with
      | inl b => rw [e] at h; simp [mem_H, challengeHist] at h
      | inr b => exact ⟨b, fun _ => e⟩
    · exact ⟨true, fun h => absurd h hf⟩
  have h2 : ∀ φ, ∃ b, ∀ h,
      (challengeForm final).act s [Sum.inl φ, Sum.inr true] h = Sum.inr b := by
    intro φ
    by_cases hf : (challengeForm final).IsNonterminal [Sum.inl φ, Sum.inr true]
    · have h := (challengeForm final).act_mem s _ hf
      cases e : (challengeForm final).act s [Sum.inl φ, Sum.inr true] hf with
      | inl b => rw [e] at h; simp [mem_H, challengeHist] at h
      | inr b => exact ⟨b, fun _ => e⟩
    · exact ⟨true, fun h => absurd h hf⟩
  choose p hp using h1
  choose c hc using h2
  cases e : (challengeForm final).act s [] (nt_nil φ0) with
  | inl m => exact ⟨m, p, c, fun _ => e, hp, hc⟩
  | inr b => rw [e] at h0; simp [mem_H, challengeHist] at h0

/-- The action prescribed by `m`, `p`, `c` at each history. -/
def planAct (m : Ann) (p c : Ann → Bool) : List (Ann ⊕ Bool) → Ann ⊕ Bool
  | [] => Sum.inl m
  | [Sum.inl φ] => Sum.inr (p φ)
  | Sum.inl φ :: _ :: _ => Sum.inr (c φ)
  | Sum.inr _ :: _ => Sum.inl m

/-- The profile given by `m`, `p`, `c`. -/
def plan (final : Ann → Bool) (m : Ann) (p c : Ann → Bool) :
    Profile (challengeForm final).Strategy :=
  (challengeForm final).ofChoiceProfile (planAct m p c) fun h hh => by
    rcases nt_cases hh with rfl | ⟨φ, hf, rfl | rfl⟩
    · trivial
    · exact hf
    · exact hf

theorem plan_plays (m : Ann) (p c : Ann → Bool) : Plays (plan final m p c) m p c :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Two profiles with the same description on the announcements that do not end the game are equal.
-/
theorem plays_unique {s s' : Profile (challengeForm final).Strategy} {m : Ann}
    {p c p' c' : Ann → Bool} (h : Plays s m p c) (h' : Plays s' m p' c')
    (hp : ∀ φ, final φ = false → p φ = p' φ) (hc : ∀ φ, final φ = false → c φ = c' φ) : s = s' := by
  funext i
  refine (challengeForm final).strategy_ext fun k hk hi => ?_
  subst hi
  change (challengeForm final).act s k hk = (challengeForm final).act s' k hk
  rcases nt_cases hk with rfl | ⟨φ, hf, rfl | rfl⟩
  · rw [h.ann, h'.ann]
  · rw [h.chal, h'.chal, hp φ hf]
  · rw [h.choice, h'.choice, hc φ hf]

variable {A : Type*} [Inhabited A] {a x y : Ann → A}

/-- The allocation the agent gets by choosing `b` after a challenge of `φ`. -/
def pick (x y : Ann → A) (φ : Ann) (b : Bool) : A := bif b then x φ else y φ

/-- The allocation that follows the principal's decision `b` on the announcement `φ`. -/
def branch (a x y : Ann → A) (c : Ann → Bool) (φ : Ann) (b : Bool) : A :=
  bif b then pick x y φ (c φ) else a φ

/-- The allocation that follows the announcement `φ`. -/
def result (final : Ann → Bool) (a x y : Ann → A) (p c : Ann → Bool) (φ : Ann) : A :=
  bif final φ then a φ else branch a x y c φ (p φ)

/-- The allocation reached from the history `h`. -/
noncomputable def reach (a x y : Ann → A) (s : Profile (challengeForm final).Strategy)
    (h : List (Ann ⊕ Bool)) (hh : h ∈ (challengeForm final).H) : A :=
  challengeOutcome a x y ((challengeForm final).outcomeFrom s h hh).1

theorem reach_terminal (s : Profile (challengeForm final).Strategy) {h : List (Ann ⊕ Bool)}
    (ht : (challengeForm final).IsFiniteTerminal h) (hh : h ∈ (challengeForm final).H) :
    reach a x y s h hh = challengeOutcome a x y (Sum.inl h) := by
  unfold reach
  rw [(challengeForm final).outcomeFrom_of_isFiniteTerminal s ht]

theorem reach_step (s : Profile (challengeForm final).Strategy) {h : List (Ann ⊕ Bool)}
    (hn : (challengeForm final).IsNonterminal h) (hh : h ∈ (challengeForm final).H)
    {b : Ann ⊕ Bool} (hb : (challengeForm final).act s h hn = b)
    (hh' : h ++ [b] ∈ (challengeForm final).H) :
    reach a x y s h hh = reach a x y s (h ++ [b]) hh' := by
  subst hb
  unfold reach
  rw [(challengeForm final).outcomeFrom_eq_append_act s hn]

theorem reach_choice (s : Profile (challengeForm final).Strategy) {φ : Ann} (hf : final φ = false)
    (b : Bool) (hh : [Sum.inl φ, Sum.inr true, Sum.inr b] ∈ (challengeForm final).H) :
    reach a x y s [Sum.inl φ, Sum.inr true, Sum.inr b] hh = pick x y φ b := by
  rw [reach_terminal s (t_choice hf b)]
  cases b <;> rfl

theorem reach_challenge {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool}
    (h : Plays s m p c) {φ : Ann} (hf : final φ = false) (b : Bool)
    (hh : [Sum.inl φ, Sum.inr b] ∈ (challengeForm final).H) :
    reach a x y s [Sum.inl φ, Sum.inr b] hh = branch a x y c φ b := by
  cases b
  · rw [reach_terminal s (t_agree hf)]
    rfl
  · rw [reach_step s (nt_two hf) hh (h.choice φ _) hf]
    exact reach_choice s hf _ _

theorem reach_announce {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool}
    (h : Plays s m p c) (φ : Ann) (hh : [Sum.inl φ] ∈ (challengeForm final).H) :
    reach a x y s [Sum.inl φ] hh = result final a x y p c φ := by
  cases hf : final φ
  · rw [reach_step s (nt_one hf) hh (h.chal φ _) hf]
    simp only [result, hf, Bool.cond_false]
    exact reach_challenge h hf _ _
  · rw [reach_terminal s (t_final hf)]
    simp only [result, hf, Bool.cond_true]
    rfl

theorem reach_root {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool}
    (h : Plays s m p c) (hh : [] ∈ (challengeForm final).H) :
    reach a x y s [] hh = result final a x y p c m := by
  rw [reach_step s (nt_nil m) hh (h.ann _) trivial]
  exact reach_announce h m _

/-- **Backward induction for the three-stage mechanism** (Laffont-Martimort, p. 249). A profile
described by `m`, `p`, `c` is a subgame perfect equilibrium in state `θ` iff the agent's choices `c`
are optimal at stage 3, the principal's decisions `p` are optimal at stage 2 given `c`, and the
announcement `m` is optimal at stage 1 given both. -/
theorem challenge_spe_iff {Θ : Type*} {E : Env Θ A} {θ : Θ}
    {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool} (h : Plays s m p c) :
    IsSPE E (challengeGame final a x y) θ s ↔
      (∀ φ, final φ = false → ∀ b, E.U θ (pick x y φ b) ≤ E.U θ (pick x y φ (c φ))) ∧
      (∀ φ, final φ = false →
        ∀ b, E.V θ (branch a x y c φ b) ≤ E.V θ (branch a x y c φ (p φ))) ∧
      ∀ φ, E.U θ (result final a x y p c φ) ≤ E.U θ (result final a x y p c m) := by
  have key : IsSPE E (challengeGame final a x y) θ s ↔
      ∀ (k : List (Ann ⊕ Bool)) (hk : (challengeForm final).IsNonterminal k) (b : Ann ⊕ Bool)
        (hb : k ++ [b] ∈ (challengeForm final).H),
        E.pay θ (challengeMover k) (reach a x y s (k ++ [b]) hb) ≤
          E.pay θ (challengeMover k) (reach a x y s k hk.1) :=
    (inducedExtGame (challengeGame final a x y) (stateProfile E θ)
      (stateProfile_isPref E θ)).isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon
      finiteHorizon s
  rw [key]
  constructor
  · intro hd
    refine ⟨fun φ hf b => ?_, fun φ hf b => ?_, fun φ => ?_⟩
    · have := hd _ (nt_two hf) (Sum.inr b) hf
      rw [reach_challenge h hf] at this
      have e := reach_choice (a := a) (x := x) (y := y) s hf b hf
      exact (congrArg (E.U θ) e).symm.trans_le this
    · have := hd _ (nt_one hf) (Sum.inr b) hf
      rw [reach_announce h] at this
      have e := reach_challenge (a := a) (x := x) (y := y) h hf b hf
      refine (congrArg (E.V θ) e).symm.trans_le (this.trans_eq ?_)
      simp only [result, hf, Bool.cond_false]
      rfl
    · have := hd _ (nt_nil m) (Sum.inl φ) trivial
      rw [reach_root h] at this
      exact (congrArg (E.U θ) (reach_announce h φ trivial)).symm.trans_le this
  · rintro ⟨h3, h2, h1⟩ k hk b hb
    rcases nt_cases hk with rfl | ⟨φ, hf, rfl | rfl⟩
    · rcases b with φ | b
      · rw [reach_root h]
        exact (congrArg (E.U θ) (reach_announce h φ trivial)).trans_le (h1 φ)
      · simp [mem_H, challengeHist] at hb
    · rcases b with ψ | b
      · simp [mem_H, challengeHist] at hb
      · rw [reach_announce h]
        refine (congrArg (E.V θ) (reach_challenge h hf b hf)).trans_le ((h2 φ hf b).trans_eq ?_)
        simp only [result, hf, Bool.cond_false]
        rfl
    · rcases b with ψ | b
      · simp [mem_H, challengeHist] at hb
      · rw [reach_challenge h hf]
        exact (congrArg (E.U θ) (reach_choice s hf b hf)).trans_le (h3 φ hf b)

/-- If in state `θ` the choices `c`, the decisions `p` and the announcement `m` are strictly optimal
at their stages, there is exactly one subgame perfect equilibrium, and it yields the allocation that
follows the announcement `m`. -/
theorem challenge_unique {Θ : Type*} {E : Env Θ A} {θ : Θ} {m : Ann} {p c : Ann → Bool}
    (h3 : ∀ φ, final φ = false → E.U θ (pick x y φ (!c φ)) < E.U θ (pick x y φ (c φ)))
    (h2 : ∀ φ, final φ = false →
      E.V θ (branch a x y c φ (!p φ)) < E.V θ (branch a x y c φ (p φ)))
    (h1 : ∀ φ, φ ≠ m → E.U θ (result final a x y p c φ) < E.U θ (result final a x y p c m)) :
    ∃ s, IsSPE E (challengeGame final a x y) θ s ∧
      (challengeGame final a x y).outcome ((challengeForm final).outcome s) =
        result final a x y p c m ∧
      ∀ s', IsSPE E (challengeGame final a x y) θ s' → s' = s := by
  classical
  have hP := plan_plays (final := final) m p c
  refine ⟨plan final m p c,
    (challenge_spe_iff hP).2 ⟨fun φ hf b => ?_, fun φ hf b => ?_, fun φ => ?_⟩,
    reach_root hP _, fun s' hs' => ?_⟩
  · rcases Bool.eq_or_eq_not b (c φ) with e | e <;> rw [e]
    exact (h3 φ hf).le
  · rcases Bool.eq_or_eq_not b (p φ) with e | e <;> rw [e]
    exact (h2 φ hf).le
  · by_cases e : φ = m
    · rw [e]
    · exact (h1 φ e).le
  · have : Nonempty Ann := ⟨m⟩
    obtain ⟨m', p', c', h'⟩ := exists_plays s'
    obtain ⟨g3, g2, g1⟩ := (challenge_spe_iff h').1 hs'
    have ec : ∀ φ, final φ = false → c' φ = c φ := fun φ hf => by
      rcases Bool.eq_or_eq_not (c' φ) (c φ) with e | e
      · exact e
      · have := g3 φ hf (c φ)
        rw [e] at this
        exact absurd this (not_le.2 (h3 φ hf))
    have eb : ∀ φ, final φ = false → ∀ b, branch a x y c' φ b = branch a x y c φ b :=
      fun φ hf b => by unfold branch; rw [ec φ hf]
    have ep : ∀ φ, final φ = false → p' φ = p φ := fun φ hf => by
      rcases Bool.eq_or_eq_not (p' φ) (p φ) with e | e
      · exact e
      · have := g2 φ hf (p φ)
        rw [e, eb φ hf, eb φ hf] at this
        exact absurd this (not_le.2 (h2 φ hf))
    have er : ∀ φ, result final a x y p' c' φ = result final a x y p c φ := fun φ => by
      unfold result
      cases hf : final φ
      · rw [ep φ hf, eb φ hf]
      · rfl
    have em : m' = m := by
      by_contra e
      have := g1 m
      rw [er, er] at this
      exact absurd this (not_le.2 (h1 m' e))
    subst em
    exact plays_unique h' hP ep ec

end Challenge

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A first best that is not monotonic

Laffont and Martimort, Section 6.5 (pp. 246-248) with Figure 6.7 and footnote 7. The principal's
surplus is `S(q) = μ q - λ q²/2` and the cost of an agent of type `(θ1, θ2)` is `θ1 q + θ2 q²/2`.
Each parameter takes the values `L < H`.

* `BidimModel.output_iff`, `claim_6_balance_iff`: the first-best outputs, and the exact condition
  `μ - λ = L + H` under which the states `(L, H)` and `(H, L)` have the same output. It is the
  condition printed on p. 246; the common output is then 1.
* `claim_6_figure_6_7`: outputs, transfers and profits in the four states.
* `claim_6_tangency`, `footnote_6_7`: the indifference curves of the two middle types through the
  allocation `C*` are tangent, and that of `(L, H)` is above.
* `claim_6_not_monotonic`, `claim_6_no_nash`: so the first best is not monotonic, and no mechanism
  implements it uniquely in Nash equilibrium; `claim_6_persistence`: every equilibrium of state
  `(H, L)` that yields the first best is also one of state `(L, H)`.
* `claim_6_weak_reading`: with "for some `θ'`" in Definition 6.6 read literally the rule would be
  monotonic.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- The example of Section 6.5 (Laffont-Martimort, p. 246): `S(q) = μ q - lam q²/2`, two possible
values `L < H` of each cost parameter, and positive first-best outputs (`H < μ`). -/
structure BidimModel where
  /-- The intercept of the marginal surplus. -/
  μ : ℝ
  /-- The slope of the marginal surplus. -/
  lam : ℝ
  /-- The low value of a parameter. -/
  L : ℝ
  /-- The high value of a parameter. -/
  H : ℝ
  lam_pos : 0 < lam
  L_pos : 0 < L
  L_lt : L < H
  H_lt : H < μ

namespace BidimModel

variable (M : BidimModel)

/-- The value of a parameter: `L` for `true`, `H` for `false`. -/
def par (b : Bool) : ℝ := bif b then M.L else M.H

/-- The surplus `S(q) = μ q - lam q²/2`. -/
noncomputable def S (q : ℝ) : ℝ := M.μ * q - M.lam * q ^ 2 / 2

/-- The cost `θ1 q + θ2 q²/2` in state `θ = (θ1, θ2)`. -/
noncomputable def cost (q : ℝ) (θ : Bool × Bool) : ℝ := M.par θ.1 * q + M.par θ.2 * q ^ 2 / 2

/-- The utilities `V = S(q) - t` and `U = t - θ1 q - θ2 q²/2`. -/
noncomputable def env : Env (Bool × Bool) (ℝ × ℝ) := quasi (fun q _ => M.S q) M.cost

/-- The first-best output `(μ - θ1)/(lam + θ2)`. -/
noncomputable def qStar (θ : Bool × Bool) : ℝ := (M.μ - M.par θ.1) / (M.lam + M.par θ.2)

/-- The first-best rule: output `qStar θ`, paid at cost. -/
noncomputable def rule (θ : Bool × Bool) : ℝ × ℝ := (M.qStar θ, M.cost (M.qStar θ) θ)

/-- The condition of p. 246 under which the two middle states have the same first-best output. -/
def Balanced : Prop := M.μ - M.lam = M.L + M.H

variable {M}

theorem H_pos : 0 < M.H := M.L_pos.trans M.L_lt

theorem par_pos (b : Bool) : 0 < M.par b := by
  cases b
  · exact H_pos
  · exact M.L_pos

theorem par_lt (b : Bool) : M.par b < M.μ := by
  cases b
  · exact M.H_lt
  · exact M.L_lt.trans M.H_lt

theorem denom_pos (b : Bool) : 0 < M.lam + M.par b := add_pos M.lam_pos (par_pos b)

theorem qStar_pos (θ : Bool × Bool) : 0 < M.qStar θ :=
  div_pos (sub_pos.2 (par_lt _)) (denom_pos _)

/-- The loss of surplus at output `q` is `(lam + θ2)(q - q*(θ))²/2`. -/
theorem surplus_loss (θ : Bool × Bool) (q : ℝ) :
    (M.S (M.qStar θ) - M.cost (M.qStar θ) θ) - (M.S q - M.cost q θ) =
      (M.lam + M.par θ.2) * (q - M.qStar θ) ^ 2 / 2 := by
  have h : (M.lam + M.par θ.2) * M.qStar θ = M.μ - M.par θ.1 := by
    unfold qStar
    field_simp [(denom_pos (M := M) θ.2).ne']
  unfold S cost
  linear_combination (q - M.qStar θ) * h

/-- **p. 246** (Laffont-Martimort). The first-best output in state `θ` is `(μ - θ1)/(λ + θ2)`: it is
the only maximiser of the surplus, and the only solution of `S'(q) = θ1 + θ2 q`. -/
theorem output_iff {θ : Bool × Bool} {q : ℝ} :
    (OutputMax (fun q => M.S q - M.cost q θ) q ↔ q = M.qStar θ) ∧
      (M.μ - M.lam * q = M.par θ.1 + M.par θ.2 * q ↔ q = M.qStar θ) := by
  have hd := denom_pos (M := M) θ.2
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have h1 := h.2 (M.qStar θ) (qStar_pos θ).le
    have h2 := surplus_loss (M := M) θ q
    simp only at h1
    have h3 : (q - M.qStar θ) ^ 2 ≤ 0 := by
      by_contra hc
      have := mul_pos hd (not_le.1 hc)
      linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (le_antisymm h3 (sq_nonneg _)))
  · rintro rfl
    refine ⟨(qStar_pos θ).le, fun x _ => ?_⟩
    have h2 := surplus_loss (M := M) θ x
    have := mul_nonneg hd.le (sq_nonneg (x - M.qStar θ))
    simp only
    linarith
  · unfold qStar
    rw [eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith

/-- **p. 246** (Laffont-Martimort). The outputs in the states `(L, H)` and `(H, L)` coincide exactly
when `μ - λ = L + H`. -/
theorem claim_6_balance_iff : M.qStar (true, false) = M.qStar (false, true) ↔ M.Balanced := by
  have h1 := denom_pos (M := M) true
  have h2 := denom_pos (M := M) false
  unfold qStar Balanced
  rw [div_eq_div_iff h2.ne' h1.ne']
  simp only [par, Bool.cond_true, Bool.cond_false]
  have h3 := sub_pos.2 M.L_lt
  constructor
  · intro h
    have : (M.H - M.L) * (M.μ - M.lam - (M.L + M.H)) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · intro h
    linear_combination -(M.H - M.L) * h

theorem qStar_mid (h : M.Balanced) :
    M.qStar (true, false) = 1 ∧ M.qStar (false, true) = 1 := by
  have h1 := denom_pos (M := M) true
  have h2 := denom_pos (M := M) false
  unfold Balanced at h
  simp only [par, Bool.cond_true, Bool.cond_false] at h1 h2
  constructor
  · simp only [qStar, par, Bool.cond_true, Bool.cond_false]
    rw [div_eq_one_iff_eq h2.ne']; linarith
  · simp only [qStar, par, Bool.cond_true, Bool.cond_false]
    rw [div_eq_one_iff_eq h1.ne']; linarith

/-- **p. 246 and Figure 6.7** (Laffont-Martimort). Under `μ - λ = L + H` there are three first-best
outputs, `q̄* < 1 < q*`, with `q̄* = (λ + L)/(λ + H)` and `q* = (λ + H)/(λ + L)` its inverse; the
positivity assumed in the book is then automatic. The two middle states have different transfers,
`L + H/2 < H + L/2`, and the principal's profits fall in the order `(L, L)`, `(L, H)`, `(H, L)`,
`(H, H)`. -/
theorem claim_6_figure_6_7 (h : M.Balanced) :
    (M.qStar (true, true) = (M.lam + M.H) / (M.lam + M.L) ∧
      M.qStar (false, false) = (M.lam + M.L) / (M.lam + M.H)) ∧
    (M.qStar (false, false) < 1 ∧ M.qStar (true, false) = 1 ∧ M.qStar (false, true) = 1 ∧
      1 < M.qStar (true, true)) ∧
    ((M.rule (true, false)).2 = M.L + M.H / 2 ∧ (M.rule (false, true)).2 = M.H + M.L / 2 ∧
      (M.rule (true, false)).2 < (M.rule (false, true)).2) ∧
    M.env.V (false, false) (M.rule (false, false)) < M.env.V (false, true) (M.rule (false, true)) ∧
    M.env.V (false, true) (M.rule (false, true)) < M.env.V (true, false) (M.rule (true, false)) ∧
    M.env.V (true, false) (M.rule (true, false)) < M.env.V (true, true) (M.rule (true, true)) := by
  have h1 := denom_pos (M := M) true
  have h2 := denom_pos (M := M) false
  have hL := M.L_lt
  obtain ⟨m1, m2⟩ := qStar_mid h
  have l1 := (output_iff (M := M) (θ := (false, true))).1.2 rfl
  have l2 := (output_iff (M := M) (θ := (true, true))).1.2 rfl
  have p0 := qStar_pos (M := M) (false, false)
  have a1 := l1.2 _ p0.le
  have a2 := l2.2 1 zero_le_one
  have b := h
  unfold Balanced at b
  simp only [par, Bool.cond_true, Bool.cond_false] at h1 h2
  have e1 : M.qStar (true, true) = (M.lam + M.H) / (M.lam + M.L) := by
    simp only [qStar, par, Bool.cond_true]
    congr 1; linarith
  have e2 : M.qStar (false, false) = (M.lam + M.L) / (M.lam + M.H) := by
    simp only [qStar, par, Bool.cond_false]
    congr 1; linarith
  refine ⟨⟨e1, e2⟩, ⟨?_, m1, m2, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e2, div_lt_one h2]; linarith
  · rw [e1, one_lt_div h1]; linarith
  · simp only [rule, m1, cost, par, Bool.cond_true, Bool.cond_false]; ring
  · simp only [rule, m2, cost, par, Bool.cond_true, Bool.cond_false]; ring
  · simp only [rule, m1, m2, cost, par, Bool.cond_true, Bool.cond_false]; linarith
  · have := mul_pos (sub_pos.2 hL) (pow_pos p0 2)
    simp only [cost, par, Bool.cond_true, Bool.cond_false] at a1
    simp only [env, quasi, rule, cost, par, Bool.cond_true, Bool.cond_false]
    linarith
  · simp only [env, quasi, rule, m1, m2, cost, par, Bool.cond_true, Bool.cond_false]; linarith
  · rw [m2] at a1
    simp only [cost, par, Bool.cond_true] at a2
    simp only [env, quasi, rule, m1, cost, par, Bool.cond_true, Bool.cond_false]
    linarith

/-- The indifference curve of type `θ` through the allocation `x`, as a function of output. -/
noncomputable def curve (M : BidimModel) (θ : Bool × Bool) (x : ℝ × ℝ) (q : ℝ) : ℝ :=
  x.2 + M.cost q θ - M.cost x.1 θ

theorem curve_hasDerivAt (θ : Bool × Bool) (x : ℝ × ℝ) (q : ℝ) :
    HasDerivAt (M.curve θ x) (M.par θ.1 + M.par θ.2 * q) q := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
  have h2 := ((((hasDerivAt_id' q).const_mul (M.par θ.1)).fun_add
    ((h1.const_mul (M.par θ.2)).div_const 2)).const_add x.2).sub_const (M.cost x.1 θ)
  exact h2.congr_deriv (by ring)

theorem curve_diff (h : M.Balanced) (q : ℝ) :
    M.curve (true, false) (M.rule (false, true)) q -
        M.curve (false, true) (M.rule (false, true)) q =
      (M.H - M.L) * (q - 1) ^ 2 / 2 := by
  simp only [curve, rule, (qStar_mid h).2, cost, par, Bool.cond_true, Bool.cond_false]
  ring

/-- **p. 247** (Laffont-Martimort). The indifference curve of a `(θ_, θ̄)` agent through
`C* = a*(θ̄, θ_)` is above that of a `(θ̄, θ_)` agent, strictly except at `C*`, where they are
tangent. (The printed sentence says that the curve is tangent "to that of a `(θ_, θ̄)`", that is, to
itself; the other type is meant.) -/
theorem claim_6_tangency (h : M.Balanced) :
    let C := M.rule (false, true)
    M.curve (true, false) C 1 = C.2 ∧ M.curve (false, true) C 1 = C.2 ∧
      (∃ d, HasDerivAt (M.curve (true, false) C) d 1 ∧ HasDerivAt (M.curve (false, true) C) d 1) ∧
      ∀ q, q ≠ 1 → M.curve (false, true) C q < M.curve (true, false) C q := by
  intro C
  have h0 : C.1 = 1 := (qStar_mid h).2
  refine ⟨by simp [curve, h0], by simp [curve, h0], ⟨M.L + M.H, ?_, ?_⟩, fun q hq => ?_⟩
  · refine (curve_hasDerivAt (true, false) C 1).congr_deriv ?_
    simp only [par, Bool.cond_true, Bool.cond_false]; ring
  · refine (curve_hasDerivAt (false, true) C 1).congr_deriv ?_
    simp only [par, Bool.cond_true, Bool.cond_false]; ring
  · have h1 := curve_diff h q
    have h2 := mul_pos (sub_pos.2 M.L_lt) (pow_pos (abs_pos.2 (sub_ne_zero.2 hq)) 2)
    rw [sq_abs] at h2
    simp only [C]
    linarith

/-- **Footnote 7** (Laffont-Martimort, p. 247). The second derivative of an indifference curve of
type `(θ1, θ2)` is `θ2`; so that of the `(θ_, θ̄)` curve, `H`, exceeds that of the `(θ̄, θ_)` curve,
`L`. -/
theorem footnote_6_7 (θ : Bool × Bool) (x : ℝ × ℝ) (q : ℝ) :
    HasDerivAt (M.curve θ x) (M.par θ.1 + M.par θ.2 * q) q ∧
      HasDerivAt (fun q => M.par θ.1 + M.par θ.2 * q) (M.par θ.2) q ∧
      M.par true < M.par false := by
  refine ⟨curve_hasDerivAt θ x q, ?_, M.L_lt⟩
  simpa using ((hasDerivAt_id q).const_mul (M.par θ.2)).const_add (M.par θ.1)

/-- If the type `(H, L)` weakly prefers `C* = a*(H, L)` to `x`, so does the type `(L, H)`. -/
theorem claim_6_no_reversal (h : M.Balanced) {x : ℝ × ℝ}
    (hx : M.env.U (false, true) x ≤ M.env.U (false, true) (M.rule (false, true))) :
    M.env.U (true, false) x ≤ M.env.U (true, false) (M.rule (false, true)) := by
  have h1 := curve_diff h x.1
  have h2 := mul_nonneg (sub_pos.2 M.L_lt).le (sq_nonneg (x.1 - 1))
  simp only [env, quasi, curve] at hx h1 ⊢
  linarith

theorem rule_mid_ne (h : M.Balanced) : M.rule (false, true) ≠ M.rule (true, false) :=
  fun e => (claim_6_figure_6_7 h).2.2.1.2.2.ne' (congrArg Prod.snd e)

/-- **p. 247** (Laffont-Martimort). Condition (A) of Definition 6.6 fails for `θ = (H, L)` and
`θ' = (L, H)`, whatever the allocation, and so does (P). The first-best rule is not monotonic, even
if all pairs of real numbers, also with negative outputs, are feasible. -/
theorem claim_6_not_monotonic (h : M.Balanced) (F : Set (ℝ × ℝ)) :
    (∀ x, ¬ CondA M.env M.rule (false, true) (true, false) x) ∧
      (∀ θ θ' x, ¬ CondP M.env M.rule θ θ' x) ∧ ¬ Monotonic F M.env M.rule := by
  have hA : ∀ x, ¬ CondA M.env M.rule (false, true) (true, false) x := fun x ⟨h1, h2⟩ =>
    absurd (claim_6_no_reversal h h1) (not_le.2 h2)
  have hP : ∀ θ θ' x, ¬ CondP M.env M.rule θ θ' x := fun θ θ' x => claim_6_no_condP rfl x
  refine ⟨hA, hP, fun hm => ?_⟩
  obtain ⟨x, -, hx | hx⟩ := hm _ _ (rule_mid_ne h)
  · exact hP _ _ _ hx
  · exact hA _ hx

/-- **pp. 247-248** (Laffont-Martimort). In any mechanism, a pair of messages that is an equilibrium
in state `(H, L)` with allocation `a*(H, L)` remains an equilibrium in state `(L, H)`. -/
theorem claim_6_persistence (h : M.Balanced) {Ma Mp : Type*}
    {g : TwoPartyMechanism Ma Mp (ℝ × ℝ)} {ma : Ma} {mp : Mp}
    (hN : IsNash M.env g (false, true) ma mp) (hg : g ma mp = M.rule (false, true)) :
    IsNash M.env g (true, false) ma mp := by
  obtain ⟨h1, h2⟩ := hN
  refine ⟨h1, fun ma' => ?_⟩
  have := h2 ma'
  rw [hg] at this ⊢
  exact claim_6_no_reversal h this

/-- **p. 247** (Laffont-Martimort). No mechanism implements the first best of this example fully,
hence none uniquely, in Nash equilibrium. -/
theorem claim_6_no_nash (h : M.Balanced) {Ma Mp : Type*} (g : TwoPartyMechanism Ma Mp (ℝ × ℝ)) :
    ¬ FullyImplements M.env g M.rule ∧ ¬ UniquelyImplements M.env g M.rule := by
  have : ¬ FullyImplements M.env g M.rule := fun hf => by
    obtain ⟨⟨ma, mp, h1⟩, h2⟩ := hf (false, true)
    have h3 := h2 ma mp h1
    have h4 := (hf (true, false)).2 ma mp (claim_6_persistence h h1 h3)
    exact rule_mid_ne h (h3.symm.trans h4)
  exact ⟨this, fun hu => this hu.fully⟩

/-- The difference of the costs of the extreme types increases with output. -/
theorem cost_lt (θ : Bool × Bool) (hθ : θ ≠ (false, false)) {q : ℝ} (hq : 0 < q) :
    M.cost q θ < M.cost q (false, false) := by
  have h1 := mul_pos (sub_pos.2 M.L_lt) hq
  have h2 := mul_pos (sub_pos.2 M.L_lt) (pow_pos hq 2)
  obtain ⟨a, b⟩ := θ
  cases a <;> cases b
  · exact absurd rfl hθ
  all_goals simp only [cost, par, Bool.cond_true, Bool.cond_false]; linarith

/-- **Definition 6.6** (Laffont-Martimort, p. 244), the reading to be avoided. If the condition is
asked only for *some* `θ'` with `a(θ') ≠ a(θ)`, then the first-best rule of Section 6.5 is
monotonic, in contradiction with p. 247. So the definition must be read for all pairs of states. -/
theorem claim_6_weak_reading (h : M.Balanced) :
    WeaklyMonotonic nonnegOutput M.env M.rule ∧ ¬ Monotonic nonnegOutput M.env M.rule := by
  refine ⟨fun θ _ => ?_, (claim_6_not_monotonic h _).2.2⟩
  obtain ⟨-, ⟨q1, q2, q3, q4⟩, -⟩ := claim_6_figure_6_7 h
  have h0 : ∀ θ, M.env.U θ (M.rule θ) = 0 := fun θ => sub_self _
  by_cases hθ : θ = (false, false)
  · subst hθ
    refine ⟨(true, true), fun e => ?_, (2, M.cost 2 (false, false)), ?_, Or.inr ⟨?_, ?_⟩⟩
    · have := congrArg Prod.fst e
      simp only [rule] at this
      linarith
    · change (0 : ℝ) ≤ 2; norm_num
    · rw [h0]; exact (sub_self _).le
    · have p0 := qStar_pos (M := M) (false, false)
      simp only [env, quasi, rule, cost, par, Bool.cond_true, Bool.cond_false]
      set q := M.qStar (false, false)
      have : 0 < (M.H - M.L) * ((2 - q) * (1 + (2 + q) / 2)) :=
        mul_pos (sub_pos.2 M.L_lt) (mul_pos (by linarith) (by linarith))
      linarith
  · refine ⟨(false, false), fun e => ?_, (0, 0), ?_, Or.inr ⟨?_, ?_⟩⟩
    · have := congrArg Prod.fst e
      simp only [rule] at this
      obtain ⟨a, b⟩ := θ
      cases a <;> cases b
      · exact hθ rfl
      all_goals linarith
    · exact le_refl (0 : ℝ)
    · rw [h0]; simp [env, quasi, cost]
    · have := cost_lt (M := M) θ hθ (qStar_pos (M := M) θ)
      simp only [env, quasi, rule]
      simp only [cost] at this ⊢
      linarith

end BidimModel

/-- An instance of the example: `L = 1`, `H = 2`, `λ = 1`, `μ = 4`. -/
def bidimExample : BidimModel where
  μ := 4
  lam := 1
  L := 1
  H := 2
  lam_pos := one_pos
  L_pos := one_pos
  L_lt := one_lt_two
  H_lt := by norm_num

theorem bidimExample_balanced : bidimExample.Balanced := by
  simp only [BidimModel.Balanced, bidimExample]; norm_num

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subgame perfect implementation of the first best

Laffont and Martimort, Section 6.5 (pp. 248-250): (6.21)-(6.26), Figures 6.8 and 6.9.

* `ChallengeConditions`: the list (6.21)-(6.26). `ChallengeConditions.spe`: under it the extensive
  form of Figure 6.8 has a unique subgame perfect equilibrium in each of the states `(L, H)`, `(H,
  L)`, with the desired allocation.
* `equations_6_21_to_6_26`: such allocations exist in the example, with an explicit choice.
* `claim_6_figure_6_8`: hence the "reduced" extensive form implements the first best on the two
  middle states, where Nash implementation is impossible.
* `claim_6_spe_general`: the book leaves out the other two states ("the reader should be convinced
  that there is not too much problem"). Here a mechanism with three stages implements the first best
  uniquely for any finite set of states in which the types' costs are ordered in the same way at the
  first-best outputs and at some small output. `claim_6_spe_four_states` applies this to all four
  states of the example and `claim_6_spe_basic` to the standard model of Chapter 2. The parties may
  be risk-averse.

Only cited in the book: the general theory of Moore and Repullo, and virtual implementation (Abreu
and Matsushima). `ORImplementation` proves a theorem on virtual implementation in subgame perfect
equilibrium for three or more players (its Proposition 193.1).
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- **(6.21)-(6.26)** (Laffont-Martimort, p. 249), for arbitrary utilities. State `true` is `(L, H)`
and state `false` is `(H, L)`; `a1`, `a2` are the allocations wanted in these states, and `x1`, `x2`
are the allocations `(t̂1, q̂1)`, `(t̂2, q̂2)` between which the agent chooses after a challenge. -/
structure ChallengeConditions {A : Type*} (E : Env Bool A) (a1 a2 x1 x2 : A) : Prop where
  eq21 : E.U false x2 < E.U false x1
  eq22 : E.U true x1 < E.U true x2
  eq23 : E.V false x1 < E.V false a2
  eq24 : E.U false a1 < E.U false a2
  eq25 : E.V true a2 < E.V true x2
  eq26 : E.U true x2 < E.U true a1

/-- **Figure 6.8** (Laffont-Martimort, p. 248). The agent announces a state. If he announces `(L,
H)` the game ends with `a1`. If he announces `(H, L)`, the principal agrees, with allocation `a2`,
or challenges, and then the agent chooses `x1` or `x2`. -/
def figure_6_8 {A : Type*} [Inhabited A] (a1 a2 x1 x2 : A) :
    OR.Implementation.ExtGameForm Bool (Bool ⊕ Bool) A :=
  challengeGame id (twoStateRule a1 a2) (fun _ => x1) fun _ => x2

theorem ChallengeConditions.transform {A : Type*} {E : Env Bool A} {a1 a2 x1 x2 : A}
    (h : ChallengeConditions E a1 a2 x1 x2) {v u : ℝ → ℝ} (hv : StrictMono v) (hu : StrictMono u) :
    ChallengeConditions (E.transform v u) a1 a2 x1 x2 :=
  ⟨hu h.eq21, hu h.eq22, hv h.eq23, hu h.eq24, hv h.eq25, hu h.eq26⟩

/-- **pp. 248-249** (Laffont-Martimort). Under (6.21)-(6.26) the game of Figure 6.8 has a unique
subgame perfect equilibrium in each of the two states, with allocation `a1` in `(L, H)` and `a2` in
`(H, L)`. -/
theorem ChallengeConditions.spe {A : Type*} [Inhabited A] {E : Env Bool A} {a1 a2 x1 x2 : A}
    (h : ChallengeConditions E a1 a2 x1 x2) :
    SPEUniquelyImplements E (figure_6_8 a1 a2 x1 x2) (twoStateRule a1 a2) := by
  intro θ
  have hf : ∀ φ : Bool, id φ = false → φ = false := fun _ h => h
  cases θ
  · refine Challenge.challenge_unique (m := false) (p := fun _ => false) (c := fun _ => true)
      (fun φ _ => h.eq21) (fun φ hφ => ?_) fun φ hφ => ?_
    · rw [hf φ hφ]; exact h.eq23
    · cases φ
      · exact absurd rfl hφ
      · exact h.eq24
  · refine Challenge.challenge_unique (m := true) (p := fun _ => true) (c := fun _ => false)
      (fun φ _ => h.eq22) (fun φ hφ => ?_) fun φ hφ => ?_
    · rw [hf φ hφ]; exact h.eq25
    · cases φ
      · exact h.eq26
      · exact absurd rfl hφ

namespace BidimModel

variable {M : BidimModel}

/-- The example restricted to the two states `(L, H)` (`true`) and `(H, L)` (`false`). -/
noncomputable def midEnv (M : BidimModel) : Env Bool (ℝ × ℝ) where
  V b := M.env.V (b, !b)
  U b := M.env.U (b, !b)

/-- **p. 249 and Figure 6.9** (Laffont-Martimort). Allocations satisfying (6.21)-(6.26) exist. With
`m = min (H - L) (λ + L)`, take `x2 = (1, t̂*₁ - m/4)`, which gives the type `(L, H)` the utility
`-m/4`, and `x1 = (2, 2L + 2H - 3m/8)`, which gives both types `-3m/8`. Outputs and transfers are
positive. -/
theorem equations_6_21_to_6_26 (h : M.Balanced) :
    ∃ x1 x2 : ℝ × ℝ, (0 < x1.1 ∧ 0 < x1.2) ∧ (0 < x2.1 ∧ 0 < x2.2) ∧
      ChallengeConditions M.midEnv (M.rule (true, false)) (M.rule (false, true)) x1 x2 := by
  obtain ⟨m1, m2⟩ := qStar_mid h
  have b := h
  unfold Balanced at b
  have hL := M.L_pos
  have hd := M.L_lt
  have hl := M.lam_pos
  obtain ⟨m, hm⟩ : ∃ m, m = min (M.H - M.L) (M.lam + M.L) := ⟨_, rfl⟩
  have k0 : 0 < m := hm ▸ lt_min (by linarith) (by linarith)
  have k1 : m ≤ M.H - M.L := hm ▸ min_le_left _ _
  have k2 : m ≤ M.lam + M.L := hm ▸ min_le_right _ _
  refine ⟨(2, 2 * M.L + 2 * M.H - 3 * m / 8), (1, M.L + M.H / 2 - m / 4),
    ⟨two_pos, by simp only; linarith⟩, ⟨one_pos, by simp only; linarith⟩, ?_⟩
  constructor <;>
    simp only [midEnv, env, quasi, rule, m1, m2, S, cost, par, Bool.cond_true, Bool.cond_false,
      Bool.not_true, Bool.not_false] <;> linarith

/-- **Section 6.5** (Laffont-Martimort, pp. 246-249). In the example with `μ - λ = L + H`, on the
two middle states, no mechanism implements the first best uniquely, or even fully, in Nash
equilibrium, but the extensive form of Figure 6.8 implements it uniquely in subgame perfect
equilibrium. -/
theorem claim_6_figure_6_8 (h : M.Balanced) :
    (∀ {Ma Mp : Type} (g : TwoPartyMechanism Ma Mp (ℝ × ℝ)),
      ¬ FullyImplements M.midEnv g fun b => M.rule (b, !b)) ∧
    ∃ x1 x2 : ℝ × ℝ, SPEUniquelyImplements M.midEnv
      (figure_6_8 (M.rule (true, false)) (M.rule (false, true)) x1 x2) fun b => M.rule (b, !b) := by
  constructor
  · intro Ma Mp g hf
    obtain ⟨⟨ma, mp, h1⟩, h2⟩ := hf false
    have h3 := h2 ma mp h1
    have h4 := (hf true).2 ma mp (claim_6_persistence h (g := g) h1 h3)
    exact rule_mid_ne h (h3.symm.trans h4)
  · obtain ⟨x1, x2, -, -, hC⟩ := equations_6_21_to_6_26 h
    refine ⟨x1, x2, ?_⟩
    have := hC.spe
    have e : twoStateRule (M.rule (true, false)) (M.rule (false, true)) =
        fun b => M.rule (b, !b) := by
      funext b; cases b <;> rfl
    rwa [e] at this

end BidimModel

/-! ### All states -/

/-- **Unique subgame perfect implementation with any finite number of states.** Utilities are
`v(S(q) - t)` and `u(t - C(q, θ))` with `v`, `u` strictly increasing, `S(0) = 0 = C(0, θ)`. The rule
gives output `q θ` at cost. Suppose there is a small output `δ` such that `0 ≤ C(δ, θ) < S(δ)`, the
surplus `S(δ)` is less than the total surplus of the rule in each state, and the types' costs at `δ`
are distinct and ordered as at the outputs `q φ`. Then off-path allocations with outputs `0` and `δ`
exist such that the following game has in each state a unique subgame perfect equilibrium, with the
right allocation: the agent announces a state `φ`; the principal accepts `a φ` or challenges; after
a challenge the agent chooses between `x φ` and `y φ`. -/
theorem claim_6_spe_general {Θ : Type*} [Finite Θ] {S : ℝ → ℝ} {C : ℝ → Θ → ℝ} {q : Θ → ℝ} {δ : ℝ}
    (hS : S 0 = 0) (hC : ∀ θ, C 0 θ = 0) (hn : ∀ θ, 0 ≤ C δ θ) (h1 : ∀ θ, C δ θ < S δ)
    (h2 : ∀ θ, S δ < S (q θ) - C (q θ) θ) (hinj : Function.Injective (C δ))
    (hord : ∀ θ φ, C δ φ < C δ θ → C (q φ) φ < C (q φ) θ) :
    ∃ x y : Θ → ℝ × ℝ, (∀ φ, (x φ).1 = 0) ∧ (∀ φ, (y φ).1 = δ) ∧
      ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
        SPEUniquelyImplements ((quasi (fun q _ => S q) C).transform v u)
          (challengeGame (fun _ => false) (fun θ => (q θ, C (q θ) θ)) x y)
          fun θ => (q θ, C (q θ) θ) := by
  have hs : ∀ φ, ∃ s, s < C δ φ ∧ ∀ θ, C δ θ < C δ φ → C δ θ < s := by
    intro φ
    have e1 : ∀ᶠ s in nhdsWithin (C δ φ) (Set.Iio (C δ φ)), ∀ θ, C δ θ < C δ φ → C δ θ < s := by
      refine Filter.eventually_all.2 fun θ => ?_
      by_cases h : C δ θ < C δ φ
      · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with s hs _ using hs
      · exact Filter.Eventually.of_forall fun s h' => absurd h' h
    obtain ⟨s, hs1, hs2⟩ := (e1.and self_mem_nhdsWithin).exists
    exact ⟨s, hs2, hs1⟩
  choose s hs1 hs2 using hs
  set W : Θ → ℝ := fun φ => S (q φ) - C (q φ) φ with hW
  set ε : Θ → ℝ := fun φ => W φ - (S δ - C δ φ) / 2 with hε
  refine ⟨fun φ => (0, -ε φ), fun φ => (δ, s φ - ε φ), fun _ => rfl, fun _ => rfl,
    fun v u hv hu θ => ?_⟩
  classical
  have key := Challenge.challenge_unique (final := fun _ : Θ => false)
    (E := (quasi (fun q _ => S q) C).transform v u) (θ := θ)
    (a := fun θ => (q θ, C (q θ) θ)) (x := fun φ => (0, -ε φ)) (y := fun φ => (δ, s φ - ε φ))
    (m := θ) (p := fun φ => decide (C δ θ < C δ φ)) (c := fun φ => !decide (C δ θ < C δ φ))
    (fun φ _ => ?_) (fun φ _ => ?_) fun φ hφ => ?_
  · obtain ⟨t, k1, k2, k3⟩ := key
    refine ⟨t, k1, k2.trans ?_, k3⟩
    simp [Challenge.result, Challenge.branch]
  · refine hu ?_
    by_cases h : C δ θ < C δ φ
    · have := hs2 φ θ h
      simp only [h, decide_true, Bool.not_true, Bool.not_false, Challenge.pick, Bool.cond_true,
        Bool.cond_false, quasi, hC]
      linarith
    · have := hs1 φ
      simp only [h, decide_false, Bool.not_true, Bool.not_false, Challenge.pick, Bool.cond_true,
        Bool.cond_false, quasi, hC]
      linarith [not_lt.1 h]
  · refine hv ?_
    have a1 := h1 φ
    by_cases h : C δ θ < C δ φ
    · have := hs1 φ
      simp only [h, decide_true, Bool.not_true, Challenge.pick, Challenge.branch, Bool.cond_true,
        Bool.cond_false, quasi, hε, hW]
      linarith
    · simp only [h, decide_false, Bool.not_false, Challenge.pick, Challenge.branch, Bool.cond_true,
        Bool.cond_false, quasi, hε, hW, hS]
      linarith
  · refine hu ?_
    by_cases h : C δ θ < C δ φ
    · have a1 := h1 φ
      have a2 := h2 φ
      have a3 := hs1 φ
      have a4 := hn θ
      simp only [h, lt_irrefl, decide_true, decide_false, Bool.not_true, Challenge.pick,
        Challenge.branch, Challenge.result, Bool.cond_true, Bool.cond_false, quasi, hε, hW]
      linarith
    · have a1 := hord θ φ ((not_lt.1 h).lt_of_ne fun e => hφ (hinj e))
      simp only [h, lt_irrefl, decide_false, Challenge.branch, Challenge.result, Bool.cond_false,
        quasi]
      linarith

/-- **p. 248** (Laffont-Martimort), "there is not too much problem in eliciting the preferences of
the agent in states `(θ_, θ_)` and `(θ̄, θ̄)`". In the example with `μ - λ = L + H`, a three-stage
mechanism implements the first best uniquely in subgame perfect equilibrium in all four states, for
all strictly increasing utility functions; no mechanism does so in Nash equilibrium. -/
theorem BidimModel.claim_6_spe_four_states {M : BidimModel} (h : M.Balanced) :
    (∀ {Ma Mp : Type} (g : TwoPartyMechanism Ma Mp (ℝ × ℝ)),
      ¬ UniquelyImplements M.env g M.rule) ∧
    ∃ x y : Bool × Bool → ℝ × ℝ, (∀ φ, 0 ≤ (x φ).1 ∧ 0 ≤ (y φ).1) ∧
      ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
        SPEUniquelyImplements (M.env.transform v u) (challengeGame (fun _ => false) M.rule x y)
          M.rule := by
  refine ⟨fun g => (BidimModel.claim_6_no_nash h g).2, ?_⟩
  obtain ⟨⟨-, e2⟩, ⟨q1, q2, q3, q4⟩, -, w1, w2, w3⟩ := BidimModel.claim_6_figure_6_7 h
  have hL := M.L_pos
  have hd := sub_pos.2 M.L_lt
  have hl := M.lam_pos
  have p0 := BidimModel.qStar_pos (M := M) (false, false)
  have hμ : 0 < M.μ := BidimModel.H_pos.trans M.H_lt
  have hW : 0 < M.env.V (false, false) (M.rule (false, false)) := by
    have a1 := BidimModel.surplus_loss (M := M) (false, false) 0
    have a2 := mul_pos (BidimModel.denom_pos (M := M) false) (pow_pos p0 2)
    simp only [BidimModel.S, BidimModel.cost] at a1
    simp only [BidimModel.env, quasi, BidimModel.rule, BidimModel.S, BidimModel.cost]
    linarith
  obtain ⟨δ, d0, d1⟩ := exists_between (show 0 < min (M.qStar (false, false))
    (M.env.V (false, false) (M.rule (false, false)) / M.μ) from lt_min p0 (div_pos hW hμ))
  obtain ⟨d2, d3⟩ := lt_min_iff.1 d1
  have d4 : M.μ * δ < M.env.V (false, false) (M.rule (false, false)) := by
    rw [lt_div_iff₀ hμ] at d3; linarith
  have d5 : δ < 1 := d2.trans q1
  have d6 : 0 < δ ^ 2 := pow_pos d0 2
  have d7 : 0 < M.lam * δ ^ 2 := mul_pos hl d6
  have d8 : (M.lam + M.H) * δ < M.lam + M.L := by
    rw [e2, lt_div_iff₀ (by linarith [M.L_lt])] at d2; linarith
  have d9 : (M.lam + M.H) * δ ^ 2 < (M.lam + M.L) * δ := by
    have := mul_lt_mul_of_pos_right d8 d0
    linarith
  have d10 := mul_pos (add_pos hl hL) d0
  have c1 : M.cost δ (true, true) < M.cost δ (true, false) := by
    have := mul_pos hd d6
    simp only [BidimModel.cost, BidimModel.par, Bool.cond_true, Bool.cond_false]; linarith
  have c2 : M.cost δ (true, false) < M.cost δ (false, true) := by
    have := mul_pos hd (mul_pos d0 (by linarith : 0 < 2 - δ))
    simp only [BidimModel.cost, BidimModel.par, Bool.cond_true, Bool.cond_false]; linarith
  have c3 := BidimModel.cost_lt (M := M) (false, true) (by simp) d0
  have c0 : 0 ≤ M.cost δ (true, true) := by
    have := mul_pos hL d0
    have := mul_pos hL d6
    simp only [BidimModel.cost, BidimModel.par, Bool.cond_true]; linarith
  have c4 : M.cost δ (false, false) < M.S δ := by
    have b := h
    unfold BidimModel.Balanced at b
    have : M.μ = M.lam + M.L + M.H := by linarith
    simp only [BidimModel.cost, BidimModel.S, BidimModel.par, Bool.cond_false, this]; linarith
  have c5 : M.S δ < M.env.V (false, false) (M.rule (false, false)) := by
    simp only [BidimModel.S] at d4 ⊢
    linarith
  have key := claim_6_spe_general (S := M.S) (C := M.cost) (q := M.qStar) (δ := δ)
    (by simp [BidimModel.S]) (fun θ => by simp [BidimModel.cost])
    (fun θ => ?_) (fun θ => ?_) (fun θ => ?_) (fun θ φ e => ?_) (fun θ φ e => ?_)
  · obtain ⟨x, y, hx, hy, hI⟩ := key
    exact ⟨x, y, fun φ => ⟨(hx φ).ge, (hy φ).symm ▸ d0.le⟩, hI⟩
  · obtain ⟨a, b⟩ := θ
    cases a <;> cases b <;> linarith
  · obtain ⟨a, b⟩ := θ
    cases a <;> cases b <;> linarith
  · obtain ⟨a, b⟩ := θ
    cases a <;> cases b
    · exact c5
    · exact c5.trans w1
    · exact c5.trans (w1.trans w2)
    · exact c5.trans (w1.trans (w2.trans w3))
  · obtain ⟨a, b⟩ := θ
    obtain ⟨a', b'⟩ := φ
    cases a <;> cases b <;> cases a' <;> cases b' <;> first | rfl | (exfalso; linarith)
  · have r0 := BidimModel.qStar_pos (M := M) φ
    obtain ⟨a, b⟩ := θ
    obtain ⟨a', b'⟩ := φ
    have r1 := mul_pos hd r0
    have r2 := mul_pos hd (pow_pos r0 2)
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      first
        | (exfalso; linarith)
        | (simp only [q2, q3, BidimModel.cost, BidimModel.par, Bool.cond_true, Bool.cond_false]
            at r1 r2 ⊢
           linarith)

/-- **Sections 6.5 and 6.6.1** (Laffont-Martimort). In the standard model with valuable trade in
both states, the first best can also be implemented uniquely in subgame perfect equilibrium by a
three-stage mechanism, whatever the strictly increasing utility functions of the two parties. -/
theorem claim_6_spe_basic {M : BasicModel} (hH : 0 < M.qH) :
    ∃ x y : Bool → ℝ × ℝ, (∀ φ, 0 ≤ (x φ).1 ∧ 0 ≤ (y φ).1) ∧
      ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
        SPEUniquelyImplements ((basicEnv M).transform v u)
          (challengeGame (fun _ => false) (firstBestRule M) x y) (firstBestRule M) := by
  have hc : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), M.S q < M.S M.qH - M.θH * M.qH := by
    have h1 := (M.surplus.cont 0 (Set.mem_Ici.2 le_rfl)).mono_left
      (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    rw [M.surplus.zero] at h1
    exact h1.eventually (gt_mem_nhds (bestSurplus_high_pos hH))
  have hb : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), q < M.qH :=
    nhdsWithin_le_nhds (gt_mem_nhds hH)
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((hc.and hb).and self_mem_nhdsWithin).exists
  have h3 : 0 < δ := h3
  have h4 := mul_lt_mul_of_pos_right M.θ_lt h3
  have h5 : M.θH * δ < M.S δ := by
    have a1 := M.surplus.sub_deriv_mul_pos h3
    have a2 := M.surplus.anti h3 (h3.trans h2) h2
    rw [(BasicModel.equation_2_5 (h3.trans h2)).1 rfl] at a2
    have := mul_lt_mul_of_pos_right a2 h3
    linarith
  have h6 := bestSurplus_lt hH
  have key := claim_6_spe_general (S := M.S) (C := fun q b => costOf M b * q)
    (q := fun b => bif b then M.qL else M.qH) (δ := δ) M.surplus.zero (fun θ => by simp)
    (fun θ => ?_) (fun θ => ?_) (fun θ => ?_) (fun θ φ e => ?_) (fun θ φ e => ?_)
  · obtain ⟨x, y, hx, hy, hI⟩ := key
    refine ⟨x, y, fun φ => ⟨(hx φ).ge, (hy φ).symm ▸ h3.le⟩, ?_⟩
    have e : (fun θ => ((bif θ then M.qL else M.qH : ℝ), costOf M θ * bif θ then M.qL else M.qH)) =
        firstBestRule M := by
      funext θ; cases θ <;> rfl
    rw [e] at hI
    exact hI
  · cases θ
    · exact (mul_pos M.θH_pos h3).le
    · exact (mul_pos M.θL_pos h3).le
  · cases θ
    · exact h5
    · exact h4.trans h5
  · cases θ
    · exact h1
    · exact h1.trans h6
  · exact by
      cases θ <;> cases φ <;> first
        | rfl
        | (simp only [costOf] at e; exfalso; linarith)
  · have hq : 0 < (bif φ then M.qL else M.qH : ℝ) := by
      cases φ
      · exact hH
      · exact hH.trans (BasicModel.qH_lt_qL hH)
    exact mul_lt_mul_of_pos_right (lt_of_mul_lt_mul_right e h3.le) hq

end Incentives.NonVerifiability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Risk aversion

Laffont and Martimort, Section 6.6 (pp. 251-252) with Figure 6.10.

* `box_split_iff`: the exact condition under which first-best outputs with given utilities `UL`,
  `UH` of the agent in the two states can be implemented by a box with (6.11)-(6.16): `UH - UL <
  WH`.
* `claim_6_riskAverse_agent`: with a risk-averse agent, Nash and subgame perfect implementation give
  the first best with full insurance, and every incentive contract is worse.
* `claim_6_riskAverse_principal_no_contract`: with a risk-averse principal, waiting and making an
  offer ex post is worse than the best contract.
* `equation_6_27_28`: the first best with a risk-averse principal; `claim_6_insurance_optimal`: it
  is optimal among all allocation rules; `claim_6_riskAverse_principal_incentive`: the incentive
  contract attains it (bridge to Section 2.12.2).
* `equations_6_29_to_6_34`: the sets `E` and `F` of Figure 6.10 are nonempty, and the box implements
  the first best uniquely.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

variable {M : BasicModel}

/-- The rule with first-best outputs that gives the agent utility `UL` in state `θL` and `UH` in
state `θH`. -/
noncomputable def splitRule (M : BasicModel) (UL UH : ℝ) : Bool → ℝ × ℝ :=
  twoStateRule (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH)

/-- For large outputs the surplus `S(q) - θH q` is below any given number. -/
theorem surplus_unbounded_below (M : BasicModel) (K : ℝ) :
    ∃ q, M.qH < q ∧ M.S q - M.θH * q < K := by
  have h0 : 0 < M.qH + 1 := by linarith [M.qH_nonneg]
  have h1 : M.S' (M.qH + 1) < M.θH := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · exact absurd ((BasicModel.equation_2_5 h0).2 e.symm) (by linarith)
    · have a1 := (M.surplus.net M.θH).le_tangent h0 M.qH_nonneg
      have a2 := M.qH_spec.2 _ h0.le
      simp only at a1 a2
      linarith
  set d := M.θH - M.S' (M.qH + 1) with hd
  have hd0 : 0 < d := sub_pos.2 h1
  set B := M.S (M.qH + 1) - M.θH * (M.qH + 1) - K with hB
  have hz : 0 < |B| / d + 1 := by positivity
  refine ⟨M.qH + 1 + (|B| / d + 1), by linarith, ?_⟩
  have a1 := (M.surplus.net M.θH).le_tangent h0 (x := M.qH + 1 + (|B| / d + 1)) (by linarith)
  have a2 : d * (|B| / d + 1) = |B| + d := by field_simp
  have a3 := le_abs_self B
  linarith

/-- **When is a division of the surplus implementable?** With `qL > 0`, punishments with
(6.11)-(6.16) and nonnegative outputs exist for the first-best outputs and the agent's utilities
`UL`, `UH` iff `UH - UL` is less than the first-best surplus in state `θH`. -/
theorem box_split_iff (hL : 0 < M.qL) {UL UH : ℝ} :
    (∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ BoxConditions (basicEnv M)
      (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH) h1 h2) ↔
        UH - UL < M.S M.qH - M.θH * M.qH := by
  refine (box_exists_iff (S := fun q _ => M.S q) (C := fun q b => costOf M b * q)
    (Q := Set.Ici 0)).trans ⟨?_, fun h => ⟨⟨0, Set.mem_Ici.2 le_rfl, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨⟨q, h0, h1, h2⟩, -⟩
    have h0 : 0 ≤ q := h0
    simp only [costOf] at h1 h2
    have h3 : q < M.qL := by
      by_contra hc
      nlinarith [M.θ_lt, not_lt.1 hc]
    have h4 : 0 ≤ M.S q - M.θL * q := by
      rcases h0.eq_or_lt with h | h
      · rw [← h, M.surplus.zero]; simp
      · have a1 := M.surplus.sub_deriv_mul_pos h
        have a2 := M.surplus.anti h (h.trans h3) h3
        rw [(BasicModel.equation_2_4 (h.trans h3)).1 rfl] at a2
        nlinarith
    linarith
  · have := mul_lt_mul_of_pos_right M.θ_lt hL
    simp only [costOf]; linarith
  · simp only [costOf, M.surplus.zero]; linarith
  · obtain ⟨q, h1, h2⟩ := surplus_unbounded_below M (M.S M.qL - M.θL * M.qL - UL + UH)
    refine ⟨q, Set.mem_Ici.2 (M.qH_nonneg.trans h1.le), ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h1 (sub_pos.2 M.θ_lt)
      simp only [costOf]; linarith
    · simp only [costOf]; linarith

/-- **p. 251** (Laffont-Martimort), for risk aversion of either or both parties. If trade is
valuable in state `θH` and the agent's utility gain is not larger there than in state `θL`, a box
implements the rule uniquely for all strictly increasing utility functions, also in mixed
strategies. -/
theorem claim_6_any_split (hH : 0 < M.qH) {UL UH : ℝ} (h : UH ≤ UL) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
      UniquelyImplements ((basicEnv M).transform v u)
        (boxMech (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH) h1 h2) (splitRule M UL UH) ∧
      ∀ θ (σa σp : Bool → ℝ), IsMixedNash ((basicEnv M).transform v u)
        (boxMech (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH) h1 h2) θ σa σp ↔
          σa = Pi.single θ 1 ∧ σp = Pi.single θ 1 := by
  obtain ⟨h1, h2, a1, a2, hB⟩ := (box_split_iff (hH.trans (BasicModel.qH_lt_qL hH))
    (UL := UL) (UH := UH)).2 (by linarith [bestSurplus_high_pos hH])
  exact ⟨h1, h2, a1, a2, fun v u hv hu =>
    ⟨(hB.transform hv hu).unique.2, fun θ _ _ => (hB.transform hv hu).unique_mixed θ⟩⟩

/-! ### A risk-averse agent -/

/-- The first best with a risk-averse agent: any rule `a` with nonnegative outputs that the agent
accepts ex ante, incentive compatible or not, gives the principal at most the first-best expected
surplus. -/
theorem claim_6_riskAverse_agent_bound {u u' : ℝ → ℝ} (hu : UtilityFn u u') {a : Bool → ℝ × ℝ}
    (hq : ∀ b, 0 ≤ (a b).1)
    (hp : 0 ≤ M.ν * u ((basicEnv M).U true (a true)) +
      (1 - M.ν) * u ((basicEnv M).U false (a false))) :
    M.ν * (basicEnv M).V true (a true) + (1 - M.ν) * (basicEnv M).V false (a false) ≤
      M.firstBestValue := by
  have h1 := hp.trans (hu.jensen M.ν_pos M.ν_lt _ _).1
  rw [← hu.zero] at h1
  have h2 := hu.strictMono.le_iff_le.1 h1
  have h3 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ (hq true)) M.ν_pos.le
  have h4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ (hq false)) M.one_sub_ν_pos.le
  simp only [basicEnv, quasi, costOf] at h2 h3 h4 ⊢
  unfold BasicModel.firstBestValue
  linarith

/-- **Section 6.6.1** (Laffont-Martimort, p. 251). A risk-averse agent, with valuable trade in both
states. The first-best rule gives him utility 0 in both states, that is full insurance, and the
principal the first-best expected surplus. A box implements it uniquely in Nash equilibrium and a
three-stage mechanism uniquely in subgame perfect equilibrium. Every incentive compatible contract
that he accepts ex ante gives the principal strictly less. -/
theorem claim_6_riskAverse_agent (hH : 0 < M.qH) {u u' : ℝ → ℝ} (hu : UtilityFn u u') :
    (∀ θ, ((basicEnv M).transform id u).U θ (firstBestRule M θ) = 0) ∧
    M.ν * (basicEnv M).V true (firstBestRule M true) +
      (1 - M.ν) * (basicEnv M).V false (firstBestRule M false) = M.firstBestValue ∧
    (∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ UniquelyImplements ((basicEnv M).transform id u)
      (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2) (firstBestRule M)) ∧
    (∃ x y : Bool → ℝ × ℝ, SPEUniquelyImplements ((basicEnv M).transform id u)
      (challengeGame (fun _ => false) (firstBestRule M) x y) (firstBestRule M)) ∧
    ∀ m : Menu ℝ, M.ExAnteFeasible (BasicModel.exAnteU M.ν u) m →
      M.payoff m < M.firstBestValue := by
  refine ⟨fun θ => ?_, ?_, ?_, ?_, fun m hm => claim_6_riskAverse_inefficient hu hH hm⟩
  · cases θ <;>
      simp only [Env.transform, basicEnv, quasi, firstBestRule, twoStateRule, costOf, sub_self,
        hu.zero]
  · simp only [basicEnv, quasi, firstBestRule, twoStateRule, BasicModel.firstBestValue]
  · obtain ⟨h1, h2, ⟨a1, -⟩, ⟨a2, -⟩, hB, -⟩ := proposition_6_2 hH
    exact ⟨h1, h2, a1.le, a2.le, (hB.transform strictMono_id hu.strictMono).unique.2⟩
  · obtain ⟨x, y, -, h⟩ := claim_6_spe_basic hH
    exact ⟨x, y, h id u strictMono_id hu.strictMono⟩

/-! ### A risk-averse principal -/

/-- **Section 6.6.2** (Laffont-Martimort, p. 251). Without a contract the principal obtains by ex
post offers the whole surplus, `WL` or `WH`. If he is risk-averse this is strictly worse than
receiving the first-best expected surplus for sure, as soon as `θL` is a state with valuable trade.
-/
theorem claim_6_riskAverse_principal_no_contract (hH : 0 < M.qH) {v v' : ℝ → ℝ}
    (hv : UtilityFn v v') :
    M.ν * v (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * v (M.S M.qH - M.θH * M.qH) <
      v M.firstBestValue :=
  (hv.jensen M.ν_pos M.ν_lt _ _).2 (bestSurplus_lt hH).ne'

/-- **(6.27), (6.28)** (Laffont-Martimort, p. 251). The transfers `tL`, `tH` at which the principal
gets the same payoff in both states and the agent's ex ante constraint binds are unique; the agent's
utilities are `(1 - ν)(WL - WH) > 0` and `-ν(WL - WH) < 0`, and the principal gets the expected
surplus. -/
theorem equation_6_27_28 (hH : 0 < M.qH) {tL tH : ℝ} :
    let D := M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)
    ((M.S M.qL - tL = M.S M.qH - tH ∧
      M.ν * (tL - M.θL * M.qL) + (1 - M.ν) * (tH - M.θH * M.qH) = 0) ↔
        tL - M.θL * M.qL = (1 - M.ν) * D ∧ tH - M.θH * M.qH = -M.ν * D) ∧
      0 < (1 - M.ν) * D ∧ -M.ν * D < 0 ∧
      M.S M.qL - (M.θL * M.qL + (1 - M.ν) * D) = M.firstBestValue ∧
      M.S M.qH - (M.θH * M.qH + -M.ν * D) = M.firstBestValue := by
  intro D
  have hD : 0 < D := sub_pos.2 (bestSurplus_lt hH)
  refine ⟨?_, mul_pos M.one_sub_ν_pos hD, by nlinarith [mul_pos M.ν_pos hD], ?_, ?_⟩
  · rw [← BasicModel.equation_2_71_72 (M := M) (Ue := tL - M.θL * M.qL) (Ui := tH - M.θH * M.qH)]
    refine and_congr_left fun _ => ?_
    constructor <;> intro h <;> linarith
  · simp only [D, BasicModel.firstBestValue]; ring
  · simp only [D, BasicModel.firstBestValue]; ring

/-- The first-best rule with a risk-averse principal: the utilities of (6.27), (6.28). -/
noncomputable def insuranceRule (M : BasicModel) : Bool → ℝ × ℝ :=
  splitRule M ((1 - M.ν) * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)))
    (-M.ν * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)))

/-- **p. 251** (Laffont-Martimort). The rule given by (6.27), (6.28) is optimal for the risk-averse
principal among all rules with nonnegative outputs that a risk-neutral agent accepts ex ante,
incentive compatible or not: it gives the sure payoff `firstBestValue`, and no other rule gives
more. -/
theorem claim_6_insurance_optimal {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    (∀ θ, (basicEnv M).V θ (insuranceRule M θ) = M.firstBestValue) ∧
    M.ν * (basicEnv M).U true (insuranceRule M true) +
      (1 - M.ν) * (basicEnv M).U false (insuranceRule M false) = 0 ∧
    ∀ a : Bool → ℝ × ℝ, (∀ b, 0 ≤ (a b).1) →
      0 ≤ M.ν * (basicEnv M).U true (a true) + (1 - M.ν) * (basicEnv M).U false (a false) →
      M.ν * v ((basicEnv M).V true (a true)) + (1 - M.ν) * v ((basicEnv M).V false (a false)) ≤
        v M.firstBestValue := by
  refine ⟨fun θ => ?_, ?_, fun a hq hp => (hv.jensen M.ν_pos M.ν_lt _ _).1.trans
    (hv.strictMono.monotone ?_)⟩
  · cases θ <;>
      simp only [basicEnv, quasi, insuranceRule, splitRule, twoStateRule,
        BasicModel.firstBestValue] <;> ring
  · simp only [basicEnv, quasi, insuranceRule, splitRule, twoStateRule, costOf]; ring
  · have h3 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ (hq true)) M.ν_pos.le
    have h4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ (hq false)) M.one_sub_ν_pos.le
    simp only [basicEnv, quasi, costOf] at hp h3 h4 ⊢
    unfold BasicModel.firstBestValue
    linarith

/-- **p. 251** (Laffont-Martimort), from Section 2.12.2: with a risk-averse principal and a
risk-neutral agent the incentive contract that makes the agent residual claimant is the only optimal
one; its allocations are those of (6.27), (6.28). -/
theorem claim_6_riskAverse_principal_incentive {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    IsBest (M.ExAnteFeasible (exAnte M.ν 0))
        (fun m => M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti))
        ⟨M.S M.qL - M.firstBestValue, M.qL, M.S M.qH - M.firstBestValue, M.qH⟩ ∧
      insuranceRule M true = (M.qL, M.S M.qL - M.firstBestValue) ∧
      insuranceRule M false = (M.qH, M.S M.qH - M.firstBestValue) := by
  refine ⟨(BasicModel.proposition_2_5 hv).2 rfl, ?_, ?_⟩
  · simp only [insuranceRule, splitRule, twoStateRule, BasicModel.firstBestValue]
    congr 1; ring
  · simp only [insuranceRule, splitRule, twoStateRule, BasicModel.firstBestValue]
    congr 1; ring

/-- **(6.29)-(6.34) and Figure 6.10** (Laffont-Martimort, p. 252). For transfers `tL`, `tH` solving
(6.27), (6.28), the set `E` of allocations with (6.29)-(6.31) and the set `F` of those with
(6.32)-(6.34) contain points with nonnegative output. Each pair of such points gives a box that
implements the first-best rule uniquely in Nash equilibrium, for every strictly increasing `v` and
`u`. -/
theorem equations_6_29_to_6_34 (hH : 0 < M.qH) {tL tH : ℝ} (h27 : M.S M.qL - tL = M.S M.qH - tH)
    (h28 : M.ν * (tL - M.θL * M.qL) + (1 - M.ν) * (tH - M.θH * M.qH) = 0) :
    let E : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.2 - M.θL * x.1 < tL - M.θL * M.qL ∧
      tL - M.θH * M.qL < x.2 - M.θH * x.1 ∧ M.S x.1 - x.2 < M.S M.qH - tH}
    let F : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.2 - M.θH * x.1 < tH - M.θH * M.qH ∧
      tH - M.θL * M.qH < x.2 - M.θL * x.1 ∧ M.S x.1 - x.2 < M.S M.qL - tL}
    E.Nonempty ∧ F.Nonempty ∧ ∀ x1 ∈ E, ∀ x2 ∈ F, ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
      UniquelyImplements ((basicEnv M).transform v u) (boxMech (M.qL, tL) (M.qH, tH) x1 x2)
        (twoStateRule (M.qL, tL) (M.qH, tH)) := by
  intro E F
  obtain ⟨h1, h2, h3, -, -⟩ := equation_6_27_28 (M := M) hH (tL := tL) (tH := tH)
  obtain ⟨e1, e2⟩ := h1.1 ⟨h27, h28⟩
  obtain ⟨x1, x2, a1, a2, hB⟩ := (box_split_iff (hH.trans (BasicModel.qH_lt_qL hH))
    (UL := tL - M.θL * M.qL) (UH := tH - M.θH * M.qH)).2
      (by linarith [bestSurplus_high_pos hH])
  rw [add_sub_cancel, add_sub_cancel] at hB
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  simp only [basicEnv, quasi, costOf] at b1 b2 b3 b4 b5 b6
  refine ⟨⟨x1, a1, b2, b6, b3⟩, ⟨x2, a2, b4, b5, b1⟩, fun y1 hy1 y2 hy2 v u hv hu => ?_⟩
  obtain ⟨-, c1, c2, c3⟩ := hy1
  obtain ⟨-, d1, d2, d3⟩ := hy2
  have hB : BoxConditions (basicEnv M) (M.qL, tL) (M.qH, tH) y1 y2 := ⟨d3, c1, c3, d1, d2, c2⟩
  exact (hB.transform hv hu).unique.2

/-- An instance of the utility functions of this module (constant absolute risk aversion). -/
theorem claim_6_utility_instance :
    UtilityFn (fun x => (1 - Real.exp (-1 * x)) / 1) fun x => Real.exp (-1 * x) :=
  caraUtility one_pos

end Incentives.NonVerifiability

set_option linter.style.longLine false
#print axioms Incentives.NonVerifiability.Env
#print axioms Incentives.NonVerifiability.Env.mk
#print axioms Incentives.NonVerifiability.Env.V
#print axioms Incentives.NonVerifiability.Env.U
#print axioms Incentives.NonVerifiability.quasi
#print axioms Incentives.NonVerifiability.TwoPartyMechanism
#print axioms Incentives.NonVerifiability.TwoPartyDirect
#print axioms Incentives.NonVerifiability.IsNash
#print axioms Incentives.NonVerifiability.Implements
#print axioms Incentives.NonVerifiability.Truthful
#print axioms Incentives.NonVerifiability.ImplementsDirect
#print axioms Incentives.NonVerifiability.UniquelyImplements
#print axioms Incentives.NonVerifiability.FullyImplements
#print axioms Incentives.NonVerifiability.UniquelyImplements.fully
#print axioms Incentives.NonVerifiability.FullyImplements.implements
#print axioms Incentives.NonVerifiability.equation_6_7_8
#print axioms Incentives.NonVerifiability.equation_6_9_10
#print axioms Incentives.NonVerifiability.proposition_6_1
#print axioms Incentives.NonVerifiability.ImplementsDirect.implements
#print axioms Incentives.NonVerifiability.claim_6_implementable_iff
#print axioms Incentives.NonVerifiability.dominant_unique_nash
#print axioms Incentives.NonVerifiability.weights
#print axioms Incentives.NonVerifiability.weights_exists_pos
#print axioms Incentives.NonVerifiability.single_mem_weights
#print axioms Incentives.NonVerifiability.mixedValue
#print axioms Incentives.NonVerifiability.IsMixedNash
#print axioms Incentives.NonVerifiability.mixedValue_eq_principal
#print axioms Incentives.NonVerifiability.mixedValue_eq_agent
#print axioms Incentives.NonVerifiability.simplex_sum_le
#print axioms Incentives.NonVerifiability.IsMixedNash.mixed_deviation
#print axioms Incentives.NonVerifiability.simplex_eq_single
#print axioms Incentives.NonVerifiability.dominant_unique_mixedNash
#print axioms Incentives.NonVerifiability.footnote_6_3
#print axioms Incentives.NonVerifiability.penniesMech
#print axioms Incentives.NonVerifiability.penniesMix
#print axioms Incentives.NonVerifiability.penniesEnv
#print axioms Incentives.NonVerifiability.pennies_nash_iff
#print axioms Incentives.NonVerifiability.pennies_mixedNash
#print axioms Incentives.NonVerifiability.footnote_6_3_unique_printed_false
#print axioms Incentives.NonVerifiability.bestSurplus
#print axioms Incentives.NonVerifiability.firstBest_spec
#print axioms Incentives.NonVerifiability.bestSurplus_nonneg
#print axioms Incentives.NonVerifiability.surplus_le_best
#print axioms Incentives.NonVerifiability.surplus_eq_best_iff
#print axioms Incentives.NonVerifiability.offerPayoff
#print axioms Incentives.NonVerifiability.IsOfferSPE
#print axioms Incentives.NonVerifiability.claim_6_offer_spe
#print axioms Incentives.NonVerifiability.IsRational
#print axioms Incentives.NonVerifiability.equation_6_1_2
#print axioms Incentives.NonVerifiability.equation_6_3
#print axioms Incentives.NonVerifiability.equation_6_1_printed_false
#print axioms Incentives.NonVerifiability.claim_6_efficient_bargaining
#print axioms Incentives.NonVerifiability.firstBestValue_eq
#print axioms Incentives.NonVerifiability.claim_6_waiting_detrimental
#print axioms Incentives.NonVerifiability.equation_6_4
#print axioms Incentives.NonVerifiability.claim_6_exAnte_firstBest
#print axioms Incentives.NonVerifiability.footnote_6_2
#print axioms Incentives.NonVerifiability.claim_6_residual_claimant
#print axioms Incentives.NonVerifiability.claim_6_spenceMirrlees_printed_false
#print axioms Incentives.NonVerifiability.claim_6_implementable_two_types
#print axioms Incentives.NonVerifiability.claim_6_nonresponsive
#print axioms Incentives.NonVerifiability.claim_6_riskAverse_inefficient
#print axioms Incentives.NonVerifiability.twoStateRule
#print axioms Incentives.NonVerifiability.boxMech
#print axioms Incentives.NonVerifiability.BoxConditions
#print axioms Incentives.NonVerifiability.BoxConditions.mk
#print axioms Incentives.NonVerifiability.BoxConditions.eq11
#print axioms Incentives.NonVerifiability.BoxConditions.eq12
#print axioms Incentives.NonVerifiability.BoxConditions.eq13
#print axioms Incentives.NonVerifiability.BoxConditions.eq14
#print axioms Incentives.NonVerifiability.BoxConditions.eq15
#print axioms Incentives.NonVerifiability.BoxConditions.eq16
#print axioms Incentives.NonVerifiability.Env.transform
#print axioms Incentives.NonVerifiability.BoxConditions.transform
#print axioms Incentives.NonVerifiability.BoxConditions.dominant
#print axioms Incentives.NonVerifiability.BoxConditions.bestReply
#print axioms Incentives.NonVerifiability.BoxConditions.nash_iff
#print axioms Incentives.NonVerifiability.BoxConditions.unique
#print axioms Incentives.NonVerifiability.BoxConditions.unique_mixed
#print axioms Incentives.NonVerifiability.equation_6_15_iff
#print axioms Incentives.NonVerifiability.equation_6_16_iff
#print axioms Incentives.NonVerifiability.box_exists_iff
#print axioms Incentives.NonVerifiability.costOf
#print axioms Incentives.NonVerifiability.basicEnv
#print axioms Incentives.NonVerifiability.firstBestRule
#print axioms Incentives.NonVerifiability.bestSurplus_low
#print axioms Incentives.NonVerifiability.bestSurplus_high
#print axioms Incentives.NonVerifiability.bestSurplus_high_pos
#print axioms Incentives.NonVerifiability.bestSurplus_lt
#print axioms Incentives.NonVerifiability.claim_6_noTrade_implements
#print axioms Incentives.NonVerifiability.noTradeMech
#print axioms Incentives.NonVerifiability.claim_6_figure_6_4
#print axioms Incentives.NonVerifiability.claim_6_not_pareto_ranked
#print axioms Incentives.NonVerifiability.regionC
#print axioms Incentives.NonVerifiability.regionE
#print axioms Incentives.NonVerifiability.regionD
#print axioms Incentives.NonVerifiability.claim_6_D_subset
#print axioms Incentives.NonVerifiability.claim_6_C_output
#print axioms Incentives.NonVerifiability.claim_6_D_above
#print axioms Incentives.NonVerifiability.regionE_exists
#print axioms Incentives.NonVerifiability.claim_6_E_nonempty_iff
#print axioms Incentives.NonVerifiability.box_basic_iff
#print axioms Incentives.NonVerifiability.proposition_6_2
#print axioms Incentives.NonVerifiability.proposition_6_2_mixed
#print axioms Incentives.NonVerifiability.proposition_6_2_instance
#print axioms Incentives.NonVerifiability.proposition_6_2_general
#print axioms Incentives.NonVerifiability.proposition_6_2_reverse
#print axioms Incentives.NonVerifiability.commonEnv
#print axioms Incentives.NonVerifiability.proposition_6_2_nonresponsive
#print axioms Incentives.NonVerifiability.Env.pay
#print axioms Incentives.NonVerifiability.stateProfile
#print axioms Incentives.NonVerifiability.stateProfile_isPref
#print axioms Incentives.NonVerifiability.Msgs
#print axioms Incentives.NonVerifiability.toForm
#print axioms Incentives.NonVerifiability.isNash_iff_nashSet
#print axioms Incentives.NonVerifiability.ruleOf
#print axioms Incentives.NonVerifiability.FullyImplements.sImplements
#print axioms Incentives.NonVerifiability.CondP
#print axioms Incentives.NonVerifiability.CondA
#print axioms Incentives.NonVerifiability.Monotonic
#print axioms Incentives.NonVerifiability.WeaklyMonotonic
#print axioms Incentives.NonVerifiability.Monotonic.weakly
#print axioms Incentives.NonVerifiability.footnote_6_5
#print axioms Incentives.NonVerifiability.monotonic_of_isMonotonic
#print axioms Incentives.NonVerifiability.FullyImplements.monotonic_univ
#print axioms Incentives.NonVerifiability.proposition_6_3_full
#print axioms Incentives.NonVerifiability.Monotonic.mono
#print axioms Incentives.NonVerifiability.proposition_6_3
#print axioms Incentives.NonVerifiability.claim_6_no_condP
#print axioms Incentives.NonVerifiability.nonnegOutput
#print axioms Incentives.NonVerifiability.claim_6_firstBest_monotonic
#print axioms Incentives.NonVerifiability.claim_6_worse_for_both_printed_false
#print axioms Incentives.NonVerifiability.IsSPE
#print axioms Incentives.NonVerifiability.SPEUniquelyImplements
#print axioms Incentives.NonVerifiability.SPEUniquelyImplements.extSImplements
#print axioms Incentives.NonVerifiability.challengeHist
#print axioms Incentives.NonVerifiability.challengeHist_of_append
#print axioms Incentives.NonVerifiability.challengeMover
#print axioms Incentives.NonVerifiability.challengeForm
#print axioms Incentives.NonVerifiability.challengeOutcome
#print axioms Incentives.NonVerifiability.challengeGame
#print axioms Incentives.NonVerifiability.Challenge.mem_H
#print axioms Incentives.NonVerifiability.Challenge.nt_nil
#print axioms Incentives.NonVerifiability.Challenge.nt_one
#print axioms Incentives.NonVerifiability.Challenge.nt_two
#print axioms Incentives.NonVerifiability.Challenge.t_final
#print axioms Incentives.NonVerifiability.Challenge.t_agree
#print axioms Incentives.NonVerifiability.Challenge.t_choice
#print axioms Incentives.NonVerifiability.Challenge.nt_cases
#print axioms Incentives.NonVerifiability.Challenge.finiteHorizon
#print axioms Incentives.NonVerifiability.Challenge.Strategies
#print axioms Incentives.NonVerifiability.Challenge.Plays
#print axioms Incentives.NonVerifiability.Challenge.Plays.mk
#print axioms Incentives.NonVerifiability.Challenge.Plays.ann
#print axioms Incentives.NonVerifiability.Challenge.Plays.chal
#print axioms Incentives.NonVerifiability.Challenge.Plays.choice
#print axioms Incentives.NonVerifiability.Challenge.exists_plays
#print axioms Incentives.NonVerifiability.Challenge.planAct
#print axioms Incentives.NonVerifiability.Challenge.plan
#print axioms Incentives.NonVerifiability.Challenge.plan_plays
#print axioms Incentives.NonVerifiability.Challenge.plays_unique
#print axioms Incentives.NonVerifiability.Challenge.pick
#print axioms Incentives.NonVerifiability.Challenge.branch
#print axioms Incentives.NonVerifiability.Challenge.result
#print axioms Incentives.NonVerifiability.Challenge.reach
#print axioms Incentives.NonVerifiability.Challenge.reach_terminal
#print axioms Incentives.NonVerifiability.Challenge.reach_step
#print axioms Incentives.NonVerifiability.Challenge.reach_choice
#print axioms Incentives.NonVerifiability.Challenge.reach_challenge
#print axioms Incentives.NonVerifiability.Challenge.reach_announce
#print axioms Incentives.NonVerifiability.Challenge.reach_root
#print axioms Incentives.NonVerifiability.Challenge.challenge_spe_iff
#print axioms Incentives.NonVerifiability.Challenge.challenge_unique
#print axioms Incentives.NonVerifiability.BidimModel
#print axioms Incentives.NonVerifiability.BidimModel.mk
#print axioms Incentives.NonVerifiability.BidimModel.μ
#print axioms Incentives.NonVerifiability.BidimModel.lam
#print axioms Incentives.NonVerifiability.BidimModel.L
#print axioms Incentives.NonVerifiability.BidimModel.H
#print axioms Incentives.NonVerifiability.BidimModel.lam_pos
#print axioms Incentives.NonVerifiability.BidimModel.L_pos
#print axioms Incentives.NonVerifiability.BidimModel.L_lt
#print axioms Incentives.NonVerifiability.BidimModel.H_lt
#print axioms Incentives.NonVerifiability.BidimModel.par
#print axioms Incentives.NonVerifiability.BidimModel.S
#print axioms Incentives.NonVerifiability.BidimModel.cost
#print axioms Incentives.NonVerifiability.BidimModel.env
#print axioms Incentives.NonVerifiability.BidimModel.qStar
#print axioms Incentives.NonVerifiability.BidimModel.rule
#print axioms Incentives.NonVerifiability.BidimModel.Balanced
#print axioms Incentives.NonVerifiability.BidimModel.H_pos
#print axioms Incentives.NonVerifiability.BidimModel.par_pos
#print axioms Incentives.NonVerifiability.BidimModel.par_lt
#print axioms Incentives.NonVerifiability.BidimModel.denom_pos
#print axioms Incentives.NonVerifiability.BidimModel.qStar_pos
#print axioms Incentives.NonVerifiability.BidimModel.surplus_loss
#print axioms Incentives.NonVerifiability.BidimModel.output_iff
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_balance_iff
#print axioms Incentives.NonVerifiability.BidimModel.qStar_mid
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_figure_6_7
#print axioms Incentives.NonVerifiability.BidimModel.curve
#print axioms Incentives.NonVerifiability.BidimModel.curve_hasDerivAt
#print axioms Incentives.NonVerifiability.BidimModel.curve_diff
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_tangency
#print axioms Incentives.NonVerifiability.BidimModel.footnote_6_7
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_no_reversal
#print axioms Incentives.NonVerifiability.BidimModel.rule_mid_ne
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_not_monotonic
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_persistence
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_no_nash
#print axioms Incentives.NonVerifiability.BidimModel.cost_lt
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_weak_reading
#print axioms Incentives.NonVerifiability.bidimExample
#print axioms Incentives.NonVerifiability.bidimExample_balanced
#print axioms Incentives.NonVerifiability.ChallengeConditions
#print axioms Incentives.NonVerifiability.ChallengeConditions.mk
#print axioms Incentives.NonVerifiability.ChallengeConditions.eq21
#print axioms Incentives.NonVerifiability.ChallengeConditions.eq22
#print axioms Incentives.NonVerifiability.ChallengeConditions.eq23
#print axioms Incentives.NonVerifiability.ChallengeConditions.eq24
#print axioms Incentives.NonVerifiability.ChallengeConditions.eq25
#print axioms Incentives.NonVerifiability.ChallengeConditions.eq26
#print axioms Incentives.NonVerifiability.figure_6_8
#print axioms Incentives.NonVerifiability.ChallengeConditions.transform
#print axioms Incentives.NonVerifiability.ChallengeConditions.spe
#print axioms Incentives.NonVerifiability.BidimModel.midEnv
#print axioms Incentives.NonVerifiability.BidimModel.equations_6_21_to_6_26
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_figure_6_8
#print axioms Incentives.NonVerifiability.claim_6_spe_general
#print axioms Incentives.NonVerifiability.BidimModel.claim_6_spe_four_states
#print axioms Incentives.NonVerifiability.claim_6_spe_basic
#print axioms Incentives.NonVerifiability.splitRule
#print axioms Incentives.NonVerifiability.surplus_unbounded_below
#print axioms Incentives.NonVerifiability.box_split_iff
#print axioms Incentives.NonVerifiability.claim_6_any_split
#print axioms Incentives.NonVerifiability.claim_6_riskAverse_agent_bound
#print axioms Incentives.NonVerifiability.claim_6_riskAverse_agent
#print axioms Incentives.NonVerifiability.claim_6_riskAverse_principal_no_contract
#print axioms Incentives.NonVerifiability.equation_6_27_28
#print axioms Incentives.NonVerifiability.insuranceRule
#print axioms Incentives.NonVerifiability.claim_6_insurance_optimal
#print axioms Incentives.NonVerifiability.claim_6_riskAverse_principal_incentive
#print axioms Incentives.NonVerifiability.equations_6_29_to_6_34
#print axioms Incentives.NonVerifiability.claim_6_utility_instance
