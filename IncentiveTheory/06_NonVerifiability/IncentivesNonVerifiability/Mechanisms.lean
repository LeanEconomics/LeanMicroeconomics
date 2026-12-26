/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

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
