/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OptimalContract

/-!
# The revelation principle with one agent

Laffont and Martimort, Section 2.10 (pp. 56-58): Definitions 2.3-2.5, Proposition 2.2,
(2.34)-(2.38), and footnote 14.

The type set `Θ` and the message space `M` are arbitrary. An allocation is a pair `(q, t)`; an agent
of type `θ` gets `t - θ q` from it (`allocUtility`). The principle itself is proved for an arbitrary
utility function `u θ a` over an arbitrary set of allocations (`revelation_principle`), which later
chapters can reuse; `proposition_2_2` is the book's case.

* `BestResponse`: `mstar θ` is a best message of type `θ`, (2.36). If best messages are not unique,
  `mstar` is any selection (footnote 14).
* `claim_2_mechanisms_no_gain`: in the basic model no mechanism, whatever its message space, gives
  the principal more than the optimal menu of Proposition 2.1.
-/

namespace Incentives.RentExtraction

/-- Utility `t - θ q` of type `θ` from the allocation `(q, t)`. -/
def allocUtility (θ : ℝ) (a : ℝ × ℝ) : ℝ := a.2 - θ * a.1

/-- **Definition 2.3** (Laffont-Martimort, p. 56). A direct revelation mechanism maps each
announced type `θ ∈ Θ` to an allocation `g(θ) = (q(θ), t(θ))`; here for a general type set and a
general set of allocations. -/
abbrev DirectMechanism (Θ A : Type*) := Θ → A

/-- **Definition 2.4** (Laffont-Martimort, p. 56). A direct mechanism is truthful if announcing the
true type is optimal for every type. -/
def Truthful {Θ A : Type*} (u : Θ → A → ℝ) (g : DirectMechanism Θ A) : Prop :=
  ∀ θ θ', u θ (g θ') ≤ u θ (g θ)

/-- **Definition 2.5** (Laffont-Martimort, p. 57). A mechanism with message space `Msg` is a map
from messages to allocations. -/
abbrev Mechanism (Msg A : Type*) := Msg → A

/-- **(2.36)** (Laffont-Martimort, p. 57). `mstar θ` is a best message for every type `θ`. -/
def BestResponse {Θ Msg A : Type*} (u : Θ → A → ℝ) (g : Mechanism Msg A) (mstar : Θ → Msg) :
    Prop := ∀ θ m, u θ (g m) ≤ u θ (g (mstar θ))

/-- **The revelation principle**, for any types, messages, allocations and utilities: the allocation
rule `g ∘ mstar` that a mechanism induces is itself a truthful direct mechanism, and truth telling
yields the same allocation for every type. -/
theorem revelation_principle {Θ Msg A : Type*} {u : Θ → A → ℝ} {g : Mechanism Msg A}
    {mstar : Θ → Msg} (h : BestResponse u g mstar) :
    Truthful u (g ∘ mstar) ∧ ∀ θ, (g ∘ mstar) θ = g (mstar θ) :=
  ⟨fun θ θ' => h θ (mstar θ'), fun _ => rfl⟩

/-- Conversely, a truthful direct mechanism is a mechanism with messages `Θ` in which truth telling
is a best response. -/
theorem truthful_iff_bestResponse {Θ A : Type*} {u : Θ → A → ℝ} {g : DirectMechanism Θ A} :
    Truthful u g ↔ BestResponse u g id := Iff.rfl

/-- **Proposition 2.2** (Laffont-Martimort, p. 57). Let a mechanism `(Msg, (q̃, t̃))` be given and
let type `θ` send a best message `mstar θ`. The allocation rule `a(θ) = (q̃(mstar θ), t̃(mstar θ))`
is implemented by a direct mechanism `(q, t)` that satisfies the truthfulness constraints (2.38)
`t(θ) - θ q(θ) ≥ t(θ') - θ q(θ')` for all pairs of types. -/
theorem proposition_2_2 {Θ : Set ℝ} {Msg : Type*} {qt tt : Msg → ℝ} {mstar : Θ → Msg}
    (h : ∀ (θ : Θ) (m : Msg), tt (mstar θ) - θ * qt (mstar θ) ≥ tt m - θ * qt m) :
    ∃ q t : Θ → ℝ, (∀ θ, q θ = qt (mstar θ) ∧ t θ = tt (mstar θ)) ∧
      ∀ θ θ' : Θ, t θ - θ * q θ ≥ t θ' - θ * q θ' := by
  have hr := revelation_principle (u := fun (θ : Θ) a => allocUtility θ a)
    (g := fun m => (qt m, tt m)) (mstar := mstar) fun θ m => h θ m
  exact ⟨fun θ => qt (mstar θ), fun θ => tt (mstar θ), fun _ => ⟨rfl, rfl⟩, fun θ θ' => hr.1 θ θ'⟩

/-- **(2.34), (2.35)** (Laffont-Martimort, pp. 56-57). With two types a truthful direct mechanism is
an incentive compatible menu, (2.9) and (2.10). Types are indexed by `Bool`: `true` is `θL`. -/
theorem equation_2_34_35 {θL θH : ℝ} {g : Bool → ℝ × ℝ} :
    Truthful (fun b => allocUtility (bif b then θL else θH)) g ↔
      Menu.IncentiveCompatible (fun q => θL * q) (fun q => θH * q)
        ⟨(g true).2, (g true).1, (g false).2, (g false).1⟩ := by
  constructor
  · intro h; exact ⟨h true false, h false true⟩
  · rintro ⟨h1, h2⟩ θ θ'
    cases θ <;> cases θ' <;> first | exact le_rfl | exact h1 | exact h2

/-- **Section 2.10** (Laffont-Martimort, p. 56). In the basic model the principal cannot gain from
more complex contracts: for any message space, any mechanism with nonnegative outputs, and any best
responses that give each type at least his reservation utility, his expected payoff is at most that
of the optimal menu. -/
theorem claim_2_mechanisms_no_gain {M : BasicModel} {Msg : Type*} {qt tt : Msg → ℝ}
    (hq : ∀ m, 0 ≤ qt m) {me mi : Msg}
    (he : ∀ m, tt m - M.θL * qt m ≤ tt me - M.θL * qt me)
    (hi : ∀ m, tt m - M.θH * qt m ≤ tt mi - M.θH * qt mi)
    (hpe : 0 ≤ tt me - M.θL * qt me) (hpi : 0 ≤ tt mi - M.θH * qt mi) :
    M.ν * (M.S (qt me) - tt me) + (1 - M.ν) * (M.S (qt mi) - tt mi) ≤ M.payoff M.sbMenu :=
  BasicModel.sbMenu_optimal.2 ⟨tt me, qt me, tt mi, qt mi⟩
    ⟨⟨hq me, hq mi⟩, ⟨he mi, hi me⟩, hpe, hpi⟩

end Incentives.RentExtraction
