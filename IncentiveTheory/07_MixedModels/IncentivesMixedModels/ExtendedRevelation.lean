/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.RandomSurplus
import IncentivesRentExtraction.RevelationPrinciple

/-!
# The extended Revelation Principle (Section 7.2.2) and false moral hazard (Section 7.2.4)

Laffont and Martimort, pp. 263-265 and 274. An agent with a type privately chooses a message and an
effort.

* `extended_revelation_principle`: any mechanism, with any best choice of message and effort, is
  replicated by a direct mechanism with a recommended effort, in which every type is truthful and
  obedient, also against joint deviations; types, messages, efforts, outcomes and utilities are
  arbitrary;
* `proposition_7_2`: the book's version, with a probability of high quality `π(θ, e)`;
* `equation_7_21_7_22`: truth and obedience are equivalent to truth for the indirect utility;
* `claim_7_false_moral_hazard`: when the observable `q = Q(θ, e)` determines the effort, the model
  is one of pure adverse selection.
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

variable {Θ Msg A E : Type*}

/-- `mstar θ` and `estar θ` are a best message and effort of type `θ` in the mechanism `g`. -/
def BestMessageEffort (u : Θ → A → E → ℝ) (g : Mechanism Msg A) (mstar : Θ → Msg)
    (estar : Θ → E) : Prop :=
  ∀ θ m x, u θ (g m) x ≤ u θ (g (mstar θ)) (estar θ)

/-- A direct mechanism with recommended efforts is truthful and obedient when no type gains from any
pair of a report and an effort. -/
def TruthfulObedient (u : Θ → A → E → ℝ) (g : DirectMechanism Θ A) (rec : Θ → E) : Prop :=
  ∀ θ θ' x, u θ (g θ') x ≤ u θ (g θ) (rec θ)

/-- Truth and obedience: the agent's best message is his type and his best effort is the
recommended one. -/
theorem truthfulObedient_iff {u : Θ → A → E → ℝ} {g : DirectMechanism Θ A} {rec : Θ → E} :
    TruthfulObedient u g rec ↔ BestMessageEffort u g id rec := Iff.rfl

/-- **The extended Revelation Principle** (Laffont-Martimort, pp. 263-264; Myerson). For any
mechanism and any selection of best messages and efforts, the direct mechanism `g ∘ mstar` with
recommendation `estar` is truthful and obedient, and gives the same outcome and effort type by type.
So the principal's payoff, whatever it depends on, is the same. -/
theorem extended_revelation_principle {u : Θ → A → E → ℝ} {g : Mechanism Msg A} {mstar : Θ → Msg}
    {estar : Θ → E} (h : BestMessageEffort u g mstar estar) :
    TruthfulObedient u (g ∘ mstar) estar ∧
      ∀ (V : Θ → A → E → ℝ) θ,
        V θ ((g ∘ mstar) θ) (estar θ) = V θ (g (mstar θ)) (estar θ) :=
  ⟨fun θ θ' x => h θ (mstar θ') x, fun _ _ => rfl⟩

/-- The agent's payoff with payments `th`, `tl`, output `q`, effort `x` and a probability of high
quality `p θ x` that depends on type and effort. -/
def typedPayoff {T : Set ℝ} (p : T → Bool → ℝ) (ψ : ℝ) (θ : T) (c : QualityContract)
    (x : Bool) : ℝ :=
  p θ x * c.th + (1 - p θ x) * c.tl - θ * c.q - if x then ψ else 0

/-- **Proposition 7.2** (Laffont-Martimort, p. 264), with (7.17)-(7.20). If the messages `mstar θ`
and efforts `estar θ` are best choices in the mechanism `(th, tl, q)`, there is a direct mechanism
with the same payments and outputs, in which no type gains by any combination of a report and an
effort over truth and the recommended effort. -/
theorem proposition_7_2 {T : Set ℝ} {p : T → Bool → ℝ} {ψ : ℝ} {th tl q : Msg → ℝ} {mstar : T → Msg}
    {estar : T → Bool}
    (h : ∀ (θ : T) (m : Msg) (x : Bool),
      p θ (estar θ) * th (mstar θ) + (1 - p θ (estar θ)) * tl (mstar θ) - θ * q (mstar θ) -
          (if estar θ then ψ else 0) ≥
        p θ x * th m + (1 - p θ x) * tl m - θ * q m - if x then ψ else 0) :
    ∃ dh dl dq : T → ℝ,
      (∀ θ, dh θ = th (mstar θ) ∧ dl θ = tl (mstar θ) ∧ dq θ = q (mstar θ)) ∧
      ∀ (θ θ' : T) (x : Bool),
        p θ (estar θ) * dh θ + (1 - p θ (estar θ)) * dl θ - θ * dq θ -
            (if estar θ then ψ else 0) ≥
          p θ x * dh θ' + (1 - p θ x) * dl θ' - θ * dq θ' - if x then ψ else 0 :=
  ⟨th ∘ mstar, tl ∘ mstar, q ∘ mstar, fun _ => ⟨rfl, rfl, rfl⟩,
    (extended_revelation_principle (u := typedPayoff p ψ)
      (g := fun m => ⟨th m, tl m, q m⟩) (mstar := mstar) (estar := estar) h).1⟩

/-- **The indirect utility (7.21)** (Laffont-Martimort, p. 265): the best payoff over the two
efforts. -/
def indirect (u : Θ → A → Bool → ℝ) (θ : Θ) (a : A) : ℝ := max (u θ a false) (u θ a true)

theorem le_indirect (u : Θ → A → Bool → ℝ) (θ : Θ) (a : A) (x : Bool) :
    u θ a x ≤ indirect u θ a := by
  cases x
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **(7.21), (7.22)** (Laffont-Martimort, p. 265). A direct mechanism with recommended efforts is
truthful and obedient iff each recommended effort is a best effort for the truthful type and the
mechanism is truthful for the indirect utility. In particular a mechanism is truthful for the
indirect utility iff some recommendation makes it truthful and obedient. -/
theorem equation_7_21_7_22 {u : Θ → A → Bool → ℝ} {g : DirectMechanism Θ A} :
    (∀ rec, TruthfulObedient u g rec ↔
      (∀ θ, u θ (g θ) (rec θ) = indirect u θ (g θ)) ∧ Truthful (indirect u) g) ∧
    (Truthful (indirect u) g ↔ ∃ rec, TruthfulObedient u g rec) := by
  have key : ∀ rec, TruthfulObedient u g rec ↔
      (∀ θ, u θ (g θ) (rec θ) = indirect u θ (g θ)) ∧ Truthful (indirect u) g := by
    intro rec
    constructor
    · intro h
      have h1 : ∀ θ, u θ (g θ) (rec θ) = indirect u θ (g θ) := fun θ =>
        le_antisymm (le_indirect ..) (max_le (h θ θ false) (h θ θ true))
      exact ⟨h1, fun θ θ' => (max_le (h θ θ' false) (h θ θ' true)).trans_eq (h1 θ)⟩
    · rintro ⟨h1, h2⟩ θ θ' x
      exact (le_indirect u θ (g θ') x).trans ((h2 θ θ').trans_eq (h1 θ).symm)
  refine ⟨key, fun h => ?_, fun ⟨rec, h⟩ => ((key rec).1 h).2⟩
  have hex : ∀ θ, ∃ x, u θ (g θ) x = indirect u θ (g θ) := fun θ => by
    rcases max_choice (u θ (g θ) false) (u θ (g θ) true) with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  choose rec hrec using hex
  exact ⟨rec, (key rec).2 ⟨hrec, h⟩⟩

/-- **False moral hazard** (Laffont-Martimort, p. 274). The observable is `q = Q θ x`, and `Ei θ q`
is the only effort with which type `θ` produces `q`. The agent reports, and must then deliver the
observable `q` attached to his report. Truth together with the only effort that delivers the target
is a best choice among all reports and efforts that deliver the target reported iff the menu is
truthful in the pure adverse selection model with disutility `ψ (Ei θ q)`. -/
theorem claim_7_false_moral_hazard {X : Type*} {Q : Θ → X → ℝ} {Ei : Θ → ℝ → X}
    (hE : ∀ θ x q, Q θ x = q ↔ x = Ei θ q) (ψ : X → ℝ) (t q : Θ → ℝ) :
    (∀ θ θ' x, Q θ x = q θ' → t θ' - ψ x ≤ t θ - ψ (Ei θ (q θ))) ↔
      Truthful (fun θ (a : ℝ × ℝ) => a.1 - ψ (Ei θ a.2)) (fun θ => (t θ, q θ)) := by
  constructor
  · intro h θ θ'
    exact h θ θ' _ ((hE θ _ _).2 rfl)
  · intro h θ θ' x hx
    rw [(hE θ x _).1 hx]
    exact h θ θ'

/-- The two examples of the section satisfy the hypothesis of `claim_7_false_moral_hazard`: the cost
`C = θ - e` and, for a positive type, the income `q = θ e`. -/
theorem claim_7_false_moral_hazard_examples :
    (∀ θ x C : ℝ, θ - x = C ↔ x = θ - C) ∧
      ∀ θ : Set.Ioi (0 : ℝ), ∀ x q : ℝ, (θ : ℝ) * x = q ↔ x = q / θ := by
  refine ⟨fun θ x C => ⟨fun h => by linarith, fun h => by linarith⟩, fun θ x q => ?_⟩
  have : (θ : ℝ) ≠ 0 := (Set.mem_Ioi.1 θ.2).ne'
  rw [eq_div_iff this, mul_comm]

end Incentives.MixedModels
