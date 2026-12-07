/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.PriceIndeterminacy

/-!
# Full contingent claims as securities on the actual event tree

Kreps I, pp. 404 and 413, and Problem 16.12, p. 436. One security per noninitial
contingency trades only at the root and pays one unit at its named contingency.
Legitimate holdings are constant along the tree. This gives an explicit bridge
between the general `Securities`/`EPPPE` model and the literal monetary-claims budgets.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*}

/-- Full financial contingent claims, with root trading and a single unit payout. -/
noncomputable def fullClaims (T : EventTree (Option N)) (q : N → ℝ) :
    Securities (Option N) N := by
  classical
  exact ⟨T.predecessor, fun n _ => n = none, fun n s => if n = none then q s else 0,
    fun n s => if n = some s then 1 else 0⟩

/-- On a tree rooted at `none`, every other contingency has an immediate predecessor. -/
theorem fullClaims_predecessor (T : EventTree (Option N)) (hr : T.root = none) (n : N) :
    ∃ p, T.predecessor (some n) = some p := by
  cases hp : T.predecessor (some n) with
  | none =>
    have he := (T.root_unique (some n) hp).trans hr
    cases he
  | some p => exact ⟨p, rfl⟩

/-- An initially chosen contingent-claim position can be carried unchanged through the tree. -/
theorem fullClaims_constant_legitimate (T : EventTree (Option N)) (hr : T.root = none)
    (q v : N → ℝ) : Legitimate (fullClaims T q) (fun _ => v) := by
  intro n s hn
  cases n with
  | none => exact (hn rfl).elim
  | some n =>
    obtain ⟨p, hp⟩ := fullClaims_predecessor T hr n
    simp [inherited, fullClaims, hp]

/-- Since all trading occurs initially, every legitimate claim holding equals its root holding. -/
theorem fullClaims_holdings (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} {y : Option N → N → ℝ} (hy : Legitimate (fullClaims T q) y)
    (n : Option N) (s : N) : y n s = y none s := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      rw [(T.root_unique n hp).trans hr]
    | some p =>
      have hn : n ≠ none := by
        intro he
        have hroot : T.predecessor none = none := hr ▸ T.root_predecessor
        rw [he, hroot] at hp
        cases hp
      have he := hy n s hn
      change y n s = (T.predecessor n).elim 0 (fun m => y m s) at he
      rw [he]
      simp only [hp, Option.elim_some]
      exact ih p (T.earlier n p hp)

variable [Fintype N]

/-- The root pays the sum of claim purchase costs; each later contingency receives its claim. -/
theorem fullClaims_transfer (T : EventTree (Option N)) (hr : T.root = none)
    (q v : N → ℝ) (n : Option N) :
    transfer (fullClaims T q) (fun _ => v) n = n.elim (-(q ⬝ᵥ v)) v := by
  classical
  cases n with
  | none =>
    have hp : T.predecessor none = none := hr ▸ T.root_predecessor
    simp [transfer, fullClaims, inherited, hp, dotProduct, Finset.sum_neg_distrib]
  | some n =>
    obtain ⟨p, hp⟩ := fullClaims_predecessor T hr n
    simp [transfer, fullClaims, inherited, hp]

/-- General dynamic-security budgets specialize to exactly the two financial-claims budgets. -/
theorem fullClaims_feasible_iff {K : Type*} [Fintype K]
    (T : EventTree (Option N)) (hr : T.root = none) (q : N → ℝ)
    (r e x : Option N → K → ℝ) (v : N → ℝ) :
    FeasiblePlan (fullClaims T q) r e x (fun _ => v) ↔ CashClaimsBudget r q e x v := by
  constructor
  · rintro ⟨_, hx, hb⟩
    refine ⟨hx, ?_, fun n => ?_⟩
    · have h := hb none
      rw [fullClaims_transfer T hr] at h
      dsimp at h
      linarith
    · simpa only [fullClaims_transfer T hr, Option.elim_some] using hb (some n)
  · rintro ⟨hx, hb, hf⟩
    refine ⟨fullClaims_constant_legitimate T hr q v, hx, fun n => ?_⟩
    rw [fullClaims_transfer T hr]
    cases n with
    | none => dsimp; linarith
    | some n => exact hf n

/-- One unit of a named claim gives its exact negative root cost and unit future payoff. -/
theorem fullClaims_unit_transfer [DecidableEq N] (T : EventTree (Option N))
    (hr : T.root = none) (q : N → ℝ) (s : N) :
    transfer (fullClaims T q) (fun _ => Pi.single s 1) =
      Pi.single none (-q s) + Pi.single (some s) 1 := by
  funext n
  cases n <;> simp [fullClaims_transfer T hr, dotProduct, Pi.single_apply, eq_comm]

/-- Positive claim quotes give a strictly positive pricing vector with root coordinate one. -/
theorem fullClaims_pricing (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hq : ∀ s, 0 < q s) :
    (Option.elim' 1 q) ∈ PricingVectors (transferSpace (fullClaims T q)) := by
  constructor
  · intro n
    cases n with
    | none => exact zero_lt_one
    | some n => exact hq n
  · intro ξ hξ
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ _).mp hξ
    have he : y = fun _ => y none := by
      funext n s
      exact fullClaims_holdings T hr hy n s
    rw [he]
    simp [dotProduct, Fintype.sum_option, fullClaims_transfer T hr]

/-- Viability forces every full contingent-claim quote to be strictly positive. -/
theorem fullClaims_price_positive (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (fullClaims T q)) (s : N) : 0 < q s := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  have hm : Pi.single none (-q s) + Pi.single (some s) 1 ∈
      transferSpace (fullClaims T q) := by
    exact (mem_transferSpace _ _).mpr ⟨fun _ => Pi.single s 1,
      fullClaims_constant_legitimate T hr q _, fullClaims_unit_transfer T hr q s⟩
  have hz := hπ.2 _ hm
  simp [dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply] at hz
  nlinarith [hπ.1 none, hπ.1 (some s)]

/-- Full contingent claims are viable exactly at strictly positive root prices. -/
theorem fullClaims_viable_iff (T : EventTree (Option N)) (hr : T.root = none) (q : N → ℝ) :
    Viable (fullClaims T q) ↔ ∀ s, 0 < q s := by
  exact ⟨fun hv => fullClaims_price_positive T hr hv,
    fun hq => viable_of_pricing (fullClaims_pricing T hr hq)⟩

/-- The full contingent-claim structure on p. 413 is complete at every viable price vector. -/
theorem fullClaims_complete (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (fullClaims T q)) :
    Module.finrank ℝ (transferSpace (fullClaims T q)) = Fintype.card (Option N) - 1 := by
  classical
  apply (lemma_16_10 hv none).mpr
  intro n hn
  cases n with
  | none => exact (hn rfl).elim
  | some s =>
    refine ⟨-q s, neg_neg_of_pos (fullClaims_price_positive T hr hv s), ?_⟩
    exact (mem_transferSpace _ _).mpr ⟨fun _ => Pi.single s 1,
      fullClaims_constant_legitimate T hr q _, fullClaims_unit_transfer T hr q s⟩

variable {K H : Type*} [Fintype K] [Fintype H]

/-- A general EPPPE in full contingent claims is exactly a monetary-claims equilibrium
after recording each consumer's root holdings. -/
theorem fullClaims_to_cashClaims (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ}
    {y : H → Option N → N → ℝ} (he : EPPPE (fullClaims T q) u e r x y)
    (hq : ∀ s, 0 ≤ q s) : CashClaimsEquilibrium u e r q x (fun h => y h none) := by
  refine ⟨he.spot_nonnegative, hq, ?_, ?_, he.goods_clearing,
    fun s => he.securities_clearing none s⟩
  · intro h
    apply (fullClaims_feasible_iff T hr q r (e h) (x h) (y h none)).mp
    have hy : y h = fun _ => y h none := by
      funext n s
      exact fullClaims_holdings T hr (he.feasible h).1 n s
    rw [← hy]
    exact he.feasible h
  · intro h z v hv
    exact he.optimal h z (fun _ => v) ((fullClaims_feasible_iff T hr q r (e h) z v).mpr hv)

/-- A monetary-claims equilibrium gives a full EPPPE by carrying the root portfolios unchanged. -/
theorem cashClaims_to_fullClaims (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {y : H → N → ℝ}
    (he : CashClaimsEquilibrium u e r q x y) :
    EPPPE (fullClaims T q) u e r x (fun h _ => y h) := by
  refine ⟨he.spot_nonnegative, fun h => (fullClaims_feasible_iff T hr q r _ _ _).mpr
    (he.feasible h), ?_, he.goods_clearing, fun _ s => he.claims_clearing s⟩
  intro h z v hv
  have hy : v = fun _ => v none := by
    funext n s
    exact fullClaims_holdings T hr hv.1 n s
  rw [hy] at hv
  exact he.optimal h z (v none) ((fullClaims_feasible_iff T hr q r (e h) z _).mp hv)

/-- **Problem 16.12, EPPPE formulation:** arbitrary positive claim prices preserve the
consumption allocation in the full general-security model on the original event tree. -/
theorem problem_16_12_epppe (T : EventTree (Option N)) (hr : T.root = none)
    {q q' : N → ℝ} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ}
    {y : H → Option N → N → ℝ} (he : EPPPE (fullClaims T q) u e r x y)
    (hu : RegularConsumers u) (hq' : ∀ s, 0 < q' s) :
    ∃ (r' : Option N → K → ℝ) (y' : H → Option N → N → ℝ),
      EPPPE (fullClaims T q') u e r' x y' := by
  have hv := (proposition_16_8b (fullClaims T q)).1.mpr (epppe_noArbitrage he hu.2)
  have hq := fullClaims_price_positive T hr hv
  have hc := fullClaims_to_cashClaims T hr he (fun s => (hq s).le)
  exact ⟨_, _, cashClaims_to_fullClaims T hr (problem_16_12 hc hu hq')⟩

end Kreps.TimeAndUncertainty
