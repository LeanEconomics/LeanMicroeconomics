/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two-type incentive program in rents and outputs

Laffont and Martimort, Sections 2.4-2.7 (pp. 44-54), in a form that every two-type screening
problem of the book reuses. There are two types: `e` (efficient, probability `ν`) and `i`
(inefficient, probability `1 - ν`). In the procurement model these are the book's `θ̲` and `θ̄`
(written `θL < θH` in this project); in the pricing applications of Section 2.16 the efficient type
is the high-valuation buyer.

A program is given by the set `X` of possible outputs (any type `Q`: numbers, vectors, lotteries),
the social surplus functions `We`, `Wi` of the two types, and `Φ(q)`, the extra utility that type
`e` gets over type `i` from any contract with output `q` (`Φ(q) = Δθ q` in the basic model). A
contract is written in rents and outputs, `(Ue, qe, Ui, qi)`.

* `Program.IC`, `Program.Feasible`: the incentive constraints (2.20), (2.21), and incentive
  feasibility for an arbitrary participation condition `A` on the two rents; `exPost`, `exAnte` are
  the conditions of the book.
* `IsBest F J K`: `K` satisfies `F` and maximises `J` among everything that satisfies `F`.
  `Program.IsOptimal A K` is optimality among **all** incentive-feasible contracts.
* `Program.implementable_iff`: outputs are implementable iff `Φ(qi) ≤ Φ(qe)` ((2.15), (2.59)).
* `Program.optimal_outside_iff`: with reservation utilities `ue`, `ui` that may depend on the
  type, the optimal contracts are exactly those with the minimal rents `max ue (ui + Φ(qi))`,
  `max ui (ue - Φ(qe))` whose outputs maximise the resulting reduced objective over implementable
  pairs. No assumption on the functions is used.
* `Program.optimal_common_iff`: if the inefficient type's participation constraint is the relevant
  one, the rents are `Ui = ui`, `Ue = ui + Φ(qi)` ((2.24), (2.25)).
* `Program.pair_max_iff`, `Program.optimal_iff`: under private values (`We = Wi + k Φ`), the pair
  constraint is automatically satisfied: the optimal contracts are exactly those in which `qe`
  maximises `We`, `qi` maximises the virtual surplus `(1 - ν) Wi - ν Φ`, `Ui = ui` and
  `Ue = ui + Φ(qi)`. This is the general form of Propositions 2.1 and 2.3, for any output space and
  without a single-crossing or concavity assumption.
* `Program.optimal_exAnte_iff`: the same with the ex ante participation constraint (2.60).
* `Menu`: contracts in transfers, and the change of variables `Menu.toRent`.
-/

namespace Incentives.RentExtraction

/-- `K` satisfies the constraint `F` and maximises `J` among all elements that satisfy `F`. -/
def IsBest {α : Type*} (F : α → Prop) (J : α → ℝ) (K : α) : Prop := F K ∧ ∀ K', F K' → J K' ≤ J K

/-- The data of a two-type screening program over outputs of type `Q`: possible outputs `X`, the
social surplus `We`, `Wi` with the efficient and the inefficient type, the utility difference `Φ`
between the types, and the probability `ν` of the efficient type. -/
structure Program (Q : Type*) where
  X : Set Q
  We : Q → ℝ
  Wi : Q → ℝ
  Φ : Q → ℝ
  ν : ℝ

/-- A menu of contracts in information rents and outputs, `{(Ue, qe), (Ui, qi)}`. -/
structure RentContract (Q : Type*) where
  Ue : ℝ
  qe : Q
  Ui : ℝ
  qi : Q

/-- A menu of contracts in transfers and outputs, `{(te, qe), (ti, qi)}`. -/
structure Menu (Q : Type*) where
  te : ℝ
  qe : Q
  ti : ℝ
  qi : Q

/-- The ex post (interim) participation constraints with reservation utilities `ue`, `ui`. -/
def exPost (ue ui : ℝ) : ℝ → ℝ → Prop := fun Ue Ui => ue ≤ Ue ∧ ui ≤ Ui

/-- The ex ante participation constraint of a risk-neutral agent, (2.60). -/
def exAnte (ν u0 : ℝ) : ℝ → ℝ → Prop := fun Ue Ui => u0 ≤ ν * Ue + (1 - ν) * Ui

namespace Program

variable {Q : Type*} (P : Program Q)

/-- The principal's expected payoff (2.19): expected social surplus minus the expected rent. -/
def payoff (K : RentContract Q) : ℝ :=
  P.ν * (P.We K.qe - K.Ue) + (1 - P.ν) * (P.Wi K.qi - K.Ui)

/-- The incentive constraints (2.20) and (2.21) in rents and outputs. -/
def IC (K : RentContract Q) : Prop := K.Ui + P.Φ K.qi ≤ K.Ue ∧ K.Ue - P.Φ K.qe ≤ K.Ui

/-- Incentive feasibility for a participation condition `A` on the pair of rents. -/
def Feasible (A : ℝ → ℝ → Prop) (K : RentContract Q) : Prop :=
  (K.qe ∈ P.X ∧ K.qi ∈ P.X) ∧ P.IC K ∧ A K.Ue K.Ui

/-- An optimal contract: it maximises the principal's payoff among all incentive-feasible
contracts. -/
def IsOptimal (A : ℝ → ℝ → Prop) (K : RentContract Q) : Prop := IsBest (P.Feasible A) P.payoff K

/-- The virtual surplus of the inefficient type's output, `(1 - ν) Wi(q) - w Φ(q)`, when a unit of
the efficient type's rent has weight `w` (`w = ν` in the book). -/
def virtualWith (w : ℝ) (q : Q) : ℝ := (1 - P.ν) * P.Wi q - w * P.Φ q

/-- The virtual surplus `(1 - ν) Wi(q) - ν Φ(q)` of the reduced program (P'), p. 50. -/
def virtual (q : Q) : ℝ := P.virtualWith P.ν q

/-- `q ∈ X` maximises `J` over the possible outputs. -/
def ArgMax (J : Q → ℝ) (q : Q) : Prop := q ∈ P.X ∧ ∀ x ∈ P.X, J x ≤ J q

/-- The output pair `(x, y)` maximises `J` over the implementable pairs `Φ(y) ≤ Φ(x)`. -/
def PairMax (J : Q → Q → ℝ) (x y : Q) : Prop :=
  (x ∈ P.X ∧ y ∈ P.X ∧ P.Φ y ≤ P.Φ x) ∧
    ∀ x' ∈ P.X, ∀ y' ∈ P.X, P.Φ y' ≤ P.Φ x' → J x' y' ≤ J x y

/-- Private values: the surplus with the efficient type is the surplus with the inefficient type
plus `k Φ` for a constant `k ≥ 0`. In the book `k = 1`: the gross surplus does not depend on the
type, and `Φ` is the cost difference. (`k ≠ 1` occurs when rents have a weight, Section 2.16.1.) -/
def PrivateValues (k : ℝ) : Prop := 0 ≤ k ∧ ∀ q ∈ P.X, P.We q = P.Wi q + k * P.Φ q

variable {P}

/-- Adding the incentive constraints: `Φ(qi) ≤ Φ(qe)`, the general form of (2.15) and (2.59). -/
theorem IC.monotone {K : RentContract Q} (h : P.IC K) : P.Φ K.qi ≤ P.Φ K.qe := by
  obtain ⟨h1, h2⟩ := h; linarith

/-- Outputs are implementable, that is, part of some incentive-compatible contract, iff
`Φ(qi) ≤ Φ(qe)`. -/
theorem implementable_iff {x y : Q} : (∃ Ue Ui, P.IC ⟨Ue, x, Ui, y⟩) ↔ P.Φ y ≤ P.Φ x := by
  constructor
  · rintro ⟨Ue, Ui, h⟩; exact h.monotone
  · intro h; exact ⟨P.Φ y, 0, by simp, by simpa using h⟩

/-- The smallest rents that satisfy incentive compatibility and reservation utilities `ue`, `ui`,
given implementable outputs. -/
theorem minRent {ue ui : ℝ} {K : RentContract Q} (h : P.Feasible (exPost ue ui) K) :
    max ue (ui + P.Φ K.qi) ≤ K.Ue ∧ max ui (ue - P.Φ K.qe) ≤ K.Ui := by
  obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨max_le h3 (by linarith), max_le h4 (by linarith)⟩

/-- The smallest rents of `minRent` are themselves incentive feasible. -/
theorem minRent_feasible {ue ui : ℝ} {x y : Q} (hx : x ∈ P.X) (hy : y ∈ P.X)
    (hxy : P.Φ y ≤ P.Φ x) :
    P.Feasible (exPost ue ui) ⟨max ue (ui + P.Φ y), x, max ui (ue - P.Φ x), y⟩ := by
  refine ⟨⟨hx, hy⟩, ⟨?_, ?_⟩, le_max_left _ _, le_max_left _ _⟩
  · simp only
    rcases le_total ui (ue - P.Φ x) with h | h
    · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_left _ _)
    · rw [max_eq_left h]; exact le_max_right _ _
  · simp only
    rcases le_total ue (ui + P.Φ y) with h | h
    · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_left _ _)
    · rw [max_eq_left h]; exact le_max_right _ _

/-- The reduced objective over outputs when reservation utilities `ue`, `ui` may depend on the
type. -/
def reduced (P : Program Q) (ue ui : ℝ) (x y : Q) : ℝ :=
  P.ν * (P.We x - max ue (ui + P.Φ y)) + (1 - P.ν) * (P.Wi y - max ui (ue - P.Φ x))

/-- **The two-type program with type-dependent reservation utilities.** A contract is optimal among
all incentive-feasible contracts iff its rents are the minimal ones and its outputs maximise the
reduced objective over the implementable pairs. No regularity of the functions is needed. -/
theorem optimal_outside_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {ue ui : ℝ} {K : RentContract Q} :
    P.IsOptimal (exPost ue ui) K ↔ P.PairMax (P.reduced ue ui) K.qe K.qi ∧
      K.Ue = max ue (ui + P.Φ K.qi) ∧ K.Ui = max ui (ue - P.Φ K.qe) := by
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨m1, m2⟩ := minRent hf
    have hown := hmax _ (minRent_feasible (ue := ue) (ui := ui) hf.1.1 hf.1.2 hf.2.1.monotone)
    simp only [payoff] at hown
    have hUe : K.Ue = max ue (ui + P.Φ K.qi) := by
      refine le_antisymm ?_ m1
      by_contra hc
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) h0,
        mul_le_mul_of_nonneg_left m2 (sub_pos.2 h1).le]
    have hUi : K.Ui = max ui (ue - P.Φ K.qe) := by
      refine le_antisymm ?_ m2
      by_contra hc
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) (sub_pos.2 h1),
        mul_le_mul_of_nonneg_left m1 h0.le]
    refine ⟨⟨⟨hf.1.1, hf.1.2, hf.2.1.monotone⟩, fun x hx y hy hxy => ?_⟩, hUe, hUi⟩
    have := hmax _ (minRent_feasible (ue := ue) (ui := ui) hx hy hxy)
    simp only [payoff] at this
    rw [hUe, hUi] at this
    exact this
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hUe, hUi⟩
    obtain ⟨Ue, x, Ui, y⟩ := K
    simp only at hx hy hxy hUe hUi hmax
    subst hUe; subst hUi
    refine ⟨minRent_feasible hx hy hxy, fun K' hK' => ?_⟩
    obtain ⟨m1, m2⟩ := minRent hK'
    have h3 := hmax _ hK'.1.1 _ hK'.1.2 hK'.2.1.monotone
    simp only [reduced, payoff] at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_left m2 (sub_pos.2 h1).le, mul_le_mul_of_nonneg_left m1 h0.le]

/-- **The relevant constraints** ((2.24), (2.25); p. 50). If the efficient type's reservation
utility never exceeds what he gets by mimicking (`ue ≤ ui + Φ(q)` on `X`; with equal reservation
utilities this is `Φ ≥ 0`), a contract is optimal iff `Ui = ui`, `Ue = ui + Φ(qi)`, and the outputs
maximise `ν We(qe) + [(1 - ν) Wi(qi) - ν Φ(qi)]` over the implementable pairs. Private values are
not assumed. -/
theorem optimal_common_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {ue ui : ℝ}
    (hdom : ∀ q ∈ P.X, ue ≤ ui + P.Φ q) {K : RentContract Q} :
    P.IsOptimal (exPost ue ui) K ↔
      P.PairMax (fun x y => P.ν * P.We x + P.virtual y) K.qe K.qi ∧
        K.Ue = ui + P.Φ K.qi ∧ K.Ui = ui := by
  have hred : ∀ x ∈ P.X, ∀ y ∈ P.X, P.reduced ue ui x y = P.ν * P.We x + P.virtual y - ui := by
    intro x hx y hy
    unfold reduced virtual virtualWith
    rw [max_eq_right (hdom y hy), max_eq_left (by linarith [hdom x hx])]
    ring
  rw [optimal_outside_iff h0 h1]
  constructor
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hUe, hUi⟩
    rw [max_eq_right (hdom _ hy)] at hUe
    rw [max_eq_left (by linarith [hdom _ hx])] at hUi
    refine ⟨⟨⟨hx, hy, hxy⟩, fun x' hx' y' hy' h => ?_⟩, hUe, hUi⟩
    have := hmax x' hx' y' hy' h
    rw [hred _ hx' _ hy', hred _ hx _ hy] at this
    linarith
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hUe, hUi⟩
    rw [max_eq_right (hdom _ hy), max_eq_left (by linarith [hdom _ hx])]
    refine ⟨⟨⟨hx, hy, hxy⟩, fun x' hx' y' hy' h => ?_⟩, hUe, hUi⟩
    rw [hred _ hx' _ hy', hred _ hx _ hy]
    linarith [hmax x' hx' y' hy' h]

/-- **The neglected incentive constraint is automatic under private values** (pp. 51, 60, 64). If
`x` maximises the surplus with the efficient type and `y` the virtual surplus of the inefficient
type's output, then `Φ(y) ≤ Φ(x)`. This is a revealed-preference argument: it needs neither
single crossing nor concavity, and holds for any output space. -/
theorem argMax_implementable (h1 : P.ν < 1) {k w : ℝ} (hpv : P.PrivateValues k) (hw : 0 ≤ w)
    (hkw : 0 < k + w) {x y : Q} (hx : P.ArgMax P.We x) (hy : P.ArgMax (P.virtualWith w) y) :
    P.Φ y ≤ P.Φ x := by
  have a1 := hx.2 y hy.1
  have a2 := hy.2 x hx.1
  rw [hpv.2 y hy.1, hpv.2 x hx.1] at a1
  unfold virtualWith at a2
  by_contra hc
  have hν : 0 < 1 - P.ν := sub_pos.2 h1
  have hc' : 0 < P.Φ y - P.Φ x := sub_pos.2 (not_le.1 hc)
  have b1 := mul_le_mul_of_nonneg_left a1 hν.le
  have b2 : 0 < (k * (1 - P.ν) + w) * (P.Φ y - P.Φ x) := by
    refine mul_pos ?_ hc'
    rcases hpv.1.lt_or_eq with hk | hk
    · have := mul_pos hk hν; linarith
    · rw [← hk] at hkw ⊢; linarith
  nlinarith

/-- **Separation of the reduced program under private values.** A pair maximises
`ν We(x) + [(1 - ν) Wi(y) - w Φ(y)]` over the implementable pairs iff `x` maximises `We` and `y`
maximises `(1 - ν) Wi - w Φ`, each over all of `X`. -/
theorem pair_max_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {k w : ℝ} (hpv : P.PrivateValues k)
    (hw : 0 ≤ w) (hkw : 0 < k + w) {a b : Q} :
    P.PairMax (fun x y => P.ν * P.We x + P.virtualWith w y) a b ↔
      P.ArgMax P.We a ∧ P.ArgMax (P.virtualWith w) b := by
  have hν : 0 < 1 - P.ν := sub_pos.2 h1
  constructor
  · rintro ⟨⟨ha, hb, hab⟩, hmax⟩
    have hA : P.ArgMax P.We a := by
      refine ⟨ha, fun x hx => ?_⟩
      by_contra hc
      rw [not_le] at hc
      rcases le_or_gt (P.Φ b) (P.Φ x) with hle | hlt
      · have := hmax x hx b hb hle
        nlinarith [mul_lt_mul_of_pos_left hc h0]
      · have h2 := hmax b hb b hb le_rfl
        have h3 : P.We b ≤ P.We a := by
          by_contra h4
          nlinarith [mul_lt_mul_of_pos_left (not_le.1 h4) h0]
        have h5 := hmax a ha x hx (hlt.le.trans hab)
        have h6 : P.We b < P.We x := h3.trans_lt hc
        rw [hpv.2 b hb, hpv.2 x hx] at h6
        unfold virtualWith at h5
        have h7 : P.Wi b < P.Wi x := by nlinarith [mul_nonneg hpv.1 (sub_pos.2 hlt).le]
        nlinarith [mul_lt_mul_of_pos_left h7 hν, mul_nonneg hw (sub_pos.2 hlt).le]
    refine ⟨hA, hb, fun y hy => ?_⟩
    by_contra hc
    rw [not_le] at hc
    rcases le_or_gt (P.Φ y) (P.Φ a) with hle | hlt
    · have := hmax a ha y hy hle
      simp only at this; linarith
    · have h2 := hmax a ha a ha le_rfl
      have h3 := hA.2 y hy
      rw [hpv.2 y hy, hpv.2 a ha] at h3
      have h4 : P.Wi y ≤ P.Wi a := by nlinarith [mul_nonneg hpv.1 (sub_pos.2 hlt).le]
      unfold virtualWith at hc h2
      nlinarith [mul_le_mul_of_nonneg_left h4 hν.le, mul_nonneg hw (sub_pos.2 hlt).le]
  · rintro ⟨hA, hB⟩
    refine ⟨⟨hA.1, hB.1, argMax_implementable h1 hpv hw hkw hA hB⟩, fun x hx y hy _ => ?_⟩
    have := mul_le_mul_of_nonneg_left (hA.2 x hx) h0.le
    have := hB.2 y hy
    simp only; linarith

/-- **The optimal two-type contract** (general form of Propositions 2.1 and 2.3). Under private
values, and when the inefficient type's participation constraint is the relevant one, a contract is
optimal among all incentive-feasible contracts iff

* the efficient type's output maximises his surplus (no distortion),
* the inefficient type's output maximises the virtual surplus `(1 - ν) Wi - ν Φ`,
* the inefficient type gets his reservation utility and the efficient type the rent `Φ(qi)` on
  top of it.

Existence and uniqueness reduce to those of the two unconstrained maximisers. -/
theorem optimal_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {k ue ui : ℝ} (hpv : P.PrivateValues k)
    (hdom : ∀ q ∈ P.X, ue ≤ ui + P.Φ q) {K : RentContract Q} :
    P.IsOptimal (exPost ue ui) K ↔ P.ArgMax P.We K.qe ∧ P.ArgMax P.virtual K.qi ∧
      K.Ue = ui + P.Φ K.qi ∧ K.Ui = ui := by
  rw [optimal_common_iff h0 h1 hdom]
  have := pair_max_iff (P := P) h0 h1 hpv h0.le (by linarith [hpv.1]) (a := K.qe) (b := K.qi)
  unfold virtual
  rw [this, and_assoc]

/-- With an ex ante participation constraint and a risk-neutral agent, a contract is optimal iff it
is incentive compatible, leaves the agent exactly his ex ante reservation utility, and its outputs
maximise the expected surplus over the implementable pairs. Private values are not assumed. -/
theorem optimal_exAnte_pair_iff {u0 : ℝ} {K : RentContract Q} :
    P.IsOptimal (exAnte P.ν u0) K ↔
      P.PairMax (fun x y => P.ν * P.We x + (1 - P.ν) * P.Wi y) K.qe K.qi ∧ P.IC K ∧
        P.ν * K.Ue + (1 - P.ν) * K.Ui = u0 := by
  have hcand : ∀ x ∈ P.X, ∀ y ∈ P.X, P.Φ y ≤ P.Φ x → P.Feasible (exAnte P.ν u0)
      ⟨u0 + (1 - P.ν) * P.Φ y, x, u0 - P.ν * P.Φ y, y⟩ := by
    intro x hx y hy hxy
    refine ⟨⟨hx, hy⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp only [exAnte]; linarith
  constructor
  · rintro ⟨hf, hmax⟩
    have hprice : P.ν * K.Ue + (1 - P.ν) * K.Ui = u0 := by
      have h := hmax _ (hcand _ hf.1.1 _ hf.1.2 hf.2.1.monotone)
      have h2 := hf.2.2
      simp only [payoff, exAnte] at h h2
      linarith
    refine ⟨⟨⟨hf.1.1, hf.1.2, hf.2.1.monotone⟩, fun x hx y hy hxy => ?_⟩, hf.2.1, hprice⟩
    have h := hmax _ (hcand x hx y hy hxy)
    simp only [payoff] at h ⊢
    linarith
  · rintro ⟨⟨⟨hx, hy, hxy⟩, hmax⟩, hic, hprice⟩
    refine ⟨⟨⟨hx, hy⟩, hic, hprice.ge⟩, fun K' hK' => ?_⟩
    have h := hmax _ hK'.1.1 _ hK'.1.2 hK'.2.1.monotone
    have h2 := hK'.2.2
    simp only [payoff, exAnte] at h h2 ⊢
    linarith

/-- **Ex ante contracting with a risk-neutral agent** (Section 2.12.1), general form. Under private
values the optimal contracts are exactly the incentive-compatible ones with first-best outputs that
leave the agent his ex ante reservation utility. -/
theorem optimal_exAnte_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) {k u0 : ℝ} (hpv : P.PrivateValues k)
    (hk : 0 < k) {K : RentContract Q} :
    P.IsOptimal (exAnte P.ν u0) K ↔ P.ArgMax P.We K.qe ∧ P.ArgMax P.Wi K.qi ∧ P.IC K ∧
      P.ν * K.Ue + (1 - P.ν) * K.Ui = u0 := by
  have hv : ∀ q, P.ArgMax (P.virtualWith 0) q ↔ P.ArgMax P.Wi q := by
    intro q
    refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
    simp only [virtualWith, zero_mul, sub_zero]
    exact mul_le_mul_iff_right₀ (sub_pos.2 h1)
  have h := pair_max_iff (P := P) h0 h1 hpv le_rfl (by linarith) (a := K.qe) (b := K.qi)
  rw [hv] at h
  simp only [virtualWith, zero_mul, sub_zero] at h
  rw [optimal_exAnte_pair_iff, h, and_assoc]

/-- The principal's value of an optimal contract under private values and reservation utility
`ui`. -/
theorem payoff_of_optimal (h0 : 0 < P.ν) (h1 : P.ν < 1) {k ue ui : ℝ} (hpv : P.PrivateValues k)
    (hdom : ∀ q ∈ P.X, ue ≤ ui + P.Φ q) {K : RentContract Q} (hK : P.IsOptimal (exPost ue ui) K) :
    P.payoff K = P.ν * P.We K.qe + P.virtual K.qi - ui := by
  obtain ⟨-, -, hUe, hUi⟩ := (optimal_iff h0 h1 hpv hdom).1 hK
  unfold payoff virtual virtualWith
  rw [hUe, hUi]; ring

end Program

namespace Menu

variable {Q : Type*}

/-- **Change of variables** (p. 48): the menu in rents and outputs, for cost functions `Ce`, `Ci`
of the two types: `Ue = te - Ce(qe)`, `Ui = ti - Ci(qi)`. -/
def toRent (Ce Ci : Q → ℝ) (M : Menu Q) : RentContract Q :=
  ⟨M.te - Ce M.qe, M.qe, M.ti - Ci M.qi, M.qi⟩

/-- The inverse change of variables. -/
def ofRent (Ce Ci : Q → ℝ) (K : RentContract Q) : Menu Q :=
  ⟨K.Ue + Ce K.qe, K.qe, K.Ui + Ci K.qi, K.qi⟩

@[simp] theorem toRent_ofRent (Ce Ci : Q → ℝ) (K : RentContract Q) :
    (ofRent Ce Ci K).toRent Ce Ci = K := by
  obtain ⟨a, b, c, d⟩ := K; simp [toRent, ofRent]

@[simp] theorem ofRent_toRent (Ce Ci : Q → ℝ) (M : Menu Q) :
    ofRent Ce Ci (M.toRent Ce Ci) = M := by
  obtain ⟨a, b, c, d⟩ := M; simp [toRent, ofRent]

/-- Incentive compatibility in transfers: each type weakly prefers his own contract. -/
def IncentiveCompatible (Ce Ci : Q → ℝ) (M : Menu Q) : Prop :=
  M.ti - Ce M.qi ≤ M.te - Ce M.qe ∧ M.te - Ci M.qe ≤ M.ti - Ci M.qi

/-- The principal's expected payoff `ν (Se(qe) - te) + (1 - ν)(Si(qi) - ti)`. -/
def payoff (Se Si : Q → ℝ) (ν : ℝ) (M : Menu Q) : ℝ :=
  ν * (Se M.qe - M.te) + (1 - ν) * (Si M.qi - M.ti)

/-- The program in rents and outputs of a model with gross surplus `Se`, `Si` and costs `Ce`,
`Ci`. -/
def program (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) : Program Q :=
  ⟨X, fun q => Se q - Ce q, fun q => Si q - Ci q, fun q => Ci q - Ce q, ν⟩

/-- The incentive constraints in transfers are (2.20), (2.21) in rents. -/
theorem incentiveCompatible_iff (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (M : Menu Q) :
    M.IncentiveCompatible Ce Ci ↔ (program X Se Si Ce Ci ν).IC (M.toRent Ce Ci) := by
  unfold IncentiveCompatible Program.IC toRent program
  simp only
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The payoff in transfers is the payoff (2.19) in rents. -/
theorem payoff_eq (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (M : Menu Q) :
    M.payoff Se Si ν = (program X Se Si Ce Ci ν).payoff (M.toRent Ce Ci) := by
  unfold payoff Program.payoff toRent program
  simp only
  ring

/-- Incentive feasibility of a menu in transfers, for a participation condition `A` on the two
utility levels. -/
def Feasible (X : Set Q) (Ce Ci : Q → ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) : Prop :=
  (M.qe ∈ X ∧ M.qi ∈ X) ∧ M.IncentiveCompatible Ce Ci ∧ A (M.te - Ce M.qe) (M.ti - Ci M.qi)

/-- Optimality of a menu among all incentive-feasible menus. -/
def IsOptimal (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) : Prop :=
  IsBest (Feasible X Ce Ci A) (payoff Se Si ν) M

/-- The change of variables preserves incentive feasibility. -/
theorem feasible_iff (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) :
    M.Feasible X Ce Ci A ↔ (program X Se Si Ce Ci ν).Feasible A (M.toRent Ce Ci) := by
  unfold Feasible Program.Feasible
  rw [incentiveCompatible_iff X Se Si Ce Ci ν]
  rfl

/-- **The change of variables is without loss** (p. 48): a menu in transfers is optimal iff the
corresponding contract in rents and outputs is. -/
theorem isOptimal_iff (X : Set Q) (Se Si Ce Ci : Q → ℝ) (ν : ℝ) (A : ℝ → ℝ → Prop) (M : Menu Q) :
    M.IsOptimal X Se Si Ce Ci ν A ↔
      (program X Se Si Ce Ci ν).IsOptimal A (M.toRent Ce Ci) := by
  unfold IsOptimal Program.IsOptimal IsBest
  rw [← feasible_iff]
  refine and_congr_right fun _ => ⟨fun h K hK => ?_, fun h M' hM' => ?_⟩
  · have hf : (ofRent Ce Ci K).Feasible X Ce Ci A := by
      rw [feasible_iff X Se Si Ce Ci ν, toRent_ofRent]; exact hK
    have := h _ hf
    rwa [payoff_eq X Se Si Ce Ci, payoff_eq X Se Si Ce Ci, toRent_ofRent] at this
  · rw [payoff_eq X Se Si Ce Ci, payoff_eq X Se Si Ce Ci]
    exact h _ ((feasible_iff X Se Si Ce Ci ν A M').1 hM')

end Menu

end Incentives.RentExtraction
