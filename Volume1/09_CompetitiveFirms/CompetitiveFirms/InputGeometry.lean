/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.CostRegularity

/-!
# Geometry of input requirements

Kreps, Proposition 9.23, p. 224. Output and input coordinates are represented as
an ordered pair. Negating the input coordinate gives the book's signed netput vector;
unused coordinates are omitted. Requirements are defined on the entire output space,
with empty fibers at infeasible outputs, as permitted on p. 224. This ambient-domain
convention is necessary for the closed-graph equivalence in part e.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

variable {m n : ℕ}

/-- The nonnegative output-input graph, before signing inputs as negative netputs. -/
def InputGraph (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := {yx | yx.2 ∈ V yx.1}

/-- The same production possibilities with inputs signed as negative netputs. -/
def SignedInputGraph (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := {yz | -yz.2 ∈ V yz.1}

/-- The feasible output set is the domain of the input-requirement correspondence. -/
def FeasibleOutputs (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Set (Fin m → ℝ) :=
  {y | (V y).Nonempty}

/-- The book's nonnegative output domain, including empty fibers outside it. -/
def NonnegativeOutputs (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∀ y, (V y).Nonempty → 0 ≤ y

/-- Restricted disposal means that feasible outputs may decrease and required inputs increase. -/
def InputDisposal (V : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∀ y x, x ∈ V y → ∀ y' x', 0 ≤ y' → y' ≤ y → x ≤ x' → x' ∈ V y'

/-- Proposition 9.23a: no nonzero nonnegative signed netput is feasible exactly when
no positive output vector can be produced using zero inputs. -/
theorem proposition_9_23_a {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) :
    (∀ z ∈ SignedInputGraph V, 0 ≤ z → z = 0) ↔
      ∀ y : Fin m → ℝ, 0 ≤ y → y ≠ 0 → (0 : Fin n → ℝ) ∉ V y := by
  constructor
  · intro h y hy hne hzero
    have hz : (y, (0 : Fin n → ℝ)) ∈ SignedInputGraph V := by
      simpa only [SignedInputGraph, Set.mem_ofPred_eq, neg_zero] using hzero
    have heq := congrArg Prod.fst (h _ hz ⟨hy, le_rfl⟩)
    exact hne heq
  · intro h z hz hz0
    have hin : 0 ≤ -z.2 := hV z.1 hz
    have hz2 : z.2 = 0 := le_antisymm (neg_nonneg.mp hin) hz0.2
    have hz1 : z.1 = 0 := by
      by_contra hn
      exact h z.1 hz0.1 hn (by simpa only [SignedInputGraph, Set.mem_ofPred_eq, hz2,
        neg_zero] using hz)
    exact Prod.ext hz1 hz2

/-- Proposition 9.23b: the zero netput is feasible exactly when shutdown uses zero inputs. -/
theorem proposition_9_23_b (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    (0 : (Fin m → ℝ) × (Fin n → ℝ)) ∈ SignedInputGraph V ↔
      0 ∈ FeasibleOutputs V ∧ (0 : Fin n → ℝ) ∈ V 0 := by
  change -(0 : Fin n → ℝ) ∈ V 0 ↔ _
  rw [neg_zero]
  exact ⟨fun h => ⟨⟨0, h⟩, h⟩, And.right⟩

/-- Proposition 9.23c: disposal is equivalent to downward feasible outputs,
comprehensive input fibers, and nesting on the feasible output domain. -/
theorem proposition_9_23_c {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hY : NonnegativeOutputs V) : InputDisposal V ↔
      (∀ y ∈ FeasibleOutputs V, ∀ y', 0 ≤ y' → y' ≤ y → y' ∈ FeasibleOutputs V) ∧
      (∀ y, ∀ x ∈ V y, ∀ x', x ≤ x' → x' ∈ V y) ∧
      (∀ y ∈ FeasibleOutputs V, ∀ y' ∈ FeasibleOutputs V, y' ≤ y → V y ⊆ V y') := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro y ⟨x, hx⟩ y' hy' hyy
      exact ⟨x, h y x hx y' x hy' hyy le_rfl⟩
    · intro y x hx x' hxx
      exact h y x hx y x' (hY y ⟨x, hx⟩) le_rfl hxx
    · intro y _ y' hy' hyy x hx
      exact h y x hx y' x (hY y' hy') hyy le_rfl
  · rintro ⟨hdown, hup, hnest⟩ y x hx y' x' hy' hyy hxx
    have hy : y ∈ FeasibleOutputs V := ⟨x, hx⟩
    exact hup y' x (hnest y hy y' (hdown y hy y' hy' hyy) hyy hx) x' hxx

/-- Proposition 9.23d: convexity of the joint graph includes the way fibers fit together. -/
theorem proposition_9_23_d (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Convex ℝ (InputGraph V) ↔ Convex ℝ (FeasibleOutputs V) ∧
      ∀ y y' x x', x ∈ V y → x' ∈ V y' → ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • x' ∈ V (a • y + b • y') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro y ⟨x, hx⟩ y' ⟨x', hx'⟩ a b ha hb hab
      exact ⟨a • x + b • x', h (x := (y, x)) (y := (y', x')) hx hx' ha hb hab⟩
    · intro y y' x x' hx hx' a b ha hb hab
      exact h (x := (y, x)) (y := (y', x')) hx hx' ha hb hab
  · rintro ⟨_, h⟩ z hz w hw a b ha hb hab
    exact h z.1 w.1 z.2 w.2 hz hw a b ha hb hab

/-- A convex production graph has convex input-requirement fibers. -/
theorem proposition_9_23_d_fibers {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hc : Convex ℝ (InputGraph V)) (y : Fin m → ℝ) : Convex ℝ (V y) := by
  intro x hx x' hx' a b ha hb hab
  have h := (proposition_9_23_d V).mp hc |>.2 y y x x' hx hx' a b ha hb hab
  simpa only [← add_smul, hab, one_smul] using h

/-- Signing the input coordinates preserves convexity. -/
theorem inputGraph_convex_iff_signed (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    Convex ℝ (InputGraph V) ↔ Convex ℝ (SignedInputGraph V) := by
  constructor
  · intro h z hz w hw a b ha hb hab
    have hh := h (x := (z.1, -z.2)) (y := (w.1, -w.2)) hz hw ha hb hab
    simpa only [InputGraph, SignedInputGraph, Set.mem_ofPred_eq, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_neg, neg_add_rev, add_comm] using hh
  · intro h z hz w hw a b ha hb hab
    have hz' : (z.1, -z.2) ∈ SignedInputGraph V := by simpa [SignedInputGraph, InputGraph] using hz
    have hw' : (w.1, -w.2) ∈ SignedInputGraph V := by simpa [SignedInputGraph, InputGraph] using hw
    have hh := h hz' hw' ha hb hab
    simpa only [InputGraph, SignedInputGraph, Set.mem_ofPred_eq, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_neg, neg_add_rev, neg_neg,
      add_comm] using hh

/-- Proposition 9.23e: the sequential upper condition is exactly ambient graph closedness. -/
theorem proposition_9_23_e (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    SequentialUpper V ↔ IsClosed (InputGraph V) := by
  constructor
  · intro h
    apply isSeqClosed_iff_isClosed.mp
    intro z z₀ hz ht
    exact h (fun j => (z j).1) (fun j => (z j).2) z₀.1 z₀.2
      (continuous_fst.continuousAt.tendsto.comp ht)
      (continuous_snd.continuousAt.tendsto.comp ht) hz
  · intro h y x y₀ x₀ hy hx hm
    exact h.mem_of_tendsto (hy.prodMk_nhds hx) (Eventually.of_forall hm)

/-- Signing the input coordinates preserves closedness. -/
theorem inputGraph_closed_iff_signed (V : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    IsClosed (InputGraph V) ↔ IsClosed (SignedInputGraph V) := by
  have hc : Continuous (fun z : (Fin m → ℝ) × (Fin n → ℝ) => (z.1, -z.2)) := by fun_prop
  constructor
  · intro h
    exact h.preimage hc
  · intro h
    simpa only [SignedInputGraph, InputGraph, Set.preimage_ofPred_eq, neg_neg] using h.preimage hc

/-- Proposition 9.23e's corollary: closed production possibilities give closed fibers. -/
theorem proposition_9_23_e_fibers {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hc : IsClosed (SignedInputGraph V)) (y : Fin m → ℝ) : IsClosed (V y) :=
  ((proposition_9_23_e V).mpr ((inputGraph_closed_iff_signed V).mpr hc)).isClosed y

end Kreps.CompetitiveFirms
