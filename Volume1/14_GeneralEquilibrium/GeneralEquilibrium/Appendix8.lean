/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.FixedPoint.Kakutani
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals

/-!
# Fixed-point theory: Appendix 8

Kreps I, pp. 535–542. Brouwer and Kakutani are proved through attributed local copies of
LeanEconomics' analytic proofs. Banach is Mathlib's contraction theorem. Tarski and Zhou are
proved directly with the book's order completeness hypotheses. See the appendix inventory for
the remaining rational-interval construction. Nadler is proved in `Nadler.lean`.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped NNReal

/-- Proposition A8.1: the interval fixed-point theorem, by the intermediate value theorem. -/
theorem proposition_A8_1 {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hm : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = x := by
  have hφ : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0 := hm (Set.left_mem_Icc.mpr zero_le_one)
  have h1 := hm (Set.right_mem_Icc.mpr zero_le_one)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' zero_le_one hφ
    (show (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f 0 - 0) by constructor <;> linarith [h0.1, h1.2])
  exact ⟨x, hx, by linarith [hx0]⟩

/-- Proposition A8.2: Brouwer on any nonempty compact convex subset of finite-dimensional
commodity space; the map's domain is exactly that subset. -/
theorem proposition_A8_2 {k : ℕ} {X : Set (Fin k → ℝ)}
    (hne : X.Nonempty) (hc : IsCompact X) (hv : Convex ℝ X)
    {f : X → X} (hf : Continuous f) : ∃ x, f x = x :=
  FixedPoint.brouwer_subtype hc hv hne hf

/-- Kreps' sequential definition of upper semicontinuity on a compact domain (Appendix 3).
It includes closed values because constant input sequences are permitted. -/
def UpperSemicontinuousCorrespondence {k : ℕ} (X : Set (Fin k → ℝ))
    (F : (Fin k → ℝ) → Set (Fin k → ℝ)) : Prop :=
  ∀ (xs ys : ℕ → Fin k → ℝ) (x y : Fin k → ℝ),
    (∀ n, xs n ∈ X) → x ∈ X → (∀ n, ys n ∈ F (xs n)) →
    Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 y) → y ∈ F x

/-- On a closed domain, the sequential condition gives the closed graph required by Kakutani. -/
theorem upperSemicontinuous_closedGraph {k : ℕ} {X : Set (Fin k → ℝ)}
    {F : (Fin k → ℝ) → Set (Fin k → ℝ)} (hX : IsClosed X)
    (hF : UpperSemicontinuousCorrespondence X F) : IsClosed (FixedPoint.graphOn X F) := by
  refine IsSeqClosed.isClosed fun s a hs ha => ?_
  have hx : Tendsto (fun n => (s n).1) atTop (𝓝 a.1) := (continuous_fst.tendsto _).comp ha
  have hy : Tendsto (fun n => (s n).2) atTop (𝓝 a.2) := (continuous_snd.tendsto _).comp ha
  have haX := hX.mem_of_tendsto hx (Eventually.of_forall fun n => (hs n).1)
  exact ⟨haX, hF _ _ _ _ (fun n => (hs n).1) haX (fun n => (hs n).2) hx hy⟩

/-- Proposition A8.3, also Proposition 14.6: Kakutani with the book's upper-semicontinuity
hypothesis, derived from the fully proved closed-graph theorem. -/
theorem proposition_A8_3 {k : ℕ} {X : Set (Fin k → ℝ)}
    (hne : X.Nonempty) (hc : IsCompact X) (hv : Convex ℝ X)
    {F : (Fin k → ℝ) → Set (Fin k → ℝ)} (hF : UpperSemicontinuousCorrespondence X F)
    (hneF : ∀ x ∈ X, (F x).Nonempty) (hvF : ∀ x ∈ X, Convex ℝ (F x))
    (hm : ∀ x ∈ X, F x ⊆ X) : ∃ x ∈ X, x ∈ F x :=
  FixedPoint.kakutani hc hv hne hneF hvF hm (upperSemicontinuous_closedGraph hc.isClosed hF)

/-- Proposition 14.6, the Kakutani theorem used in Chapter 14, p. 338. -/
theorem proposition_14_6 {k : ℕ} {X : Set (Fin k → ℝ)}
    (hne : X.Nonempty) (hc : IsCompact X) (hv : Convex ℝ X)
    {F : (Fin k → ℝ) → Set (Fin k → ℝ)} (hF : UpperSemicontinuousCorrespondence X F)
    (hneF : ∀ x ∈ X, (F x).Nonempty) (hvF : ∀ x ∈ X, Convex ℝ (F x))
    (hm : ∀ x ∈ X, F x ⊆ X) : ∃ x ∈ X, x ∈ F x :=
  proposition_A8_3 hne hc hv hF hneF hvF hm

/-- Corollary A8.4: transport Brouwer through a homeomorphism. Nonemptiness, implicit in the
printed reference to Brouwer, is explicit; the empty space has no fixed point. -/
theorem corollary_A8_4 {X : Type*} [TopologicalSpace X] {k : ℕ}
    {Y : Set (Fin k → ℝ)} (hne : Y.Nonempty) (hc : IsCompact Y) (hv : Convex ℝ Y)
    (e : X ≃ₜ Y) {f : X → X} (hf : Continuous f) : ∃ x, f x = x := by
  obtain ⟨y, hy⟩ := proposition_A8_2 hne hc hv
    (e.continuous.comp (hf.comp e.symm.continuous))
  refine ⟨e.symm y, e.injective ?_⟩
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hy

/-- Definition A8.5: a contraction with some real Lipschitz bound less than one. -/
def IsContraction {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∃ a : ℝ, a < 1 ∧ ∀ x y, dist (f x) (f y) ≤ a * dist x y

/-- Proposition A8.6: existence and uniqueness on every nonempty complete metric space. -/
theorem proposition_A8_6 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} (hf : IsContraction f) : ∃! x, f x = x := by
  obtain ⟨a, ha, hdist⟩ := hf
  let b : ℝ≥0 := ⟨max 0 a, le_max_left _ _⟩
  have hb : ContractingWith b f := by
    constructor
    · exact max_lt zero_lt_one ha
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (hdist x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  exact ⟨hb.fixedPoint f, hb.fixedPoint_isFixedPt, fun _ hx => hb.fixedPoint_unique hx⟩

/-- The convergence and geometric error estimate in the proof of A8.6, p. 538. -/
theorem banach_iteration {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {a : ℝ≥0} (hf : ContractingWith a f) (x : X) :
    Tendsto (fun n => f^[n] x) atTop (𝓝 (hf.fixedPoint f)) ∧
      ∀ n, dist (f^[n] x) (hf.fixedPoint f) ≤ dist x (f x) * (a : ℝ) ^ n / (1 - a) :=
  ⟨hf.tendsto_iterate_fixedPoint x, hf.apriori_dist_iterate_fixedPoint_le x⟩

/-- Proposition A8.10, in exactly the order-completeness form of the book: a bottom element
and suprema of all nonempty subsets suffice. The greatest fixed point is also the supremum of
all fixed points. Binary joins and a top element follow from these hypotheses. -/
theorem proposition_A8_10 {X : Type*} [PartialOrder X] (bottom : X)
    (hbottom : ∀ x, bottom ≤ x)
    (hsup : ∀ S : Set X, S.Nonempty → ∃ s, IsLUB S s)
    {f : X → X} (hf : Monotone f) :
    ∃ x, f x = x ∧ IsLUB {y | f y = y} x := by
  let S : Set X := {x | x ≤ f x}
  obtain ⟨x, hx⟩ := hsup S ⟨bottom, hbottom (f bottom)⟩
  have hxf : x ≤ f x := hx.2 (fun y hy => hy.trans (hf (hx.1 hy)))
  have hfx : f x ≤ x := hx.1 (hf hxf)
  have heq : f x = x := le_antisymm hfx hxf
  refine ⟨x, heq, ?_⟩
  constructor
  · intro y hy
    exact hx.1 (le_of_eq hy.symm)
  · intro y hy
    exact hy heq

/-- Proposition A8.11: Zhou's correspondence version of Tarski, with the printed join
condition and attainment of the supremum of every value. -/
theorem proposition_A8_11 {X : Type*} [SemilatticeSup X] (bottom : X)
    (hbottom : ∀ x, bottom ≤ x)
    (hsup : ∀ S : Set X, S.Nonempty → ∃ s, IsLUB S s)
    {F : X → Set X} (hvalues : ∀ x, ∃ m ∈ F x, IsLUB (F x) m)
    (hjoin : ∀ x y, y ≤ x → ∀ u ∈ F x, ∀ v ∈ F y, u ⊔ v ∈ F x) :
    ∃ x, x ∈ F x := by
  choose f hfmem hflub using hvalues
  have hm : Monotone f := by
    intro y x hyx
    have h := (hflub x).1 (hjoin x y hyx (f x) (hfmem x) (f y) (hfmem y))
    exact le_sup_right.trans h
  obtain ⟨x, hx, _⟩ := proposition_A8_10 bottom hbottom hsup hm
  exact ⟨x, by simpa only [hx] using hfmem x⟩

/-- The cube example following A8.10: continuity is not needed for a monotone cube self-map. -/
theorem tarski_cube {k : ℕ} {f : (Fin k → Set.Icc (0 : ℝ) 1) →
    (Fin k → Set.Icc (0 : ℝ) 1)} (hf : Monotone f) : ∃ x, f x = x := by
  let g : (Fin k → Set.Icc (0 : ℝ) 1) →o (Fin k → Set.Icc (0 : ℝ) 1) := ⟨f, hf⟩
  exact ⟨g.gfp, g.isFixedPt_gfp⟩

/-- The real-line counterexample on p. 540: without an upper bound, translation has no fixed
point despite monotonicity and conditional completeness. -/
theorem translation_no_fixed_point : Monotone (fun x : ℝ => x + 1) ∧
    ¬ ∃ x : ℝ, x + 1 = x := by
  constructor
  · intro x y h; linarith
  · rintro ⟨x, hx⟩; linarith

/-- The nonpositive half-line example on p. 540: removing the lower bound is also fatal. -/
theorem negative_translation_no_fixed_point :
    Set.MapsTo (fun x : ℝ => x - 1) (Set.Iic 0) (Set.Iic 0) ∧
      Monotone (fun x : ℝ => x - 1) ∧ ¬ ∃ x ∈ Set.Iic (0 : ℝ), x - 1 = x := by
  refine ⟨fun x hx => by change x ≤ 0 at hx; change x - 1 ≤ 0; linarith, ?_, ?_⟩
  · intro x y h; linarith
  · rintro ⟨x, _, hx⟩; linarith

end Kreps.GeneralEquilibrium
