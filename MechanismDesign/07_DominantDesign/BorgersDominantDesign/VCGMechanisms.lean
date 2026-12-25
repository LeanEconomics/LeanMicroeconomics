/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.TransferEquivalence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Efficient decision rules and Vickrey-Clarke-Groves mechanisms

Börgers, Section 7.3 (pp. 132-134) and Problems (a) and (b) of Section 7.7 (p. 140).

* `proposition_7_4`: VCG mechanisms are dominant strategy incentive-compatible.
* `equation_7_1`: the payment differences are the externality on the other agents.
* `corollary_7_1`: with convex type spaces and utilities that are convex *and continuous* in the
  type, every dominant strategy incentive-compatible mechanism with an efficient rule is a VCG
  mechanism. Without continuity this is false (`corollary_7_1_printed_false`).
* `problem_7_a`: efficient rules are cyclically monotone, proved directly.
* `problem_7_b`: the payments for agents with utility `uᵢ(a, θᵢ) - μᵢ(tᵢ)`.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]

/-! ## VCG mechanisms -/

/-- Total utility from the alternative `a` after a change of the type of agent `i` to `x`. -/
theorem sum_update_type (u : (i : ι) → A → Θ i → ℝ) (θ : (i : ι) → Θ i) (i : ι) (x : Θ i) (a : A) :
    ∑ j, u j a (Function.update θ i x j) =
      u i a x + ∑ j ∈ Finset.univ.erase i, u j a (θ j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Total utility split into the utility of agent `i` and that of the others. -/
theorem sum_split_type (u : (i : ι) → A → Θ i → ℝ) (θ : (i : ι) → Θ i) (i : ι) (a : A) :
    ∑ j, u j a (θ j) = u i a (θ i) + ∑ j ∈ Finset.univ.erase i, u j a (θ j) :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

/-- The first display of the proof of Proposition 7.4 (Börgers, p. 133): in a VCG mechanism, the
utility of agent `i` from the report `x` is the total utility from the resulting alternative at the
true types, minus a term which does not depend on the report. -/
theorem vcg_report_utility {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} {i : ι} {τ : Others Θ i → ℝ}
    (hτ : ∀ θ, t i θ = -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ (others i θ))
    (θ : (i : ι) → Θ i) (x : Θ i) :
    u i (q (Function.update θ i x)) (θ i) - t i (Function.update θ i x) =
      ∑ j, u j (q (Function.update θ i x)) (θ j) - τ (others i θ) := by
  have h : ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (Function.update θ i x j) =
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hτ, others_update, h, sum_split_type u θ i]
  ring

/-- **Proposition 7.4** (Börgers, p. 133). VCG mechanisms are dominant strategy
incentive-compatible. -/
theorem proposition_7_4 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (h : IsVCG u q t) : IsDSIC u q t := by
  intro θ i x
  obtain ⟨τ, hτ⟩ := h.2 i
  have h1 := vcg_report_utility hτ θ x
  have h2 := vcg_report_utility hτ θ (θ i)
  rw [Function.update_eq_self] at h2
  rw [h1, h2]
  exact sub_le_sub_right (h.1 θ _) _

omit [DecidableEq ι] in
/-- With finitely many alternatives there is an efficient decision rule. -/
theorem exists_isEfficient [Finite A] [Nonempty A] (u : (i : ι) → A → Θ i → ℝ) :
    ∃ q, IsEfficient u q := by
  have h : ∀ θ : (i : ι) → Θ i, ∃ a, ∀ b, ∑ i, u i b (θ i) ≤ ∑ i, u i a (θ i) :=
    fun θ => Finite.exists_max fun a => ∑ i, u i a (θ i)
  choose q hq using h
  exact ⟨q, hq⟩

/-- Every efficient rule has a VCG mechanism, for any choice of the functions `τᵢ`
(Börgers, p. 133). -/
theorem isVCG_of_efficient {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (h : IsEfficient u q) (τ : (i : ι) → Others Θ i → ℝ) :
    IsVCG u q fun i θ => -∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) + τ i (others i θ) :=
  ⟨h, fun i => ⟨τ i, fun _ => rfl⟩⟩

/-- **Text of Section 7.3** (Börgers, p. 134): efficient decision rules can be implemented by a
dominant strategy incentive-compatible mechanism. (The book refers to Proposition 7.3; it is
Proposition 7.4.) -/
theorem claim_7_3_efficient_implementable {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (h : IsEfficient u q) : DSImplementable u q :=
  ⟨_, proposition_7_4 (isVCG_of_efficient h fun _ _ => 0)⟩

/-- **Display (7.1)** (Börgers, p. 134): the payment of agent `i` after a true report minus the
payment after the report `x` is minus the difference of the total utilities of the others. The text
calls this the difference of the payments that the agent "receives"; with its sign it is the
difference of the payments that the agent *makes*. -/
theorem equation_7_1 {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (h : HasVCGTransfers u q t) (θ : (i : ι) → Θ i) (i : ι)
    (x : Θ i) :
    t i θ - t i (Function.update θ i x) = -(∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) -
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j)) := by
  obtain ⟨τ, hτ⟩ := h i
  have h1 : ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (Function.update θ i x j) =
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hτ, hτ, others_update, h1]
  ring

/-- **Text after (7.1)** (Börgers, p. 134): by a false report the net receipts `-tᵢ` of agent `i`
fall by exactly the loss which the changed decision causes to the other agents. -/
theorem claim_7_3_externality {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (h : HasVCGTransfers u q t) (θ : (i : ι) → Θ i) (i : ι)
    (x : Θ i) :
    -t i θ - -t i (Function.update θ i x) = ∑ j ∈ Finset.univ.erase i, u j (q θ) (θ j) -
      ∑ j ∈ Finset.univ.erase i, u j (q (Function.update θ i x)) (θ j) := by
  linarith [equation_7_1 h θ i x]

/-- Adding functions of the types of the others to VCG transfers gives VCG transfers: the last step
of the proof of Corollary 7.1 (Börgers, p. 134). -/
theorem HasVCGTransfers.add {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t t' : ι → ((i : ι) → Θ i) → ℝ} (h : HasVCGTransfers u q t)
    (h' : ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ)) :
    HasVCGTransfers u q t' := by
  intro i
  obtain ⟨τ, hτ⟩ := h i
  obtain ⟨σ, hσ⟩ := h' i
  exact ⟨fun η => τ η + σ η, fun θ => by rw [hσ, hτ]; ring⟩

/-! ## Uniqueness: Corollary 7.1 -/

/-- If the transfers of dominant strategy mechanisms with the efficient rule `q` are unique up to
functions of the types of the others, then all these mechanisms are VCG mechanisms. -/
theorem vcg_of_transfers_unique {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (hq : IsEfficient u q)
    (huniq : ∀ t t' : ι → ((i : ι) → Θ i) → ℝ, IsDSIC u q t → IsDSIC u q t' →
      ∀ i, ∃ τ : Others Θ i → ℝ, ∀ θ, t' i θ = t i θ + τ (others i θ))
    {t : ι → ((i : ι) → Θ i) → ℝ} (hIC : IsDSIC u q t) : IsVCG u q t :=
  have h0 := isVCG_of_efficient hq fun _ _ => 0
  ⟨hq, h0.2.add (huniq _ t (proposition_7_4 h0) hIC)⟩

variable {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- **Corollary 7.1** with continuity along segments only. -/
theorem corollary_7_1_segment {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun r : ℝ => u i a (AffineMap.lineMap x y r)) (Set.Icc 0 1))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t)
    (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    IsVCG (fun i a (x : S i) => u i a x) q t :=
  vcg_of_transfers_unique hq
    (fun _ t' h h' => (proposition_7_3_segment hS hconv hcont h t').1 h') hIC

variable [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, ContinuousSMul ℝ (E i)]

/-- **Corollary 7.1** (Börgers, p. 134), corrected. Let every type space be a convex set and let the
utility of every alternative be a convex and continuous function of the type. If `(q, t)` is
dominant strategy incentive-compatible and `q` is efficient, then `(q, t)` is a VCG mechanism. -/
theorem corollary_7_1 {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    {u : (i : ι) → A → E i → ℝ} (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t)
    (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    IsVCG (fun i a (x : S i) => u i a x) q t :=
  vcg_of_transfers_unique hq
    (fun _ t' h h' => (proposition_7_3 hS hconv hcont h t').1 h') hIC

/-- **Corollary 7.1** as printed is true for open convex type spaces. -/
theorem corollary_7_1_isOpen {S : (i : ι) → Set (E i)} (hS : ∀ i, Convex ℝ (S i))
    (hO : ∀ i, IsOpen (S i)) {u : (i : ι) → A → E i → ℝ}
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    {q : ((i : ι) → S i) → A} {t : ι → ((i : ι) → S i) → ℝ}
    (hIC : IsDSIC (fun i a (x : S i) => u i a x) q t)
    (hq : IsEfficient (fun i a (x : S i) => u i a x) q) :
    IsVCG (fun i a (x : S i) => u i a x) q t :=
  vcg_of_transfers_unique hq
    (fun _ t' h h' => (proposition_7_3_isOpen hS hO hconv h t').1 h') hIC

/-- The rule of the counterexample to Proposition 7.3 is efficient. -/
theorem jumpRule_isEfficient :
    IsEfficient (fun i a (x : Set.Icc (0 : ℝ) 1) => jumpUtility i a x) jumpRule := by
  intro θ a
  by_cases h : 1 ≤ (θ 0 : ℝ) <;> cases a <;>
    simp [jumpUtility, jumpRule, IncentiveCompatibility.revenueJumpUtility, h]

/-- **Corollary 7.1** (Börgers, p. 134) is false as printed, without continuity: with two agents,
types in `[0, 1]` and utilities which are convex in the type, there is a dominant strategy
incentive-compatible mechanism with an efficient rule which is not a VCG mechanism. -/
theorem corollary_7_1_printed_false :
    ¬ ∀ (A : Type) [Finite A] (S : Fin 2 → Set ℝ) (u : Fin 2 → A → ℝ → ℝ)
      (q : ((i : Fin 2) → S i) → A) (t : Fin 2 → ((i : Fin 2) → S i) → ℝ),
      (∀ i, Convex ℝ (S i)) → (∀ i a, ConvexOn ℝ (S i) (u i a)) →
      IsDSIC (fun i a (x : S i) => u i a x) q t →
      IsEfficient (fun i a (x : S i) => u i a x) q →
      IsVCG (fun i a (x : S i) => u i a x) q t := by
  intro h
  obtain ⟨τ, hτ⟩ := (h Bool (fun _ => Set.Icc 0 1) jumpUtility jumpRule _
    (fun _ => convex_Icc 0 1) jumpUtility_convexOn (jump_isDSIC zero_le_one le_rfl)
    jumpRule_isEfficient).2 0
  let θ : Fin 2 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, le_rfl, zero_le_one⟩
  have h0 := hτ θ
  have h1 := hτ (Function.update θ 0 ⟨1, zero_le_one, le_rfl⟩)
  rw [others_update] at h1
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  norm_num [jumpTransfer, jumpUtility, θ, he] at h0 h1
  linarith

/-! ## The second price auction -/

omit [Fintype ι] in
/-- The utilities in the allocation of one good: the alternative is the agent who gets the good. -/
def goodUtility (i : ι) (a : ι) (x : ℝ) : ℝ := if a = i then x else 0

theorem sum_goodUtility (θ : ι → ℝ) (a : ι) : ∑ i, goodUtility i a (θ i) = θ a := by
  simp [goodUtility]

/-- **Text of Section 7.3** (Börgers, p. 133): special cases of VCG mechanisms are in Chapter 4. The
second price auction is one: the good goes to an agent with the highest value, who pays the highest
value of the other agents, and nobody else pays. -/
theorem claim_7_3_second_price {q : (ι → ℝ) → ι} (hq : ∀ (θ : ι → ℝ) j, θ j ≤ θ (q θ)) :
    IsVCG (Θ := fun _ => ℝ) (fun i a x => goodUtility i a x) q
      (fun i θ => if q θ = i then ⨆ j : {j : ι // j ≠ i}, θ j else 0) := by
  refine ⟨fun θ a => ?_, fun i => ⟨fun η => ⨆ j, η j, fun θ => ?_⟩⟩
  · rw [sum_goodUtility, sum_goodUtility]
    exact hq θ a
  · have hs := sum_split_type (fun i a x => goodUtility i a x) θ i (q θ)
    rw [sum_goodUtility] at hs
    simp only [others]
    by_cases h : q θ = i
    · have h0 : ∑ j ∈ Finset.univ.erase i, goodUtility j (q θ) (θ j) = 0 := by
        rw [h] at hs ⊢
        simp only [goodUtility, ↓reduceIte] at hs ⊢
        linarith
      rw [h0]
      simp [h]
    · simp only [goodUtility, h, ↓reduceIte, zero_add] at hs ⊢
      rw [← hs]
      have : Nonempty {j : ι // j ≠ i} := ⟨⟨q θ, h⟩⟩
      have h1 : ⨆ j : {j : ι // j ≠ i}, θ j = θ (q θ) :=
        le_antisymm (ciSup_le fun j => hq θ j)
          (le_ciSup (f := fun j : {j : ι // j ≠ i} => θ j) (Set.finite_range _).bddAbove ⟨q θ, h⟩)
      rw [h1]
      ring

/-! ## Problems (a) and (b) -/

/-- **Problem (a)** (Börgers, p. 140): a direct proof that efficient decision rules are cyclically
monotone in the type of every agent. By efficiency at the type `x (κ + 1)`, each term of the sum is
at most the increase of the total utility along the sequence, and these increases add up to zero. -/
theorem problem_7_a {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} (h : IsEfficient u q)
    (i : ι) (θ : (i : ι) → Θ i) :
    IncentiveCompatibility.CyclicallyMonotone (u i) (sectionRule q i θ) := by
  intro k x hx
  let G : ℕ → ℝ := fun κ => u i (sectionRule q i θ (x κ)) (x κ) +
    ∑ j ∈ Finset.univ.erase i, u j (sectionRule q i θ (x κ)) (θ j)
  have hstep : ∀ κ ∈ Finset.range k, u i (sectionRule q i θ (x κ)) (x (κ + 1)) -
      u i (sectionRule q i θ (x κ)) (x κ) ≤ G (κ + 1) - G κ := by
    intro κ _
    have := h (Function.update θ i (x (κ + 1))) (sectionRule q i θ (x κ))
    rw [sum_update_type, sum_update_type] at this
    simp only [G]
    simp only [sectionRule] at this ⊢
    linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_range_sub]
  simp [G, hx]

/-- The route proposed on p. 134: with Proposition 7.1, Problem (a) shows again that efficient
decision rules are implementable, without an explicit mechanism. -/
theorem problem_7_a_implementable {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (h : IsEfficient u q) : DSImplementable u q :=
  dsImplementable_iff_sections.2 fun i θ =>
    (IncentiveCompatibility.proposition_5_2 (u i) _).2 (problem_7_a h i θ)

/-- **Problem (b)** (Börgers, p. 140). Let the preferences be `uᵢ(a, θᵢ) - μᵢ(tᵢ)` with strictly
increasing `μᵢ` from the real line onto the real line. The payments `μᵢ⁻¹(pᵢ θ)`, where `p` are the
payments of any VCG mechanism, make the efficient rule dominant strategy incentive-compatible. -/
theorem problem_7_b {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {p : ι → ((i : ι) → Θ i) → ℝ} (hp : IsVCG u q p) {μ : ι → ℝ → ℝ} (hμ : ∀ i, StrictMono (μ i))
    (hsurj : ∀ i, Function.Surjective (μ i)) :
    let t : ι → ((i : ι) → Θ i) → ℝ := fun i θ =>
      ((hμ i).orderIsoOfSurjective (μ i) (hsurj i)).symm (p i θ)
    ∀ θ i (x : Θ i), u i (q (Function.update θ i x)) (θ i) - μ i (t i (Function.update θ i x)) ≤
      u i (q θ) (θ i) - μ i (t i θ) := by
  intro t θ i x
  have key : ∀ θ, μ i (t i θ) = p i θ := fun θ =>
    ((hμ i).orderIsoOfSurjective (μ i) (hsurj i)).apply_symm_apply (p i θ)
  rw [key, key]
  exact proposition_7_4 hp θ i x

/-- **Problem (b)**, without surjectivity: it is enough that the payments of some VCG mechanism are
values of the functions `μᵢ`. -/
theorem problem_7_b_range {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {p : ι → ((i : ι) → Θ i) → ℝ} (hp : IsVCG u q p) {μ : ι → ℝ → ℝ}
    (hrange : ∀ i θ, p i θ ∈ Set.range (μ i)) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, (∀ i θ, μ i (t i θ) = p i θ) ∧
      ∀ θ i (x : Θ i), u i (q (Function.update θ i x)) (θ i) -
        μ i (t i (Function.update θ i x)) ≤ u i (q θ) (θ i) - μ i (t i θ) := by
  choose t ht using hrange
  exact ⟨t, ht, fun θ i x => by rw [ht, ht]; exact proposition_7_4 hp θ i x⟩

/-- **Problem (b)** needs a condition on the range of `μᵢ`: strict monotonicity, which is all that
the book assumes, is not enough. If `μᵢ` is the arc tangent, disutilities of payments differ by less
than four, and an efficient rule which requires a difference of at least four cannot be
implemented. -/
theorem problem_7_b_onto_needed :
    let u : Fin 2 → Bool → Bool → ℝ := fun i a x =>
      if i = 0 then (if a = true then (if x = true then 6 else 4) else 0)
      else if a = true then 0 else 5
    let q : (Fin 2 → Bool) → Bool := fun θ => θ 0
    StrictMono Real.arctan ∧ IsEfficient u q ∧ ¬ ∃ t : Fin 2 → (Fin 2 → Bool) → ℝ,
      ∀ θ i (x : Bool), u i (q (Function.update θ i x)) (θ i) -
        Real.arctan (t i (Function.update θ i x)) ≤ u i (q θ) (θ i) - Real.arctan (t i θ) := by
  intro u q
  refine ⟨Real.arctan_strictMono, fun θ a => ?_, ?_⟩
  · cases h : θ 0 <;> cases a <;> simp [Fin.sum_univ_two, u, q, h] <;> norm_num
  · rintro ⟨t, ht⟩
    have h := ht (fun _ => false) 0 true
    simp only [u, q, ↓reduceIte, Function.update_self, Bool.false_eq_true] at h
    have h1 := Real.arctan_lt_pi_div_two (t 0 (Function.update (fun _ => false) 0 true))
    have h2 := Real.neg_pi_div_two_lt_arctan (t 0 fun _ => false)
    have h3 := Real.pi_le_four
    linarith

end Borgers.DominantDesign
