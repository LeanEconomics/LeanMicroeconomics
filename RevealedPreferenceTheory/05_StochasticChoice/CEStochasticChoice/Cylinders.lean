/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.BlockMarschak
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.List
import Mathlib.Tactic.FieldSimp

/-!
# Cylinders and distributions built by successive choices

Chambers and Echenique, *Revealed Preference Theory*, §7.1.1, pp. 99-101, steps 1-3 of the proof of
Theorem 7.2: the cylinders of strict preferences with given top elements, the distribution whose
probability of a preference is the product of the conditional probabilities of the next best
element, equations (7.2)-(7.7), and the implication (III) ⇒ (I) of Theorem 7.2.

A d-sequence is written here from its last to its first term, so that extending `(x₁, …, x_k)` by
`x` is `x :: l`. For conditional probabilities `q x A` of `x` coming next after the set `A`, the
distribution is `π ↦ ∏ₓ q x (strict upper contour set of x)` (`pathDistribution`).
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The **cylinder** of a d-sequence (p. 99): the strict preferences that rank the terms of the list
`l` in this order, from worst to best, and above all other alternatives. -/
def cylinder (l : List X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun ω => l.Pairwise (fun a b => ω a < ω b) ∧ ∀ a ∈ l, ∀ b ∉ l, ω b < ω a

/-- The set `R_A` (p. 99) of the d-sequences that enumerate `A`. -/
def dSequences (A : Finset X) : Finset (List X) := (Multiset.lists A.val).toFinset

omit [Fintype X] in
/-- Members of `R_A` are the lists without repetitions whose set of terms is `A`. -/
theorem mem_dSequences {A : Finset X} {l : List X} :
    l ∈ dSequences A ↔ l.Nodup ∧ l.toFinset = A := by
  rw [dSequences, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  constructor
  · intro h
    have hn : l.Nodup := by
      have := A.nodup
      rw [h] at this
      exact this
    refine ⟨hn, Finset.val_injective ?_⟩
    rw [h, List.toFinset_val, hn.dedup]
    rfl
  · rintro ⟨hn, rfl⟩
    rw [List.toFinset_val, hn.dedup]
    rfl

omit [DecidableEq X] in
/-- The strict upper contour set of `x`: membership. -/
theorem mem_strictlyAbove {ω : StrictUtility X} {x y : X} : y ∈ strictlyAbove ω x ↔ ω x < ω y := by
  simp [strictlyAbove]

/-- A preference is in the cylinder of `x :: l` iff it is in that of `l` and the elements above `x`
are the terms of `l`. -/
theorem mem_cylinder_cons {x : X} {l : List X} (hx : x ∉ l) {ω : StrictUtility X} :
    ω ∈ cylinder (x :: l) ↔ strictlyAbove ω x = l.toFinset ∧ ω ∈ cylinder l := by
  simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, List.pairwise_cons,
    List.mem_cons, not_or, Finset.ext_iff, mem_strictlyAbove, List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun y => ⟨fun hy => ?_, h1 y⟩, h2, fun a ha b hb => ?_⟩
    · by_contra hyl
      exact lt_asymm hy (h3 x (Or.inl rfl) y ⟨fun h => lt_irrefl _ (h ▸ hy), hyl⟩)
    · rcases eq_or_ne b x with rfl | hbx
      · exact h1 a ha
      · exact h3 a (Or.inr ha) b ⟨hbx, hb⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun b hb => (h1 b).2 hb, h2⟩, ?_⟩
    rintro a (rfl | ha) b ⟨hba, hbl⟩
    · exact lt_of_le_of_ne (not_lt.1 fun h => hbl ((h1 b).1 h)) fun h => hba (ω.injective h)
    · exact h3 a ha b hbl

/-- Two preferences in a cylinder have the same upper contour sets at the terms of the list. -/
theorem strictlyAbove_eq_of_mem_cylinder {l : List X} (hl : l.Nodup) {ω ρ : StrictUtility X}
    (hω : ω ∈ cylinder l) (hρ : ρ ∈ cylinder l) :
    ∀ x ∈ l, strictlyAbove ω x = strictlyAbove ρ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [mem_cylinder_cons hl.1] at hω hρ
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hω.1, hρ.1]
    · exact ih hl.2 hω.2 hρ.2 x hx

/-- **The cylinder of a complete d-sequence is one point** (p. 101, step 3). -/
theorem cylinder_eq_singleton {l : List X} (hl : l.Nodup) (hall : ∀ x, x ∈ l) :
    ∃ ω, cylinder l = {ω} := by
  obtain ⟨ω, hω, -⟩ := strictUtility_existsUnique_of_injective (X := X)
    (U := fun x => l.idxOf x) fun x y h => (List.idxOf_inj (hall x)).1 h
  have hmem : ω ∈ cylinder l := by
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun a _ b hb => absurd (hall b) hb⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hω, hl.idxOf_getElem, hl.idxOf_getElem]
    exact hij
  refine ⟨ω, Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun ρ hρ => ?_⟩⟩
  refine strictUtility_ext_of_lt fun x y => ?_
  rw [← mem_strictlyAbove, ← mem_strictlyAbove,
    strictlyAbove_eq_of_mem_cylinder hl hρ hmem x (hall x)]

/-- Splitting a cylinder according to the next best element. -/
theorem sum_cylinder_eq_sum_cons (f : StrictUtility X → ℝ) {l : List X}
    (hall : l.toFinsetᶜ.Nonempty) :
    ∑ ω ∈ cylinder l, f ω = ∑ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), f ω := by
  have h : ∀ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), f ω =
      ∑ ω ∈ cylinder l, f ω * if ∀ y ∈ l.toFinsetᶜ, ω y ≤ ω x then 1 else 0 := by
    intro x hx
    have hxl : x ∉ l := fun h => Finset.mem_compl.1 hx (List.mem_toFinset.2 h)
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    rw [mem_cylinder_cons hxl, Finset.mem_filter, best_compl_iff, and_comm]
    refine and_congr_right fun hω => ⟨fun h => h.subset, fun h => h.antisymm fun a ha => ?_⟩
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact mem_strictlyAbove.2 (hω.2 a (List.mem_toFinset.1 ha) x hxl)
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, sum_best_indicator ω hall, mul_one]

/-! ### The distribution of successive choices -/

/-- The weight of a d-sequence for the conditional probabilities `q`, as in (7.4). -/
def pathWeight (q : X → Finset X → ℝ) : List X → ℝ
  | [] => 1
  | x :: l => pathWeight q l * q x l.toFinset

/-- The probability of a strict preference when its elements are chosen successively, from the best
to the worst, with conditional probabilities `q`. -/
def pathDistribution (q : X → Finset X → ℝ) (ω : StrictUtility X) : ℝ :=
  ∏ x, q x (strictlyAbove ω x)

/-- The weight of a d-sequence is a product of conditional probabilities along any preference in its
cylinder. -/
theorem pathWeight_eq_prod (q : X → Finset X → ℝ) {l : List X} (hl : l.Nodup)
    {ω : StrictUtility X} (hω : ω ∈ cylinder l) :
    pathWeight q l = ∏ x ∈ l.toFinset, q x (strictlyAbove ω x) := by
  induction l with
  | nil => simp [pathWeight]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [mem_cylinder_cons hl.1] at hω
    rw [pathWeight, List.toFinset_cons, Finset.prod_insert (by simpa using hl.1), hω.1,
      ih hl.2 hω.2, mul_comm]

/-- **The product formula on cylinders** (pp. 99-101): if the conditional probabilities of the next
element sum to one, the probability of a cylinder is the weight of its d-sequence. -/
theorem sum_cylinder_pathDistribution {q : X → Finset X → ℝ}
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1) :
    ∀ (n : ℕ) (l : List X), l.Nodup → l.toFinsetᶜ.card = n →
      ∑ ω ∈ cylinder l, pathDistribution q ω = pathWeight q l := by
  intro n
  induction n with
  | zero =>
    intro l hl hc
    have hu : l.toFinset = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff]
      exact Finset.card_eq_zero.1 hc
    obtain ⟨ω, hω⟩ := cylinder_eq_singleton hl fun x =>
      List.mem_toFinset.1 (hu ▸ Finset.mem_univ x)
    rw [hω, Finset.sum_singleton, pathWeight_eq_prod q hl (hω ▸ Finset.mem_singleton_self ω), hu,
      pathDistribution]
  | succ n ih =>
    intro l hl hc
    have hne : l.toFinsetᶜ.Nonempty := Finset.card_pos.1 (by omega)
    have hu : l.toFinset ≠ Finset.univ := fun h => by simp [h] at hne
    rw [sum_cylinder_eq_sum_cons _ hne]
    have : ∀ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), pathDistribution q ω =
        pathWeight q l * q x l.toFinset := by
      intro x hx
      have hxl : x ∉ l := fun h => Finset.mem_compl.1 hx (List.mem_toFinset.2 h)
      refine ih (x :: l) (List.nodup_cons.2 ⟨hxl, hl⟩) ?_
      rw [List.toFinset_cons, Finset.compl_insert, Finset.card_erase_of_mem hx, hc]
      rfl
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hq _ hu, mul_one]

/-- The strict preferences for which `A` is an upper set: all of `A` is above all of its
complement. -/
def upperEvent (A : Finset X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun ω => ∀ a ∈ A, ∀ b ∉ A, ω b < ω a

/-- The elements of `A`, sorted from worst to best for `π`, form a d-sequence `l`, and `π` is in the
cylinder of `l` iff `A` is an upper set. -/
theorem exists_sorting (A : Finset X) : ∃ s : StrictUtility X → List X,
    (∀ ω, s ω ∈ dSequences A) ∧ ∀ l ∈ dSequences A, ∀ ω,
      ω ∈ cylinder l ↔ ω ∈ upperEvent A ∧ s ω = l := by
  have key : ∀ ω : StrictUtility X, ∃ s : List X, s ∈ dSequences A ∧ ∀ l ∈ dSequences A,
      (l.Pairwise (fun a b => ω a < ω b) ↔ s = l) := by
    intro ω
    let _ : LinearOrder X := LinearOrder.lift' ω ω.injective
    have hle : ∀ a b : X, a ≤ b ↔ ω a ≤ ω b := fun _ _ => Iff.rfl
    refine ⟨A.sort, mem_dSequences.2 ⟨A.sort_nodup _, A.sort_toFinset _⟩, fun l hl => ?_⟩
    obtain ⟨hn, rfl⟩ := mem_dSequences.1 hl
    rw [List.toFinset_sort _ hn]
    constructor
    · exact fun h => h.imp fun hab => (hle _ _).2 hab.le
    · exact fun h => (h.and hn).imp fun hab => lt_of_le_of_ne ((hle _ _).1 hab.1)
        fun he => hab.2 (ω.injective he)
  choose s hs1 hs2 using key
  refine ⟨s, hs1, fun l hl ω => ?_⟩
  obtain ⟨-, rfl⟩ := mem_dSequences.1 hl
  simp only [cylinder, upperEvent, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, ← hs2 ω l hl]
  exact and_comm

/-- The event that `A` is an upper set is the disjoint union of the cylinders of the d-sequences
that enumerate `A`. -/
theorem sum_upperEvent (f : StrictUtility X → ℝ) (A : Finset X) :
    ∑ ω ∈ upperEvent A, f ω = ∑ l ∈ dSequences A, ∑ ω ∈ cylinder l, f ω := by
  obtain ⟨s, hs1, hs2⟩ := exists_sorting A
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := dSequences A) fun ω _ => hs1 ω]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  rw [Finset.mem_filter, hs2 l hl]

/-- `M_{x,A}` is the disjoint union of the cylinders of the d-sequences that enumerate `A` and then
have `x` (p. 99, the idea behind (7.2)). -/
theorem sum_rankedAfter (f : StrictUtility X → ℝ) {x : X} {A : Finset X} (hx : x ∉ A) :
    ∑ ω ∈ rankedAfter x A, f ω = ∑ l ∈ dSequences A, ∑ ω ∈ cylinder (x :: l), f ω := by
  obtain ⟨s, hs1, hs2⟩ := exists_sorting A
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := dSequences A) fun ω _ => hs1 ω]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr ?_ fun _ _ => rfl
  obtain ⟨-, hlA⟩ := mem_dSequences.1 hl
  have hxl : x ∉ l := fun h => hx (hlA ▸ List.mem_toFinset.2 h)
  ext ω
  rw [Finset.mem_filter, mem_cylinder_cons hxl, hs2 l hl, mem_rankedAfter_iff, hlA]
  refine and_congr_right fun h => ⟨fun h2 => ⟨?_, h2⟩, fun h2 => h2.2⟩
  simp only [upperEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a ha b hb
  rw [← h, mem_strictlyAbove] at ha hb
  exact lt_of_le_of_lt (not_lt.1 hb) ha

/-- **Equation (7.5)** (p. 100): a nonempty `A` is an upper set iff some `x ∈ A` has exactly the
rest of `A` above it. -/
theorem sum_upperEvent_eq_sum_rankedAfter (f : StrictUtility X → ℝ) {A : Finset X}
    (hA : A.Nonempty) :
    ∑ ω ∈ upperEvent A, f ω = ∑ x ∈ A, ∑ ω ∈ rankedAfter x (A \ {x}), f ω := by
  have h : ∀ x ∈ A, ∑ ω ∈ rankedAfter x (A \ {x}), f ω =
      ∑ ω ∈ upperEvent A, if strictlyAbove ω x = A \ {x} then f ω else 0 := by
    intro x hx
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    rw [mem_rankedAfter_iff, Finset.mem_filter]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    simp only [upperEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha b hb
    have h1 : ∀ y, ω x < ω y ↔ y ∈ A ∧ y ≠ x := fun y => by
      rw [← mem_strictlyAbove, h, Finset.mem_sdiff, Finset.mem_singleton]
    have h2 : ω b < ω x := lt_of_le_of_ne (not_lt.1 fun hlt => hb ((h1 b).1 hlt).1) fun he =>
      hb (ω.injective he ▸ hx)
    rcases eq_or_ne a x with rfl | hax
    · exact h2
    · exact h2.trans ((h1 a).2 ⟨ha, hax⟩)
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [upperEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  obtain ⟨x, hx, hmin⟩ := A.exists_min_image ω hA
  have habove : strictlyAbove ω x = A \ {x} := by
    ext y
    rw [mem_strictlyAbove, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun hy => ⟨?_, fun he => lt_irrefl _ (he ▸ hy)⟩, fun hy =>
      lt_of_le_of_ne (hmin y hy.1) fun he => hy.2 (ω.injective he).symm⟩
    by_contra hyA
    exact lt_asymm hy (hω x hx y hyA)
  rw [Finset.sum_eq_single_of_mem x hx, ite_eq_left habove]
  intro z hz hzx
  refine ite_eq_right fun hz' => ?_
  have h1 : x ∈ strictlyAbove ω z := by
    rw [hz', Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hx, hzx.symm⟩
  exact absurd (mem_strictlyAbove.1 h1) (not_lt.2 (hmin z hz))

omit [DecidableEq X] in
/-- The upper contour set never contains the point itself. -/
theorem notMem_strictlyAbove (ω : StrictUtility X) (x : X) : x ∉ strictlyAbove ω x := fun h =>
  lt_irrefl _ (mem_strictlyAbove.1 h)

/-- The successive-choice weights form a distribution over strict preferences. -/
theorem pathDistribution_isPreferenceDistribution {q : X → Finset X → ℝ}
    (hq0 : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ q x A)
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1) :
    IsPreferenceDistribution (pathDistribution q) := by
  refine ⟨fun ω => Finset.prod_nonneg fun x _ =>
    hq0 _ x (Finset.mem_compl.2 (notMem_strictlyAbove ω x)), ?_⟩
  have h := sum_cylinder_pathDistribution hq _ [] List.nodup_nil rfl
  simpa [cylinder, pathWeight] using h

/-- For the successive-choice distribution, the probability of `M_{x,A}` is the probability that `A`
is an upper set times the conditional probability of `x`. -/
theorem sum_rankedAfter_pathDistribution {q : X → Finset X → ℝ}
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1) {x : X} {A : Finset X}
    (hx : x ∉ A) : ∑ ω ∈ rankedAfter x A, pathDistribution q ω =
      (∑ ω ∈ upperEvent A, pathDistribution q ω) * q x A := by
  rw [sum_rankedAfter _ hx, sum_upperEvent, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hn, hlA⟩ := mem_dSequences.1 hl
  have hxl : x ∉ l := fun h => hx (hlA ▸ List.mem_toFinset.2 h)
  rw [sum_cylinder_pathDistribution hq _ _ (List.nodup_cons.2 ⟨hxl, hn⟩) rfl,
    sum_cylinder_pathDistribution hq _ _ hn rfl, pathWeight, hlA]

/-- **Distributions with prescribed values of the `M_{x,A}`.** Let `K x A` satisfy the
conservation law of Lemma 7.4 (II), with `∑ₓ K x ∅ = 1`, and let `q` be conditional probabilities
with `K x A = (∑_{y ∉ A} K y A) q x A`. Then the successive-choice distribution gives `M_{x,A}` the
probability `K x A`, and it gives the upper sets `A ≠ X` the probabilities `∑_{y ∉ A} K y A`. -/
theorem pathDistribution_flow {K q : X → Finset X → ℝ}
    (hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, q x A = 1)
    (hKq : ∀ A : Finset X, ∀ x ∈ Aᶜ, K x A = (∑ y ∈ Aᶜ, K y A) * q x A)
    (h0 : ∑ x, K x ∅ = 1)
    (hcons : ∀ A : Finset X, A.Nonempty → A ≠ Finset.univ →
      ∑ x ∈ Aᶜ, K x A = ∑ x ∈ A, K x (A \ {x})) (A : Finset X) (hA : A ≠ Finset.univ) :
    ∑ ω ∈ upperEvent A, pathDistribution q ω = ∑ x ∈ Aᶜ, K x A ∧
      ∀ x ∈ Aᶜ, ∑ ω ∈ rankedAfter x A, pathDistribution q ω = K x A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    have h1 : ∑ ω ∈ upperEvent A, pathDistribution q ω = ∑ x ∈ Aᶜ, K x A := by
      rcases A.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.compl_empty, h0]
        have h := sum_cylinder_pathDistribution hq _ [] List.nodup_nil rfl
        simpa [cylinder, upperEvent, pathWeight] using h
      · rw [sum_upperEvent_eq_sum_rankedAfter _ hne, hcons A hne hA]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hss : A \ {x} ⊂ A := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.erase_ssubset hx
        have hnu : A \ {x} ≠ Finset.univ := fun h => by
          have := h ▸ Finset.mem_univ x
          simp at this
        exact (ih _ hss hnu).2 x (by simp)
    exact ⟨h1, fun x hx => by
      rw [sum_rankedAfter_pathDistribution hq (Finset.mem_compl.1 hx), h1, ← hKq A x hx]⟩

/-! ### Falmagne's construction -/

/-- The conditional probability of `x` after the set `A` in (7.4), p. 100: `K_{x,A}` divided by the
sum of the `K_{y,A}`. If that sum is zero, `A` has probability zero as an upper set and the value is
immaterial; it is set to the uniform one. -/
noncomputable def falmagneStep (P : Finset X → X → ℝ) (x : X) (A : Finset X) : ℝ :=
  if ∑ y ∈ Aᶜ, blockMarschak P y A = 0 then (Aᶜ.card : ℝ)⁻¹
  else blockMarschak P x A / ∑ y ∈ Aᶜ, blockMarschak P y A

/-- The conditional probabilities of the next element sum to one. -/
theorem sum_falmagneStep (P : Finset X → X → ℝ) {A : Finset X} (hA : A ≠ Finset.univ) :
    ∑ x ∈ Aᶜ, falmagneStep P x A = 1 := by
  have hne : Aᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hA
  unfold falmagneStep
  split_ifs with h
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hne))
  · rw [← Finset.sum_div, div_self h]

/-- The conditional probabilities are nonnegative if the Block-Marschak polynomials are. -/
theorem falmagneStep_nonneg {P : Finset X → X → ℝ}
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak P x A) (A : Finset X) (x : X) (hx : x ∈ Aᶜ) :
    0 ≤ falmagneStep P x A := by
  unfold falmagneStep
  split_ifs with h
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact div_nonneg (hK A x hx) (Finset.sum_nonneg fun y hy => hK A y hy)

/-- The defining relation of the conditional probabilities. -/
theorem blockMarschak_eq_mul_falmagneStep {P : Finset X → X → ℝ}
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak P x A) (A : Finset X) (x : X) (hx : x ∈ Aᶜ) :
    blockMarschak P x A = (∑ y ∈ Aᶜ, blockMarschak P y A) * falmagneStep P x A := by
  unfold falmagneStep
  split_ifs with h
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hK A y hy).1 h x hx
  · rw [mul_div_cancel₀ _ h]

/-- **Falmagne's distribution** (pp. 99-101): the distribution `ν` constructed in the proof of
Theorem 7.2. -/
noncomputable def falmagneDistribution (P : Finset X → X → ℝ) : StrictUtility X → ℝ :=
  pathDistribution (falmagneStep P)

/-- The values of Falmagne's distribution: `ν(M_{x,A}) = K_{x,A}`, and `∑_{y ∉ A} K_{y,A}` is the
probability that `A` is an upper set. -/
theorem falmagneDistribution_flow [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) (A : Finset X)
    (hA : A ≠ Finset.univ) :
    ∑ ω ∈ upperEvent A, falmagneDistribution C.P ω = ∑ x ∈ Aᶜ, blockMarschak C.P x A ∧
      ∀ x ∈ Aᶜ, ∑ ω ∈ rankedAfter x A, falmagneDistribution C.P ω = blockMarschak C.P x A :=
  pathDistribution_flow (fun _ h => sum_falmagneStep C.P h) (blockMarschak_eq_mul_falmagneStep hK)
    (by simpa using (lemma_7_4_II_empty C).1) (fun _ h h' => lemma_7_4_II C h h') A hA

/-- **Theorem 7.2, (III) ⇒ (I)** (Falmagne; Chambers-Echenique, pp. 99-101): if the Block-Marschak
polynomials are nonnegative, Falmagne's distribution rationalizes the system. -/
theorem theorem_7_2_III_I [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) :
    Rationalizes Set.univ C.P (falmagneDistribution C.P) := by
  have hd : IsPreferenceDistribution (falmagneDistribution C.P) :=
    pathDistribution_isPreferenceDistribution (falmagneStep_nonneg hK)
      fun _ h => sum_falmagneStep C.P h
  refine (proposition_7_3 C hd).2 fun A x hx => ?_
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  exact ((falmagneDistribution_flow C hK A hA).2 x hx).symm

/-- **Equation (7.2)** (p. 99): the cylinders of the d-sequences that enumerate `A` and then have
`x` have total probability `K_{x,A}`. -/
theorem equation_7_2 [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) (A : Finset X) (x : X)
    (hx : x ∈ Aᶜ) : ∑ l ∈ dSequences A, ∑ ω ∈ cylinder (x :: l), falmagneDistribution C.P ω =
      blockMarschak C.P x A := by
  have hA : A ≠ Finset.univ := fun h => by simp [h] at hx
  rw [← sum_rankedAfter _ (Finset.mem_compl.1 hx)]
  exact (falmagneDistribution_flow C hK A hA).2 x hx

/-- **Equation (7.3)** (p. 99): the probability of a cylinder is the sum of the probabilities of its
one-step extensions. It holds for every distribution. -/
theorem equation_7_3 (ν : StrictUtility X → ℝ) {l : List X} (hl : l.toFinset ≠ Finset.univ) :
    ∑ x ∈ l.toFinsetᶜ, ∑ ω ∈ cylinder (x :: l), ν ω = ∑ ω ∈ cylinder l, ν ω := by
  refine (sum_cylinder_eq_sum_cons ν ?_).symm
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  exact hl

/-- **Equations (7.5)-(7.7)** (p. 100): for `A` nonempty and different from `X` the cylinders of the
d-sequences that enumerate `A` have total probability
`∑_{x ∈ A} K_{x, A \ {x}} = ∑_{x ∉ A} K_{x,A}`. -/
theorem equation_7_5_to_7_7 [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) {A : Finset X} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) :
    ∑ l ∈ dSequences A, ∑ ω ∈ cylinder l, falmagneDistribution C.P ω =
        ∑ x ∈ A, blockMarschak C.P x (A \ {x}) ∧
      ∑ x ∈ A, blockMarschak C.P x (A \ {x}) = ∑ x ∈ Aᶜ, blockMarschak C.P x A := by
  have h := lemma_7_4_II C hA hA'
  rw [← sum_upperEvent, (falmagneDistribution_flow C hK A hA').1, h]
  exact ⟨rfl, rfl⟩

/-- **Equation (7.4)** (p. 100): the recursive definition of the probabilities of cylinders, with
the convention of the book that the value is zero if the denominator is zero. -/
theorem equation_7_4 [Nonempty X] (C : ChoiceProbabilities X)
    (hK : ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A) {l : List X} (hl : l.Nodup) {x : X}
    (hx : x ∉ l) :
    ∑ ω ∈ cylinder (x :: l), falmagneDistribution C.P ω =
      if ∑ l' ∈ dSequences l.toFinset, ∑ ω ∈ cylinder l', falmagneDistribution C.P ω = 0 then 0
      else (∑ ω ∈ cylinder l, falmagneDistribution C.P ω) * blockMarschak C.P x l.toFinset /
        ∑ l' ∈ dSequences l.toFinset, ∑ ω ∈ cylinder l', falmagneDistribution C.P ω := by
  have hxc : x ∈ l.toFinsetᶜ := by simpa using hx
  have hA : l.toFinset ≠ Finset.univ := fun h => by simp [h] at hxc
  have hq : ∀ A : Finset X, A ≠ Finset.univ → ∑ x ∈ Aᶜ, falmagneStep C.P x A = 1 :=
    fun _ h => sum_falmagneStep C.P h
  have hd := pathDistribution_isPreferenceDistribution (falmagneStep_nonneg hK) hq
  have hsum : ∑ l' ∈ dSequences l.toFinset, ∑ ω ∈ cylinder l', falmagneDistribution C.P ω =
      ∑ y ∈ l.toFinsetᶜ, blockMarschak C.P y l.toFinset := by
    rw [← sum_upperEvent, (falmagneDistribution_flow C hK _ hA).1]
  have hstep : ∑ ω ∈ cylinder (x :: l), falmagneDistribution C.P ω =
      (∑ ω ∈ cylinder l, falmagneDistribution C.P ω) * falmagneStep C.P x l.toFinset := by
    unfold falmagneDistribution
    rw [sum_cylinder_pathDistribution hq _ _ (List.nodup_cons.2 ⟨hx, hl⟩) rfl,
      sum_cylinder_pathDistribution hq _ _ hl rfl, pathWeight]
  split_ifs with h
  · have h2 : ∑ ω ∈ cylinder l, falmagneDistribution C.P ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l' _ => Finset.sum_nonneg fun ω _ => hd.1 ω).1 h l
        (mem_dSequences.2 ⟨hl, rfl⟩)
    rw [hstep, h2, zero_mul]
  · rw [hstep, hsum, falmagneStep, ite_eq_right (hsum ▸ h), mul_div_assoc]

end CE.StochasticChoice
