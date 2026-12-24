/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Tactic.FinCases
import TopkisLattices.IncreasableCovers
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# Supermodularity on a sublattice of a finite product of chains

Topkis, *Supermodularity and Complementarity*, pp. 47-48: Theorem 2.6.3 and the remarks around it.
On an arbitrary sublattice `S` of a finite product of chains, supermodularity has to be checked only
for the unordered pairs `x`, `y` for which `S` meets the box `∏ {x i, y i}` in the four points
`x`, `y`, `x ⊔ y`, `x ⊓ y` alone.

These are exactly the pairs that correspond to distinct increasable covers for `x ⊓ y` in the part
of `S` inside the box (`claim_2_6_four_points_iff_covers`). Covers in `S` itself would not be
enough: `claim_2_6_covers_in_set_false`.
-/

namespace Topkis.SupermodularFunctions

/-- The two cases of the induction for Theorem 2.6.3. If `x`, `y` are unordered in a sublattice of
a product of chains and the box spanned by them contains a fifth point of `S`, then there is a point
of `S` in the box strictly between `x ⊓ y` and one of `x`, `y`. -/
theorem exists_between_of_box_ne {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) {x y : ∀ i, X i} (hx : x ∈ S) (hy : y ∈ S)
    (hne : S ∩ Set.univ.pi (fun i => {x i, y i}) ≠ {x, y, x ⊔ y, x ⊓ y}) :
    ∃ a ∈ S, (∀ i, a i = x i ∨ a i = y i) ∧
      ((x ⊓ y < a ∧ a < x) ∨ (x ⊓ y < a ∧ a < y)) := by
  by_contra hcon
  push Not at hcon
  apply hne
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzbox⟩
    have hzi : ∀ i, z i = x i ∨ z i = y i := fun i => hzbox i trivial
    have hzle : z ≤ x ⊔ y := fun i => by
      rcases hzi i with h | h <;> rw [h]
      exacts [le_sup_left, le_sup_right]
    have hlez : x ⊓ y ≤ z := fun i => by
      rcases hzi i with h | h <;> rw [h]
      exacts [inf_le_left, inf_le_right]
    have hdec : z = z ⊓ x ⊔ z ⊓ y := by rw [← inf_sup_left, inf_eq_left.2 hzle]
    have h1 := hcon (z ⊓ x) (hS.infClosed hz hx) (fun i => by
      rcases min_choice (z i) (x i) with h | h
      · exact (hzi i).imp (fun e => h.trans e) fun e => h.trans e
      · exact Or.inl h)
    have h2 := hcon (z ⊓ y) (hS.infClosed hz hy) (fun i => by
      rcases min_choice (z i) (y i) with h | h
      · exact (hzi i).imp (fun e => h.trans e) fun e => h.trans e
      · exact Or.inr h)
    have m1 : x ⊓ y ≤ z ⊓ x := le_inf hlez inf_le_left
    have m2 : x ⊓ y ≤ z ⊓ y := le_inf hlez inf_le_right
    have c1 : z ⊓ x = x ⊓ y ∨ z ⊓ x = x := by
      rcases m1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by_contra fun hn => h1.1 h (lt_of_le_of_ne inf_le_right hn))
    have c2 : z ⊓ y = x ⊓ y ∨ z ⊓ y = y := by
      rcases m2.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by_contra fun hn => h2.2 h (lt_of_le_of_ne inf_le_right hn))
    rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2 <;> rw [e1, e2] at hdec <;> rw [hdec]
    · simp
    · simp
    · simp
    · simp
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨hx, fun i _ => Or.inl rfl⟩
    · exact ⟨hy, fun i _ => Or.inr rfl⟩
    · exact ⟨hS.supClosed hx hy, fun i _ => max_choice (x i) (y i)⟩
    · exact ⟨hS.infClosed hx hy, fun i _ => min_choice (x i) (y i)⟩

/-- The lattice identities that split the pair `x`, `y` at a point `a` between `x ⊓ y` and `x`. -/
theorem split_pair_identities {α : Type*} [DistribLattice α] {x y a : α} (h1 : x ⊓ y ≤ a)
    (h2 : a ≤ x) : a ⊓ y = x ⊓ y ∧ x ⊓ (a ⊔ y) = a ∧ x ⊔ (a ⊔ y) = x ⊔ y := by
  refine ⟨le_antisymm (inf_le_inf_right y h2) (le_inf h1 inf_le_right), ?_, ?_⟩
  · rw [inf_sup_left, inf_eq_right.2 h2, sup_eq_left.2 h1]
  · rw [← sup_assoc, sup_eq_left.2 h2]

/-- **Theorem 2.6.3**, strict version (Topkis, p. 47): let `S` be a sublattice of a finite product
of chains. If `f` is strictly supermodular on `{x, y, x ⊔ y, x ⊓ y}` for all unordered `x`, `y` in
`S` for which these are the only points of `S` whose components are all taken from `x` or `y`, then
`f` is strictly supermodular on `S`. -/
theorem theorem_2_6_3_strict {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      StrictSupermodularOn f {x, y, x ⊔ y, x ⊓ y}) : StrictSupermodularOn f S := by
  classical
  cases nonempty_fintype ι
  have main : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter fun i => x i ≠ y i).card = n →
      ¬ x ≤ y → ¬ y ≤ x → f x + f y < f (x ⊔ y) + f (x ⊓ y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx y hy hn hxy hyx
      -- a split point below `x` reduces the pair to two pairs with fewer different components
      have step : ∀ u ∈ S, ∀ v ∈ S, (Finset.univ.filter fun i => u i ≠ v i).card = n →
          ¬ v ≤ u → ∀ a ∈ S, (∀ i, a i = u i ∨ a i = v i) → u ⊓ v < a → a < u →
          f u + f v < f (u ⊔ v) + f (u ⊓ v) := by
        intro u hu v hv hc hvu a ha hai h1 h2
        obtain ⟨e1, e2, e3⟩ := split_pair_identities h1.le h2.le
        have hav := hS.supClosed ha hv
        have hle : ∀ i, u i = v i → a i = v i := fun i hi =>
          (hai i).elim (fun h => h.trans hi) id
        have s1 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun hi e => hi (hle i e)
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h2
            refine ⟨i, by
              simpa using fun e => hi.ne ((hle i e).trans e.symm), ?_⟩
            simpa using (hai i).resolve_left hi.ne) a ha v hv rfl
          (fun hle' => h1.ne' (by rw [← e1, inf_eq_left.2 hle'])) fun hle' =>
            hvu (hle'.trans h2.le)
        have s2 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hi e
            apply hi
            rw [Pi.sup_apply, hle i e, sup_idem, e]
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h1
            have hau : a i = u i := (hai i).resolve_right fun e => by
              have h3 : a i ≤ u i := h2.le i
              rw [Pi.inf_apply, inf_eq_right.2 (e ▸ h3), e] at hi
              exact lt_irrefl _ hi
            have hvu' : v i < u i := by
              rw [Pi.inf_apply, hau, inf_lt_left] at hi
              exact not_le.1 hi
            refine ⟨i, by simpa using hvu'.ne', ?_⟩
            simpa [hau] using hvu'.le) u hu (a ⊔ v) hav rfl
          (fun hle' => h2.ne (by rw [← e2, inf_eq_left.2 hle'])) fun hle' =>
            hvu (le_sup_right.trans hle')
        rw [e2, e3] at s2
        rw [e1] at s1
        linarith
      by_cases hbox : S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y}
      · exact h x hx y hy hxy hyx hbox (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hxy hyx
      · obtain ⟨a, ha, hai, h1 | h1⟩ := exists_between_of_box_ne hS hx hy hbox
        · exact step x hx y hy hn hyx a ha hai h1.1 h1.2
        · have := step y hy x hx (by rw [← hn]; simp only [ne_comm]) hxy a ha
            (fun i => (hai i).symm) (by rw [inf_comm]; exact h1.1) h1.2
          rw [sup_comm, inf_comm, add_comm] at this
          exact this
  exact fun x hx y hy => main _ x hx y hy rfl

/-- **Theorem 2.6.3** (Topkis, p. 47): let `S` be a sublattice of a finite product of chains. If
`f` is supermodular on `{x, y, x ⊔ y, x ⊓ y}` for all unordered `x`, `y` in `S` for which these are
the only points of `S` whose components are all taken from `x` or `y`, then `f` is supermodular on
`S`. -/
theorem theorem_2_6_3 {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      SupermodularOn f {x, y, x ⊔ y, x ⊓ y}) : SupermodularOn f S := by
  classical
  cases nonempty_fintype ι
  have main : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter fun i => x i ≠ y i).card = n →
      ¬ x ≤ y → ¬ y ≤ x → f x + f y ≤ f (x ⊔ y) + f (x ⊓ y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx y hy hn hxy hyx
      have step : ∀ u ∈ S, ∀ v ∈ S, (Finset.univ.filter fun i => u i ≠ v i).card = n →
          ¬ v ≤ u → ∀ a ∈ S, (∀ i, a i = u i ∨ a i = v i) → u ⊓ v < a → a < u →
          f u + f v ≤ f (u ⊔ v) + f (u ⊓ v) := by
        intro u hu v hv hc hvu a ha hai h1 h2
        obtain ⟨e1, e2, e3⟩ := split_pair_identities h1.le h2.le
        have hav := hS.supClosed ha hv
        have hle : ∀ i, u i = v i → a i = v i := fun i hi =>
          (hai i).elim (fun h => h.trans hi) id
        have s1 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun hi e => hi (hle i e)
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h2
            refine ⟨i, by
              simpa using fun e => hi.ne ((hle i e).trans e.symm), ?_⟩
            simpa using (hai i).resolve_left hi.ne) a ha v hv rfl
          (fun hle' => h1.ne' (by rw [← e1, inf_eq_left.2 hle'])) fun hle' =>
            hvu (hle'.trans h2.le)
        have s2 := ih _ (by
          rw [← hc]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
          · intro i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hi e
            apply hi
            rw [Pi.sup_apply, hle i e, sup_idem, e]
          · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h1
            have hau : a i = u i := (hai i).resolve_right fun e => by
              have h3 : a i ≤ u i := h2.le i
              rw [Pi.inf_apply, inf_eq_right.2 (e ▸ h3), e] at hi
              exact lt_irrefl _ hi
            have hvu' : v i < u i := by
              rw [Pi.inf_apply, hau, inf_lt_left] at hi
              exact not_le.1 hi
            refine ⟨i, by simpa using hvu'.ne', ?_⟩
            simpa [hau] using hvu'.le) u hu (a ⊔ v) hav rfl
          (fun hle' => h2.ne (by rw [← e2, inf_eq_left.2 hle'])) fun hle' =>
            hvu (le_sup_right.trans hle')
        rw [e2, e3] at s2
        rw [e1] at s1
        linarith
      by_cases hbox : S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y}
      · exact h x hx y hy hxy hyx hbox (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · obtain ⟨a, ha, hai, h1 | h1⟩ := exists_between_of_box_ne hS hx hy hbox
        · exact step x hx y hy hn hyx a ha hai h1.1 h1.2
        · have := step y hy x hx (by rw [← hn]; simp only [ne_comm]) hxy a ha
            (fun i => (hai i).symm) (by rw [inf_comm]; exact h1.1) h1.2
          rw [sup_comm, inf_comm, add_comm] at this
          exact this
  exact supermodularOn_of_unordered fun x hx y hy => main _ x hx y hy rfl

/-- **Theorem 2.6.3** with its converse: the condition on four-point boxes characterises the
supermodular functions on a sublattice of a finite product of chains (Topkis, p. 47). -/
theorem theorem_2_6_3_iff {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S) :
    SupermodularOn f S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      f x + f y ≤ f (x ⊔ y) + f (x ⊓ y) := by
  refine ⟨fun h x hx y hy _ _ _ => h hx hy, fun h => theorem_2_6_3 hS ?_⟩
  intro x hx y hy hxy hyx hbox
  refine supermodularOn_of_unordered ?_
  rintro u hu v hv h1 h2
  have hxy' := h x hx y hy hxy hyx hbox
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact hxy'
    | (rw [sup_comm, inf_comm, add_comm]; exact hxy')
    | exact absurd le_rfl h1
    | exact absurd le_sup_left h1
    | exact absurd le_sup_right h1
    | exact absurd inf_le_left h1
    | exact absurd inf_le_right h1
    | exact absurd le_sup_left h2
    | exact absurd le_sup_right h2
    | exact absurd inf_le_left h2
    | exact absurd inf_le_right h2
    | exact absurd (inf_le_left.trans le_sup_left) h1
    | exact absurd (inf_le_left.trans le_sup_left) h2

/-- **Theorem 2.6.3** for submodular functions (Topkis, p. 47). -/
theorem theorem_2_6_3_submodular {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      SubmodularOn f {x, y, x ⊔ y, x ⊓ y}) : SubmodularOn f S := theorem_2_6_3 hS h

/-- **Theorem 2.6.3** for strictly submodular functions (Topkis, p. 47). -/
theorem theorem_2_6_3_strictSubmodular {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hS : IsSublattice S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ x ≤ y → ¬ y ≤ x →
      S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} →
      StrictSubmodularOn f {x, y, x ⊔ y, x ⊓ y}) : StrictSubmodularOn f S :=
  theorem_2_6_3_strict hS h

/-! ### Increasable covers -/

/-- The pairs of Theorem 2.6.3 are the pairs that correspond to distinct increasable covers for
`x ⊓ y` in the part `B` of `S` inside the box spanned by `x` and `y` (Topkis, p. 47, text). -/
theorem claim_2_6_four_points_iff_covers {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) {x y : ∀ i, X i}
    (hx : x ∈ S) (hy : y ∈ S) :
    (¬ x ≤ y ∧ ¬ y ≤ x ∧ S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y}) ↔
      ∃ I J, I ≠ J ∧
        Lattices.IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I ∧
        Lattices.IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J ∧
        Lattices.CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I x ∧
        Lattices.CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J y := by
  constructor
  · rintro ⟨hxy, hyx, hbox⟩
    obtain ⟨z, hz, w, hw, -, ⟨I, J, hIJ, hI, hJ, hzI, hwJ⟩, hzx, hwy, h1, h2⟩ :=
      Lattices.theorem_2_2_3_c hS hx hy hxy hyx
    have hzm : z ≠ x ⊓ y := fun e => h2.ne (by rw [e, sup_eq_left.2 inf_le_right])
    have hwm : w ≠ x ⊓ y := fun e => h1.ne (by rw [e, sup_eq_left.2 inf_le_left])
    have hzx' : z = x := by
      rw [hbox] at hz
      rcases hz with h | h | h | h
      · exact h
      · exact absurd (h ▸ hzx) hyx
      · exact absurd (le_sup_right.trans (h ▸ hzx)) hyx
      · exact absurd h hzm
    have hwy' : w = y := by
      rw [hbox] at hw
      rcases hw with h | h | h | h
      · exact absurd (h ▸ hwy) hxy
      · exact h
      · exact absurd (le_sup_left.trans (h ▸ hwy)) hxy
      · exact absurd h hwm
    subst hzx' hwy'
    exact ⟨I, J, hIJ, hI, hJ, hzI, hwJ⟩
  · rintro ⟨I, J, hIJ, hI, hJ, hxI, hyJ⟩
    have hB : IsSublattice (S ∩ Set.univ.pi fun i => {x i, y i}) :=
      hS.inter (isSublattice_box fun _ =>
        ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩)
    have hbox := Lattices.theorem_2_2_3_b hB hI hJ hIJ hxI hyJ
    rw [Set.inter_assoc, Set.inter_self] at hbox
    refine ⟨fun hle => ?_, fun hle => ?_, hbox⟩
    · obtain ⟨i, hi⟩ := hI.1
      have := (hxI.2.2 i).2 hi
      rw [inf_eq_left.2 hle] at this
      exact lt_irrefl _ this
    · obtain ⟨i, hi⟩ := hJ.1
      have := (hyJ.2.2 i).2 hi
      rw [inf_eq_right.2 hle] at this
      exact lt_irrefl _ this

/-- The sublattice of the counterexample `claim_2_6_covers_in_set_false`: the second component
jumps from `0` to `1` when the first one reaches `1`; the third is free. -/
def jumpSet : Set (Fin 3 → ℝ) := {v | (v 0 < 1 ∧ v 1 = 0) ∨ (1 ≤ v 0 ∧ v 1 = 1)}

/-- `jumpSet` is a sublattice of `ℝ³`. -/
theorem isSublattice_jumpSet : IsSublattice jumpSet := by
  constructor
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) y (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact Or.inl ⟨by simp [h1, h3], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h3], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h1], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h1], by simp [h2, h4]⟩
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) y (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact Or.inl ⟨by simp [h1], by simp [h2, h4]⟩
    · exact Or.inl ⟨by simp [h1], by simp [h2, h4]⟩
    · exact Or.inl ⟨by simp [h3], by simp [h2, h4]⟩
    · exact Or.inr ⟨by simp [h1, h3], by simp [h2, h4]⟩

/-- In Theorem 2.6.3 the increasable covers have to be taken inside the box of the two points. For
covers in the sublattice `S` itself the condition is too weak (Topkis, p. 47, text): on `jumpSet`
the function `-v₂ v₃` satisfies the inequality for all pairs that correspond to distinct increasable
covers for `x ⊓ y` in `S`, but it is not supermodular. -/
theorem claim_2_6_covers_in_set_false :
    (∀ x ∈ jumpSet, ∀ y ∈ jumpSet, (∃ I J, I ≠ J ∧
      Lattices.IsIncreasableCover jumpSet (x ⊓ y) I ∧
      Lattices.IsIncreasableCover jumpSet (x ⊓ y) J ∧
      Lattices.CorrespondsTo jumpSet (x ⊓ y) I x ∧
      Lattices.CorrespondsTo jumpSet (x ⊓ y) J y) →
      -(x 1 * x 2) + -(y 1 * y 2) ≤ -((x ⊔ y) 1 * (x ⊔ y) 2) + -((x ⊓ y) 1 * (x ⊓ y) 2)) ∧
    ¬ SupermodularOn (fun v : Fin 3 → ℝ => -(v 1 * v 2)) jumpSet := by
  constructor
  · rintro x hx y hy ⟨I, J, hIJ, hI, hJ, hxI, hyJ⟩
    -- the second component is constant on each pair of covers
    have key : ∀ (m z : Fin 3 → ℝ) (K : Set (Fin 3)), m ∈ jumpSet →
        Lattices.IsIncreasableCover jumpSet m K → Lattices.CorrespondsTo jumpSet m K z →
        m 1 = z 1 := by
      intro m z K hm hK hz
      by_contra hne
      have hlt : m 1 < z 1 := lt_of_le_of_ne (hz.2.1 1) hne
      have h1K : (1 : Fin 3) ∈ K := (hz.2.2 1).1 hlt
      have hm0 : m 0 < 1 ∧ m 1 = 0 := by
        rcases hm with h | h
        · exact h
        · rcases hz.1 with h' | h' <;> linarith
      have hz0 : 1 ≤ z 0 := by
        rcases hz.1 with h' | h'
        · linarith
        · exact h'.1
      have h0K : (0 : Fin 3) ∈ K := (hz.2.2 0).1 (by linarith)
      have hinc : Lattices.IsIncreasable jumpSet m {0} :=
        Lattices.isIncreasable_singleton (a := (m 0 + 1) / 2) (by linarith)
          (Or.inl ⟨by simp; linarith, by simpa using hm0.2⟩)
      have := hK.eq_singleton hinc h0K
      rw [this] at h1K
      simp at h1K
    have hm := isSublattice_jumpSet.infClosed hx hy
    have e1 := key _ _ _ hm hI hxI
    have e2 := key _ _ _ hm hJ hyJ
    have e3 : (x ⊔ y) 1 = x 1 := by rw [Pi.sup_apply, ← e1, ← e2, sup_idem]
    rw [e1] at e2
    rw [e3, e1, ← e2, Pi.sup_apply, Pi.inf_apply]
    have : x 2 ⊔ y 2 + x 2 ⊓ y 2 = x 2 + y 2 := max_add_min (x 2) (y 2)
    have := congrArg (x 1 * ·) this
    linarith
  · intro h
    have := h (x := ![1, 1, 0]) (Or.inr (by simp)) (y := ![0, 0, 1]) (Or.inl (by simp))
    simp at this
    norm_num at this

end Topkis.SupermodularFunctions
