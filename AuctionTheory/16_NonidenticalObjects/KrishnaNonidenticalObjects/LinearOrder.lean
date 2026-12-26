/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.AllocationProblem
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Linearly ordered objects and the linear programming relaxation

Krishna, *Auction Theory*, §16.5, p. 235. The objects are `a₁, …, aₙ`, here `Fin n`; they are
complements, and the values are strictly superadditive only among adjacent objects
(`IsAdjacentOnly`). The book claims that the integer program can then be solved as a linear program.

* `claim_16_linear_order`: the maximal value of the linear relaxation is `W(x)`, and it is attained
  by a `0`-`1` solution. The constraint (16.12) is not needed for this.
* `claim_16_linear_order_unique`: if the linear program has only one solution, it is a `0`-`1`
  solution.
* `claim_16_linear_order_printed_false`: the solution need not "automatically" satisfy
  `θⁱ(S) ∈ {0, 1}`. If there are ties, even an extreme point of the feasible set can be a fractional
  solution of the linear program.
* `claim_16_relaxation_gap`: without the assumption of adjacency the relaxation can fail for
  complements.

The proof prices the objects: with `V(k)` the maximal welfare from the first `k` objects, the prices
`V(k) - V(k - 1)` support `W(x)`, because superadditivity allows adding a block of adjacent objects
to what a buyer already has.
-/

namespace Krishna.NonidenticalObjects

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Krishna, p. 235: the values are strictly superadditive only among adjacent objects. If no object
of `S` equals or is adjacent to an object of `T`, then `x(S ∪ T) = x(S) + x(T)`; for example
`x(a₁a₂a₄) = x(a₁a₂) + x(a₄)`. -/
def IsAdjacentOnly (x : PackageValue (Fin n)) : Prop :=
  ∀ S T : Finset (Fin n), (∀ s ∈ S, ∀ t ∈ T, s.val + 1 < t.val ∨ t.val + 1 < s.val) →
    x (S ∪ T) = x S + x T

/-- The objects with numbers in `[l, r)`. -/
def block (n l r : ℕ) : Finset (Fin n) := Finset.univ.filter fun a => l ≤ a.val ∧ a.val < r

/-- Membership in a block. -/
theorem mem_block {l r : ℕ} {a : Fin n} : a ∈ block n l r ↔ l ≤ a.val ∧ a.val < r := by
  simp [block]

/-- The values when only the first `k` objects are available. -/
def truncValue (x : ι → PackageValue (Fin n)) (k : ℕ) : ι → PackageValue (Fin n) :=
  fun i S => x i (S.filter fun a => a.val < k)

/-- The maximal welfare from the first `k` objects. -/
noncomputable def prefixWelfare (x : ι → PackageValue (Fin n)) (k : ℕ) : ℝ :=
  maxWelfare (truncValue x k)

/-- Giving a block of objects after the first `l` to any buyer is one way to allocate the first `r`
objects. -/
theorem prefixWelfare_add_le [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsSuperadditive (x i)) (i : ι) {l r : ℕ} (hlr : l ≤ r) :
    prefixWelfare x l + x i (block n l r) ≤ prefixWelfare x r := by
  classical
  obtain ⟨A, hA⟩ := exists_efficient (truncValue x l)
  let B : Allocation ι (Fin n) := ofAssign fun a => if l ≤ a.val then i else owner A a
  have hBm : ∀ (a : Fin n) (j : ι), a ∈ B.1 j ↔ (if l ≤ a.val then i else owner A a) = j :=
    fun a j => mem_ofAssign _ j a
  have h1 : ∀ j, x j ((A.1 j).filter fun a => a.val < l) +
      (if j = i then x i (block n l r) else 0) ≤ x j ((B.1 j).filter fun a => a.val < r) := by
    intro j
    by_cases hj : j = i
    · subst hj
      have he : (B.1 j).filter (fun a => a.val < r) =
          (A.1 j).filter (fun a => a.val < l) ∪ block n l r := by
        ext a
        simp only [Finset.mem_filter, hBm, Finset.mem_union, mem_block, mem_alloc_iff A]
        by_cases hl : l ≤ a.val
        · simp [hl]
        · simp only [hl, ↓reduceIte, false_and, or_false]
          constructor
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
      rw [he]
      simp only [↓reduceIte]
      refine hx j _ _ (Finset.disjoint_left.2 fun a h h' => ?_)
      have := (Finset.mem_filter.1 h).2
      have := (mem_block.1 h').1
      omega
    · have he : (B.1 j).filter (fun a => a.val < r) = (A.1 j).filter fun a => a.val < l := by
        ext a
        simp only [Finset.mem_filter, hBm, mem_alloc_iff A]
        by_cases hl : l ≤ a.val
        · simp only [hl, ↓reduceIte]
          constructor
          · rintro ⟨h, _⟩; exact absurd h.symm hj
          · rintro ⟨_, h⟩; omega
        · simp only [hl, ↓reduceIte]
          constructor
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
      rw [he]; simp [hj]
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at h2
  simp only [Finset.mem_univ, ↓reduceIte] at h2
  rw [prefixWelfare, equation_16_2 hA]
  exact h2.trans (welfare_le_max (truncValue x r) B)

/-- The price of an object: the increase in the maximal welfare when it is added to its
predecessors. -/
noncomputable def objectPrice (x : ι → PackageValue (Fin n)) (a : Fin n) : ℝ :=
  prefixWelfare x (a.val + 1) - prefixWelfare x a.val

/-- The prices of the objects in a block add up to the increase in the maximal welfare. -/
theorem sum_objectPrice (x : ι → PackageValue (Fin n)) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    ∑ a ∈ block n l r, objectPrice x a = prefixWelfare x r - prefixWelfare x l := by
  induction r, hlr using Nat.le_induction with
  | base =>
    have : block n l l = ∅ := Finset.eq_empty_of_forall_notMem fun a h => by
      have := mem_block.1 h
      omega
    simp [this]
  | succ r hlr ih =>
    have h1 : block n l (r + 1) = insert ⟨r, by omega⟩ (block n l r) := by
      ext a
      simp only [mem_block, Finset.mem_insert, Fin.ext_iff]
      omega
    have h2 : (⟨r, by omega⟩ : Fin n) ∉ block n l r := by simp [mem_block]
    rw [h1, Finset.sum_insert h2, ih (by omega), objectPrice]
    ring

/-- No package is worth more to any buyer than the sum of the prices of its objects. -/
theorem value_le_prices [Nonempty ι] {x : ι → PackageValue (Fin n)} (h0 : ∀ i, x i ∅ = 0)
    (hs : ∀ i, IsSuperadditive (x i)) (ha : ∀ i, IsAdjacentOnly (x i)) (i : ι) (r : ℕ) :
    r ≤ n → ∀ S : Finset (Fin n), (∀ a ∈ S, a.val < r) → x i S ≤ ∑ a ∈ S, objectPrice x a := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr S hS
    rcases r with _ | r
    · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun a h => absurd (hS a h) (by omega)
      simp [this, h0]
    · by_cases hrS : (⟨r, by omega⟩ : Fin n) ∈ S
      · -- the last maximal run of adjacent objects in `S` is `[l, r]`
        have hex : ∃ l, block n l (r + 1) ⊆ S := ⟨r, fun a h => by
          have := mem_block.1 h
          have : a = ⟨r, by omega⟩ := Fin.ext (by simp only; omega)
          rwa [this]⟩
        classical
        set l := Nat.find hex with hl
        have hlS : block n l (r + 1) ⊆ S := Nat.find_spec hex
        have hlr : l ≤ r := Nat.find_min' hex (fun a h => by
          have := mem_block.1 h
          have : a = ⟨r, by omega⟩ := Fin.ext (by simp only; omega)
          rwa [this])
        have hgap : ∀ a ∈ S, a.val < l → a.val + 1 < l := by
          intro a haS hal
          by_contra hcon
          have hal' : a.val + 1 = l := by omega
          refine Nat.find_min hex (m := a.val) (by omega) fun b hb => ?_
          have hb' := mem_block.1 hb
          rcases Nat.eq_or_lt_of_le hb'.1 with h | h
          · rwa [← Fin.ext h]
          · exact hlS (mem_block.2 ⟨by omega, hb'.2⟩)
        have hsplit : S = (S.filter fun a => a.val < l) ∪ block n l (r + 1) := by
          ext a
          simp only [Finset.mem_union, Finset.mem_filter, mem_block]
          constructor
          · intro h
            by_cases hal : a.val < l
            · exact Or.inl ⟨h, hal⟩
            · exact Or.inr ⟨by omega, hS a h⟩
          · rintro (h | h)
            · exact h.1
            · exact hlS (mem_block.2 h)
        have hdis : Disjoint (S.filter fun a => a.val < l) (block n l (r + 1)) :=
          Finset.disjoint_left.2 fun a h h' => by
            have := (Finset.mem_filter.1 h).2
            have := (mem_block.1 h').1
            omega
        have hval : x i S = x i (S.filter fun a => a.val < l) + x i (block n l (r + 1)) := by
          conv_lhs => rw [hsplit]
          refine ha i _ _ fun s hs t ht => Or.inl ?_
          have h1 := hgap s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
          have h2 := (mem_block.1 ht).1
          omega
        have h1 := ih l (by omega) (by omega) (S.filter fun a => a.val < l)
          fun a h => (Finset.mem_filter.1 h).2
        have h2 := prefixWelfare_add_le hs i (l := l) (r := r + 1) (by omega)
        have h3 := sum_objectPrice x (l := l) (r := r + 1) (by omega) hr
        rw [hval]
        conv_rhs => rw [hsplit, Finset.sum_union hdis]
        linarith
      · refine ih r (by omega) (by omega) S fun a h => ?_
        have h1 := hS a h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h2 | h2
        · exact h2
        · exact absurd (by rwa [← (Fin.ext h2 : a = ⟨r, by omega⟩)]) hrS

/-- The bound behind the claim on p. 235: for complements that are strictly superadditive only among
adjacent objects, nonnegative variables that satisfy (16.13) give at most `W(x)`. The constraint
(16.12) is not used. -/
theorem objective_le_maxWelfare [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsPackageValue (x i)) (hs : ∀ i, IsSuperadditive (x i))
    (ha : ∀ i, IsAdjacentOnly (x i)) {θ : ι → Finset (Fin n) → ℝ} (h0 : ∀ i S, 0 ≤ θ i S)
    (hob : ∀ a : Fin n, ∑ S with a ∈ S, ∑ i, θ i S ≤ 1) : objective x θ ≤ maxWelfare x := by
  classical
  have hp : ∀ a, 0 ≤ objectPrice x a := fun a => by
    have h := prefixWelfare_add_le hs (Classical.arbitrary ι) (l := a.val) (r := a.val + 1)
      (by omega)
    have := (hx (Classical.arbitrary ι)).nonneg (block n a.val (a.val + 1))
    rw [objectPrice]; linarith
  have h1 : objective x θ ≤ ∑ i, ∑ S, (∑ a ∈ S, objectPrice x a) * θ i S :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_right
        (value_le_prices (fun i => (hx i).empty) hs ha i n le_rfl S fun a _ => a.2) (h0 i S)
  have h2 : ∑ i, ∑ S, (∑ a ∈ S, objectPrice x a) * θ i S =
      ∑ a, objectPrice x a * ∑ S with a ∈ S, ∑ i, θ i S := by
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun a haS => ?_
      simp only [haS, ↓reduceIte, Finset.mul_sum]
    · intro a _ haS
      simp [haS]
  have h3 : ∑ a, objectPrice x a = maxWelfare x := by
    have hb : block n 0 n = Finset.univ := by ext a; simp [mem_block]
    have h4 := sum_objectPrice x (Nat.zero_le n) le_rfl
    have h5 : prefixWelfare x 0 = 0 := by
      have h6 : truncValue x 0 = fun _ _ => 0 := by
        funext i S; simp [truncValue, (hx i).empty]
      obtain ⟨A, hA⟩ := exists_efficient (truncValue x 0)
      rw [prefixWelfare, equation_16_2 hA, h6]
      simp [welfare]
    have h7 : truncValue x n = x := by
      funext i S; simp [truncValue]
    rw [hb, h5, prefixWelfare, h7, sub_zero] at h4
    exact h4
  rw [h2] at h1
  refine h1.trans ?_
  rw [← h3]
  exact Finset.sum_le_sum fun a _ =>
    (mul_le_mul_of_nonneg_left (hob a) (hp a)).trans_eq (mul_one _)

/-- **Claim, corrected** (Krishna, p. 235): suppose that the objects can be linearly ordered, that
they are complements, and that the values are strictly superadditive only among adjacent objects.
Then the linear program obtained from (16.11)-(16.13) by dropping `θⁱ(S) ∈ {0, 1}` has the same
maximal value as the integer program, `W(x)`, and it has a solution with all `θⁱ(S) ∈ {0, 1}`, the
one that describes an efficient allocation. -/
theorem claim_16_linear_order [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsPackageValue (x i)) (hc : ∀ i, IsComplements (x i))
    (ha : ∀ i, IsAdjacentOnly (x i)) :
    IsGreatest {w | ∃ θ, IsLPFeasible θ ∧ objective x θ = w} (maxWelfare x) ∧
      ∃ θ, IsIPFeasible θ ∧ objective x θ = maxWelfare x := by
  obtain ⟨θ, h1, h2⟩ := (equation_16_11 hx).1
  refine ⟨⟨⟨θ, h1.1, h2⟩, ?_⟩, ⟨θ, h1, h2⟩⟩
  rintro w ⟨θ', hθ', rfl⟩
  exact objective_le_maxWelfare hx (fun i => claim_16_superadditive (hx i).empty (hc i)) ha
    hθ'.nonneg hθ'.object

/-- **Claim, corrected** (Krishna, p. 235): under the same assumptions, if the linear program has
only one solution, then this solution satisfies `θⁱ(S) ∈ {0, 1}`. -/
theorem claim_16_linear_order_unique [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsPackageValue (x i)) (hc : ∀ i, IsComplements (x i))
    (ha : ∀ i, IsAdjacentOnly (x i)) {θ : ι → Finset (Fin n) → ℝ}
    (hopt : ∀ θ', IsLPFeasible θ' → objective x θ' ≤ objective x θ)
    (huniq : ∀ θ', IsLPFeasible θ' → objective x θ' = objective x θ → θ' = θ)
    (hθ : IsLPFeasible θ) : ∀ i S, θ i S = 0 ∨ θ i S = 1 := by
  obtain ⟨hg, θ', h1, h2⟩ := claim_16_linear_order hx hc ha
  have h3 := huniq θ' h1.1 (le_antisymm (hopt θ' h1.1) (h2 ▸ hg.2 ⟨θ, hθ, rfl⟩))
  exact h3 ▸ h1.2

/-! ### An instance -/

/-- The objects of `S` whose successor also belongs to `S`. -/
def adjacentPairs (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun a => ∃ b ∈ S, b.val = a.val + 1

/-- One unit of value for each object and one for each pair of adjacent objects. -/
def adjacentValue (n : ℕ) : PackageValue (Fin n) := fun S => S.card + (adjacentPairs S).card

/-- The hypotheses of `claim_16_linear_order` can be met with strict complementarity between
adjacent objects: `adjacentValue n` is monotone, the objects are complements, and the values are
strictly superadditive only among adjacent objects. -/
theorem adjacentValue_spec (n : ℕ) :
    IsPackageValue (adjacentValue n) ∧ IsComplements (adjacentValue n) ∧
      IsAdjacentOnly (adjacentValue n) ∧
      ∀ a b : Fin n, b.val = a.val + 1 →
        adjacentValue n {a} + adjacentValue n {b} < adjacentValue n {a, b} := by
  have hmono : ∀ S T : Finset (Fin n), S ⊆ T → adjacentPairs S ⊆ adjacentPairs T := by
    intro S T hST a ha
    obtain ⟨h1, b, hb, h2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨hST h1, b, hST hb, h2⟩
  refine ⟨⟨by simp [adjacentValue, adjacentPairs], fun S T hST => ?_⟩, ?_, fun S T hST => ?_, ?_⟩
  · unfold adjacentValue
    exact_mod_cast add_le_add (Finset.card_le_card hST) (Finset.card_le_card (hmono S T hST))
  · rw [equation_16_9]
    intro S T
    have h1 := Finset.card_union_add_card_inter S T
    have h2 := Finset.card_union_add_card_inter (adjacentPairs S) (adjacentPairs T)
    have h3 : (adjacentPairs S ∪ adjacentPairs T).card ≤ (adjacentPairs (S ∪ T)).card :=
      Finset.card_le_card (Finset.union_subset (hmono _ _ Finset.subset_union_left)
        (hmono _ _ Finset.subset_union_right))
    have h4 : (adjacentPairs S ∩ adjacentPairs T).card ≤ (adjacentPairs (S ∩ T)).card := by
      refine Finset.card_le_card fun a ha => ?_
      obtain ⟨hS, hT⟩ := Finset.mem_inter.1 ha
      obtain ⟨h1, b, hb, h2⟩ := Finset.mem_filter.1 hS
      obtain ⟨h1', b', hb', h2'⟩ := Finset.mem_filter.1 hT
      have : b = b' := Fin.ext (h2.trans h2'.symm)
      subst this
      exact Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨h1, h1'⟩, b, Finset.mem_inter.2 ⟨hb, hb'⟩, h2⟩
    unfold adjacentValue
    have : S.card + (adjacentPairs S).card + (T.card + (adjacentPairs T).card) ≤
        (S ∪ T).card + (adjacentPairs (S ∪ T)).card +
          ((S ∩ T).card + (adjacentPairs (S ∩ T)).card) := by omega
    exact_mod_cast this
  · have h1 : Disjoint S T := Finset.disjoint_left.2 fun a h h' => by
      have := hST a h a h'
      omega
    have h2 : adjacentPairs (S ∪ T) = adjacentPairs S ∪ adjacentPairs T := by
      refine Finset.Subset.antisymm (fun a ha => ?_)
        (Finset.union_subset (hmono _ _ Finset.subset_union_left)
          (hmono _ _ Finset.subset_union_right))
      obtain ⟨h1, b, hb, h2⟩ := Finset.mem_filter.1 ha
      rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 hb with hb | hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, b, hb, h2⟩)
      · have := hST a h1 b hb; omega
      · have := hST b hb a h1; omega
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, b, hb, h2⟩)
    have h3 : Disjoint (adjacentPairs S) (adjacentPairs T) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) h1)
    unfold adjacentValue
    rw [h2, Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h3]
    push_cast
    ring
  · intro a b hab
    have hne : a ≠ b := fun h => by rw [h] at hab; omega
    have h1 : ∀ c : Fin n, adjacentPairs {c} = ∅ := fun c => by
      refine Finset.filter_eq_empty_iff.2 fun d hd => ?_
      rintro ⟨e, he, h⟩
      rw [Finset.mem_singleton.1 hd, Finset.mem_singleton.1 he] at h
      omega
    have h2 : 0 < (adjacentPairs {a, b}).card :=
      Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨by simp, b, by simp, hab⟩⟩
    unfold adjacentValue
    rw [h1, h1, Finset.card_pair hne]
    have : (0 : ℝ) < (adjacentPairs {a, b}).card := by exact_mod_cast h2
    simp only [Finset.card_singleton, Finset.card_empty]
    push_cast
    linarith

/-! ### Fractional solutions -/

/-- Three packages of two objects each, any two of which share an object. -/
def cyclePackage : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

/-- Buyer `i` gets half of the package `cyclePackage i`. -/
noncomputable def cycleVar : Fin 3 → Finset (Fin 3) → ℝ := fun i S =>
  if cyclePackage i = S then 1 / 2 else 0

/-- `cycleVar` satisfies the constraints of the linear program. -/
theorem cycleVar_feasible : IsLPFeasible cycleVar := by
  refine ⟨fun i S => ?_, fun i => ?_, fun a => ?_⟩
  · unfold cycleVar; split_ifs <;> norm_num
  · simp only [cycleVar, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; norm_num
  · rw [Finset.sum_comm]
    simp only [cycleVar, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.sum_univ_three]
    fin_cases a <;> simp [cyclePackage] <;> norm_num

/-- The value of `cycleVar`. -/
theorem objective_cycleVar (x : Fin 3 → PackageValue (Fin 3)) :
    objective x cycleVar =
      (x 0 (cyclePackage 0) + x 1 (cyclePackage 1) + x 2 (cyclePackage 2)) / 2 := by
  simp only [objective, cycleVar, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Fin.sum_univ_three]
  ring

/-- **The claim on p. 235 is false as printed** (Krishna): the solution of the linear program need
not satisfy `θⁱ(S) ∈ {0, 1}`. With three objects and three buyers who value every object at `1`, all
the assumptions hold, and `cycleVar` is a solution of the linear program with values `1/2`. It is
even an extreme point of the feasible set. -/
theorem claim_16_linear_order_printed_false :
    ∃ x : Fin 3 → PackageValue (Fin 3), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsComplements (x i)) ∧ (∀ i, IsAdjacentOnly (x i)) ∧
      ∃ θ : Fin 3 → Finset (Fin 3) → ℝ, IsLPFeasible θ ∧
        (∀ θ', IsLPFeasible θ' → objective x θ' ≤ objective x θ) ∧
        θ ∈ Set.extremePoints ℝ {θ' | IsLPFeasible θ'} ∧ θ 0 {0, 1} = 1 / 2 := by
  let x : Fin 3 → PackageValue (Fin 3) := fun _ S => S.card
  have hadd : ∀ i, IsAdditive (x i) := fun i S => by simp [x]
  have hx : ∀ i, IsPackageValue (x i) := fun i =>
    ⟨by simp [x], fun S T hST => by simpa [x] using Finset.card_le_card hST⟩
  have hc : ∀ i, IsComplements (x i) := fun i => ((claim_16_additive _).1 (hadd i)).2.2
  have ha : ∀ i, IsAdjacentOnly (x i) := fun i S T hST => by
    have : Disjoint S T := Finset.disjoint_left.2 fun a h h' => by
      have := hST a h a h'
      omega
    simp [x, Finset.card_union_of_disjoint this]
  have hW : maxWelfare x = 3 := by
    obtain ⟨A, hA⟩ := exists_efficient x
    rw [equation_16_2 hA, welfare_additive hadd]
    simp [x]
  have hobj : objective x cycleVar = 3 := by
    rw [objective_cycleVar]
    have h2 : ∀ i, (cyclePackage i).card = 2 := by decide
    simp only [x, h2]
    norm_num
  refine ⟨x, hx, hc, ha, cycleVar, cycleVar_feasible, fun θ' h => ?_, ?_, ?_⟩
  · rw [hobj, ← hW]
    exact (claim_16_linear_order hx hc ha).1.2 ⟨θ', h, rfl⟩
  · refine mem_extremePoints.2 ⟨cycleVar_feasible, fun θ₁ h₁ θ₂ h₂ hseg => ?_⟩
    obtain ⟨a, b, hapos, hbpos, hab, he⟩ := hseg
    have hev : ∀ i S, a * θ₁ i S + b * θ₂ i S = cycleVar i S := fun i S => by
      rw [← he]; simp
    have hhalf : ∀ i, cycleVar i (cyclePackage i) = 1 / 2 := fun i => by simp [cycleVar]
    -- the weights on the three packages are determined by the three binding constraints
    have hpair : ∀ i j (c : Fin 3), i ≠ j → c ∈ cyclePackage i → c ∈ cyclePackage j →
        θ₁ i (cyclePackage i) + θ₁ j (cyclePackage j) = 1 ∧
          θ₂ i (cyclePackage i) + θ₂ j (cyclePackage j) = 1 := by
      intro i j c hij hi hj
      have k1 := pair_le_one h₁.nonneg h₁.object hij hi hj
      have k2 := pair_le_one h₂.nonneg h₂.object hij hi hj
      have e1 := hev i (cyclePackage i)
      have e2 := hev j (cyclePackage j)
      rw [hhalf] at e1 e2
      have k3 := mul_le_mul_of_nonneg_left k1 hapos.le
      have k4 := mul_le_mul_of_nonneg_left k2 hbpos.le
      constructor
      · refine le_antisymm k1 (le_of_mul_le_mul_left ?_ hapos)
        linarith
      · refine le_antisymm k2 (le_of_mul_le_mul_left ?_ hbpos)
        linarith
    have p1 := hpair 0 1 1 (by decide) (by decide) (by decide)
    have p2 := hpair 1 2 2 (by decide) (by decide) (by decide)
    have p3 := hpair 0 2 0 (by decide) (by decide) (by decide)
    have hon : ∀ i, θ₁ i (cyclePackage i) = 1 / 2 ∧ θ₂ i (cyclePackage i) = 1 / 2 := by
      refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · exact ⟨by linarith [p1.1, p2.1, p3.1], by linarith [p1.2, p2.2, p3.2]⟩
      · change θ₁ 1 (cyclePackage 1) = 1 / 2 ∧ θ₂ 1 (cyclePackage 1) = 1 / 2
        exact ⟨by linarith [p1.1, p2.1, p3.1], by linarith [p1.2, p2.2, p3.2]⟩
      · change θ₁ 2 (cyclePackage 2) = 1 / 2 ∧ θ₂ 2 (cyclePackage 2) = 1 / 2
        exact ⟨by linarith [p1.1, p2.1, p3.1], by linarith [p1.2, p2.2, p3.2]⟩
    have hall : ∀ i S, θ₁ i S = cycleVar i S ∧ θ₂ i S = cycleVar i S := by
      intro i S
      by_cases hS : cyclePackage i = S
      · subst hS; rw [hhalf]; exact hon i
      · have h0 : cycleVar i S = 0 := by simp [cycleVar, hS]
        have e := hev i S
        rw [h0] at e ⊢
        have g1 := mul_nonneg hapos.le (h₁.nonneg i S)
        have g2 := mul_nonneg hbpos.le (h₂.nonneg i S)
        exact ⟨(mul_eq_zero.1 (by linarith : a * θ₁ i S = 0)).resolve_left hapos.ne',
          (mul_eq_zero.1 (by linarith : b * θ₂ i S = 0)).resolve_left hbpos.ne'⟩
    exact ⟨funext fun i => funext fun S => (hall i S).1,
      funext fun i => funext fun S => (hall i S).2⟩
  · exact (by simp [cycleVar, cyclePackage] : cycleVar 0 {0, 1} = 1 / 2)

/-- The relaxation is not exact for complements in general (Krishna, pp. 234-235): three buyers,
each with value `2` for one of three packages of two objects that pairwise share an object. The
maximal welfare is `2`, but the linear program has the value `3`. Here the first and the third
object are complements without being adjacent. -/
theorem claim_16_relaxation_gap :
    ∃ x : Fin 3 → PackageValue (Fin 3), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsComplements (x i)) ∧ maxWelfare x = 2 ∧
      ∃ θ, IsLPFeasible θ ∧ objective x θ = 3 := by
  let x : Fin 3 → PackageValue (Fin 3) := fun i S => if cyclePackage i ⊆ S then 2 else 0
  have hne : ∀ i, ¬cyclePackage i ⊆ ∅ := by decide
  have hx : ∀ i, IsPackageValue (x i) := fun i => by
    refine ⟨by simp only [x, hne i, ↓reduceIte], fun S T hST => ?_⟩
    by_cases h : cyclePackage i ⊆ S
    · simp [x, h, h.trans hST]
    · by_cases h' : cyclePackage i ⊆ T <;> simp [x, h, h']
  have hc : ∀ i, IsComplements (x i) := fun i => by
    rw [equation_16_9]
    intro S T
    by_cases hS : cyclePackage i ⊆ S
    · have h1 : cyclePackage i ⊆ S ∪ T := hS.trans Finset.subset_union_left
      by_cases hT : cyclePackage i ⊆ T
      · simp [x, hS, hT, h1, Finset.subset_inter hS hT]
      · by_cases h2 : cyclePackage i ⊆ S ∩ T <;> simp [x, hS, hT, h1, h2]
    · by_cases hT : cyclePackage i ⊆ T
      · have h1 : cyclePackage i ⊆ S ∪ T := hT.trans Finset.subset_union_right
        by_cases h2 : cyclePackage i ⊆ S ∩ T <;> simp [x, hS, hT, h1, h2]
      · have := add_nonneg ((hx i).nonneg (S ∪ T)) ((hx i).nonneg (S ∩ T))
        simpa [x, hS, hT] using this
  refine ⟨x, hx, hc, ?_, cycleVar, cycleVar_feasible, ?_⟩
  · refine (maxWelfare_eq_of (giveAll 0) ?_ fun B => ?_).1
    · rw [welfare, Fin.sum_univ_three, giveAll_self, giveAll_of_ne (by decide),
        giveAll_of_ne (by decide), (hx 1).empty, (hx 2).empty]
      simp [x]
    · have hex : ∀ i j, i ≠ j → x i (B.1 i) = 0 ∨ x j (B.1 j) = 0 := by
        intro i j hij
        by_contra hcon
        rw [not_or] at hcon
        have h1 : cyclePackage i ⊆ B.1 i := by
          by_contra h; exact hcon.1 (by simp [x, h])
        have h2 : cyclePackage j ⊆ B.1 j := by
          by_contra h; exact hcon.2 (by simp [x, h])
        have h3 : ∀ i j, i ≠ j → ∃ c, c ∈ cyclePackage i ∧ c ∈ cyclePackage j := by decide
        obtain ⟨c, hci, hcj⟩ := h3 i j hij
        exact Finset.disjoint_left.1 (B.2.disj i j hij) (h1 hci) (h2 hcj)
      have hle : ∀ i, x i (B.1 i) ≤ 2 := fun i => by
        by_cases h : cyclePackage i ⊆ B.1 i <;> simp [x, h]
      rw [welfare, Fin.sum_univ_three]
      rcases hex 0 1 (by decide) with h | h <;> rcases hex 1 2 (by decide) with k | k <;>
        rcases hex 0 2 (by decide) with m | m <;> linarith [hle 0, hle 1, hle 2]
  · rw [objective_cycleVar]
    simp [x]
    norm_num

end Krishna.NonidenticalObjects
