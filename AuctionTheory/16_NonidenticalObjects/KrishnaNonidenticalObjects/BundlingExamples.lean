/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.Bundling
import KrishnaNonidenticalObjects.Substitutes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Example 16.1 and Problems 16.1-16.2

Krishna, *Auction Theory*, pp. 233 and 237. Objects `a, b` are `0, 1 : Fin 2`, and buyers `1, 2, 3`
are `0, 1, 2 : Fin 3`. `twoGoods a b ab` is the value vector with the entries `a`, `b`, `ab` of the
book's tables. All payments are computed for every efficient allocation rule.

* `example_16_1`: with three buyers and complements, revenue is `13` if the objects are sold
  separately and `12` if they are sold as one bundle.
* `claim_16_three_buyers`: with three buyers either way of selling can raise more revenue, whether
  the objects are substitutes or complements.
* `problem_16_1_a`, `problem_16_1_b`, `problem_16_2_a`.
-/

namespace Krishna.NonidenticalObjects

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Two objects -/

/-- The value vector for two objects with `x(a) = a`, `x(b) = b` and `x(ab) = ab`. -/
def twoGoods (a b ab : ℝ) : PackageValue (Fin 2) := fun S =>
  if 0 ∈ S then if 1 ∈ S then ab else a else if 1 ∈ S then b else 0

/-- The standing assumptions for two objects. -/
theorem isPackageValue_twoGoods {a b ab : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ ab)
    (h2 : b ≤ ab) : IsPackageValue (twoGoods a b ab) := by
  refine ⟨by simp [twoGoods], fun S T hST => ?_⟩
  have h0 := @hST 0
  have h1' := @hST 1
  unfold twoGoods
  split_ifs <;> first | linarith | (exfalso; tauto)

/-- The entries of the table. -/
theorem twoGoods_apply (a b ab : ℝ) :
    twoGoods a b ab {0} = a ∧ twoGoods a b ab {1} = b ∧ twoGoods a b ab {0, 1} = ab ∧
      twoGoods a b ab Finset.univ = ab ∧ twoGoods a b ab ∅ = 0 := by
  simp [twoGoods]

/-- The value vector `0`. -/
theorem twoGoods_zero : twoGoods 0 0 0 = 0 := by funext S; simp [twoGoods]

/-- Two objects are complements iff `x(a) + x(b) ≤ x(ab)`, and substitutes iff
`x(ab) ≤ x(a) + x(b)`. -/
theorem twoGoods_iff (a b ab : ℝ) :
    (IsComplements (twoGoods a b ab) ↔ a + b ≤ ab) ∧
      (IsSubstitutes (twoGoods a b ab) ↔ ab ≤ a + b) := by
  have hs : ∀ (c : Fin 2) (S T : Finset (Fin 2)), c ∉ S → c ∉ T → S ⊂ T →
      (c = 0 ∧ S = ∅ ∧ T = {1}) ∨ (c = 1 ∧ S = ∅ ∧ T = {0}) := by decide
  constructor
  · constructor
    · intro h
      have := h 0 ∅ {1} (by simp) (by simp) (by decide)
      simp [twoGoods] at this
      linarith
    · intro h c S T hS hT hST
      rcases hs c S T hS hT hST with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [twoGoods] <;>
        linarith
  · constructor
    · intro h
      have := h 0 ∅ {1} (by simp) (by simp) (by decide)
      simp [twoGoods] at this
      linarith
    · intro h c S T hS hT hST
      rcases hs c S T hS hT hST with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [twoGoods] <;>
        linarith

omit [DecidableEq ι] in
/-- Welfare with two objects, in terms of the buyers who receive `a` and `b`. -/
theorem welfare_twoGoods [DecidableEq ι] (a b ab : ι → ℝ) (A : Allocation ι (Fin 2)) :
    welfare (fun i => twoGoods (a i) (b i) (ab i)) A.1 =
      if owner A 0 = owner A 1 then ab (owner A 0) else a (owner A 0) + b (owner A 1) := by
  simp only [welfare, twoGoods, mem_alloc_iff]
  by_cases h : owner A 0 = owner A 1
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (owner A 1)]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  · simp only [h, ↓reduceIte]
    have : ∀ i, (if owner A 0 = i then if owner A 1 = i then ab i else a i
        else if owner A 1 = i then b i else 0) =
        (if owner A 0 = i then a i else 0) + if owner A 1 = i then b i else 0 := by
      intro i
      by_cases h0 : owner A 0 = i
      · have h1 : owner A 1 ≠ i := fun h1 => h (h0.trans h1.symm)
        simp [h0, h1]
      · simp [h0]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [Fintype ι] in
/-- Replacing one row of the table by zeros. -/
theorem update_twoGoods (a b ab : ι → ℝ) (i : ι) :
    Function.update (fun j => twoGoods (a j) (b j) (ab j)) i 0 = fun j =>
      twoGoods (Function.update a i 0 j) (Function.update b i 0 j) (Function.update ab i 0 j) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [twoGoods_zero]
  · simp [Function.update_of_ne hj]

/-- The allocation that gives `a` to buyer `p` and `b` to buyer `q`. -/
def giveTwo (p q : ι) : Allocation ι (Fin 2) := ofAssign ![p, q]

/-- The owners in `giveTwo p q`. -/
@[simp] theorem owner_giveTwo (p q : ι) :
    owner (giveTwo p q) 0 = p ∧ owner (giveTwo p q) 1 = q :=
  ⟨(mem_alloc_iff _ _ _).1 (by simp [giveTwo]), (mem_alloc_iff _ _ _).1 (by simp [giveTwo])⟩

/-- An allocation of two objects is determined by the owners. -/
theorem eq_giveTwo {A : Allocation ι (Fin 2)} {p q : ι} (hp : owner A 0 = p)
    (hq : owner A 1 = q) : A = giveTwo p q := by
  refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
  rw [mem_alloc_iff, giveTwo, mem_ofAssign]
  fin_cases a
  · simp [hp]
  · simp [hq]

/-- `W` for two objects: an upper bound for all pairs of owners that is attained. -/
theorem maxWelfare_twoGoods {a b ab : ι → ℝ} {c : ℝ} (p q : ι)
    (hpq : (if p = q then ab p else a p + b q) = c)
    (h : ∀ p q, (if p = q then ab p else a p + b q) ≤ c) :
    maxWelfare (fun i => twoGoods (a i) (b i) (ab i)) = c ∧
      IsEfficient (fun i => twoGoods (a i) (b i) (ab i)) (giveTwo p q) := by
  refine maxWelfare_eq_of _ ?_ fun B => ?_
  · rw [welfare_twoGoods, (owner_giveTwo p q).1, (owner_giveTwo p q).2, hpq]
  · rw [welfare_twoGoods]; exact h _ _

/-- The revenue from selling one bundle if buyer `w` has the highest value for `K` and `p` is the
highest value among the others. -/
theorem single_bundle_second_price {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {x : ι → PackageValue K} (hx : ∀ i, IsPackageValue (x i))
    {S : AllocationRule ι (singleBundle K).parts}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) (w : ι) {p : ℝ}
    (hw : ∀ j, j ≠ w → x j Finset.univ < x w Finset.univ)
    (hp : IsGreatest {q | ∃ j, j ≠ w ∧ x j Finset.univ = q} p) :
    S (fun i => bundleValue (singleBundle K) (x i)) = giveAll w ∧
      vcgPay S (fun i => bundleValue (singleBundle K) (x i)) w = p ∧
      vcgRevenue S (fun i => bundleValue (singleBundle K) (x i)) = p := by
  obtain ⟨h1, h2⟩ := singleBundle_parts (K := K)
  obtain ⟨j, hj, -⟩ := hp.1
  have hN : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨j, w, hj⟩
  obtain ⟨w', hA, hmax, hlose, hpay⟩ :=
    claim_16_second_price (fun i => isPackageValue_bundle (singleBundle K) (hx i)) hS hN
  simp only [bundleValue_univ] at hmax hpay
  obtain rfl : w' = w := by
    by_contra hne
    exact absurd (hmax w) (not_le.2 (hw w' hne))
  have hp' := hpay.unique hp
  refine ⟨hA, hp', ?_⟩
  rw [vcgRevenue, Finset.sum_eq_single w' (fun i _ hi => hlose i hi) (by simp), hp']

/-! ### Example 16.1 -/

/-- The value vectors of Example 16.1 (Krishna, p. 233). -/
def exValues : Fin 3 → PackageValue (Fin 2) := fun i =>
  twoGoods (![8, 4, 7] i) (![4, 7, 1] i) (![14, 12, 10] i)

/-- The values of Example 16.1 satisfy the standing assumptions, and the objects are complements for
every buyer, strictly (Krishna, p. 233). -/
theorem example_16_1_complements :
    (∀ i, IsPackageValue (exValues i)) ∧ (∀ i, IsComplements (exValues i)) ∧
      ∀ i, exValues i {0} + exValues i {1} < exValues i {0, 1} := by
  refine ⟨fun i => ?_, fun i => (twoGoods_iff _ _ _).1.2 ?_, fun i => ?_⟩
  · refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp <;> norm_num
  · fin_cases i <;> simp <;> norm_num
  · simp only [exValues, twoGoods_apply]
    fin_cases i <;> simp <;> norm_num

/-- The welfare numbers of Example 16.1 (Krishna, p. 233): `W(x) = 15`, and `W(0, x⁻ⁱ)` is `14`,
`14` and `15` for the three buyers. The efficient allocation, `a` to buyer 1 and `b` to buyer 2, is
strictly better than every other allocation. -/
theorem example_16_1_welfare :
    maxWelfare exValues = 15 ∧ maxWelfare (Function.update exValues 0 0) = 14 ∧
      maxWelfare (Function.update exValues 1 0) = 14 ∧
      maxWelfare (Function.update exValues 2 0) = 15 ∧
      ∀ B : Allocation (Fin 3) (Fin 2), B ≠ giveTwo 0 1 → welfare exValues B.1 < 15 := by
  unfold exValues
  simp only [update_twoGoods]
  refine ⟨(maxWelfare_twoGoods 0 1 ?_ ?_).1, (maxWelfare_twoGoods 2 1 ?_ ?_).1,
    (maxWelfare_twoGoods 0 0 ?_ ?_).1, (maxWelfare_twoGoods 0 1 ?_ ?_).1, fun B hB => ?_⟩
  · simp; norm_num
  · intro p q; fin_cases p <;> fin_cases q <;> simp <;> norm_num
  · simp [Function.update]; norm_num
  · intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  · simp [Function.update]
  · intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  · simp [Function.update]; norm_num
  · intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  · rw [welfare_twoGoods]
    have hne : ¬(owner B 0 = 0 ∧ owner B 1 = 1) := fun h => hB (eq_giveTwo h.1 h.2)
    revert hne
    generalize owner B 0 = p
    generalize owner B 1 = q
    fin_cases p <;> fin_cases q <;> simp <;> norm_num

/-- **Example 16.1** (Krishna, p. 233): without bundling the VCG mechanism gives `a` to buyer 1 and
`b` to buyer 2, who pay `7` and `6`, and the revenue is `13`. The single bundle goes to buyer 1, who
pays `12`. So with three buyers it can be better to sell the objects separately, although all buyers
consider them to be complements. -/
theorem example_16_1 {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S)
    {S₁ : AllocationRule (Fin 3) (singleBundle (Fin 2)).parts}
    (hS₁ : EfficientOn (fun _ => {z | IsPackageValue z}) S₁) :
    (S exValues = giveTwo 0 1 ∧ vcgPay S exValues 0 = 7 ∧ vcgPay S exValues 1 = 6 ∧
      vcgPay S exValues 2 = 0 ∧ vcgRevenue S exValues = 13) ∧
    (S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) = giveAll 0 ∧
      vcgPay S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) 0 = 12 ∧
      vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) = 12) ∧
    vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) <
      vcgRevenue S exValues := by
  have hx := example_16_1_complements.1
  obtain ⟨hW, h0, h1, h2, huniq⟩ := example_16_1_welfare
  have hz : ∀ _ : Fin 3, (0 : PackageValue (Fin 2)) ∈ {z | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  have hA : S exValues = giveTwo 0 1 := by
    by_contra hne
    have := equation_16_2 (hS _ hx)
    rw [hW] at this
    exact absurd this (huniq _ hne).ne'
  have hv : ∀ i, exValues i ((S exValues).1 i) = ![8, 7, 0] i := by
    intro i
    simp only [exValues, twoGoods, hA, mem_alloc_iff, (owner_giveTwo (0 : Fin 3) 1).1,
      (owner_giveTwo (0 : Fin 3) 1).2]
    fin_cases i <;> simp
  have hpay : ∀ i, vcgPay S exValues i =
      ![8, 7, 0] i - (15 - maxWelfare (Function.update exValues i 0)) := fun i => by
    have := equation_16_5_truthful hS hz hx i
    rw [hv, hW] at this
    linarith
  have p0 : vcgPay S exValues 0 = 7 := by rw [hpay, h0]; simp; norm_num
  have p1 : vcgPay S exValues 1 = 6 := by rw [hpay, h1]; simp; norm_num
  have p2 : vcgPay S exValues 2 = 0 := by rw [hpay, h2]; simp
  have hrev : vcgRevenue S exValues = 13 := by
    rw [vcgRevenue, Fin.sum_univ_three, p0, p1, p2]; norm_num
  have hu : ∀ i, exValues i Finset.univ = ![14, 12, 10] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
  have hb := single_bundle_second_price hx hS₁ 0 (p := 12)
    (fun j hj => by rw [hu, hu]; fin_cases j <;> simp at hj ⊢ <;> norm_num)
    ⟨⟨1, by decide, by rw [hu]; simp⟩, by
      rintro q ⟨j, hj, rfl⟩
      rw [hu]
      fin_cases j <;> simp at hj ⊢
      norm_num⟩
  exact ⟨⟨hA, p0, p1, p2, hrev⟩, hb, by rw [hb.2.2, hrev]; norm_num⟩

/-- **Claim** (Krishna, pp. 231-232): bundling can destroy welfare. In Example 16.1 the maximal
welfare is `15`, but only `14` if the two objects are sold as one bundle. -/
theorem claim_16_bundling_inefficient :
    maxWelfare (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) = 14 ∧
      maxWelfare exValues = 15 := by
  refine ⟨?_, example_16_1_welfare.1⟩
  have hb := fun i => isPackageValue_bundle (singleBundle (Fin 2)) (example_16_1_complements.1 i)
  obtain ⟨h1, ⟨l⟩⟩ := singleBundle_parts (K := Fin 2)
  have : Nonempty (singleBundle (Fin 2)).parts := ⟨l⟩
  have hu : ∀ i, exValues i Finset.univ = ![14, 12, 10] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
  refine (maxWelfare_eq_of (giveAll 0) ?_ fun B => ?_).1
  · rw [welfare_giveAll hb, bundleValue_univ, hu]; simp
  · rw [alloc_eq_giveAll B l, welfare_giveAll hb, bundleValue_univ, hu]
    generalize owner B l = k
    fin_cases k <;> simp <;> norm_num

/-- **Claim** (Krishna, p. 233): with three buyers, whether bundling is advantageous depends on the
values. In both cases below the values are additive, so the objects are substitutes and complements
at the same time. In the first case selling separately raises `18` and the bundle `10`, in the
second case selling separately raises `0` and the bundle `3`. -/
theorem claim_16_three_buyers {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S)
    {S₁ : AllocationRule (Fin 3) (singleBundle (Fin 2)).parts}
    (hS₁ : EfficientOn (fun _ => {z | IsPackageValue z}) S₁) :
    (∃ x : Fin 3 → PackageValue (Fin 2), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsSubstitutes (x i) ∧ IsComplements (x i)) ∧ vcgRevenue S x = 18 ∧
      vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (x i)) = 10) ∧
    ∃ x : Fin 3 → PackageValue (Fin 2), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsSubstitutes (x i) ∧ IsComplements (x i)) ∧ vcgRevenue S x = 0 ∧
      vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (x i)) = 3 := by
  have hz : ∀ _ : Fin 3, (0 : PackageValue (Fin 2)) ∈ {z | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  constructor
  · let x : Fin 3 → PackageValue (Fin 2) := fun i =>
      twoGoods (![10, 0, 9] i) (![0, 10, 9] i) (![10, 10, 18] i)
    have hx : ∀ i, IsPackageValue (x i) := fun i => by
      refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp <;> norm_num
    have hu : ∀ i, x i Finset.univ = ![10, 10, 18] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
    refine ⟨x, hx, fun i => ⟨(twoGoods_iff _ _ _).2.2 ?_, (twoGoods_iff _ _ _).1.2 ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp; norm_num
    · fin_cases i <;> simp; norm_num
    · rw [vcgRevenue_eq hS hz hx, Fin.sum_univ_three]
      simp only [x, update_twoGoods]
      rw [(maxWelfare_twoGoods (c := 19) 2 1 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 19) 0 2 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 20) 0 1 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 20) 0 1 (by simp; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp <;> norm_num)).1]
      simp; norm_num
    · exact (single_bundle_second_price hx hS₁ 2 (p := 10)
        (fun j hj => by rw [hu, hu]; fin_cases j <;> simp at hj ⊢ <;> norm_num)
        ⟨⟨1, by decide, by rw [hu]; simp⟩, by
          rintro q ⟨j, hj, rfl⟩
          rw [hu]
          fin_cases j <;> simp at hj ⊢⟩).2.2
  · let x : Fin 3 → PackageValue (Fin 2) := fun i =>
      twoGoods (![4, 0, 0] i) (![0, 3, 0] i) (![4, 3, 0] i)
    have hx : ∀ i, IsPackageValue (x i) := fun i => by
      refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp
    have hu : ∀ i, x i Finset.univ = ![4, 3, 0] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
    refine ⟨x, hx, fun i => ⟨(twoGoods_iff _ _ _).2.2 ?_, (twoGoods_iff _ _ _).1.2 ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> simp
    · rw [vcgRevenue_eq hS hz hx, Fin.sum_univ_three]
      simp only [x, update_twoGoods]
      rw [(maxWelfare_twoGoods (c := 3) 1 1 (by simp [Function.update]) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update])).1,
        (maxWelfare_twoGoods (c := 4) 0 0 (by simp [Function.update]) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update])).1,
        (maxWelfare_twoGoods (c := 7) 0 1 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 7) 0 1 (by simp; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp <;> norm_num)).1]
      simp; norm_num
    · exact (single_bundle_second_price hx hS₁ 0 (p := 3)
        (fun j hj => by rw [hu, hu]; fin_cases j <;> simp at hj ⊢; norm_num)
        ⟨⟨1, by decide, by rw [hu]; simp⟩, by
          rintro q ⟨j, hj, rfl⟩
          rw [hu]
          fin_cases j <;> simp at hj ⊢⟩).2.2

/-! ### Problem 16.1 -/

/-- The value vectors of Problem 16.1 (Krishna, p. 237). The third row of the table is printed with
the label `x²`; it is buyer 3's. -/
def lowRevenueValues (ε : ℝ) : Fin 3 → PackageValue (Fin 2) := fun i =>
  twoGoods (![0, 10, 10] i) (![0, 10, 10] i) (![10 + ε, 10, 10] i)

/-- **Problem 16.1 a** (Krishna, p. 237): it is efficient to give one object to buyer 2 and the
other to buyer 3, with welfare `20`. In the VCG mechanism buyer 1 pays `0` and buyers 2 and 3 pay
`ε` each, for every selection of the efficient allocations. -/
theorem problem_16_1_a {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    (∀ i, IsPackageValue (lowRevenueValues ε i)) ∧
      IsEfficient (lowRevenueValues ε) (giveTwo 1 2) ∧ maxWelfare (lowRevenueValues ε) = 20 ∧
      vcgPay S (lowRevenueValues ε) 0 = 0 ∧ vcgPay S (lowRevenueValues ε) 1 = ε ∧
      vcgPay S (lowRevenueValues ε) 2 = ε := by
  have hx : ∀ i, IsPackageValue (lowRevenueValues ε i) := fun i => by
    refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp <;> linarith
  have hz : ∀ _ : Fin 3, (0 : PackageValue (Fin 2)) ∈ {z | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  have hW : maxWelfare (lowRevenueValues ε) = 20 ∧
      IsEfficient (lowRevenueValues ε) (giveTwo 1 2) := by
    refine maxWelfare_twoGoods 1 2 (by simp; norm_num) ?_
    intro p q; fin_cases p <;> fin_cases q <;> simp <;> linarith
  have w0 : maxWelfare (Function.update (lowRevenueValues ε) 0 0) = 20 := by
    unfold lowRevenueValues
    rw [update_twoGoods]
    refine (maxWelfare_twoGoods 1 2 (by simp [Function.update]; norm_num) ?_).1
    intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  have w1 : maxWelfare (Function.update (lowRevenueValues ε) 1 0) = 10 + ε := by
    unfold lowRevenueValues
    rw [update_twoGoods]
    refine (maxWelfare_twoGoods 0 0 (by simp [Function.update]) ?_).1
    intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> linarith
  have w2 : maxWelfare (Function.update (lowRevenueValues ε) 2 0) = 10 + ε := by
    unfold lowRevenueValues
    rw [update_twoGoods]
    refine (maxWelfare_twoGoods 0 0 (by simp [Function.update]) ?_).1
    intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> linarith
  have hv : ∀ i, lowRevenueValues ε i ((S (lowRevenueValues ε)).1 i) = ![0, 10, 10] i := by
    have he := equation_16_2 (hS _ hx)
    rw [hW.1] at he
    unfold lowRevenueValues at he
    rw [welfare_twoGoods] at he
    have key : ∀ p q i : Fin 3, (if p = q then ![10 + ε, 10, 10] p
        else ![0, 10, 10] p + ![0, 10, 10] q) = 20 →
        (if p = i then if q = i then ![10 + ε, 10, 10] i else ![0, 10, 10] i
          else if q = i then ![0, 10, 10] i else 0) = ![0, 10, 10] i := by
      intro p q i hpq
      fin_cases p <;> fin_cases q <;> first
        | (exfalso; simp at hpq; linarith)
        | (exfalso; simp at hpq; done)
        | (fin_cases i <;> simp)
    intro i
    simp only [lowRevenueValues, twoGoods, mem_alloc_iff]
    exact key _ _ i he.symm
  have hpay : ∀ i, vcgPay S (lowRevenueValues ε) i =
      ![0, 10, 10] i - (20 - maxWelfare (Function.update (lowRevenueValues ε) i 0)) := fun i => by
    have := equation_16_5_truthful hS hz hx i
    rw [hv, hW.1] at this
    linarith
  refine ⟨hx, hW.2, hW.1, ?_, ?_, ?_⟩
  · rw [hpay, w0]; simp
  · rw [hpay, w1]; simp; ring
  · rw [hpay, w2]; simp; ring

/-- **Problem 16.1 b** (Krishna, p. 237): the revenue in the VCG mechanism is `2ε`. -/
theorem problem_16_1_b {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    vcgRevenue S (lowRevenueValues ε) = 2 * ε := by
  obtain ⟨-, -, -, p0, p1, p2⟩ := problem_16_1_a h0 h1 hS
  rw [vcgRevenue, Fin.sum_univ_three, p0, p1, p2]; ring

/-! ### Problem 16.2 -/

/-- The packages of Problem 16.2 (Krishna, p. 237), with `a₁, a₂, b₁, b₂` numbered `0, 1, 2, 3`:
buyer 1 uses `a₁ b₁`, buyers 2 and 3 `a₂ b₂`, buyer 4 `b₁ b₂` and buyer 5 `a₁ a₂`. -/
def usedPackage : Fin 5 → Finset (Fin 4) := ![{0, 2}, {1, 3}, {1, 3}, {2, 3}, {0, 1}]

/-- The values of the packages in Problem 16.2 (Krishna, p. 237). -/
def usedValue : Fin 5 → ℝ := ![10, 20, 25, 10, 10]

/-- The value vectors of Problem 16.2 with free disposal: a package is worth `usedValue i` to buyer
`i` if it contains the package he has use for, and `0` otherwise. -/
def usedValues : Fin 5 → PackageValue (Fin 4) := fun i S =>
  if usedPackage i ⊆ S then usedValue i else 0

/-- The value vectors of Problem 16.2 read literally: all other packages, also larger ones, are
worth `0`. These values are not monotone. -/
def usedValuesLiteral : Fin 5 → PackageValue (Fin 4) := fun i S =>
  if S = usedPackage i then usedValue i else 0

/-- The allocation of Problem 16.2: `a₁ b₁` to buyer 1 and `a₂ b₂` to buyer 3. -/
def usedAlloc : Allocation (Fin 5) (Fin 4) := ofAssign ![0, 2, 0, 2]

/-- The arithmetic of Problem 16.2: `pᵢ ∈ {0, 1}` says whether buyer `i` gets his package. -/
theorem used_arith {p0 p1 p2 p3 p4 : ℝ} (h0 : p0 = 0 ∨ p0 = 1) (h1 : p1 = 0 ∨ p1 = 1)
    (h2 : p2 = 0 ∨ p2 = 1) (h3 : p3 = 0 ∨ p3 = 1) (h4 : p4 = 0 ∨ p4 = 1) (c1 : p0 + p3 ≤ 1)
    (c2 : p0 + p4 ≤ 1) (c3 : p1 + p2 ≤ 1) (c4 : p1 + p3 ≤ 1) (c5 : p1 + p4 ≤ 1)
    (c6 : p2 + p3 ≤ 1) (c7 : p2 + p4 ≤ 1) :
    10 * p0 + 20 * p1 + 25 * p2 + 10 * p3 + 10 * p4 ≤ 35 ∧
      20 * p1 + 25 * p2 + 10 * p3 + 10 * p4 ≤ 25 ∧
      10 * p0 + 20 * p1 + 10 * p3 + 10 * p4 ≤ 30 ∧
      (35 ≤ 10 * p0 + 20 * p1 + 25 * p2 + 10 * p3 + 10 * p4 → p0 = 1 ∧ p2 = 1) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> first
    | (exfalso; linarith)
    | (refine ⟨by norm_num, by norm_num, by norm_num, fun h => ?_⟩
       first | exact ⟨rfl, rfl⟩ | (exfalso; linarith))

/-- The combinatorial bounds behind Problem 16.2. The packages of two buyers who need the same
object cannot both be provided. -/
theorem usedPackage_bounds (A : Allocation (Fin 5) (Fin 4)) :
    let y : Fin 5 → ℝ := fun i => usedValues i (A.1 i)
    y 0 + y 1 + y 2 + y 3 + y 4 ≤ 35 ∧ y 1 + y 2 + y 3 + y 4 ≤ 25 ∧
      y 0 + y 1 + y 3 + y 4 ≤ 30 ∧ (35 ≤ y 0 + y 1 + y 2 + y 3 + y 4 → A = usedAlloc) := by
  intro y
  let p : Fin 5 → ℝ := fun i => if usedPackage i ⊆ A.1 i then 1 else 0
  have hp : ∀ i, p i = 0 ∨ p i = 1 := fun i => by
    by_cases h : usedPackage i ⊆ A.1 i <;> simp [p, h]
  have hsub : ∀ i, p i = 1 → usedPackage i ⊆ A.1 i := fun i h => by
    by_contra hn
    simp [p, hn] at h
  have hc : ∀ i j (a : Fin 4), i ≠ j → a ∈ usedPackage i → a ∈ usedPackage j →
      p i + p j ≤ 1 := by
    intro i j a hij hi hj
    rcases hp i with h | h <;> rcases hp j with k | k <;> rw [h, k] <;> norm_num
    exact Finset.disjoint_left.1 (A.2.disj i j hij) (hsub i h hi) (hsub j k hj)
  have hy : ∀ i, y i = usedValue i * p i := fun i => by
    by_cases h : usedPackage i ⊆ A.1 i <;> simp [y, usedValues, p, h]
  obtain ⟨a1, a2, a3, a4⟩ := used_arith (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
    (hc 0 3 2 (by decide) (by decide) (by decide)) (hc 0 4 0 (by decide) (by decide) (by decide))
    (hc 1 2 1 (by decide) (by decide) (by decide)) (hc 1 3 3 (by decide) (by decide) (by decide))
    (hc 1 4 1 (by decide) (by decide) (by decide)) (hc 2 3 3 (by decide) (by decide) (by decide))
    (hc 2 4 1 (by decide) (by decide) (by decide))
  have v : usedValue 0 = 10 ∧ usedValue 1 = 20 ∧ usedValue 2 = 25 ∧ usedValue 3 = 10 ∧
      usedValue 4 = 10 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]
  refine ⟨a1, a2, a3, fun h => ?_⟩
  obtain ⟨h0, h2⟩ := a4 h
  have g0 := hsub 0 h0
  have g2 := hsub 2 h2
  refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
  rw [mem_alloc_iff, usedAlloc, mem_ofAssign]
  have key : owner A a = ![0, 2, 0, 2] a := by
    fin_cases a
    · exact (mem_alloc_iff A 0 0).1 (g0 (by decide))
    · exact (mem_alloc_iff A 2 1).1 (g2 (by decide))
    · exact (mem_alloc_iff A 0 2).1 (g0 (by decide))
    · exact (mem_alloc_iff A 2 3).1 (g2 (by decide))
  rw [key]

/-- The computation behind Problem 16.2, for any values that agree with the table and give the other
packages at most their value under free disposal. -/
theorem problem_16_2_general {x : Fin 5 → PackageValue (Fin 4)} (hx0 : ∀ i S, 0 ≤ x i S)
    (hx1 : ∀ i S, x i S ≤ usedValues i S) (hx2 : ∀ i, x i (usedPackage i) = usedValue i)
    {X : Fin 5 → Set (PackageValue (Fin 4))} (hX : ∀ i, x i ∈ X i) (h0 : ∀ i, 0 ∈ X i)
    {S : AllocationRule (Fin 5) (Fin 4)} (hS : EfficientOn X S) :
    IsEfficient x usedAlloc ∧ maxWelfare x = 35 ∧ S x = usedAlloc ∧
      (∀ i, vcgPay S x i = ![0, 0, 20, 0, 0] i) ∧ vcgRevenue S x = 20 := by
  have he : ∀ i, x i ∅ = 0 := fun i => by
    refine le_antisymm ((hx1 i ∅).trans (le_of_eq ?_)) (hx0 i ∅)
    fin_cases i <;> simp [usedValues, usedPackage]
  have u : usedAlloc.1 0 = usedPackage 0 ∧ usedAlloc.1 1 = ∅ ∧ usedAlloc.1 2 = usedPackage 2 ∧
      usedAlloc.1 3 = ∅ ∧ usedAlloc.1 4 = ∅ := by decide
  have hu : ∀ i, x i (usedAlloc.1 i) = ![10, 0, 25, 0, 0] i := by
    intro i
    fin_cases i
    · change x 0 (usedAlloc.1 0) = 10
      rw [u.1, hx2]; rfl
    · change x 1 (usedAlloc.1 1) = 0
      rw [u.2.1, he]
    · change x 2 (usedAlloc.1 2) = 25
      rw [u.2.2.1, hx2]; rfl
    · change x 3 (usedAlloc.1 3) = 0
      rw [u.2.2.2.1, he]
    · change x 4 (usedAlloc.1 4) = 0
      rw [u.2.2.2.2, he]
  have hw : ∀ B : Allocation (Fin 5) (Fin 4), welfare x B.1 ≤ 35 := fun B => by
    have := (usedPackage_bounds B).1
    rw [welfare, Fin.sum_univ_five]
    linarith [hx1 0 (B.1 0), hx1 1 (B.1 1), hx1 2 (B.1 2), hx1 3 (B.1 3), hx1 4 (B.1 4)]
  have hwu : welfare x usedAlloc.1 = 35 := by
    simp only [welfare, hu, Fin.sum_univ_five]; simp; norm_num
  obtain ⟨hW, hE⟩ := maxWelfare_eq_of usedAlloc hwu hw
  have hoth : ∀ i, othersWelfare x i usedAlloc.1 = 35 - ![10, 0, 25, 0, 0] i := fun i => by
    have := welfare_eq x i usedAlloc.1
    rw [hwu, hu] at this
    linarith
  have hge : ∀ i, 35 - ![10, 0, 25, 0, 0] i ≤ maxWelfare (Function.update x i 0) := fun i =>
    hoth i ▸ othersWelfare_le x i usedAlloc
  have hle : ∀ i, maxWelfare (Function.update x i 0) ≤ 35 := fun i =>
    (maxWelfare_zero_le (hx0 i)).trans hW.le
  have hsum : ∀ (i : Fin 5) (B : Allocation (Fin 5) (Fin 4)), othersWelfare x i B.1 =
      x 0 (B.1 0) + x 1 (B.1 1) + x 2 (B.1 2) + x 3 (B.1 3) + x 4 (B.1 4) - x i (B.1 i) :=
    fun i B => by
      have := welfare_eq x i B.1
      rw [welfare, Fin.sum_univ_five] at this
      linarith
  have w0 : maxWelfare (Function.update x 0 0) = 25 := by
    refine le_antisymm (maxWelfare_le fun B => ?_) (le_trans (by simp; norm_num) (hge 0))
    have := (usedPackage_bounds B).2.1
    rw [welfare_update_zero, hsum]
    linarith [hx1 1 (B.1 1), hx1 2 (B.1 2), hx1 3 (B.1 3), hx1 4 (B.1 4)]
  -- without buyer 3 the package `a₂ b₂` goes to buyer 2
  have w2 : maxWelfare (Function.update x 2 0) = 30 := by
    refine le_antisymm (maxWelfare_le fun B => ?_) ?_
    · have := (usedPackage_bounds B).2.2.1
      rw [welfare_update_zero, hsum]
      linarith [hx1 0 (B.1 0), hx1 1 (B.1 1), hx1 3 (B.1 3), hx1 4 (B.1 4)]
    · let C : Allocation (Fin 5) (Fin 4) := ofAssign ![0, 1, 0, 1]
      have hC : C.1 0 = usedPackage 0 ∧ C.1 1 = usedPackage 1 ∧ C.1 3 = ∅ ∧ C.1 4 = ∅ := by
        decide
      have := othersWelfare_le x 2 C
      rw [hsum, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hx2, hx2, he, he] at this
      have v0 : usedValue 0 = 10 := rfl
      have v1 : usedValue 1 = 20 := rfl
      rw [v0, v1] at this
      linarith
  have w1 : ∀ i, i = 1 ∨ i = 3 ∨ i = 4 → maxWelfare (Function.update x i 0) = 35 := by
    intro i hi
    refine le_antisymm (hle i) (le_trans (le_of_eq ?_) (hge i))
    rcases hi with rfl | rfl | rfl <;> simp
  have hSx : S x = usedAlloc := by
    refine (usedPackage_bounds (S x)).2.2.2 ?_
    have := equation_16_2 (hS x hX)
    rw [hW, welfare, Fin.sum_univ_five] at this
    linarith [hx1 0 ((S x).1 0), hx1 1 ((S x).1 1), hx1 2 ((S x).1 2), hx1 3 ((S x).1 3),
      hx1 4 ((S x).1 4)]
  have hpay : ∀ i, vcgPay S x i = ![0, 0, 20, 0, 0] i := fun i => by
    rw [equation_16_4 hS h0 hX, hSx, hoth]
    fin_cases i
    · change maxWelfare (Function.update x 0 0) - (35 - 10) = 0
      rw [w0]; norm_num
    · change maxWelfare (Function.update x 1 0) - (35 - 0) = 0
      rw [w1 1 (by simp)]; norm_num
    · change maxWelfare (Function.update x 2 0) - (35 - 25) = 20
      rw [w2]; norm_num
    · change maxWelfare (Function.update x 3 0) - (35 - 0) = 0
      rw [w1 3 (by simp)]; norm_num
    · change maxWelfare (Function.update x 4 0) - (35 - 0) = 0
      rw [w1 4 (by simp)]; norm_num
  refine ⟨hE, hW, hSx, hpay, ?_⟩
  simp [vcgRevenue, hpay, Fin.sum_univ_five]

/-- **Problem 16.2 a** (Krishna, p. 237): the efficient allocation gives `a₁ b₁` to buyer 1 and `a₂
b₂` to buyer 3, with welfare `35`. In the VCG mechanism buyer 3 pays `20`, and the other buyers,
buyer 1 included, pay `0`. The values are read with free disposal, as the model of §16.1 requires.
-/
theorem problem_16_2_a {S : AllocationRule (Fin 5) (Fin 4)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    (∀ i, IsPackageValue (usedValues i)) ∧ IsEfficient usedValues usedAlloc ∧
      maxWelfare usedValues = 35 ∧ S usedValues = usedAlloc ∧
      (∀ i, vcgPay S usedValues i = ![0, 0, 20, 0, 0] i) ∧ vcgRevenue S usedValues = 20 := by
  have hc : ∀ i, 0 ≤ usedValue i := by intro i; fin_cases i <;> simp [usedValue]
  have hx : ∀ i, IsPackageValue (usedValues i) := fun i => by
    refine ⟨?_, fun S T hST => ?_⟩
    · fin_cases i <;> simp [usedValues, usedPackage]
    · by_cases h : usedPackage i ⊆ S
      · simp [usedValues, h, h.trans hST]
      · by_cases h' : usedPackage i ⊆ T <;> simp [usedValues, h, h', hc]
  exact ⟨hx, problem_16_2_general (fun i S => (hx i).nonneg S) (fun _ _ => le_rfl)
    (fun i => by simp [usedValues]) hx (fun _ => isPackageValue_zero) hS⟩

/-- **Problem 16.2 a** (Krishna, p. 237) with the values as printed, where every other package, also
a larger one, is worth `0`. These values violate the monotonicity assumed in §16.1, but the
allocation and the payments are the same. The allocation rule is efficient at every profile. -/
theorem problem_16_2_a_literal {S : AllocationRule (Fin 5) (Fin 4)}
    (hS : EfficientOn (fun _ => Set.univ) S) :
    (∀ i, ¬IsPackageValue (usedValuesLiteral i)) ∧ IsEfficient usedValuesLiteral usedAlloc ∧
      maxWelfare usedValuesLiteral = 35 ∧ S usedValuesLiteral = usedAlloc ∧
      (∀ i, vcgPay S usedValuesLiteral i = ![0, 0, 20, 0, 0] i) ∧
      vcgRevenue S usedValuesLiteral = 20 := by
  have hc : ∀ i, 0 < usedValue i := by intro i; fin_cases i <;> simp [usedValue]
  have hne : ∀ i, (Finset.univ : Finset (Fin 4)) ≠ usedPackage i := by decide
  refine ⟨fun i h => ?_, problem_16_2_general (fun i S => ?_) (fun i S => ?_)
    (fun i => by simp [usedValuesLiteral]) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hS⟩
  · have := h.mono (usedPackage i) Finset.univ (Finset.subset_univ _)
    simp only [usedValuesLiteral, hne i, ↓reduceIte] at this
    exact absurd this (not_le.2 (hc i))
  · by_cases h : S = usedPackage i <;> simp [usedValuesLiteral, h, (hc i).le]
  · by_cases h : S = usedPackage i
    · simp [usedValuesLiteral, usedValues, h]
    · by_cases h' : usedPackage i ⊆ S <;> simp [usedValuesLiteral, usedValues, h, h', (hc i).le]

end Krishna.NonidenticalObjects
