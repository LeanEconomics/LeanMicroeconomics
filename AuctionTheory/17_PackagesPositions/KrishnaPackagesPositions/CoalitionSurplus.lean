/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.PriceProcess

/-!
# The surplus of coalitions of bidders

Krishna, *Auction Theory*, §17.1.2, p. 242, and Problem 17.4, p. 248.

* `surplus x I` is the book's `w(I)`: the maximum over the allocations `S` of all the objects to all
  the bidders of `∑_{i ∈ I} xⁱ(Sⁱ)`. Objects that go to bidders outside `I` add nothing.
* `surplus_univ`, `surplus_erase`: `w(N) = W(x)` and `w(N \ i) = W(0, x⁻ⁱ)`.
* `equation_17_1`: the payoff in the VCG mechanism is `w(N) - w(N \ i)`.
* `lemma_17_1`: if all bidders satisfy the gross substitutes condition, `w` is submodular. The book
  omits the proof.
* `problem_17_4`: the case of identical objects and identical buyers.

**The proof of Lemma 17.1.** For nonnegative item prices `p` the *dual value*
`∑_{i ∈ I} Vᵢ(p) + ∑_a p_a`, where `Vᵢ` is the maximal profit at the prices `p`, is at least `w(I)`.
If `I` is not the set of all bidders, the dual value is arbitrarily close to `w(I)` for some prices
(`exists_dual_price`), by the ascending process of the module `PriceProcess`. Take such prices `p`
for `I ∪ i` and `q` for `I ∪ j`. Then the prices `max(p, q)` for `I ∪ i ∪ j` and `min(p, q)` for `I`
give the inequality, since each `Vᵢ` is submodular and falls if prices rise. Monotone values are not
needed.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-- Krishna, p. 242: the maximal surplus `w(I)` attainable by the bidders in `I` from an optimal
allocation of all the objects. -/
noncomputable def surplus (x : ι → PackageValue K) (I : Finset ι) : ℝ :=
  ⨆ A : Allocation ι K, ∑ i ∈ I, x i (A.1 i)

/-- No allocation gives the bidders in `I` more than `w(I)`. -/
theorem le_surplus (x : ι → PackageValue K) (I : Finset ι) (A : Allocation ι K) :
    ∑ i ∈ I, x i (A.1 i) ≤ surplus x I := by
  classical
  exact le_ciSup (f := fun A : Allocation ι K => ∑ i ∈ I, x i (A.1 i))
    (Set.finite_range _).bddAbove A

/-- The maximum in the definition of `w(I)` is attained. -/
theorem exists_surplus [Nonempty ι] (x : ι → PackageValue K) (I : Finset ι) :
    ∃ A : Allocation ι K, ∑ i ∈ I, x i (A.1 i) = surplus x I := by
  classical
  have := nonempty_allocation (ι := ι) (K := K)
  exact exists_eq_ciSup_of_finite (f := fun A : Allocation ι K => ∑ i ∈ I, x i (A.1 i))

/-- A bound for all allocations bounds `w(I)`. -/
theorem surplus_le [Nonempty ι] {x : ι → PackageValue K} {I : Finset ι} {c : ℝ}
    (h : ∀ A : Allocation ι K, ∑ i ∈ I, x i (A.1 i) ≤ c) : surplus x I ≤ c := by
  have := nonempty_allocation (ι := ι) (K := K)
  exact ciSup_le h

/-- The surplus of the empty coalition is `0`. -/
@[simp] theorem surplus_empty (x : ι → PackageValue K) : surplus x ∅ = 0 := by
  simp [surplus]

/-- Krishna, p. 242: `w(N) = W(x)`. -/
theorem surplus_univ (x : ι → PackageValue K) : surplus x Finset.univ = maxWelfare x := rfl

/-- Krishna, p. 242: `w(N \ i) = W(0, x⁻ⁱ)`. -/
theorem surplus_erase [DecidableEq ι] (x : ι → PackageValue K) (i : ι) :
    surplus x (Finset.univ.erase i) = maxWelfare (Function.update x i 0) := by
  simp only [surplus, maxWelfare, welfare_update_zero, othersWelfare]

/-- With nonnegative values the surplus does not fall if the coalition grows. -/
theorem surplus_mono [Nonempty ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S)
    {I J : Finset ι} (h : I ⊆ J) : surplus x I ≤ surplus x J :=
  surplus_le fun A => (Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hx i _).trans
    (le_surplus x J A)

/-- A single bidder gets the best package. -/
theorem surplus_singleton {x : ι → PackageValue K} {i : ι}
    (hx : IsPackageValue (x i)) : surplus x {i} = x i Finset.univ := by
  classical
  have : Nonempty ι := ⟨i⟩
  refine le_antisymm (surplus_le fun A => ?_) ?_
  · rw [Finset.sum_singleton]; exact hx.mono _ _ (Finset.subset_univ _)
  · have := le_surplus x {i} (giveAll i)
    rwa [Finset.sum_singleton, giveAll_self] at this

/-- Krishna, p. 242: the payoff of buyer `i` in the VCG mechanism in terms of `w`: his marginal
contribution to the total surplus. -/
noncomputable def vcgPayoff [DecidableEq ι] (x : ι → PackageValue K) (i : ι) : ℝ :=
  surplus x Finset.univ - surplus x (Finset.univ.erase i)

/-- **Equation (17.1)** (Krishna, p. 242): the payoff (not the payment) of buyer `i` in the VCG
mechanism of Chapter 16 is `w(N) - w(N \ i)`, whatever efficient allocations the mechanism
selects. -/
theorem equation_17_1 [DecidableEq ι] {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    (i : ι) : x i ((S x).1 i) - vcgPay S x i = vcgPayoff x i := by
  rw [equation_16_5_truthful hS h0 hx i, vcgPayoff, surplus_univ, surplus_erase]

/-- The payoff in the VCG mechanism is nonnegative for nonnegative values. -/
theorem vcgPayoff_nonneg [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S) (i : ι) :
    0 ≤ vcgPayoff x i := by
  have : Nonempty ι := ⟨i⟩
  exact sub_nonneg.2 (surplus_mono hx (Finset.erase_subset _ _))

/-! ### Duality -/

/-- The objects in the packages of an allocation are all the objects. -/
theorem sum_alloc (A : Allocation ι K) (p : K → ℝ) :
    ∑ i, ∑ a ∈ A.1 i, p a = ∑ a, p a := by
  classical
  rw [← A.2.cover, Finset.sum_biUnion fun i _ j _ hij => A.2.disj i j hij]

/-- Weak duality: at nonnegative prices, the maximal profits of the bidders in `I` and the prices of
all objects add up to at least `w(I)`. -/
theorem surplus_le_dual [Nonempty ι] (x : ι → PackageValue K) (I : Finset ι) {p : K → ℝ}
    (hp : ∀ a, 0 ≤ p a) :
    surplus x I ≤ ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a := by
  refine surplus_le fun A => ?_
  have h1 : ∑ i ∈ I, ∑ a ∈ A.1 i, p a ≤ ∑ a, p a := by
    rw [← sum_alloc A p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      Finset.sum_nonneg fun a _ => hp a
  have h2 : ∑ i ∈ I, x i (A.1 i) ≤ ∑ i ∈ I, (indirectUtility (x i) p + ∑ a ∈ A.1 i, p a) :=
    Finset.sum_le_sum fun i _ => by
      have := netProfit_le (x i) p (A.1 i)
      rw [netProfit] at this
      linarith
  rw [Finset.sum_add_distrib] at h2
  linarith

/-- Strong duality up to `δ`, for coalitions that do not contain all bidders: under the gross
substitutes condition there are nonnegative prices at which the dual value exceeds `w(I)` by at most
`δ`. -/
theorem exists_dual_price {x : ι → PackageValue K} (hx : ∀ i, GrossSubstitutes (x i))
    {I : Finset ι} {i₀ : ι} (hI : i₀ ∉ I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : K → ℝ, (∀ a, 0 ≤ p a) ∧
      ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a ≤ surplus x I + δ := by
  classical
  let c : ℝ := Fintype.card ι * Fintype.card K
  have hc : 0 ≤ c := by positivity
  let y : ι → PackageValue K := fun i => if i ∈ I then x i else 0
  have hyI : ∀ i ∈ I, y i = x i := fun i hi => by simp [y, hi]
  have hyO : ∀ i, i ∉ I → y i = 0 := fun i hi => by simp [y, hi]
  have hy : ∀ i, GrossSubstitutes (y i) := fun i => by
    by_cases hi : i ∈ I
    · rw [hyI i hi]; exact hx i
    · rw [hyO i hi]; exact grossSubstitutes_zero.nonneg
  obtain ⟨p, hp, A, hA⟩ := exists_near_equilibrium hy (hyO i₀ hI) (ε := δ / (c + 1))
    (by positivity)
  refine ⟨p, hp, ?_⟩
  have h1 : ∑ i, indirectUtility (y i) p ≤
      ∑ i, y i (A.1 i) - ∑ a, p a + c * (δ / (c + 1)) := by
    refine (Finset.sum_le_sum fun i _ => hA i).trans (le_of_eq ?_)
    simp only [netProfit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_alloc A p, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 : ∑ i ∈ I, indirectUtility (x i) p ≤ ∑ i, indirectUtility (y i) p := by
    rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_]
    · exact Finset.sum_le_sum fun i hi => by rw [hyI i hi]
    · refine le_antisymm (indirectUtility_le fun S => ?_)
        (indirectUtility_nonneg (by rw [hyO i hi]; rfl) p)
      rw [hyO i hi, netProfit, Pi.zero_apply, zero_sub, neg_nonpos]
      exact Finset.sum_nonneg fun a _ => hp a
  have h3 : ∑ i, y i (A.1 i) = ∑ i ∈ I, x i (A.1 i) := by
    rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [hyO i hi]; rfl]
    exact Finset.sum_congr rfl fun i hi => by rw [hyI i hi]
  have h4 := le_surplus x I A
  have h5 : c * (δ / (c + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Lemma 17.1 -/

omit [Fintype ι] in
/-- To prove that a set function has decreasing marginal values it is enough to compare the marginal
value of `i` before and after adding one other element `j`. -/
theorem isSubstitutes_of_pairs [DecidableEq ι] {w : Finset ι → ℝ}
    (h : ∀ (I : Finset ι) (i j : ι), i ∉ I → j ∉ I → i ≠ j →
      w (insert i (insert j I)) - w (insert j I) ≤ w (insert i I) - w I) :
    IsSubstitutes w := by
  have key : ∀ (D I : Finset ι) (i : ι), Disjoint I D → i ∉ I → i ∉ D →
      w (insert i (I ∪ D)) - w (I ∪ D) ≤ w (insert i I) - w I := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro I i _ _ _; simp
    | insert j D hj ih =>
      intro I i hd hi hiD
      rw [Finset.disjoint_insert_right] at hd
      simp only [Finset.mem_insert, not_or] at hiD
      rw [Finset.union_insert]
      exact (h (I ∪ D) i j (by simp [hi, hiD.2]) (by simp [hd.1, hj]) hiD.1).trans
        (ih I i hd.2 hi hiD.2)
  intro i I J hi hj hIJ
  have := key (J \ I) I i Finset.disjoint_sdiff hi fun hc => hj (Finset.mem_sdiff.1 hc).1
  rwa [Finset.union_sdiff_of_subset hIJ.subset] at this

/-- **Lemma 17.1** (Krishna, p. 242): if all bidders satisfy the gross substitutes condition, the
surplus function `w` is submodular: for `I ⊂ J` and `i ∉ J`,
`w(I ∪ i) - w(I) ≥ w(J ∪ i) - w(J)`. The coalition `I` may be empty. Neither monotone values nor
`x(∅) = 0` is needed. The book omits the proof. -/
theorem lemma_17_1 [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i, GrossSubstitutes (x i))
    {I J : Finset ι} {i : ι} (hIJ : I ⊂ J) (hi : i ∉ J) :
    surplus x (insert i J) - surplus x J ≤ surplus x (insert i I) - surplus x I := by
  refine isSubstitutes_of_pairs (w := surplus x) (fun I i j hi hj hij => ?_) i I J
    (fun h => hi (hIJ.subset h)) hi hIJ
  have : Nonempty ι := ⟨i⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨p, hp, h1⟩ := exists_dual_price hx (I := insert i I) (i₀ := j)
    (by simp [hj, hij.symm]) (half_pos hδ)
  obtain ⟨q, hq, h2⟩ := exists_dual_price hx (I := insert j I) (i₀ := i)
    (by simp [hi, hij]) (half_pos hδ)
  have h3 := surplus_le_dual x (insert i (insert j I)) (p := fun a => max (p a) (q a))
    fun a => le_max_of_le_left (hp a)
  have h4 := surplus_le_dual x I (p := fun a => min (p a) (q a)) fun a => le_min (hp a) (hq a)
  rw [Finset.sum_insert hi] at h1
  rw [Finset.sum_insert hj] at h2
  rw [Finset.sum_insert (by simp [hi, hij]), Finset.sum_insert hj] at h3
  have h5 := indirectUtility_anti (x i) (p := p) (q := fun a => max (p a) (q a))
    fun a => le_max_left _ _
  have h6 := indirectUtility_anti (x j) (p := q) (q := fun a => max (p a) (q a))
    fun a => le_max_right _ _
  have h7 := Finset.sum_le_sum (s := I) fun k _ => indirectUtility_submodular (hx k) hp hq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h7
  have h8 : ∑ a, max (p a) (q a) + ∑ a, min (p a) (q a) = ∑ a, p a + ∑ a, q a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => max_add_min _ _
  linarith

/-- **Lemma 17.1** (Krishna, p. 242) in the form (16.7): `w(I ∪ J) + w(I ∩ J) ≤ w(I) + w(J)`. -/
theorem lemma_17_1_lattice [DecidableEq ι] {x : ι → PackageValue K}
    (hx : ∀ i, GrossSubstitutes (x i)) : IsSubmodular (surplus x) :=
  (equation_16_7 _).1 fun _ _ _ _ hJ hIJ => lemma_17_1 hx hIJ hJ

/-- What Proposition 17.1 needs from Lemma 17.1: bidder `i` adds at least his payoff in the VCG
mechanism to the surplus of every coalition. -/
theorem vcgPayoff_le_marginal [DecidableEq ι] {x : ι → PackageValue K}
    (hx : IsSubstitutes (surplus x)) {I : Finset ι} {i : ι} (hi : i ∉ I) :
    vcgPayoff x i ≤ surplus x (insert i I) - surplus x I := by
  have h1 : I ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.2 ⟨fun h => hi (h ▸ hj), Finset.mem_univ j⟩
  rcases h1.eq_or_ssubset with h | h
  · rw [vcgPayoff, h, Finset.insert_erase (Finset.mem_univ i)]
  · have := hx i I _ hi (Finset.notMem_erase i _) h
    rwa [Finset.insert_erase (Finset.mem_univ i)] at this

/-! ### Problem 17.4 -/

/-- Krishna, Problem 17.4: the surplus `w(I)` of the first `I` of `N` identical buyers when `k`
identical units are allotted, where `x(s)` is the value of `s` units. An allocation is a vector
`(s¹, …, sᴺ)` of numbers of units that add up to `k`. -/
noncomputable def identicalSurplus (x : ℕ → ℝ) (k N I : ℕ) : ℝ :=
  ⨆ s : {s : Fin N → ℕ // ∑ i, s i = k}, ∑ i : Fin N with i.1 < I, x (s.1 i)

omit [Fintype K] [DecidableEq K] in
/-- Every vector of numbers of units that add up to `k` comes from an assignment of the units. -/
theorem exists_counts {N k : ℕ} (s : Fin N → ℕ) (hs : ∑ i, s i = k) :
    ∃ A : Allocation (Fin N) (Fin k), ∀ i, (A.1 i).card = s i := by
  let e : Fin k ≃ Σ i, Fin (s i) := Fintype.equivOfCardEq (by simp [hs])
  refine ⟨ofAssign fun a => (e a).1, fun i => ?_⟩
  have h1 : (Finset.univ.filter fun a => (e a).1 = i).card = Fintype.card (Fin (s i)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr ((e.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i))
  rw [Fintype.card_fin] at h1
  exact h1

omit [Fintype K] [DecidableEq K] in
/-- The surplus of Problem 17.4 is the surplus function of §17.1.2 for identical objects and
identical buyers. -/
theorem identicalSurplus_eq (x : ℕ → ℝ) (k N I : ℕ) :
    identicalSurplus x k N I =
      surplus (fun (_ : Fin N) (S : Finset (Fin k)) => x S.card)
        (Finset.univ.filter fun i => i.1 < I) := by
  rw [identicalSurplus, surplus, iSup, iSup]
  congr 1
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨A, hA⟩ := exists_counts s.1 s.2
    exact ⟨A, by simp only [hA]⟩
  · rintro ⟨A, rfl⟩
    refine ⟨⟨fun i => (A.1 i).card, ?_⟩, rfl⟩
    rw [← Finset.card_biUnion fun i _ j _ hij => A.2.disj i j hij, A.2.cover, Finset.card_univ,
      Fintype.card_fin]

/-- With identical buyers it does not matter which buyer joins a coalition. -/
theorem surplus_swap [DecidableEq ι] (v : PackageValue K) {I : Finset ι} {i j : ι} (hi : i ∉ I)
    (hj : j ∉ I) : surplus (fun _ : ι => v) (insert i I) ≤ surplus (fun _ => v) (insert j I) := by
  have : Nonempty ι := ⟨i⟩
  refine surplus_le fun A => ?_
  let B : Allocation ι K := ⟨fun k => A.1 (Equiv.swap i j k), ⟨by
    rw [← A.2.cover]
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => ⟨_, hk⟩, fun ⟨k, hk⟩ => ⟨Equiv.swap i j k, by simpa using hk⟩⟩,
    fun k l hkl => A.2.disj _ _ fun h => hkl ((Equiv.swap i j).injective h)⟩⟩
  refine le_trans (le_of_eq ?_) (le_surplus _ _ B)
  rw [Finset.sum_insert hi, Finset.sum_insert hj]
  simp only [B, Equiv.swap_apply_right]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj)]

omit [Fintype K] [DecidableEq K] in
/-- **Problem 17.4** (Krishna, p. 248): with `k` identical units, `N` identical buyers and
decreasing marginal values, `w(I + 1) - w(I) ≥ w(J + 1) - w(J)` for `I < J < N`. This is Lemma 17.1
for identical objects and identical buyers, as the note in the problem says. -/
theorem problem_17_4 {x : ℕ → ℝ} {k N : ℕ}
    (hx : ∀ s, s + 2 ≤ k → x (s + 2) - x (s + 1) ≤ x (s + 1) - x s) {I J : ℕ} (hIJ : I < J)
    (hJ : J < N) :
    identicalSurplus x k N (J + 1) - identicalSurplus x k N J ≤
      identicalSurplus x k N (I + 1) - identicalSurplus x k N I := by
  have hgs : GrossSubstitutes fun S : Finset (Fin k) => x S.card :=
    ((claim_17_identical x).2 (by simpa using hx)).nonneg
  have hset : ∀ M (hM : M < N), (Finset.univ.filter fun i : Fin N => i.1 < M + 1) =
      insert ⟨M, hM⟩ (Finset.univ.filter fun i : Fin N => i.1 < M) := fun M hM => by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have h1 := lemma_17_1 (x := fun (_ : Fin N) (S : Finset (Fin k)) => x S.card) (fun _ => hgs)
    (I := Finset.univ.filter fun i : Fin N => i.1 < I)
    (J := Finset.univ.filter fun i : Fin N => i.1 < J) (i := ⟨J, hJ⟩)
    (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega, fun h => by
      have : (⟨I, hIJ.trans hJ⟩ : Fin N) ∈ Finset.univ.filter fun i : Fin N => i.1 < I := by
        rw [h]; simpa using hIJ
      simp at this⟩) (by simp)
  have h2 := surplus_swap (fun S : Finset (Fin k) => x S.card)
    (I := Finset.univ.filter fun i : Fin N => i.1 < I) (i := ⟨J, hJ⟩) (j := ⟨I, hIJ.trans hJ⟩)
    (by simpa using hIJ.le) (by simp)
  rw [identicalSurplus_eq, identicalSurplus_eq, identicalSurplus_eq, identicalSurplus_eq,
    hset J hJ, hset I (hIJ.trans hJ)]
  linarith

end Krishna.PackagesPositions
