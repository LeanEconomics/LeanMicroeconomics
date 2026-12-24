/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.VCGMechanism
import KrishnaPackagesPositions.Positions

/-!
# The VCG mechanism for positions

Krishna, *Auction Theory*, §17.2, p. 245.

The VCG mechanism of Chapter 16 is applied to the values `posValue α K xⁱ` of sets of positions. The
payments (17.4), taken as prices of the positions, support the allocation in which the bidder with
the `r`-th highest value gets position `r`: everybody prefers the position of his rank. The bidders
below rank `r` are also indifferent between their position and the next higher one at these prices.
So if bidder `r` leaves, the same prices support the allocation in which they all move up by one.
Comparing the two gives the VCG payoffs.

* `positions_efficient`: the assortative allocation is efficient.
* `vcgPayoff_positions`: the VCG payoff of the bidder with rank `r` is `α_r x^r` less (17.4).
* `equation_17_4`: the VCG payments, if values are different. The efficient allocation is then
  unique, also among the allocations that give several positions to one bidder.
* `vcgPay_positions`: with ties, the payments of a VCG mechanism that selects the allocation.
* `claim_17_vcg_dominant`: reporting one's value is weakly dominant.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {α : ℕ → ℝ} {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The payments (17.4) as prices of the positions. -/
def positionPrices (α : ℕ → ℝ) (K : ℕ) (x : ι → ℝ) (e : ℕ → ι) (a : Fin K) : ℝ :=
  positionPay α K (fun j => x (e j)) (a + 1)

omit [Fintype ι] [DecidableEq ι] in
/-- The profit from a package that consists of position `k` only, or of nothing if `k > K`. -/
theorem netProfit_position (hα : IsPositions α K) (x : ι → ℝ) (e : ℕ → ι) (v : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {S : Finset (Fin K)} (hS : ∀ a, a ∈ S ↔ a.1 + 1 = k) :
    netProfit (posValue α K v) (positionPrices α K x e) S =
      α k * v - positionPay α K (fun j => x (e j)) k := by
  rcases le_or_gt k K with h | h
  · have : S = {⟨k - 1, by omega⟩} := by
      ext a
      rw [hS, Finset.mem_singleton, Fin.ext_iff]
      simp only
      omega
    rw [this, netProfit, posValue_singleton, Finset.sum_singleton, positionPrices]
    simp only
    rw [Nat.sub_add_cancel hk, mul_comm]
  · have : S = ∅ := by
      ext a
      have := a.2
      simp only [hS, Finset.notMem_empty, iff_false]
      omega
    rw [this, netProfit, posValue_empty, Finset.sum_empty, hα.zero k h, positionPay_eq_menu,
      menuPrice_of_lt h]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- The prices are nonnegative. -/
theorem positionPay_nonneg (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (e : ℕ → ι)
    {k : ℕ} (hk : 1 ≤ k) : 0 ≤ positionPay α K (fun j => x (e j)) k := by
  rw [positionPay_eq_menu]
  exact menuPrice_nonneg hα (fun j _ _ => hx _) hk

omit [DecidableEq ι] in
/-- At the prices (17.4) no set of positions is better for the bidder with rank `r` than position
`r` alone, or nothing if `r > K`. -/
theorem netProfit_le_rank (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ Fintype.card ι)
    (S : Finset (Fin K)) :
    netProfit (posValue α K (x (e r))) (positionPrices α K x e) S ≤
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := by
  have key : ∀ k, 1 ≤ k → α k * x (e r) - positionPay α K (fun j => x (e j)) k ≤
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := fun k hk => by
    rw [positionPay_eq_menu, positionPay_eq_menu]
    exact menu_optimal hα hr (fun j h1 h2 => h.anti _ _ (by omega) (by omega) hrN)
      (fun j h1 h2 => h.anti _ _ hr (by omega) (by omega)) hk
  by_cases hS : S.Nonempty
  · refine le_trans ?_ (key (S.min' hS + 1) (by omega))
    have h1 := Finset.single_le_sum (f := positionPrices α K x e)
      (fun a _ => positionPay_nonneg hα hx e (Nat.succ_pos a.1)) (S.min'_mem hS)
    rw [positionPrices] at h1
    simp only [netProfit, posValue, hS, ↓reduceDIte]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have := key (K + 1) (by omega)
    rw [hα.zero _ (Nat.lt_succ_self K), positionPay_eq_menu, menuPrice_of_lt (Nat.lt_succ_self K)]
      at this
    rw [hS, netProfit, posValue_empty, Finset.sum_empty]
    linarith

omit [DecidableEq ι] in
/-- The maximal profit of the bidder with rank `r` at the prices (17.4). -/
theorem indirectUtility_rank (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    indirectUtility (posValue α K (x (e r))) (positionPrices α K x e) =
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := by
  classical
  refine le_antisymm (indirectUtility_le (netProfit_le_rank hα hx h hK hr hrN)) ?_
  rw [← netProfit_position hα x e (x (e r)) hr (posAlloc_apply (α := α) h hK hr hrN).1]
  exact netProfit_le _ _ _

omit [DecidableEq ι] in
/-- If every bidder in `I` gets an optimal package at the prices `p` and the others get nothing,
then the surplus of `I` is attained. -/
theorem surplus_eq_of_support {L : Type*} [Fintype L] [DecidableEq L] {x : ι → PackageValue L}
    {I : Finset ι} {p : L → ℝ} (hp : ∀ a, 0 ≤ p a) (A : Allocation ι L)
    (hA : ∀ i ∈ I, netProfit (x i) p (A.1 i) = indirectUtility (x i) p)
    (h0 : ∀ i, i ∉ I → A.1 i = ∅) :
    ∑ i ∈ I, x i (A.1 i) = surplus x I ∧
      surplus x I = ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
    have hL : IsEmpty L := ⟨fun a => by obtain ⟨i, -⟩ := exists_owner A a; exact hι.false i⟩
    subst hI; simp
  · have h1 : ∑ i ∈ I, x i (A.1 i) = ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a := by
      rw [← sum_alloc A p, ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
        rw [h0 i hi, Finset.sum_empty], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [← hA i hi, netProfit]; ring
    have h2 := le_surplus x I A
    have h3 := surplus_le_dual x I hp
    constructor <;> linarith

/-- **Claim** (Krishna, p. 245): the social surplus is maximised by giving position `k` to the
bidder with the `k`-th highest value. The maximal surplus is the sum of the profits and the prices
at the prices (17.4). -/
theorem positions_support (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) :
    IsEfficient (fun i => posValue α K (x i)) (posAlloc K e) ∧
      surplus (fun i => posValue α K (x i)) Finset.univ =
        ∑ i, indirectUtility (posValue α K (x i)) (positionPrices α K x e) +
          ∑ a, positionPrices α K x e a := by
  have h1 := surplus_eq_of_support (x := fun i => posValue α K (x i)) (I := Finset.univ)
    (p := positionPrices α K x e) (fun a => positionPay_nonneg hα hx e (Nat.succ_pos a.1))
    (posAlloc K e) (fun i _ => by
      obtain ⟨r, hr, hrN, rfl⟩ := h.exists_rank i
      rw [indirectUtility_rank hα hx h hK hr hrN]
      exact netProfit_position hα x e (x (e r)) hr (posAlloc_apply (α := α) h hK hr hrN).1)
    fun i hi => absurd (Finset.mem_univ i) hi
  exact ⟨isEfficient_iff.2 (h1.1.trans (surplus_univ _)), h1.2⟩

/-- **Claim** (Krishna, p. 245): it is efficient to give position `1` to the bidder with the highest
value, position `2` to the bidder with the second highest value, and so on. -/
theorem positions_efficient (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) :
    IsEfficient (fun i => posValue α K (x i)) (posAlloc K e) :=
  (positions_support hα hx h hK).1

/-- The surplus without the bidder with rank `r`: all bidders below him move up by one position. -/
theorem surplus_without_rank (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    surplus (fun i => posValue α K (x i)) (Finset.univ.erase (e r)) =
      ∑ i ∈ Finset.univ.erase (e r), indirectUtility (posValue α K (x i))
        (positionPrices α K x e) + ∑ a, positionPrices α K x e a := by
  let B : Allocation ι (Fin K) :=
    ofAssign fun a => if a.1 + 1 < r then e (a + 1) else e (a + 2)
  have hB : ∀ s, 1 ≤ s → s ≤ Fintype.card ι → ∀ a : Fin K, a ∈ B.1 (e s) ↔
      (a.1 + 1 < r ∧ a.1 + 1 = s) ∨ (r ≤ a.1 + 1 ∧ a.1 + 2 = s) := fun s hs hsN a => by
    have := a.2
    rw [mem_ofAssign]
    split_ifs with h1
    · refine ⟨fun h2 => Or.inl ⟨h1, h.inj _ _ (by omega) (by omega) hs hsN h2⟩, fun h2 => ?_⟩
      rcases h2 with h2 | h2
      · rw [h2.2]
      · omega
    · refine ⟨fun h2 => Or.inr ⟨by omega, h.inj _ _ (by omega) (by omega) hs hsN h2⟩, fun h2 => ?_⟩
      rcases h2 with h2 | h2
      · omega
      · rw [h2.2]
  refine (surplus_eq_of_support (x := fun i => posValue α K (x i))
    (p := positionPrices α K x e) (fun a => positionPay_nonneg hα hx e (Nat.succ_pos a.1)) B
    (fun i hi => ?_) fun i hi => ?_).2
  · obtain ⟨s, hs, hsN, rfl⟩ := h.exists_rank i
    have hsr : s ≠ r := fun hc => (Finset.mem_erase.1 hi).1 (by rw [hc])
    rw [indirectUtility_rank hα hx h hK hs hsN]
    rcases lt_or_gt_of_ne hsr with h1 | h1
    · exact netProfit_position hα x e (x (e s)) hs fun a => by rw [hB s hs hsN]; omega
    · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      rw [netProfit_position hα x e (x (e (m + 1))) (k := m) (by omega) fun a => by
        rw [hB _ hs hsN]; omega]
      have h2 := menu_diff hα (fun j => x (e (j + 1))) (x (e (m + 1))) m
      simp only [sub_self, mul_zero, ite_self] at h2
      rw [positionPay_eq_menu, positionPay_eq_menu]
      linarith
  · have : i = e r := by
      by_contra hc
      exact hi (Finset.mem_erase.2 ⟨hc, Finset.mem_univ i⟩)
    subst this
    ext a
    rw [hB r hr hrN]
    simp only [Finset.notMem_empty, iff_false]
    omega

/-- **The VCG payoffs for positions** (Krishna, p. 245): the bidder with rank `r` has the VCG payoff
`α_r x^r - ∑_{j=r+1}^{K+1} (α_{j-1} - α_j) x^j`. For `r > K` this is `0`. Ties are allowed. -/
theorem vcgPayoff_positions (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    vcgPayoff (fun i => posValue α K (x i)) (e r) =
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := by
  rw [vcgPayoff, (positions_support hα hx h hK).2, surplus_without_rank hα hx h hK hr hrN,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (e r)), indirectUtility_rank hα hx h hK hr hrN]
  ring

/-- The VCG payments of a mechanism that selects the allocation `posAlloc K e`, also if some values
are equal: the bidder with rank `r` pays (17.4), which is `0` for `r > K`. -/
theorem vcgPay_positions (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {X : ι → Set (PackageValue (Fin K))}
    {S : AllocationRule ι (Fin K)} (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i)
    (hX : ∀ i, posValue α K (x i) ∈ X i)
    (hSx : S (fun i => posValue α K (x i)) = posAlloc K e) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    vcgPay S (fun i => posValue α K (x i)) (e r) = positionPay α K (fun j => x (e j)) r := by
  have h1 := equation_17_1 hS h0 hX (e r)
  rw [vcgPayoff_positions hα hx h hK hr hrN, hSx,
    (posAlloc_apply (α := α) h hK hr hrN).2] at h1
  split_ifs at h1 with h2
  · linarith
  · rw [hα.zero r (not_le.1 h2)] at h1
    linarith

/-- If the values of the bidders are different, the efficient allocation is unique. -/
theorem positions_unique (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hinj : Function.Injective x) {e : ℕ → ι} (h : IsRanking x e) (hK : K < Fintype.card ι)
    {A : Allocation ι (Fin K)} (hA : IsEfficient (fun i => posValue α K (x i)) A) :
    A = posAlloc K e := by
  have hstrict : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι → x (e k) < x (e j) :=
    fun j k hj hjk hk => lt_of_le_of_ne (h.anti j k hj hjk.le hk) fun hc => by
      have := h.inj _ _ (by omega) hk hj (by omega) (hinj hc)
      omega
  have hp : ∀ a, 0 ≤ positionPrices α K x e a := fun a =>
    positionPay_nonneg hα hx e (Nat.succ_pos a.1)
  have hopt : ∀ i, netProfit (posValue α K (x i)) (positionPrices α K x e) (A.1 i) =
      indirectUtility (posValue α K (x i)) (positionPrices α K x e) := by
    have h1 := (positions_support hα hx h hK).2
    rw [surplus_univ, ← isEfficient_iff.1 hA, welfare, ← sum_alloc A, ← sub_eq_iff_eq_add,
      ← Finset.sum_sub_distrib] at h1
    have h2 := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      netProfit_le (posValue α K (x i)) (positionPrices α K x e) (A.1 i)).1 h1
    exact fun i => h2 i (Finset.mem_univ i)
  have hhold : ∀ r, 1 ≤ r → r ≤ K → ∀ a : Fin K, a.1 + 1 = r → a ∈ A.1 (e r) := by
    intro r
    induction r using Nat.strong_induction_on with | _ r ih => ?_
    intro hr hrK a har
    have h1 := hopt (e r)
    rw [indirectUtility_rank hα hx h hK hr (by omega)] at h1
    have hs : ∀ k, k ≤ K → r < k → α k * x (e r) - positionPay α K (fun j => x (e j)) k <
        α r * x (e r) - positionPay α K (fun j => x (e j)) r := fun k hkK hk => by
      rw [positionPay_eq_menu, positionPay_eq_menu]
      exact menu_strict hα hr (fun j a b => h.anti _ _ (by omega) (by omega) (by omega))
        (fun j a b => hstrict _ _ hr (by omega) (by omega)) hkK hk
    have hne : (A.1 (e r)).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc, netProfit, posValue_empty, Finset.sum_empty] at h1
      have h2 := menu_diff hα (fun j => x (e (j + 1))) (x (e r)) r
      simp only [hrK, ↓reduceIte] at h2
      have h3 := mul_pos (sub_pos.2 (hα.lt_succ hr hrK))
        (sub_pos.2 (hstrict r (r + 1) hr (by omega) (by omega)))
      have h4 := netProfit_le_rank hα hx h hK (r := r + 1) (by omega) (by omega) ∅
      have h5 := mul_le_mul_of_nonneg_left (hstrict r (r + 1) hr (by omega) (by omega)).le
        (hα.nonneg (k := r + 1) (by omega))
      rw [netProfit, posValue_empty, Finset.sum_empty, positionPay_eq_menu] at h4
      rw [positionPay_eq_menu] at h1
      linarith
    have hmem := (A.1 (e r)).min'_mem hne
    have h2 : (A.1 (e r)).min' hne + 1 = r := by
      rcases lt_trichotomy (((A.1 (e r)).min' hne).1 + 1) r with hc | hc | hc
      · exfalso
        have h3 := ih _ hc (by omega) (by omega) _ rfl
        rw [mem_alloc_iff] at h3 hmem
        have := h.inj _ _ (by omega) (by omega) hr (by omega) (h3.symm.trans hmem)
        omega
      · exact hc
      · exfalso
        have h3 := hs _ (by omega) hc
        have h4 := Finset.single_le_sum (f := positionPrices α K x e) (fun a _ => hp a) hmem
        simp only [netProfit, posValue, hne, ↓reduceDIte] at h1
        rw [positionPrices] at h4
        linarith
    have h3 : a = (A.1 (e r)).min' hne := Fin.ext (by omega)
    rw [h3]
    exact hmem
  refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
  have h1 := hhold (a + 1) (by omega) (by omega) a rfl
  rw [mem_alloc_iff] at h1
  rw [mem_alloc_iff, posAlloc, mem_ofAssign, ← h1]

/-- **Equation (17.4)** (Krishna, p. 245): rename the bidders so that `x¹ > x² > … > x^N`. The VCG
mechanism of Chapter 16 gives position `i` to bidder `i` for `i ≤ K`, whose payment is
`∑_{j=i+1}^{K+1} (α_{j-1} - α_j) x^j`. A bidder `i > K` gets no position and pays nothing. This is
the *total* payment for the position, not the payment per unit. -/
theorem equation_17_4 (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hinj : Function.Injective x) {e : ℕ → ι} (h : IsRanking x e) (hK : K < Fintype.card ι)
    {X : ι → Set (PackageValue (Fin K))} {S : AllocationRule ι (Fin K)} (hS : EfficientOn X S)
    (h0 : ∀ i, 0 ∈ X i) (hX : ∀ i, posValue α K (x i) ∈ X i) {i : ℕ} (hi : 1 ≤ i)
    (hiN : i ≤ Fintype.card ι) :
    (∀ a : Fin K, a ∈ (S fun j => posValue α K (x j)).1 (e i) ↔ a.1 + 1 = i) ∧
      vcgPay S (fun j => posValue α K (x j)) (e i) =
        ∑ j ∈ Finset.Icc (i + 1) (K + 1), (α (j - 1) - α j) * x (e j) ∧
      (K < i → vcgPay S (fun j => posValue α K (x j)) (e i) = 0) := by
  have h1 := positions_unique hα hx hinj h hK (hS _ hX)
  have h2 := vcgPay_positions hα hx h hK hS h0 hX h1 hi hiN
  refine ⟨by rw [h1]; exact (posAlloc_apply (α := α) h hK hi hiN).1, h2, fun hc => ?_⟩
  rw [h2, positionPay_eq_menu, menuPrice_of_lt hc]

/-- **Claim** (Krishna, p. 245): in the VCG mechanism for positions it is a weakly dominant strategy
to report one's value truthfully, for all reports of the others. -/
theorem claim_17_vcg_dominant (hα : IsPositions α K) {S : AllocationRule ι (Fin K)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι)
    {z : ℝ} (hz : 0 ≤ z) :
    let y : ι → PackageValue (Fin K) := fun j => posValue α K (x j)
    let y' : ι → PackageValue (Fin K) := Function.update y i (posValue α K z)
    y i ((S y').1 i) - vcgPay S y' i ≤ y i ((S y).1 i) - vcgPay S y i :=
  claim_16_dominant hS (fun j => isPackageValue_pos hα (hx j)) (isPackageValue_pos hα hz)

end Krishna.PackagesPositions
