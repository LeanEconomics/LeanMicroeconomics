/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.ProxyExamples

/-!
# VCG payoffs and the core

Krishna, *Auction Theory*, Chapter Notes, p. 248: the statements about the core of the cooperative
game defined by the surplus function `w`. The players are the seller and the bidders. A coalition of
the seller and the bidders in `I` is worth `w(I)`, and a coalition without the seller is worth `0`.

* `claim_17_core_largest`: the VCG payoff of a *bidder* is the largest payoff that he gets in any
  core allocation.
* `claim_17_core_seller`: the VCG revenue is a *lower* bound for the seller's payoff in the core,
  and her largest core payoff is `w(N)`. The book says that the VCG payoff is the largest core
  payoff also for the seller; `claim_17_core_seller_printed_false`.
* `claim_17_core_vcg`: under the gross substitutes condition the VCG payoffs lie in the core.
* `proxy_near_core`: for all values, the outcome of the ascending proxy auction with truthful
  reports is in the core up to a multiple of `ε`.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-- The core of the game among the seller and the bidders (Krishna, p. 248): the payoff `r` of the
seller and the payoffs `u` of the bidders divide `w(N)`, and no coalition can improve upon them. -/
structure IsCore (w : Finset ι → ℝ) (r : ℝ) (u : ι → ℝ) : Prop where
  total : r + ∑ i, u i = w Finset.univ
  bidders : ∀ i, 0 ≤ u i
  coalition : ∀ I : Finset ι, w I ≤ r + ∑ i ∈ I, u i

/-- Giving everything to the seller is a core allocation, for nonnegative values. -/
theorem isCore_seller [Nonempty ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S) :
    IsCore (surplus x) (surplus x Finset.univ) 0 :=
  ⟨by simp, fun _ => le_rfl, fun I => by simpa using surplus_mono hx (Finset.subset_univ I)⟩

/-- **Claim** (Krishna, p. 248): the payoff of bidder `i` in the VCG mechanism is the largest payoff
that he obtains in any core allocation, and there is a core allocation in which he obtains it. -/
theorem claim_17_core_largest [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S)
    (i : ι) : (∀ r u, IsCore (surplus x) r u → u i ≤ vcgPayoff x i) ∧
      ∃ r u, IsCore (surplus x) r u ∧ u i = vcgPayoff x i := by
  have : Nonempty ι := ⟨i⟩
  constructor
  · intro r u h
    have h1 := h.total
    have h2 := h.coalition (Finset.univ.erase i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    rw [vcgPayoff]
    linarith
  · refine ⟨surplus x (Finset.univ.erase i), Pi.single i (vcgPayoff x i), ⟨?_, fun j => ?_,
      fun I => ?_⟩, by simp⟩
    · rw [Finset.sum_pi_single']
      simp [vcgPayoff]
    · by_cases hj : j = i
      · subst hj; simpa using vcgPayoff_nonneg hx j
      · simp [hj]
    · rw [Finset.sum_pi_single']
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, vcgPayoff, add_sub_cancel]
        exact surplus_mono hx (Finset.subset_univ I)
      · simp only [hi, ↓reduceIte, add_zero]
        exact surplus_mono hx fun j hj =>
          Finset.mem_erase.2 ⟨fun h => hi (h ▸ hj), Finset.mem_univ j⟩

/-- The seller's revenue in the VCG mechanism is `w(N)` less the VCG payoffs of the bidders. -/
theorem vcgRevenue_eq_surplus [DecidableEq ι] {X : ι → Set (PackageValue K)}
    {S : AllocationRule ι K} (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K}
    (hx : ∀ i, x i ∈ X i) :
    vcgRevenue S x = surplus x Finset.univ - ∑ i, vcgPayoff x i := by
  simp only [← equation_17_1 hS h0 hx, Finset.sum_sub_distrib, vcgRevenue]
  rw [surplus_univ, equation_16_2 (hS x hx), welfare]
  ring

/-- **Claim** (Krishna, p. 248), corrected for the seller: in every core allocation she gets at
least her revenue in the VCG mechanism, `w(N) - ∑ᵢ πⁱ`, and at most `w(N)`, which she can obtain. -/
theorem claim_17_core_seller [DecidableEq ι] [Nonempty ι] {x : ι → PackageValue K}
    (hx : ∀ i S, 0 ≤ x i S) :
    (∀ r u, IsCore (surplus x) r u → surplus x Finset.univ - ∑ i, vcgPayoff x i ≤ r ∧
      r ≤ surplus x Finset.univ) ∧ IsCore (surplus x) (surplus x Finset.univ) 0 := by
  refine ⟨fun r u h => ⟨?_, ?_⟩, isCore_seller hx⟩
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      (claim_17_core_largest hx i).1 r u h
    linarith [h.total]
  · linarith [h.total, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h.bidders i]

/-- **The claim for the seller is false as printed** (Krishna, p. 248): the VCG payoff of the seller
is not the largest payoff that she can obtain in the core. In the example all bidders satisfy the
gross substitutes condition, and there is a core allocation that gives her more than the revenue of
the VCG mechanism. -/
theorem claim_17_core_seller_printed_false :
    ∃ x : Fin 2 → PackageValue (Fin 2), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, GrossSubstitutes (x i)) ∧ ∃ r u, IsCore (surplus x) r u ∧
        ∀ S : AllocationRule (Fin 2) (Fin 2), EfficientOn (fun _ => Set.univ) S →
          vcgRevenue S x < r := by
  have h0 := fun i S => (smallValues_ok.1 i).nonneg S
  refine ⟨_, smallValues_ok.1, smallValues_ok.2, _, _, isCore_seller h0, fun S hS => ?_⟩
  rw [vcgRevenue_eq_surplus hS (fun _ => Set.mem_univ _) fun _ => Set.mem_univ _,
    Fin.sum_univ_two, smallValues_vcg]
  linarith [vcgPayoff_nonneg h0 1]

/-- If `w` is submodular, a set `D` of additional bidders adds at least their VCG payoffs. -/
theorem sum_vcgPayoff_le [DecidableEq ι] {x : ι → PackageValue K}
    (hw : IsSubstitutes (surplus x)) (I D : Finset ι) (hD : Disjoint I D) :
    ∑ i ∈ D, vcgPayoff x i ≤ surplus x (I ∪ D) - surplus x I := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hi ih =>
    rw [Finset.disjoint_insert_right] at hD
    have := vcgPayoff_le_marginal hw (I := I ∪ D) (i := i) (by simp [hD.1, hi])
    rw [Finset.sum_insert hi, Finset.union_insert]
    linarith [ih hD.2]

/-- **Claim** (Krishna, p. 248): under the gross substitutes condition the vector of VCG payoffs,
with the VCG revenue for the seller, lies in the core. -/
theorem claim_17_core_vcg [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S)
    (hgs : ∀ i, GrossSubstitutes (x i)) :
    IsCore (surplus x) (surplus x Finset.univ - ∑ i, vcgPayoff x i) (vcgPayoff x) := by
  refine ⟨by ring, fun i => vcgPayoff_nonneg hx i, fun I => ?_⟩
  have h := sum_vcgPayoff_le (fun _ _ _ _ hJ hIJ => lemma_17_1 hgs hIJ hJ) I Iᶜ disjoint_compl_right
  rw [Finset.union_compl] at h
  have := Finset.sum_add_sum_compl I (vcgPayoff x)
  linarith

/-- For all nonnegative values, truthful reports in the ascending proxy auction lead to the core up
to multiples of `ε`: the revenue and the final payoffs of the bidders in `I` add up to at least
`w(I) - |I| ε`. -/
theorem proxy_near_core [Nonempty ι] {sel : AllocationRule ι K} (hsel : IsSellerRule sel)
    {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ι → PackageValue K} (h : IsProxyRun sel x ε b) {T : ℕ} (hT : IsFinalRound b T)
    (I : Finset ι) : surplus x I - I.card * ε ≤
      welfare (b T) (sel (b T)).1 + ∑ i ∈ I, proxyPayoff sel x (b T) i := by
  have h1 := revenue_ge (z := x) hsel (h.nonneg hε.le T) I
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ I) => (h.final_profit hε hT (hx i)).1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end Krishna.PackagesPositions
