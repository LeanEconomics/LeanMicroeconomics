/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.ProxyAuction

/-!
# Equilibrium of the ascending proxy auction

Krishna, *Auction Theory*, §17.1.3, pp. 243-244.

The book neglects the bid increment `ε`. Here it is taken into account. With `N` bidders:

* `proxyPayoff_le`: if the others report truthfully, no report gives bidder `i` more than his
  payoff in the VCG mechanism plus `(N - 1) ε`. This holds for all nonnegative values.
* `proxyPayoff_ge`: if the surplus function is submodular and all report truthfully, bidder `i` gets
  at least his payoff in the VCG mechanism less `N ε`.
* `proxy_efficient`: for all reports the final allocation maximises the reported welfare up to
  `N ε`.
* `proposition_17_1`: under the gross substitutes condition truthful reporting is an ex post
  equilibrium up to `2 N ε`, with the VCG payoffs up to `N ε`.
* `proposition_17_1_limit`: for every `δ > 0` and all small enough increments, the final allocation
  is exactly efficient, payoffs and payments are within `δ` of the VCG mechanism, and no bidder can
  gain more than `δ` by misreporting.
* `claim_17_provisional_winner`: the step of the proof that a bidder whose profit level is below his
  VCG payoff is a provisional winner.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]
  {sel : AllocationRule ι K} {ε : ℝ} {b : ℕ → ι → PackageValue K}

/-- The number of the bidders other than `i`, times `ε`. -/
theorem sum_erase_const [DecidableEq ι] (i : ι) (c : ℝ) :
    ∑ _j ∈ Finset.univ.erase i, c = (Fintype.card ι - 1) * c := by
  have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub this, Nat.cast_one]

/-- **No report is much better than the VCG payoff** (Krishna, p. 244): if the bidders other than
`i` report truthfully, then for *every* report of bidder `i` his final payoff is at most
`w(N) - w(N \ i) + (N - 1) ε`. Values are nonnegative; neither gross substitutes nor
submodularity is needed. -/
theorem proxyPayoff_le [DecidableEq ι] (hsel : IsSellerRule sel) {x z : ι → PackageValue K}
    (hx : ∀ j S, 0 ≤ x j S) {i : ι} (hz : ∀ j ≠ i, z j = x j) (hε : 0 < ε)
    (h : IsProxyRun sel z ε b) {T : ℕ} (hT : IsFinalRound b T) :
    proxyPayoff sel x (b T) i ≤ vcgPayoff x i + (Fintype.card ι - 1) * ε := by
  have h1 := equation_17_3 hsel x i h hε.le T
  have h2 : ∑ j ∈ Finset.univ.erase i, (profitLevel (x j) (b T j) - ε) ≤
      ∑ j ∈ Finset.univ.erase i, proxyPayoff sel x (b T) j := Finset.sum_le_sum fun j hj => by
    have hzj := hz j (Finset.ne_of_mem_erase hj)
    have := (h.final_profit hε hT (i := j) fun S => by rw [hzj]; exact hx j S).1
    rwa [proxyPayoff, hzj] at this
  rw [Finset.sum_sub_distrib, sum_erase_const] at h2
  have h3 := le_surplus x Finset.univ (sel (b T))
  have h4 : ∑ j, x j ((sel (b T)).1 j) =
      ∑ j, proxyPayoff sel x (b T) j + welfare (b T) (sel (b T)).1 := by
    rw [welfare, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [proxyPayoff]; ring
  rw [h4, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h3
  rw [vcgPayoff]
  linarith

/-- If bidder `i` holds no positive winning bid in round `t`, his profit level is at least his VCG
payoff less `(N - 1) ε`. -/
theorem level_ge_of_loser [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hw : IsSubstitutes (surplus x)) (hε : 0 ≤ ε) (h : IsProxyRun sel x ε b) {t : ℕ} {i : ι}
    (hi : ¬ 0 < b t i ((sel (b t)).1 i)) :
    vcgPayoff x i - (Fintype.card ι - 1) * ε ≤ profitLevel (x i) (b t i) := by
  classical
  have : Nonempty ι := ⟨i⟩
  let I : Finset ι := Finset.univ.filter fun j => 0 < b t j ((sel (b t)).1 j)
  have hiI : i ∉ I := by simpa [I] using hi
  have h1 := h.revenue_le hε t (I := I) (by simp [I])
  have h2 := revenue_ge (z := x) hsel (h.nonneg hε t) (insert i I)
  rw [Finset.sum_insert hiI] at h2
  have h3 := vcgPayoff_le_marginal hw hiI
  have h4 : ∑ _j ∈ I, ε ≤ ∑ _j ∈ Finset.univ.erase i, ε :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_erase.2
      ⟨fun hc => hiI (hc ▸ hj), Finset.mem_univ j⟩) fun _ _ _ => hε
  rw [sum_erase_const] at h4
  rw [Finset.sum_sub_distrib] at h1
  linarith

/-- **Claim** (Krishna, p. 243), with `ε` taken into account: if in some round the profit level of
bidder `i` is below his VCG payoff by more than `(N - 1) ε`, then `i` is a provisional winner, with
a positive bid. -/
theorem claim_17_provisional_winner [DecidableEq ι] (hsel : IsSellerRule sel)
    {x : ι → PackageValue K} (hx0 : ∀ i, x i ∅ = 0) (hgs : ∀ i, GrossSubstitutes (x i))
    (hε : 0 ≤ ε) (h : IsProxyRun sel x ε b) {t : ℕ} {i : ι}
    (hi : profitLevel (x i) (b t i) < vcgPayoff x i - (Fintype.card ι - 1) * ε) :
    0 < b t i ((sel (b t)).1 i) ∧ (sel (b t)).1 i ≠ ∅ := by
  have h1 : 0 < b t i ((sel (b t)).1 i) := by
    by_contra hn
    exact absurd (level_ge_of_loser hsel (fun _ _ _ _ hJ hIJ => lemma_17_1 hgs hIJ hJ) hε h hn)
      (not_le.2 hi)
  refine ⟨h1, fun he => ?_⟩
  rw [he, h.empty hε (hx0 i)] at h1
  exact lt_irrefl _ h1

/-- Krishna, p. 243: a truthful proxy never makes a bid that leaves the bidder less than his VCG
payoff minus `N ε`. -/
theorem bid_profit_ge [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hw : IsSubstitutes (surplus x)) (hε : 0 ≤ ε) (h : IsProxyRun sel x ε b) (t : ℕ) (i : ι)
    (S : Finset K) (hS : 0 < b t i S) :
    vcgPayoff x i - Fintype.card ι * ε ≤ x i S - b t i S := by
  induction t generalizing S with
  | zero => rw [h.start] at hS; exact absurd hS (lt_irrefl _)
  | succ t ih =>
    obtain ⟨M, -, hbest, hM⟩ := h.step t i
    rw [hM S] at hS ⊢
    split_ifs at hS ⊢ with h2
    · have h3 := best_ge hε (b t) (sel (b t)).1 i (hbest S h2.1)
      by_cases hw' : 0 < b t i ((sel (b t)).1 i)
      · linarith [ih _ hw']
      · linarith [level_ge_of_loser hsel hw hε h hw']
    · exact ih S hS

/-- **Truthful reports give at least the VCG payoffs** (Krishna, p. 243), up to `N ε`, if the
surplus function is submodular. -/
theorem proxyPayoff_ge [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hx : ∀ j S, 0 ≤ x j S) (hw : IsSubstitutes (surplus x)) (hε : 0 < ε)
    (h : IsProxyRun sel x ε b) {T : ℕ} (hT : IsFinalRound b T) (i : ι) :
    vcgPayoff x i - Fintype.card ι * ε ≤ proxyPayoff sel x (b T) i := by
  by_cases hi : 0 < b T i ((sel (b T)).1 i)
  · exact bid_profit_ge hsel hw hε.le h T i _ hi
  · linarith [level_ge_of_loser hsel hw hε.le h hi, (h.final_profit hε hT (hx i)).1]

/-- **The final allocation is nearly efficient** for the reported values: its reported welfare is at
least `W(z) - N ε`. This holds for all nonnegative reports, without gross substitutes. -/
theorem proxy_efficient [Nonempty ι] (hsel : IsSellerRule sel) {z : ι → PackageValue K}
    (hz : ∀ j S, 0 ≤ z j S) (hε : 0 < ε) (h : IsProxyRun sel z ε b) {T : ℕ}
    (hT : IsFinalRound b T) :
    maxWelfare z - Fintype.card ι * ε ≤ welfare z (sel (b T)).1 := by
  have h1 := revenue_ge (z := z) hsel (h.nonneg hε.le T) Finset.univ
  have h2 : ∑ j, (profitLevel (z j) (b T j) - ε) ≤ ∑ j, proxyPayoff sel z (b T) j :=
    Finset.sum_le_sum fun j _ => (h.final_profit hε hT (hz j)).1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h4 : welfare z (sel (b T)).1 =
      ∑ j, proxyPayoff sel z (b T) j + welfare (b T) (sel (b T)).1 := by
    rw [welfare, welfare, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [proxyPayoff]; ring
  rw [surplus_univ] at h1
  linarith

/-- **Proposition 17.1** (Krishna, p. 243) with the bid increment `ε` taken into account. All `N`
bidders satisfy the gross substitutes condition. If they report truthfully to their proxies, then
at the end of the ascending proxy auction the payoff of every bidder is within `N ε` of his payoff
in the VCG mechanism, and the welfare is within `N ε` of the maximal welfare. Truthful reporting is
an *ex post* equilibrium up to `2 N ε`: for all values of the others, and whatever bidder `i`
reports, he gains at most `2 N ε`. The auction ends for all reports
(`IsProxyRun.exists_finalRound`). -/
theorem proposition_17_1 [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (hgs : ∀ i, GrossSubstitutes (x i)) (hε : 0 < ε)
    (h : IsProxyRun sel x ε b) {T : ℕ} (hT : IsFinalRound b T) :
    (∀ i, |proxyPayoff sel x (b T) i - vcgPayoff x i| ≤ Fintype.card ι * ε) ∧
      maxWelfare x - Fintype.card ι * ε ≤ welfare x (sel (b T)).1 ∧
      ∀ (i : ι) (z : PackageValue K) (b' : ℕ → ι → PackageValue K) (T' : ℕ),
        IsProxyRun sel (Function.update x i z) ε b' → IsFinalRound b' T' →
          proxyPayoff sel x (b' T') i ≤ proxyPayoff sel x (b T) i + 2 * Fintype.card ι * ε := by
  have hw : IsSubstitutes (surplus x) := fun _ _ _ _ hJ hIJ => lemma_17_1 hgs hIJ hJ
  have hx0 := fun j S => (hx j).nonneg S
  refine ⟨fun i => ?_, ?_, fun i z b' T' h' hT' => ?_⟩
  · have h1 := proxyPayoff_ge hsel hx0 hw hε h hT i
    have h2 := proxyPayoff_le hsel hx0 (i := i) (fun _ _ => rfl) hε h hT
    rw [abs_le]
    constructor <;> linarith
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have h1 : ∀ A, welfare x A = 0 := fun A => by simp [welfare]
      simp [maxWelfare, h1]
    · exact proxy_efficient hsel hx0 hε h hT
  · have h1 := proxyPayoff_ge hsel hx0 hw hε h hT i
    have h2 := proxyPayoff_le hsel hx0 (i := i)
      (fun j hj => Function.update_of_ne hj z x) hε h' hT'
    linarith

/-- An allocation that is not efficient loses at least some fixed amount. -/
theorem exists_welfare_gap (x : ι → PackageValue K) : ∃ g : ℝ, 0 < g ∧
    ∀ A : Allocation ι K, maxWelfare x - g < welfare x A.1 → IsEfficient x A := by
  classical
  let F : Finset (Allocation ι K) := Finset.univ.filter fun A => ¬ IsEfficient x A
  have hlt : ∀ A ∈ F, 0 < maxWelfare x - welfare x A.1 := fun A hA => by
    refine sub_pos.2 (lt_of_le_of_ne (welfare_le_max x A) fun h => ?_)
    exact (Finset.mem_filter.1 hA).2 (isEfficient_iff.2 h)
  rcases F.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun A _ => ?_⟩
    by_contra hA
    exact Finset.notMem_empty A (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ A, hA⟩)
  · obtain ⟨B, hB, hmin⟩ := F.exists_min_image (fun A => maxWelfare x - welfare x A.1) h
    refine ⟨_, hlt B hB, fun A hA => ?_⟩
    by_contra hn
    have := hmin A (Finset.mem_filter.2 ⟨Finset.mem_univ A, hn⟩)
    linarith

/-- **Proposition 17.1** (Krishna, p. 243), the precise meaning of "the minimum bid increment is
small and can be neglected". All bidders satisfy the gross substitutes condition. For every `δ > 0`
there is an `ε₀ > 0` such that for every increment `ε < ε₀`, every seller's rule and every course of
the proxy auction with truthful reports:

* the final allocation is exactly efficient, so it is an allocation that the VCG mechanism can
  select;
* the payoffs are within `δ` of those in the VCG mechanism, and the payments are within `δ` of those
  in the VCG mechanism if it selects the same efficient allocation;
* no bidder can gain more than `δ` by any misreport. -/
theorem proposition_17_1_limit [DecidableEq ι] {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (hgs : ∀ i, GrossSubstitutes (x i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ sel : AllocationRule ι K, IsSellerRule sel →
      ∀ b, IsProxyRun sel x ε b → ∀ T, IsFinalRound b T →
        IsEfficient x (sel (b T)) ∧
        (∀ i, |proxyPayoff sel x (b T) i - vcgPayoff x i| ≤ δ) ∧
        (∀ (X : ι → Set (PackageValue K)) (S : AllocationRule ι K), EfficientOn X S →
          (∀ i, 0 ∈ X i) → (∀ i, x i ∈ X i) → S x = sel (b T) →
            ∀ i, |b T i ((sel (b T)).1 i) - vcgPay S x i| ≤ δ) ∧
        ∀ (i : ι) (z : PackageValue K) (b' : ℕ → ι → PackageValue K) (T' : ℕ),
          IsProxyRun sel (Function.update x i z) ε b' → IsFinalRound b' T' →
            proxyPayoff sel x (b' T') i ≤ proxyPayoff sel x (b T) i + δ := by
  obtain ⟨g, hg, hgap⟩ := exists_welfare_gap x
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨min g δ / (2 * N + 1), by positivity, fun ε hε hlt sel hsel b h T hT => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hlt
  have h1 := min_le_left g δ
  have h2 := min_le_right g δ
  have h3 : 0 ≤ N * ε := by positivity
  obtain ⟨hp, he, hd⟩ := proposition_17_1 hsel hx hgs hε h hT
  have hp' : ∀ i, |proxyPayoff sel x (b T) i - vcgPayoff x i| ≤ δ := fun i =>
    (hp i).trans (by change N * ε ≤ δ; nlinarith)
  refine ⟨hgap _ (lt_of_lt_of_le ?_ he), hp', fun X S hS h0 hX hST i => ?_,
    fun i z b' T' h' hT' => (hd i z b' T' h' hT').trans ?_⟩
  · change maxWelfare x - g < maxWelfare x - N * ε
    nlinarith
  · have h4 := equation_17_1 hS h0 hX i
    have h5 := hp' i
    rw [← h4, hST, proxyPayoff, abs_sub_comm] at h5
    convert h5 using 2
    ring
  · change proxyPayoff sel x (b T) i + 2 * N * ε ≤ _
    nlinarith

/-- **Proposition 17.1** (Krishna, p. 243) when the efficient allocation is unique: for small
increments the proxy auction with truthful reports ends with the allocation of the VCG mechanism,
and with payments within `δ` of the VCG payments. -/
theorem proposition_17_1_unique [DecidableEq ι] {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (hgs : ∀ i, GrossSubstitutes (x i))
    (hu : ∀ A B : Allocation ι K, IsEfficient x A → IsEfficient x B → A = B)
    {X : ι → Set (PackageValue K)} {S : AllocationRule ι K} (hS : EfficientOn X S)
    (h0 : ∀ i, 0 ∈ X i) (hX : ∀ i, x i ∈ X i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ sel : AllocationRule ι K, IsSellerRule sel →
      ∀ b, IsProxyRun sel x ε b → ∀ T, IsFinalRound b T →
        sel (b T) = S x ∧ ∀ i, |b T i ((sel (b T)).1 i) - vcgPay S x i| ≤ δ := by
  obtain ⟨ε₀, h1, h2⟩ := proposition_17_1_limit hx hgs hδ
  refine ⟨ε₀, h1, fun ε hε hlt sel hsel b h T hT => ?_⟩
  obtain ⟨h3, -, h4, -⟩ := h2 ε hε hlt sel hsel b h T hT
  have h5 := hu _ _ h3 (hS x hX)
  exact ⟨h5, h4 X S hS h0 hX h5.symm⟩

end Krishna.PackagesPositions
