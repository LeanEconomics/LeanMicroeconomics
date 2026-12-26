/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.ProxyEquilibrium
import KrishnaNonidenticalObjects.BundlingExamples

/-!
# The proxy auction with complements

Krishna, *Auction Theory*, Problem 17.3, pp. 247-248. The values are those of Problem 16.2: bidder
1 has use only for `a₁ b₁`, bidders 2 and 3 for `a₂ b₂`, bidder 4 for `b₁ b₂` and bidder 5 for
`a₁ a₂`. Bidders are numbered `0, …, 4` in the code.

* `problem_17_3_a`: every bidder violates the gross substitutes condition.
* `problem_17_3_b`: truthful reporting is not an equilibrium. For every increment `ε ≤ 1/2` bidder 1
  gains at least `5 - 7 ε` by reporting the value `6 ε` for his package instead of `10`.

**Why bidder 1 gains.** The bidders 1 and 3 together outbid 4 and 5. Whenever 4 and 5 are ahead, the
bids of 1, 2 and 3 all rise. Whenever 1 is ahead with 2 or 3, those of 4 and 5 rise, and possibly
that of the loser among 2 and 3. So as long as bidder 1 bids less than about `5`, the highest bid of
2 and 3 is at most the bid of 1 plus that of 4 (`IsRace.invariant`). To beat the final bids
`10 + 10` of 4 and 5, bidder 1 must therefore bid at least about `5`. If he reports a value close
to `0`, then the competition of 2 and 3 with 4 and 5 lifts the bid of bidder 3 to about `20`, and
bidder 1 gets his package for almost nothing.

`problem_17_3_b` is for the values as printed, where all other packages are worth `0`. For these
values it covers every way in which proxies break ties. `problem_17_3_b_monotone` is for the
monotone values of §16.1, where larger packages are worth as much, if proxies bid on all most
profitable packages.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

/-! ### Problem 17.3 a -/

/-- **Problem 17.3 a** (Krishna, p. 248) for any values between the printed ones and those with free
disposal: no bidder satisfies the gross substitutes condition. At the price `1` for the first object
of his package and `0` for the second he demands the package; if the price of the second object
rises to `30`, he does not demand the first object any more. -/
theorem not_grossSubstitutes_used {x : PackageValue (Fin 4)} {i : Fin 5} (h0 : x ∅ = 0)
    (h1 : ∀ S, x S ≤ usedValues i S) (h2 : x (usedPackage i) = usedValue i) :
    ¬ GrossSubstitutes x := by
  intro h
  obtain ⟨a, c, hac, hp⟩ : ∃ a c, a ≠ c ∧ usedPackage i = {a, c} := by
    fin_cases i
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 3, by decide, rfl⟩
    · exact ⟨1, 3, by decide, rfl⟩
    · exact ⟨2, 3, by decide, rfl⟩
    · exact ⟨0, 1, by decide, rfl⟩
  have hv : 10 ≤ usedValue i ∧ usedValue i ≤ 25 := by
    fin_cases i <;> simp [usedValue] <;> norm_num
  have hx : ∀ S, x S ≤ 25 := fun S => (h1 S).trans (by
    unfold usedValues; split_ifs <;> linarith [hv.1, hv.2])
  have hx' : ∀ S, ¬ usedPackage i ⊆ S → x S ≤ 0 := fun S hS =>
    (h1 S).trans (by simp [usedValues, hS])
  have hge : ∀ (q : Fin 4 → ℝ) (S : Finset (Fin 4)) (d : Fin 4), (∀ d, 0 ≤ q d) → d ∈ S →
      q d ≤ ∑ d ∈ S, q d := fun q S d hq hd => Finset.single_le_sum (fun d _ => hq d) hd
  let p : Fin 4 → ℝ := fun d => if d = a then 1 else if d = c then 0 else 30
  let p' : Fin 4 → ℝ := fun d => if d = a then 1 else 30
  have hp0 : ∀ d, 0 ≤ p d := fun d => by simp only [p]; split_ifs <;> norm_num
  have hp0' : ∀ d, 0 ≤ p' d := fun d => by simp only [p']; split_ifs <;> norm_num
  have hprof : netProfit x p {a, c} = usedValue i - 1 := by
    rw [netProfit, ← hp, h2, hp, Finset.sum_pair hac]
    simp [p, hac.symm]
  have hD : IsDemand x p {a, c} := fun S => by
    rw [hprof, netProfit]
    by_cases hS : usedPackage i ⊆ S
    · have hle : x S ≤ usedValue i := (h1 S).trans (by simp [usedValues, hS])
      have := hge p S a hp0 (hS (by rw [hp]; simp))
      simp only [p, ↓reduceIte] at this
      simp only [p]
      linarith
    · have := hx' S hS
      have := Finset.sum_nonneg fun d (_ : d ∈ S) => hp0 d
      linarith [hv.1]
  obtain ⟨S, hS, hsub⟩ := h p p' hp0 (fun d => by
    simp only [p, p']; split_ifs <;> norm_num) _ hD
  have ha : a ∈ S := hsub a (by simp) (by simp [p, p'])
  have h3 := hS ∅
  rw [netProfit, netProfit, h0, Finset.sum_empty] at h3
  by_cases hc : c ∈ S
  · have := hge p' S c hp0' hc
    simp only [p', hac.symm, ↓reduceIte] at this
    simp only [p'] at h3
    linarith [hx S]
  · have h4 := hx' S fun hn => hc (hn (by rw [hp]; simp))
    have := hge p' S a hp0' ha
    simp only [p', ↓reduceIte] at this
    simp only [p'] at h3
    linarith

/-- The values are nonnegative. -/
theorem usedValue_pos (i : Fin 5) : 0 < usedValue i := by fin_cases i <;> simp [usedValue]

/-- The printed values are between `0` and those with free disposal. -/
theorem usedValuesLiteral_mem (i : Fin 5) (S : Finset (Fin 4)) :
    0 ≤ usedValuesLiteral i S ∧ usedValuesLiteral i S ≤ usedValues i S := by
  have := usedValue_pos i
  by_cases h : S = usedPackage i
  · simp [usedValuesLiteral, usedValues, h, this.le]
  · by_cases h' : usedPackage i ⊆ S <;> simp [usedValuesLiteral, usedValues, h, h', this.le]

/-- **Problem 17.3 a** (Krishna, p. 248): the gross substitutes condition is violated for every
bidder, both for the values as printed and for the monotone values with free disposal. -/
theorem problem_17_3_a (i : Fin 5) :
    ¬ GrossSubstitutes (usedValuesLiteral i) ∧ ¬ GrossSubstitutes (usedValues i) := by
  have hne : ∅ ≠ usedPackage i ∧ ¬ usedPackage i ⊆ ∅ := by revert i; decide
  exact ⟨not_grossSubstitutes_used (i := i) (by simp [usedValuesLiteral, hne.1])
      (fun S => (usedValuesLiteral_mem i S).2) (by simp [usedValuesLiteral]),
    not_grossSubstitutes_used (i := i) (by simp [usedValues, hne.2]) (fun S => le_rfl)
      (by simp [usedValues])⟩

/-! ### The race between the two coalitions -/

/-- The course of the auction in Problem 17.3 in terms of the bids `β t i` of the bidders on the
packages that they have use for. `H t i` says that bidder `i` holds such a package. -/
structure IsRace (ε : ℝ) (β : ℕ → Fin 5 → ℝ) (H : ℕ → Fin 5 → Prop) : Prop where
  start : β 0 = 0
  mono : ∀ t i, β t i ≤ β (t + 1) i
  le_add : ∀ t i, β (t + 1) i ≤ β t i + ε
  rise : ∀ t i, ¬ H t i → β t i + ε < usedValue i → β (t + 1) i = β t i + ε
  conflict : ∀ t, H t 3 ∨ H t 4 → ¬ H t 0
  revenue : ∀ t, ¬ H t 3 → ¬ H t 4 →
    β t 3 + β t 4 ≤ β t 0 + β t 1 ∨ β t 3 + β t 4 ≤ β t 0 + β t 2

/-- As long as bidder 1 bids less than `5 - ε`, the bids of 2 and of 3 are at most the bid of 1 plus
the bid of 4, or of 5. -/
theorem IsRace.invariant {ε : ℝ} {β : ℕ → Fin 5 → ℝ} {H : ℕ → Fin 5 → Prop} (h : IsRace ε β H)
    (hε : 0 ≤ ε) (t : ℕ) : 5 - ε ≤ β t 0 ∨ (β t 1 ≤ β t 0 + β t 3 ∧ β t 1 ≤ β t 0 + β t 4 ∧
      β t 2 ≤ β t 0 + β t 3 ∧ β t 2 ≤ β t 0 + β t 4) := by
  have u0 : usedValue 0 = 10 := rfl
  have u3 : usedValue 3 = 10 := rfl
  have u4 : usedValue 4 = 10 := rfl
  induction t with
  | zero => right; simp [h.start]
  | succ t ih =>
    have m := h.mono t
    have a1 := h.le_add t 1
    have a2 := h.le_add t 2
    rcases ih with ih | ⟨i1, i2, i3, i4⟩
    · exact Or.inl (ih.trans (m 0))
    · by_cases hH : H t 3 ∨ H t 4
      · by_cases h0 : β t 0 + ε < usedValue 0
        · have := h.rise t 0 (h.conflict t hH) h0
          right
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [m 3, m 4]
        · left; linarith [m 0]
      · rw [not_or] at hH
        by_cases h3 : β t 3 + ε < usedValue 3
        · by_cases h4 : β t 4 + ε < usedValue 4
          · have e3 := h.rise t 3 hH.1 h3
            have e4 := h.rise t 4 hH.2 h4
            right
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [m 0]
          · left
            rcases h.revenue t hH.1 hH.2 with r | r <;> linarith [m 0]
        · left
          rcases h.revenue t hH.1 hH.2 with r | r <;> linarith [m 0]

/-- If bidder 1 holds his package at the end, his bid on it is at least `5 - ε`. -/
theorem IsRace.final_bid {ε : ℝ} {β : ℕ → Fin 5 → ℝ} {H : ℕ → Fin 5 → Prop} (h : IsRace ε β H)
    (hε : 0 < ε) {T : ℕ} (hT : β (T + 1) = β T) (h0 : H T 0) : 5 - ε ≤ β T 0 := by
  have u4 : usedValue 4 = 10 := rfl
  have hH : ¬ H T 3 ∧ ¬ H T 4 := not_or.1 fun hc => h.conflict T hc h0
  have h4 : 10 ≤ β T 4 + ε := by
    by_contra hc
    have := h.rise T 4 hH.2 (by linarith)
    rw [hT] at this
    linarith
  rcases h.invariant hε.le T with h1 | ⟨i1, i2, i3, i4⟩
  · exact h1
  · rcases h.revenue T hH.1 hH.2 with r | r <;> linarith

/-- Two bidders who need the same object cannot both hold their packages. -/
theorem used_conflict (A : Allocation (Fin 5) (Fin 4)) {i j : Fin 5} (hij : i ≠ j)
    (h : ∃ a, a ∈ usedPackage i ∧ a ∈ usedPackage j) (hi : usedPackage i ⊆ A.1 i) :
    ¬ usedPackage j ⊆ A.1 j := fun hj => by
  obtain ⟨a, h1, h2⟩ := h
  exact Finset.disjoint_left.1 (A.2.disj i j hij) (hi h1) (hj h2)

/-- The comparison of revenues behind `IsRace.revenue`: if bidders 4 and 5 contribute nothing to the
revenue, and of the bidders 2 and 3 at most one contributes, then their bids on the packages that
they need are not higher than those of the coalition that wins. -/
theorem used_revenue {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {c : Fin 5 → PackageValue (Fin 4)} (hc0 : ∀ i S, 0 ≤ c i S)
    (hu : ∀ i, c i ((sel c).1 i) ≤ c i (usedPackage i))
    (h12 : c 1 ((sel c).1 1) = 0 ∨ c 2 ((sel c).1 2) = 0)
    (h3 : c 3 ((sel c).1 3) = 0) (h4 : c 4 ((sel c).1 4) = 0) :
    c 3 (usedPackage 3) + c 4 (usedPackage 4) ≤ c 0 (usedPackage 0) + c 1 (usedPackage 1) ∨
      c 3 (usedPackage 3) + c 4 (usedPackage 4) ≤ c 0 (usedPackage 0) + c 2 (usedPackage 2) := by
  have h := hsel c (ofAssign ![4, 4, 3, 3])
  have e3 : (ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 3 = usedPackage 3 := by decide
  have e4 : (ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 4 = usedPackage 4 := by decide
  rw [welfare, welfare, Fin.sum_univ_five, Fin.sum_univ_five, e3, e4, h3, h4] at h
  have n0 := hc0 0 ((ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 0)
  have n1 := hc0 1 ((ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 1)
  have n2 := hc0 2 ((ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 2)
  rcases h12 with h1 | h2
  · right; linarith [hu 0, hu 2]
  · left; linarith [hu 0, hu 1]

/-- The report with which bidder 1 gains: a small value `δ` for the package he has use for. -/
def lowReport (δ : ℝ) : PackageValue (Fin 4) := fun S => if usedPackage 0 ⊆ S then δ else 0

/-- **The misreport works.** If the others report values between `0` and those with free disposal,
which agree with the table on the packages they have use for, and bidder 1 reports a function `z`
with `z ≤ δ`, `z(a₁ b₁) = δ` and `z(S) = 0` for packages without use, where `5 ε < δ`, then at the
end of the proxy auction bidder 1 holds a package that contains `a₁ b₁`, and pays at most `δ`. -/
theorem lowReport_wins {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {x : Fin 5 → PackageValue (Fin 4)} (hx0 : ∀ i S, 0 ≤ x i S)
    (hx1 : ∀ i S, x i S ≤ usedValues i S) (hx2 : ∀ i, x i (usedPackage i) = usedValue i) {δ ε : ℝ}
    {z : PackageValue (Fin 4)} (hz0 : ∀ S, 0 ≤ z S) (hz1 : ∀ S, z S ≤ lowReport δ S)
    (hz2 : z (usedPackage 0) = δ) (hε : 0 < ε) (hδ : 5 * ε < δ)
    {b : ℕ → Fin 5 → PackageValue (Fin 4)} (h : IsProxyRun sel (Function.update x 0 z) ε b) {T : ℕ}
    (hT : IsFinalRound b T) :
    0 < z ((sel (b T)).1 0) ∧ b T 0 ((sel (b T)).1 0) ≤ δ := by
  have hy : ∀ i ≠ 0, Function.update x 0 z i = x i := fun i hi => Function.update_of_ne hi z x
  have hy0 : Function.update x 0 z 0 = z := Function.update_self 0 z x
  have h1 := proxy_efficient hsel (fun j S => by
    by_cases hj : j = 0
    · subst hj; rw [hy0]; exact hz0 S
    · rw [hy j hj]; exact hx0 j S) hε h hT
  have h2 := welfare_le_max (Function.update x 0 z) usedAlloc
  have u : usedAlloc.1 0 = usedPackage 0 ∧ usedAlloc.1 2 = usedPackage 2 := by decide
  have v2 : usedValue 2 = 25 := rfl
  rw [welfare, Fin.sum_univ_five, hy0, hy 1 (by decide), hy 2 (by decide), hy 3 (by decide),
    hy 4 (by decide), u.1, u.2, hx2, hz2, v2] at h2
  rw [welfare, Fin.sum_univ_five, hy0, hy 1 (by decide), hy 2 (by decide), hy 3 (by decide),
    hy 4 (by decide)] at h1
  have h3 := (usedPackage_bounds (sel (b T))).2.1
  simp only at h3
  have h4 : 0 < z ((sel (b T)).1 0) := by
    simp only [Fintype.card_fin] at h1
    push_cast at h1
    linarith [hx0 1 (usedAlloc.1 1), hx0 3 (usedAlloc.1 3), hx0 4 (usedAlloc.1 4),
      hx1 1 ((sel (b T)).1 1), hx1 2 ((sel (b T)).1 2), hx1 3 ((sel (b T)).1 3),
      hx1 4 ((sel (b T)).1 4)]
  refine ⟨h4, ?_⟩
  have h5 := h.le_value T 0 ((sel (b T)).1 0)
  rw [hy0, max_eq_left h4.le] at h5
  refine h5.trans ((hz1 _).trans ?_)
  unfold lowReport
  split_ifs <;> linarith

/-! ### Problem 17.3 b -/

/-- With the printed values the auction is a race: only the bids on the packages of the table are
ever raised. -/
theorem isRace_literal {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel) {ε : ℝ}
    (hε : 0 < ε) {b : ℕ → Fin 5 → PackageValue (Fin 4)}
    (h : IsProxyRun sel usedValuesLiteral ε b) :
    IsRace ε (fun t i => b t i (usedPackage i)) fun t i => (sel (b t)).1 i = usedPackage i := by
  have hz : ∀ t i S, S ≠ usedPackage i → b t i S = 0 := fun t i S hS =>
    le_antisymm (by simpa [usedValuesLiteral, hS] using h.le_value t i S) (h.nonneg hε.le t i S)
  refine ⟨by funext i; simp [h.start], fun t i => h.le_succ hε.le t i _, fun t i => ?_,
    fun t i hH hlt => ?_, fun t hH h0 => ?_, fun t h3 h4 => ?_⟩
  · obtain ⟨M, -, -, hM⟩ := h.step t i
    rw [hM]
    split_ifs
    · exact (minBid_mem hε.le _ _ _ _).2
    · linarith
  · obtain ⟨M, ⟨S, hS⟩, hbest, hM⟩ := h.step t i
    have hm : minBid ε (b t) (sel (b t)).1 i (usedPackage i) = b t i (usedPackage i) + ε := by
      simp [minBid, Ne.symm hH]
    have hSe : S = usedPackage i := by
      by_contra hne
      have h1 := hbest S hS (usedPackage i)
      have h2 := (minBid_mem hε.le (b t) (sel (b t)).1 i S).1
      rw [hm] at h1
      rw [hz t i S hne] at h2
      simp only [usedValuesLiteral, hne, ↓reduceIte] at h1
      linarith
    rw [hM, hm]
    have h3 : usedPackage i ∈ M := hSe ▸ hS
    simp [h3, usedValuesLiteral, hlt.le]
  · rcases hH with hH | hH
    · exact used_conflict (sel (b t)) (i := 3) (j := 0) (by decide) ⟨2, by decide, by decide⟩
        hH.symm.subset h0.symm.subset
    · exact used_conflict (sel (b t)) (i := 4) (j := 0) (by decide) ⟨0, by decide, by decide⟩
        hH.symm.subset h0.symm.subset
  · refine used_revenue hsel (h.nonneg hε.le t) (fun i => ?_) ?_ (hz t 3 _ h3) (hz t 4 _ h4)
    · by_cases hi : (sel (b t)).1 i = usedPackage i
      · rw [hi]
      · rw [hz t i _ hi]; exact h.nonneg hε.le t i _
    · by_cases h1 : (sel (b t)).1 1 = usedPackage 1
      · exact Or.inr (hz t 2 _ fun h2 => used_conflict (sel (b t)) (i := 1) (j := 2) (by decide)
          ⟨1, by decide, by decide⟩ h1.symm.subset h2.symm.subset)
      · exact Or.inl (hz t 1 _ h1)

/-- The payoff of bidder 1 from truthful reports is at most `5 + ε`, with the printed values. -/
theorem truthful_payoff_literal {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {ε : ℝ} (hε : 0 < ε) {b : ℕ → Fin 5 → PackageValue (Fin 4)}
    (h : IsProxyRun sel usedValuesLiteral ε b) {T : ℕ} (hT : IsFinalRound b T) :
    proxyPayoff sel usedValuesLiteral (b T) 0 ≤ 5 + ε := by
  have h1 := isRace_literal hsel hε h
  by_cases hH : (sel (b T)).1 0 = usedPackage 0
  · have h2 := h1.final_bid hε (T := T) (by funext i; rw [hT]) hH
    have v : usedValue 0 = 10 := rfl
    simp only [proxyPayoff, hH, usedValuesLiteral, ↓reduceIte, v]
    linarith
  · have := h.nonneg hε.le T 0 ((sel (b T)).1 0)
    simp only [proxyPayoff, usedValuesLiteral, hH, ↓reduceIte]
    linarith

/-- **Problem 17.3 b** (Krishna, p. 248), with the values as printed: it is not an equilibrium for
each bidder to report truthfully to his proxy. If the others report truthfully, bidder 1 gains at
least `5 - 7 ε > 0` by reporting the value `6 ε` instead of `10` for `a₁ b₁`. This holds for every
increment `ε ≤ 1/2`, every seller's rule and every way in which the proxies break ties. -/
theorem problem_17_3_b {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {b b' : ℕ → Fin 5 → PackageValue (Fin 4)}
    (h : IsProxyRun sel usedValuesLiteral ε b) {T : ℕ} (hT : IsFinalRound b T)
    (h' : IsProxyRun sel (Function.update usedValuesLiteral 0
      fun S => if S = usedPackage 0 then 6 * ε else 0) ε b') {T' : ℕ} (hT' : IsFinalRound b' T') :
    proxyPayoff sel usedValuesLiteral (b T) 0 + (5 - 7 * ε) ≤
        proxyPayoff sel usedValuesLiteral (b' T') 0 ∧
      proxyPayoff sel usedValuesLiteral (b T) 0 < proxyPayoff sel usedValuesLiteral (b' T') 0 := by
  have h1 := truthful_payoff_literal hsel hε h hT
  obtain ⟨h2, h3⟩ := lowReport_wins (δ := 6 * ε) hsel (fun i S => (usedValuesLiteral_mem i S).1)
    (fun i S => (usedValuesLiteral_mem i S).2) (fun i => by simp [usedValuesLiteral])
    (fun S => by split_ifs <;> linarith) (fun S => by
      unfold lowReport
      by_cases hS : S = usedPackage 0
      · simp [hS]
      · by_cases hS' : usedPackage 0 ⊆ S <;> simp [hS, hS', hε.le])
    (by simp) hε (by linarith) h' hT'
  have h4 : (sel (b' T')).1 0 = usedPackage 0 := by
    by_contra hn
    simp [hn] at h2
  have v : usedValue 0 = 10 := rfl
  have h5 : 10 - 6 * ε ≤ proxyPayoff sel usedValuesLiteral (b' T') 0 := by
    rw [h4] at h3
    simp only [proxyPayoff, h4, usedValuesLiteral, ↓reduceIte, v]
    linarith
  constructor <;> linarith

/-- With monotone values nobody bids on packages without use for him. -/
theorem proxyBids_useless {sel : AllocationRule (Fin 5) (Fin 4)} {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (i : Fin 5) {S : Finset (Fin 4)} (hS : ¬ usedPackage i ⊆ S) :
    proxyBids sel usedValues ε t i S = 0 :=
  have h := proxyBids_isRun sel usedValues ε
  le_antisymm (by simpa [usedValues, hS] using h.le_value t i S) (h.nonneg hε.le t i S)

/-- One round with monotone values, if proxies bid on all most profitable packages and if the bids
of bidder `i` on all packages that contain what he needs are equal: these bids rise together if he
holds none of these packages, and stay otherwise. -/
theorem proxyBids_round {sel : AllocationRule (Fin 5) (Fin 4)} {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (i : Fin 5) (he : ∀ S, usedPackage i ⊆ S →
      proxyBids sel usedValues ε t i S = proxyBids sel usedValues ε t i (usedPackage i))
    (S : Finset (Fin 4)) (hS : usedPackage i ⊆ S) :
    proxyBids sel usedValues ε (t + 1) i S =
      if ¬ usedPackage i ⊆ (sel (proxyBids sel usedValues ε t)).1 i ∧
          proxyBids sel usedValues ε t i (usedPackage i) + ε ≤ usedValue i then
        proxyBids sel usedValues ε t i (usedPackage i) + ε
      else proxyBids sel usedValues ε t i (usedPackage i) := by
  have hz : ∀ S, ¬ usedPackage i ⊆ S → proxyBids sel usedValues ε t i S = 0 := fun S hS =>
    proxyBids_useless hε t i hS
  rw [proxyBids]
  generalize hb : proxyBids sel usedValues ε t = c at *
  generalize sel c = A at *
  have hv : ∀ T, usedPackage i ⊆ T → usedValues i T = usedValue i := fun T hT => by
    simp [usedValues, hT]
  have hv0 : ∀ T, ¬ usedPackage i ⊆ T → usedValues i T = 0 := fun T hT => by
    simp [usedValues, hT]
  by_cases hA : usedPackage i ⊆ A.1 i
  · simp only [hA, not_true_eq_false, false_and, ↓reduceIte]
    by_cases hSA : S = A.1 i
    · have : minBid ε c A.1 i S = c i S := by simp [minBid, hSA]
      rw [this, ite_self, he S hS]
    · have h1 : minBid ε c A.1 i S = c i S + ε := by simp [minBid, hSA]
      have h2 : ¬ ∀ T, usedValues i T - minBid ε c A.1 i T ≤
          usedValues i S - minBid ε c A.1 i S := fun hc => by
        have := hc (A.1 i)
        have h3 : minBid ε c A.1 i (A.1 i) = c i (A.1 i) := by simp [minBid]
        rw [h1, h3, hv _ hA, hv _ hS, he _ hA, he _ hS] at this
        linarith
      simp only [h2, false_and, ↓reduceIte]
      exact he S hS
  · have hm : ∀ T, usedPackage i ⊆ T → minBid ε c A.1 i T = c i (usedPackage i) + ε :=
      fun T hT => by
        have : T ≠ A.1 i := fun hc => hA (hc ▸ hT)
        simp [minBid, this, he T hT]
    simp only [hA, not_false_eq_true, true_and, hm S hS, hv S hS]
    by_cases hle : c i (usedPackage i) + ε ≤ usedValue i
    · have h2 : ∀ T, usedValues i T - minBid ε c A.1 i T ≤
          usedValue i - (c i (usedPackage i) + ε) := fun T => by
        by_cases hT : usedPackage i ⊆ T
        · rw [hm T hT, hv T hT]
        · have := (minBid_mem hε.le c A.1 i T).1
          rw [hz T hT] at this
          rw [hv0 T hT]
          linarith
      simp only [h2, implies_true, hle, and_self, ↓reduceIte]
    · simp only [hle, and_false, ↓reduceIte]
      exact he S hS

/-- With monotone values, if proxies bid on all most profitable packages, the bids of a bidder on
all the packages that contain what he needs are always equal. -/
theorem proxyBids_equal {sel : AllocationRule (Fin 5) (Fin 4)} {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (i : Fin 5) (S : Finset (Fin 4)) (hS : usedPackage i ⊆ S) :
    proxyBids sel usedValues ε t i S = proxyBids sel usedValues ε t i (usedPackage i) := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [proxyBids_round hε t i ih S hS, proxyBids_round hε t i ih _ (Finset.Subset.refl _)]

/-- With monotone values the auction is the same race, if proxies bid on all most profitable
packages. -/
theorem isRace_monotone {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel) {ε : ℝ}
    (hε : 0 < ε) : IsRace ε (fun t i => proxyBids sel usedValues ε t i (usedPackage i))
      fun t i => usedPackage i ⊆ (sel (proxyBids sel usedValues ε t)).1 i := by
  have h := proxyBids_isRun sel usedValues ε
  have hr := fun t i => proxyBids_round (sel := sel) hε t i (proxyBids_equal hε t i) _
    (Finset.Subset.refl _)
  refine ⟨rfl, fun t i => h.le_succ hε.le t i _, fun t i => ?_, fun t i hH hlt => ?_,
    fun t hH => ?_, fun t h3 h4 => ?_⟩
  · rw [hr]
    split_ifs <;> linarith
  · rw [hr]
    simp [hH, hlt.le]
  · rcases hH with hH | hH
    · exact used_conflict _ (i := 3) (j := 0) (by decide) ⟨2, by decide, by decide⟩ hH
    · exact used_conflict _ (i := 4) (j := 0) (by decide) ⟨0, by decide, by decide⟩ hH
  · refine used_revenue hsel (h.nonneg hε.le t) (fun i => ?_) ?_ (proxyBids_useless hε t 3 h3)
      (proxyBids_useless hε t 4 h4)
    · by_cases hi : usedPackage i ⊆ (sel (proxyBids sel usedValues ε t)).1 i
      · rw [proxyBids_equal hε t i _ hi]
      · rw [proxyBids_useless hε t i hi]; exact h.nonneg hε.le t i _
    · by_cases h1 : usedPackage 1 ⊆ (sel (proxyBids sel usedValues ε t)).1 1
      · exact Or.inr (proxyBids_useless hε t 2 (used_conflict _ (i := 1) (j := 2) (by decide)
          ⟨1, by decide, by decide⟩ h1))
      · exact Or.inl (proxyBids_useless hε t 1 h1)

/-- **Problem 17.3 b** (Krishna, p. 248) for the monotone values with free disposal, if proxies bid
on all most profitable packages: truthful reporting is not an equilibrium. If the others report
truthfully, bidder 1 gains at least `5 - 7 ε > 0` by reporting the value `6 ε` instead of `10`, for
every increment `ε ≤ 1/2`. -/
theorem problem_17_3_b_monotone {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {T T' : ℕ}
    (hT : IsFinalRound (proxyBids sel usedValues ε) T)
    (hT' : IsFinalRound (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε) T') :
    proxyPayoff sel usedValues (proxyBids sel usedValues ε T) 0 + (5 - 7 * ε) ≤ proxyPayoff sel
        usedValues (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T') 0 ∧
      proxyPayoff sel usedValues (proxyBids sel usedValues ε T) 0 < proxyPayoff sel
        usedValues (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T') 0 := by
  have v : usedValue 0 = 10 := rfl
  have h1 : proxyPayoff sel usedValues (proxyBids sel usedValues ε T) 0 ≤ 5 + ε := by
    by_cases hH : usedPackage 0 ⊆ (sel (proxyBids sel usedValues ε T)).1 0
    · have h2 := (isRace_monotone hsel hε).final_bid hε (T := T) (by funext i; rw [hT]) hH
      simp only [proxyPayoff, usedValues, hH, ↓reduceIte, v]
      rw [proxyBids_equal hε T 0 _ hH]
      linarith
    · have := (proxyBids_isRun sel usedValues ε).nonneg hε.le T 0
        ((sel (proxyBids sel usedValues ε T)).1 0)
      simp only [proxyPayoff, usedValues, hH, ↓reduceIte] at this ⊢
      linarith
  have hx0 : ∀ i S, 0 ≤ usedValues i S := fun i S =>
    (usedValuesLiteral_mem i S).1.trans (usedValuesLiteral_mem i S).2
  obtain ⟨h2, h3⟩ := lowReport_wins (δ := 6 * ε) hsel hx0 (fun i S => le_rfl)
    (fun i => by simp [usedValues]) (fun S => by unfold lowReport; split_ifs <;> linarith)
    (fun S => le_rfl) (by simp [lowReport]) hε (by linarith) (proxyBids_isRun sel _ ε) hT'
  have h4 : usedPackage 0 ⊆
      (sel (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T')).1 0 := by
    by_contra hn
    simp [lowReport, hn] at h2
  have h5 : 10 - 6 * ε ≤ proxyPayoff sel usedValues
      (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T') 0 := by
    simp only [proxyPayoff]
    have h6 : usedValues 0 ((sel (proxyBids sel (Function.update usedValues 0
        (lowReport (6 * ε))) ε T')).1 0) = 10 := by
      simp only [usedValues, h4, ↓reduceIte, v]
    rw [h6]
    linarith
  constructor <;> linarith

end Krishna.PackagesPositions
