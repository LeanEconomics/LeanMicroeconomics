/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.BidDominance
import KrishnaMultiunitPrivate.EfficientStrategies

/-!
# The bid for the first unit in the uniform-price auction

Krishna, *Auction Theory*, §13.4 (pp. 191-192).

* `tieAverage_raise`: raising one of several tied bids replaces the uniform lottery among the sets
  of winning bids by the lottery among those that contain this bid.
* `claim_13_first_unit`: a first bid `b_1 < x_1` is weakly dominated by the bid vector with the
  first bid `x_1` and the other bids `min {b_k, x_k}`, provided that no excessive bid is equal to a
  bid for a later unit that is below the value of this unit.
* `claim_13_undominated_of_le`: conversely, bid vectors with `b_1 = x_1` and `b_k ≤ x_k` are
  undominated. `claim_13_undominated_two`: with two units these are all undominated bid vectors.
  `claim_13_undominated_iff`: with more units they are all undominated bid vectors without equal
  bids that are partly excessive.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

/-! ### Raising one of several tied bids -/

/-- Suppose that the bid `s₀` is equal to the clearing price and is raised, while the price remains
the same. Then an average over the lottery among the tied bids does not fall if replacing a tied
bid in the set of winning bids by `s₀` never lowers the outcome. -/
theorem tieAverage_raise (hK : 0 < K) {B B' : ι → Fin K → ℝ} {s₀ : ι × Fin K} {p : ℝ}
    (hp : clearingPrice B = p) (hp' : clearingPrice B' = p) (h₀ : B s₀.1 s₀.2 = p)
    (h₀' : p < B' s₀.1 s₀.2)
    (hne : ∀ c : ι × Fin K, c ≠ s₀ → (p < B c.1 c.2 ↔ p < B' c.1 c.2) ∧
      (p ≤ B c.1 c.2 ↔ p ≤ B' c.1 c.2)) (F : Finset (ι × Fin K) → ℝ)
    (hF : ∀ S, IsWinning B S → s₀ ∉ S → ∀ t ∈ S, B t.1 t.2 = p →
      F S ≤ F (insert s₀ (S.erase t))) :
    tieAverage B F ≤ tieAverage B' F := by
  classical
  have hw : ∀ {b : ι → Fin K → ℝ}, clearingPrice b = p → ∀ S, IsWinning b S ↔ S.card = K ∧
      (∀ c, p < b c.1 c.2 → c ∈ S) ∧ ∀ c ∈ S, p ≤ b c.1 c.2 := fun {b} hb S => by
    refine isWinning_iff_of_threshold ?_ ?_ S
    · by_contra h
      exact absurd ((lt_clearingPrice_iff hK b p).2 (Nat.succ_le_of_lt (not_le.1 h)))
        (not_lt.2 hb.le)
    · exact (Nat.le_succ K).trans ((le_clearingPrice_iff hK b p).1 hb.ge)
  -- the winning sets after the change
  have hwin : ∀ S, IsWinning B' S ↔ IsWinning B S ∧ s₀ ∈ S := fun S => by
    rw [hw hp', hw hp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, fun c hc => ?_, fun c hc => ?_⟩, h2 _ h₀'⟩
      · by_cases hcs : c = s₀
        · rw [hcs, h₀] at hc; exact absurd hc (lt_irrefl _)
        · exact h2 c ((hne c hcs).1.1 hc)
      · by_cases hcs : c = s₀
        · rw [hcs, h₀]
        · exact (hne c hcs).2.2 (h3 c hc)
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, fun c hc => ?_, fun c hc => ?_⟩
      · by_cases hcs : c = s₀
        · rwa [hcs]
        · exact h2 c ((hne c hcs).1.2 hc)
      · by_cases hcs : c = s₀
        · rw [hcs]; exact h₀'.le
        · exact (hne c hcs).2.1 (h3 c hc)
  set W := winningSets B with hW
  set N := W.filter fun S => s₀ ∉ S with hN
  set M := W.filter fun S => s₀ ∈ S with hM
  have hM' : winningSets B' = M := by
    ext S
    rw [mem_winningSets, hwin, hM, Finset.mem_filter, hW, mem_winningSets]
  set T := Finset.univ.filter fun c : ι × Fin K => B c.1 c.2 = p with hT
  set U := Finset.univ.filter fun c : ι × Fin K => p < B c.1 c.2 with hU
  have hs₀ : s₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩
  set m := K - U.card with hm
  have hST : ∀ S ∈ W, (S ∩ T).card = m ∧ (T \ S).card = T.card - m := fun S hS => by
    obtain ⟨h1, h2, h3⟩ := (hw hp S).1 (mem_winningSets.1 hS)
    have h4 : S = U ∪ (S ∩ T) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_inter, hU, hT, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hc
        rcases (h3 c hc).eq_or_lt with h | h
        · exact Or.inr ⟨hc, h.symm⟩
        · exact Or.inl h
      · rintro (h | h)
        · exact h2 c h
        · exact h.1
    have h5 : Disjoint U (S ∩ T) := Finset.disjoint_left.2 fun c hc hc' => by
      have h6 := (Finset.mem_filter.1 hc).2
      have h7 := (Finset.mem_filter.1 (Finset.mem_inter.1 hc').2).2
      exact absurd h7 h6.ne'
    have h6 := congrArg Finset.card h4
    rw [Finset.card_union_of_disjoint h5, h1] at h6
    have h7 := Finset.card_inter_add_card_sdiff T S
    rw [Finset.inter_comm] at h7
    omega
  have hMne : M.Nonempty := by rw [← hM']; exact winningSets_nonempty B'
  have hm0 : 0 < m := by
    obtain ⟨S, hS⟩ := hMne
    have h1 := Finset.mem_filter.1 hS
    rw [← (hST S h1.1).1]
    exact Finset.card_pos.2 ⟨s₀, Finset.mem_inter.2 ⟨h1.2, hs₀⟩⟩
  -- pairs of a winning set and a tied bid that is to be exchanged for `s₀`
  have hpairs : ∀ f : Finset (ι × Fin K) → ℝ,
      ∑ S ∈ N, ∑ t ∈ S ∩ T, f (insert s₀ (S.erase t)) = ∑ S ∈ M, ∑ t ∈ T \ S, f S := fun f => by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun a _ => ⟨insert s₀ (a.1.erase a.2), a.2⟩)
      (fun a _ => ⟨insert a.2 (a.1.erase s₀), a.2⟩) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => ?_) (fun a ha => ?_) fun a _ => rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      obtain ⟨h5, h6⟩ := Finset.mem_inter.1 h2
      obtain ⟨g1, g2, g3⟩ := (hw hp _).1 (mem_winningSets.1 h3)
      have h7 : a.2 ≠ s₀ := fun h => h4 (h ▸ h5)
      refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_winningSets.2 ((hw hp _).2
        ⟨?_, fun c hc => ?_, fun c hc => ?_⟩), Finset.mem_insert_self _ _⟩,
        Finset.mem_sdiff.2 ⟨h6, ?_⟩⟩
      · rw [Finset.card_insert_of_notMem fun h => h4 (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem h5, g1]
        omega
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => ?_, g2 c hc⟩)
        rw [h, (Finset.mem_filter.1 h6).2] at hc
        exact lt_irrefl _ hc
      · rcases Finset.mem_insert.1 hc with rfl | h
        · exact h₀.ge
        · exact g3 c (Finset.mem_of_mem_erase h)
      · intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact h7 h
        · exact (Finset.mem_erase.1 h).1 rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h2
      obtain ⟨g1, g2, g3⟩ := (hw hp _).1 (mem_winningSets.1 h3)
      have h7 : a.2 ≠ s₀ := fun h => h6 (h ▸ h4)
      refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_winningSets.2 ((hw hp _).2
        ⟨?_, fun c hc => ?_, fun c hc => ?_⟩), fun h => ?_⟩,
        Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, h5⟩⟩
      · rw [Finset.card_insert_of_notMem fun h => h6 (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem h4, g1]
        omega
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => ?_, g2 c hc⟩)
        rw [h, h₀] at hc
        exact lt_irrefl _ hc
      · rcases Finset.mem_insert.1 hc with rfl | h
        · exact (Finset.mem_filter.1 h5).2.ge
        · exact g3 c (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with h | h
        · exact h7 h.symm
        · exact (Finset.mem_erase.1 h).1 rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      have h5 := (Finset.mem_inter.1 h2).1
      refine Sigma.ext ?_ HEq.rfl
      change insert a.2 ((insert s₀ (a.1.erase a.2)).erase s₀) = a.1
      rw [Finset.erase_insert fun h => h4 (Finset.mem_of_mem_erase h), Finset.insert_erase h5]
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      have h5 := (Finset.mem_sdiff.1 h2).2
      refine Sigma.ext ?_ HEq.rfl
      change insert s₀ ((insert a.2 (a.1.erase s₀)).erase a.2) = a.1
      rw [Finset.erase_insert fun h => h5 (Finset.mem_of_mem_erase h), Finset.insert_erase h4]
  have hsumN : ∀ f : Finset (ι × Fin K) → ℝ, ∑ S ∈ N, ∑ t ∈ S ∩ T, f S = m * ∑ S ∈ N, f S :=
    fun f => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_const, (hST S (Finset.mem_filter.1 hS).1).1, nsmul_eq_mul]
  have hsumM : ∀ f : Finset (ι × Fin K) → ℝ, ∑ S ∈ M, ∑ t ∈ T \ S, f S =
      ((T.card - m : ℕ) : ℝ) * ∑ S ∈ M, f S := fun f => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_const, (hST S (Finset.mem_filter.1 hS).1).2, nsmul_eq_mul]
  have h1 : (m : ℝ) * ∑ S ∈ N, F S ≤ ((T.card - m : ℕ) : ℝ) * ∑ S ∈ M, F S := by
    rw [← hsumN, ← hsumM, ← hpairs]
    refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun t ht => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hS
    obtain ⟨h5, h6⟩ := Finset.mem_inter.1 ht
    exact hF S (mem_winningSets.1 h3) h4 t h5 (Finset.mem_filter.1 h6).2
  have h2 : (m : ℝ) * N.card = ((T.card - m : ℕ) : ℝ) * M.card := by
    have := (hsumN fun _ => 1).symm.trans ((hpairs fun _ => 1).trans (hsumM fun _ => 1))
    simpa using this
  have hsplit : ∀ f : Finset (ι × Fin K) → ℝ, ∑ S ∈ W, f S = ∑ S ∈ M, f S + ∑ S ∈ N, f S :=
    fun f => (Finset.sum_filter_add_sum_filter_not W (fun S => s₀ ∈ S) f).symm
  have hcW : (W.card : ℝ) = M.card + N.card := by
    have := hsplit fun _ => 1
    simpa using this
  have hMc : (0 : ℝ) < M.card := by exact_mod_cast Finset.card_pos.2 hMne
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [tieAverage, tieAverage, hM', ← hW, hcW, hsplit F, inv_mul_eq_div, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) hMc]
  have h3 : (m : ℝ) * (M.card * ∑ S ∈ N, F S) ≤ m * (N.card * ∑ S ∈ M, F S) := by
    calc (m : ℝ) * (M.card * ∑ S ∈ N, F S) = M.card * (m * ∑ S ∈ N, F S) := by ring
      _ ≤ M.card * (((T.card - m : ℕ) : ℝ) * ∑ S ∈ M, F S) := mul_le_mul_of_nonneg_left h1 hMc.le
      _ = (((T.card - m : ℕ) : ℝ) * M.card) * ∑ S ∈ M, F S := by ring
      _ = _ := by rw [← h2]; ring
  have h4 := le_of_mul_le_mul_left h3 hm1
  linarith

/-! ### Bids below the value of the first unit -/

/-- The bid vector with the first bid `x_1` and the other bids `min {b_k, x_k}`. -/
noncomputable def truthfulFirst (b x : Fin K → ℝ) (k : Fin K) : ℝ :=
  if (k : ℕ) = 0 then x k else min (b k) (x k)

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
theorem truthfulFirst_le (b x : Fin K → ℝ) (k : Fin K) : truthfulFirst b x k ≤ x k := by
  unfold truthfulFirst
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem truthfulFirst_antitone {b x : Fin K → ℝ} (hb : Antitone b) (hx : Antitone x) :
    Antitone (truthfulFirst b x) := by
  intro k l hkl
  by_cases hk : (k : ℕ) = 0
  · rw [truthfulFirst, truthfulFirst, ite_eq_left (c := (k : ℕ) = 0) hk]
    split_ifs
    · exact hx hkl
    · exact (min_le_right _ _).trans (hx hkl)
  · have hl : (l : ℕ) ≠ 0 := fun h => hk (by have : (k : ℕ) ≤ l := hkl; omega)
    rw [truthfulFirst, truthfulFirst, ite_eq_right hk, ite_eq_right hl]
    exact min_le_min (hb hkl) (hx hkl)

theorem truthfulFirst_nonneg {b x : Fin K → ℝ} (hb : ∀ k, 0 ≤ b k) (hx : ∀ k, 0 ≤ x k)
    (k : Fin K) : 0 ≤ truthfulFirst b x k := by
  unfold truthfulFirst
  split_ifs
  · exact hx k
  · exact le_min (hb k) (hx k)

/-- **p. 191** (Krishna): raising a first bid that is below the value of the first unit to this
value, and lowering the other bids to the marginal values, never hurts. -/
theorem truthfulFirst_payoff_le {B B' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ}
    (hB : ∀ j, Antitone (B j)) (hB' : ∀ j, Antitone (B' j)) (hx : Antitone x)
    (hi : B' i = truthfulFirst (B i) x) (hne : ∀ j, j ≠ i → B' j = B j) {k₀ : Fin K}
    (hk₀ : (k₀ : ℕ) = 0) (h₀ : B i k₀ < x k₀)
    (hover : ∀ l j : Fin K, (j : ℕ) ≠ 0 → B i l = B i j → x l < B i l → x j ≤ B i j) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤
      (uniformPrice ι K).payoff B' i (totalValue x) := by
  have hK := Fin.pos k₀
  have hle0 : ∀ k : Fin K, k₀ ≤ k := fun k => Fin.mk_le_of_le_val (by omega)
  have hB'0 : B' i k₀ = x k₀ := by rw [hi, truthfulFirst, ite_eq_left hk₀]
  have hB'k : ∀ k : Fin K, k ≠ k₀ → B' i k = min (B i k) (x k) := fun k hk => by
    rw [hi, truthfulFirst, ite_eq_right fun h => hk (Fin.ext (h.trans hk₀.symm))]
  have hB'x : ∀ k, B' i k ≤ x k := fun k => by rw [hi]; exact truthfulFirst_le _ _ k
  have hoth : ∀ c : ι × Fin K, c ≠ (i, k₀) → B' c.1 c.2 ≤ B c.1 c.2 := fun c hc => by
    by_cases h : c.1 = i
    · have h1 : c.2 ≠ k₀ := fun h2 => hc (Prod.ext h h2)
      rw [h, hB'k _ h1]
      exact min_le_left _ _
    · rw [hne _ h]
  set p := clearingPrice B with hp
  have hnonneg := uniformPrice_payoff_nonneg hB' hB'x
  rcases lt_or_ge (B i k₀) p with h1 | h1
  · -- nothing is won with the bids `b`
    rw [uniformPrice_payoff_eq_zero hB x fun k => (hB i (hle0 k)).trans_lt h1]
    exact hnonneg
  rcases lt_or_ge p (clearingPrice B') with h2 | h2
  · -- there are `K` higher rival bids
    refine (tieAverage_eq (a := 0) fun S hS => ?_).trans_le hnonneg
    have hu : units S i = 0 := by
      by_contra hu
      rw [lt_clearingPrice_iff hK] at h2
      have h3 : ¬ K + 1 ≤ bidsAbove B p := fun h =>
        absurd ((lt_clearingPrice_iff hK B p).2 h) (lt_irrefl _)
      have h4 : ¬ p < B i k₀ := fun h => h3 (h2.trans (Finset.card_le_card fun c hc => by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases hc0 : c = (i, k₀)
        · rw [hc0]; exact h
        · exact (Finset.mem_filter.1 hc).2.trans_le (hoth c hc0)))
      have h5 : (Finset.univ.filter fun c : ι × Fin K => p < B' c.1 c.2).erase (i, k₀) ⊆ S :=
        fun c hc => by
          obtain ⟨hc0, hc1⟩ := Finset.mem_erase.1 hc
          by_contra hcS
          have := (hS.clearingPrice_spec hK).1 c hcS
          exact absurd ((Finset.mem_filter.1 hc1).2.trans_le (hoth c hc0)) (not_lt.2 this)
      have h6 : K ≤ ((Finset.univ.filter fun c : ι × Fin K => p < B' c.1 c.2).erase
          (i, k₀)).card := by
        have := Finset.pred_card_le_card_erase (a := (i, k₀))
          (s := Finset.univ.filter fun c : ι × Fin K => p < B' c.1 c.2)
        exact (Nat.le_sub_one_of_lt h2).trans this
      have h7 := Finset.eq_of_subset_of_card_le h5 (hS.card.trans_le h6)
      obtain ⟨l, -, hl⟩ := exists_won_ge (S := S) (i := i) (k := k₀) (by omega)
      rw [← h7] at hl
      obtain ⟨hl0, hl1⟩ := Finset.mem_erase.1 hl
      have h8 := (Finset.mem_filter.1 hl1).2.trans_le (hoth _ hl0)
      exact h4 (h8.trans_le (hB i (hle0 l)))
    change totalValue x (units S i) - (units S i : ℝ) * clearingPrice B = 0
    rw [hu, totalValue_zero]
    simp
  by_cases hv : ∃ j : Fin K, (j : ℕ) ≠ 0 ∧ B i j = p ∧ p < x j
  · obtain ⟨j, hj0, hj1, hj2⟩ := hv
    have hnov : ∀ l, B i l = p → p ≤ x l := fun l hl => by
      by_contra h
      exact absurd (hover l j hj0 (hl.trans hj1.symm) (by rw [hl]; exact not_le.1 h))
        (not_le.2 (hj1 ▸ hj2))
    have hpp : clearingPrice B' = p := by
      refine le_antisymm h2 ?_
      have h3 := (le_clearingPrice_iff hK B p).1 le_rfl
      refine (le_clearingPrice_iff hK B' p).2 (h3.trans (Finset.card_le_card fun c hc => ?_))
      have hc1 := (Finset.mem_filter.1 hc).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases hci : c.1 = i
      · rw [hci] at hc1 ⊢
        by_cases hc2 : c.2 = k₀
        · rw [hc2, hB'0]; exact h1.trans h₀.le
        · rw [hB'k _ hc2]
          refine le_min hc1 ?_
          rcases hc1.eq_or_lt with h | h
          · exact hnov _ h.symm
          · refine hj2.le.trans (hx ?_)
            by_contra h'
            exact absurd (hB i (not_le.1 h').le) (not_le.2 (hj1 ▸ h))
      · rwa [hne _ hci]
    have hcmp : ∀ c : ι × Fin K, c ≠ (i, k₀) → (p < B c.1 c.2 ↔ p < B' c.1 c.2) ∧
        (p ≤ B c.1 c.2 ↔ p ≤ B' c.1 c.2) := fun c hc => by
      refine ⟨⟨fun h => ?_, fun h => h.trans_le (hoth c hc)⟩,
        fun h => ?_, fun h => h.trans (hoth c hc)⟩
      · by_cases hci : c.1 = i
        · have hc2 : c.2 ≠ k₀ := fun h2 => hc (Prod.ext hci h2)
          rw [hci] at h ⊢
          rw [hB'k _ hc2]
          refine lt_min h (hj2.trans_le (hx ?_))
          by_contra h'
          exact absurd (hB i (not_le.1 h').le) (not_le.2 (hj1 ▸ h))
        · rwa [hne _ hci]
      · by_cases hci : c.1 = i
        · have hc2 : c.2 ≠ k₀ := fun h2 => hc (Prod.ext hci h2)
          rw [hci] at h ⊢
          rw [hB'k _ hc2]
          refine le_min h ?_
          rcases h.eq_or_lt with h | h
          · exact hnov _ h.symm
          · refine hj2.le.trans (hx ?_)
            by_contra h'
            exact absurd (hB i (not_le.1 h').le) (not_le.2 (hj1 ▸ h))
        · rwa [hne _ hci]
    rcases h1.eq_or_lt with h3 | h3
    · -- the first bid is tied
      rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq, hpp, ← hp]
      refine tieAverage_raise hK (s₀ := (i, k₀)) hp.symm hpp h3.symm
        (by change p < B' i k₀; rw [hB'0]; exact h3 ▸ h₀) hcmp _ fun S hS hs t ht htp => ?_
      -- the units won after an exchange
      have h4 : units (insert (i, k₀) (S.erase t)) i = units S i ∨
          units (insert (i, k₀) (S.erase t)) i = units S i + 1 := by
        have h5 : (i, k₀) ∉ (S.erase t).filter fun c => c.1 = i := fun h =>
          hs (Finset.mem_of_mem_erase (Finset.mem_filter.1 h).1)
        have h6 : units (insert (i, k₀) (S.erase t)) i =
            ((S.erase t).filter fun c => c.1 = i).card + 1 := by
          rw [units, Finset.filter_insert]
          simp only [↓reduceIte]
          rw [Finset.card_insert_of_notMem h5]
        rw [h6, Finset.filter_erase, Finset.card_erase_eq_ite]
        split_ifs with h7
        · have : 0 < (S.filter fun c => c.1 = i).card := Finset.card_pos.2 ⟨t, h7⟩
          left
          rw [units]
          omega
        · right
          rfl
      rcases h4 with h4 | h4
      · rw [h4]
      · rw [h4]
        have h5 : units S i < K := by
          have := units_le (insert (i, k₀) (S.erase t)) i
          omega
        rw [totalValue_succ (fun k => x k - p) ⟨units S i, h5⟩]
        refine le_add_of_nonneg_right (sub_nonneg.2 (hnov _ ?_))
        -- the exchanged set is winning as well
        have hw : IsWinning B (insert (i, k₀) (S.erase t)) := by
          have hs1 := hS.clearingPrice_spec hK
          refine ⟨?_, fun s hs2 u hu => ?_⟩
          · rw [Finset.card_insert_of_notMem fun h => hs (Finset.mem_of_mem_erase h),
              Finset.card_erase_of_mem ht, hS.card]
            omega
          · have h6 : p ≤ B s.1 s.2 := by
              rcases Finset.mem_insert.1 hs2 with rfl | h
              · exact h1
              · exact hs1.2.1 s (Finset.mem_of_mem_erase h)
            refine le_trans ?_ h6
            by_cases hut : u = t
            · rw [hut, htp]
            · refine hs1.1 u fun h => hu (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hut, h⟩))
        have h6 := hw.clearingPrice_le hB (i := i) (k := ⟨units S i, h5⟩)
          (by rw [h4]; exact Nat.lt_succ_self _)
        exact le_antisymm ((hB i (hle0 _)).trans h3.ge) h6
    · refine (uniformPrice_payoff_congr (p := p) hp.symm (fun l k => ?_) (fun l k => ?_)
        i x).2.2.ge
      · by_cases hlk : (l, k) = (i, k₀)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hlk
          exact ⟨fun _ => by rw [hB'0]; exact h3.trans h₀, fun _ => h3⟩
        · exact (hcmp _ hlk).1
      · by_cases hlk : (l, k) = (i, k₀)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hlk
          exact ⟨fun _ => by rw [hB'0]; exact h1.trans h₀.le, fun _ => h1⟩
        · exact (hcmp _ hlk).2
  · push Not at hv
    have := uniformPrice_payoff_le_of_units (e := 0) (b := B) (b' := B') (i := i) (x := x)
      fun S S' hS hS' k => by
        rw [add_zero, ← hp]
        by_cases h' : (k : ℕ) < units S' i
        · simp only [h', ↓reduceIte]
          have h4 := (hS'.clearingPrice_le hB' h').trans (hB'x k)
          split_ifs <;> linarith
        · simp only [h', ↓reduceIte]
          split_ifs with h
          · have h4 := hS.clearingPrice_le hB h
            have h5 := hS'.le_clearingPrice hB' (not_lt.1 h')
            by_cases hk : k = k₀
            · rw [hk, hB'0] at h5
              linarith
            · rw [hB'k k hk] at h5
              rcases h4.eq_or_lt with h6 | h6
              · have := hv k (fun h => hk (Fin.ext (h.trans hk₀.symm))) h6.symm
                linarith
              · rcases min_choice (B i k) (x k) with h7 | h7
                · rw [h7] at h5; linarith
                · rw [h7] at h5; linarith
          · exact le_rfl
    simpa using this

/-- **p. 191** (Krishna), made precise: "a bid that is less than the value of the first unit is
weakly dominated". Suppose that bidder `i` with the values `x` submits a bid vector `b` with `b_1 <
x_1`, and that no excessive bid `b_l > x_l` is equal to a bid for a later unit than the first that
is below the value of this unit. Then `b` is weakly dominated by the bid vector with the first bid
`x_1` and the other bids `min {b_k, x_k}`; if there are no excessive bids only the first bid
changes. -/
theorem claim_13_first_unit (i : ι) (x b : BidVec K) {k₀ : Fin K} (hk₀ : (k₀ : ℕ) = 0)
    (h₀ : b.1 k₀ < x.1 k₀)
    (hover : ∀ l j : Fin K, (j : ℕ) ≠ 0 → b.1 l = b.1 j → x.1 l < b.1 l → x.1 j ≤ b.1 j) :
    BidDominates (uniformPrice ι K) i x.1 ⟨truthfulFirst b.1 x.1,
      truthfulFirst_antitone b.2.1 x.2.1, truthfulFirst_nonneg b.2.2 x.2.2⟩ b := by
  set b' : BidVec K := ⟨truthfulFirst b.1 x.1, truthfulFirst_antitone b.2.1 x.2.1,
    truthfulFirst_nonneg b.2.2 x.2.2⟩ with hb'
  have hK := Fin.pos k₀
  refine ⟨fun c => truthfulFirst_payoff_le (bidsWith_antitone c i b) (bidsWith_antitone c i b')
    x.2.1 (by rw [bidsWith_self, bidsWith_self])
    (fun j hj => by rw [bidsWith_of_ne _ hj, bidsWith_of_ne _ hj]) hk₀
    (by rwa [bidsWith_self]) (by rwa [bidsWith_self]), ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨q, hq1, hq2⟩ := exists_between h₀
  have hq0 : 0 ≤ q := (b.2.2 k₀).trans hq1.le
  refine ⟨oneRival j q hq0, ?_⟩
  set c : ι → BidVec K := oneRival j q hq0
  have hb0 : b'.1 k₀ = x.1 k₀ := ite_eq_left hk₀
  have hpr : clearingPrice (bidsWith c i b') = q :=
    oneRival_price hj hq0 (k₀ := k₀) (by rw [hb0]; exact hq2.le)
  -- without winning, the payoff is zero
  have hzero : (uniformPrice ι K).payoff (bidsWith c i b) i (totalValue x.1) = 0 := by
    rw [uniformPrice_payoff_eq]
    refine tieAverage_eq fun S hS => Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => ?_
    exfalso
    have h1 := hS.competing_le (bidsWith_antitone c i b) hk
    have h2 := le_competing_of_ne (b := bidsWith c i b) hj (bidsWith_antitone c i b j) (Fin.rev k)
    rw [bidsWith_self] at h1
    rw [bidsWith_of_ne _ hj] at h2
    have h3 : (c j).1 (Fin.rev k) = q := by simp [c, oneRival, flatBid]
    have h4 : b.1 k ≤ b.1 k₀ := b.2.1 (Fin.mk_le_of_le_val (by omega))
    linarith
  rw [hzero, uniformPrice_payoff_eq]
  refine (tieAverage_const (bidsWith c i b') 0).symm.trans_lt
    (tieAverage_lt_of_forall fun _ S _ hS => ?_)
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
  · split_ifs with hk
    · have := hS.clearingPrice_le (bidsWith_antitone c i b') hk
      rw [bidsWith_self] at this
      exact sub_nonneg.2 (this.trans (truthfulFirst_le _ _ _))
    · exact le_rfl
  · have h1 : (k₀ : ℕ) < units S i := by
      by_contra h
      have := hS.le_clearingPrice (bidsWith_antitone c i b') (not_lt.1 h)
      rw [hpr, bidsWith_self, hb0] at this
      linarith
    simp only [h1, ↓reduceIte]
    rw [hpr]
    linarith

/-! ### Undominated bids -/

/-- If one rival bids `q` for all units and the others bid `0`, a bidder none of whose bids is `q`
wins the units with bids above `q` at the price `q`. -/
theorem oneRival_payoff {i j : ι} (hij : j ≠ i) {q : ℝ} (hq : 0 ≤ q) (x : Fin K → ℝ) {b : BidVec K}
    (hb : ∀ k, b.1 k ≠ q) :
    (uniformPrice ι K).payoff (bidsWith (oneRival j q hq) i b) i (totalValue x) =
      ∑ k, if q < b.1 k then x k - q else 0 := by
  set c : ι → BidVec K := oneRival j q hq with hc
  have hcomp : ∀ m, competing (bidsWith c i b) i m = q := fun m => by
    have h1 : bidsWith c i b j m = q := by
      rw [bidsWith_of_ne _ hij]; simp [hc, oneRival, flatBid]
    rw [competing_eq_of_ne hij (bidsWith_antitone c i b j) fun l h1' h2 m' => ?_, h1]
    rw [h1, bidsWith_of_ne _ h1']
    exact oneRival_le j hq l m'
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (k : ℕ) < units S i
  · have h1 := hS.competing_le (bidsWith_antitone c i b) h
    rw [hcomp, bidsWith_self] at h1
    have h2 : clearingPrice (bidsWith c i b) = q := oneRival_price hij hq (k₀ := k) h1
    simp only [h, lt_of_le_of_ne h1 (hb k).symm, ↓reduceIte, h2]
  · have h1 := hS.le_competing (bidsWith_antitone c i b) (not_lt.1 h)
    rw [hcomp, bidsWith_self] at h1
    simp only [h, not_lt.2 h1, ↓reduceIte]

/-- The bid vector that offers `M` for each of the first `n` units and `0` for the others. -/
noncomputable def stepBid (K n : ℕ) (M : ℝ) (hM : 0 ≤ M) : BidVec K :=
  ⟨fun k => if (k : ℕ) < n then M else 0, fun k l hkl => by
    have : (k : ℕ) ≤ l := hkl
    dsimp only
    split_ifs
    · exact le_rfl
    · omega
    · exact hM
    · exact le_rfl, fun k => by dsimp only; split_ifs <;> [exact hM; exact le_rfl]⟩

/-- One rival takes `K - k` units at any price below `M`, and the others bid `0`. If the first `k`
bids of bidder `i` are positive and the next one is less than `M`, he wins `k` units, and the price
is his own next bid. -/
theorem stepRival_payoff {i j : ι} (hij : j ≠ i) {M : ℝ} (hM : 0 ≤ M) (x : Fin K → ℝ) {b : BidVec K}
    {k : Fin K} (hk : (k : ℕ) ≠ 0) (h1 : ∀ l : Fin K, l < k → 0 < b.1 l) (h2 : b.1 k < M) :
    (uniformPrice ι K).payoff (bidsWith (fun l => if l = j then stepBid K (K - k) M hM else
      flatBid K 0 le_rfl) i b) i (totalValue x) =
        ∑ l : Fin K, if l < k then x l - b.1 k else 0 := by
  set c : ι → BidVec K := fun l => if l = j then stepBid K (K - k) M hM else flatBid K 0 le_rfl
    with hc
  have hcomp : ∀ m : Fin K, competing (bidsWith c i b) i (Fin.rev m) = if k ≤ m then M else 0 :=
    fun m => by
      have h3 : bidsWith c i b j (Fin.rev m) = if k ≤ m then M else 0 := by
        rw [bidsWith_of_ne _ hij]
        simp only [hc, ↓reduceIte, stepBid, Fin.val_rev]
        have hm := m.2
        by_cases h : k ≤ m
        · have : (k : ℕ) ≤ m := h
          simp only [h, ↓reduceIte]
          exact ite_eq_left (by omega)
        · have : ¬ (k : ℕ) ≤ m := h
          simp only [h, ↓reduceIte]
          exact ite_eq_right (by omega)
      rw [competing_eq_of_ne hij (bidsWith_antitone c i b j) fun l h1' h2 m' => ?_, h3]
      rw [h3, bidsWith_of_ne _ h1']
      simp only [hc, h2, ↓reduceIte, flatBid]
      split_ifs <;> [exact hM; exact le_rfl]
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => ?_
  have hu : units S i = k := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · have h3 := hS.competing_le (bidsWith_antitone c i b) h
      rw [hcomp, bidsWith_self] at h3
      simp only [le_refl, ↓reduceIte] at h3
      linarith
    · have h3 := hS.le_competing (bidsWith_antitone c i b) (i := i)
        (k := ⟨units S i, h.trans k.2⟩) le_rfl
      have h4 : (⟨units S i, h.trans k.2⟩ : Fin K) < k := h
      rw [hcomp, bidsWith_self] at h3
      simp only [not_le.2 h4, ↓reduceIte] at h3
      linarith [h1 _ h4]
  have hk1 : (k : ℕ) - 1 < K := (Nat.sub_le _ _).trans_lt k.2
  have hpr : clearingPrice (bidsWith c i b) = b.1 k := by
    have h3 := (claim_12_price_a (bidsWith_antitone c i b) hS (i := i) (k := ⟨k - 1, hk1⟩)
      (by rw [hu]; change (k : ℕ) = k - 1 + 1; omega)).1 k (by change (k : ℕ) = k - 1 + 1; omega)
    have h4 : ¬ k ≤ (⟨k - 1, hk1⟩ : Fin K) := fun h => by
      have h5 : (k : ℕ) ≤ k - 1 := h
      omega
    rw [h3, hcomp, bidsWith_self]
    simp only [h4, ↓reduceIte]
    exact max_eq_left (b.2.2 k)
  rw [hpr, hu]
  rfl

/-- **p. 191** (Krishna), the converse of the two statements on dominated bids: a bid vector with
`b_1 = x_1` and `b_k ≤ x_k` for all `k` is not weakly dominated. -/
theorem claim_13_undominated_of_le (i : ι) (x b : BidVec K)
    (h₀ : ∀ k : Fin K, (k : ℕ) = 0 → b.1 k = x.1 k) (hle : ∀ k, b.1 k ≤ x.1 k) :
    BidUndominated (uniformPrice ι K) i x.1 b := by
  rintro ⟨a, hweak, c, hc⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hflat : ∀ {s t : ℝ}, 0 ≤ s → s < t → ∃ q, s < q ∧ q < t ∧
      (∑ k, if q < b.1 k then x.1 k - q else 0) ≤ ∑ k, if q < a.1 k then x.1 k - q else 0 := by
    intro s t hs hst
    obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q, s < q ∧ q < t ∧ (∀ k, b.1 k ≠ q) ∧ ∀ k, a.1 k ≠ q := by
      obtain ⟨q, hq, hn⟩ := (Set.Ioo_infinite hst).exists_notMem_finset
        (Finset.univ.image b.1 ∪ Finset.univ.image a.1)
      rw [Finset.mem_union, not_or] at hn
      exact ⟨q, hq.1, hq.2, fun k hk => hn.1 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩),
        fun k hk => hn.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)⟩
    have h := hweak (oneRival j q (hs.trans hq1.le))
    rw [oneRival_payoff hj _ _ hq3.1, oneRival_payoff hj _ _ hq3.2] at h
    exact ⟨q, hq1, hq2, h⟩
  have key : ∀ n : ℕ, ∀ k : Fin K, (k : ℕ) = n → a.1 k = b.1 k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hkn
      have ih' : ∀ l : Fin K, l < k → a.1 l = b.1 l := fun l hl =>
        ih l (by have : (l : ℕ) < k := hl; omega) l rfl
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · by_cases hk : (k : ℕ) = 0
        · -- a first bid above the value
          obtain ⟨q, hq1, hq2, hq3⟩ := hflat (b.2.2 k) h
          rw [h₀ k hk] at hq1
          have hall : ∀ l, x.1 l ≤ x.1 k := fun l => x.2.1 (Fin.mk_le_of_le_val (by omega))
          have h1 : (∑ l, if q < b.1 l then x.1 l - q else 0) = 0 :=
            Finset.sum_eq_zero fun l _ => ite_eq_right fun hl => by
              linarith [hle l, hall l]
          have h2 : (∑ l, if q < a.1 l then x.1 l - q else 0) < 0 := by
            refine Finset.sum_neg' (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
            · split_ifs
              · linarith [hall l]
              · exact le_rfl
            · simp only [hq2, ↓reduceIte]
              linarith
          linarith
        · -- a later bid that raises the price
          have hb' : ∀ l : Fin K, l < k → 0 < b.1 l := fun l hl => by
            rw [← ih' l hl]
            exact ((b.2.2 k).trans_lt h).trans_le (a.2.1 hl.le)
          have hM : 0 ≤ a.1 k + 1 := by linarith [a.2.2 k]
          have h1 := hweak fun l => if l = j then stepBid K (K - k) (a.1 k + 1) hM else
            flatBid K 0 le_rfl
          rw [stepRival_payoff hj hM _ hk hb' (by linarith),
            stepRival_payoff hj hM _ hk (fun l hl => by rw [ih' l hl]; exact hb' l hl)
              (by linarith)] at h1
          refine absurd h1 (not_le.2 (Finset.sum_lt_sum (fun l _ => ?_)
            ⟨⟨0, Fin.pos k⟩, Finset.mem_univ _, ?_⟩))
          · split_ifs
            · linarith
            · exact le_rfl
          · have h2 : (⟨0, Fin.pos k⟩ : Fin K) < k := Nat.pos_of_ne_zero hk
            simp only [h2, ↓reduceIte]
            linarith
      · -- a bid that loses a unit which the original bid wins
        obtain ⟨q, hq1, hq2, hq3⟩ := hflat (a.2.2 k) h
        refine absurd hq3 (not_le.2 (Finset.sum_lt_sum (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩))
        · by_cases hl : l < k
          · rw [ih' l hl]
          · have h1 : ¬ q < a.1 l := not_lt.2 ((a.2.1 (not_lt.1 hl)).trans hq1.le)
            simp only [h1, ↓reduceIte]
            split_ifs with h2
            · linarith [hle l]
            · exact le_rfl
        · have h1 : ¬ q < a.1 k := not_lt.2 hq1.le
          simp only [h1, hq2, ↓reduceIte]
          linarith [hle k]
  have : a = b := Subtype.ext (funext fun k => key k k rfl)
  rw [this] at hc
  exact lt_irrefl _ hc

/-- **p. 191** (Krishna): the undominated bid vectors. If no excessive bid `b_l > x_l` is equal to a
bid that is below the value of its unit, then `b` is undominated if and only if `b_1 = x_1` and
`b_k ≤ x_k` for all `k`. -/
theorem claim_13_undominated_iff (i : ι) (x b : BidVec K)
    (hover : ∀ l j : Fin K, b.1 l = b.1 j → x.1 l < b.1 l → x.1 j ≤ b.1 j) :
    BidUndominated (uniformPrice ι K) i x.1 b ↔
      (∀ k : Fin K, (k : ℕ) = 0 → b.1 k = x.1 k) ∧ ∀ k, b.1 k ≤ x.1 k := by
  refine ⟨fun h => ?_, fun h => claim_13_undominated_of_le i x b h.1 h.2⟩
  have h1 : ∀ k, b.1 k ≤ x.1 k := fun k => not_lt.1 fun hk => by
    obtain ⟨b', hb', -⟩ := claim_13_overbid i x b hk fun j hj =>
      (hover k j hj.symm hk).trans_eq hj
    exact h ⟨b', hb'⟩
  refine ⟨fun k hk => le_antisymm (h1 k) (not_lt.1 fun hlt => h ⟨_, claim_13_first_unit i x b hk hlt
    fun l j _ => hover l j⟩), h1⟩

/-- **p. 191** (Krishna), for two units: the undominated bid vectors are exactly those with
`b_1 = x_1` and `b_2 ≤ x_2`. -/
theorem claim_13_undominated_two (i : ι) (x b : BidVec 2) :
    BidUndominated (uniformPrice ι 2) i x.1 b ↔ b.1 0 = x.1 0 ∧ b.1 1 ≤ x.1 1 := by
  have hx : x.1 1 ≤ x.1 0 := x.2.1 (by decide)
  have hb : b.1 1 ≤ b.1 0 := b.2.1 (by decide)
  constructor
  · intro h
    have h1 : x.1 0 ≤ b.1 0 := not_lt.1 fun hlt => h ⟨_, claim_13_first_unit i x b (k₀ := 0) rfl hlt
      fun l j hj hlj hl => by
        obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j fun h => hj (by rw [h]; rfl)
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> linarith⟩
    have h2 : ∀ l, b.1 l ≤ x.1 l := fun l => not_lt.1 fun hl => by
      obtain ⟨b', hb', -⟩ := claim_13_overbid i x b hl fun j hj => by
        rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> linarith
      exact h ⟨b', hb'⟩
    exact ⟨le_antisymm (h2 0) h1, h2 1⟩
  · rintro ⟨h1, h2⟩
    refine claim_13_undominated_of_le i x b (fun k hk => ?_) (Fin.forall_fin_two.2 ⟨h1.le, h2⟩)
    obtain rfl : k = 0 := Fin.ext hk
    exact h1

end Krishna.MultiunitPrivate
