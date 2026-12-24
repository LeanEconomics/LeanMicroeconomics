/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.WinningBids

/-!
# Efficient allocations of `K` units

Krishna, *Auction Theory*, §12.1.3 (p. 179), §13.1 (p. 185) and §13.3 (p. 189).

* `totalValue x n`: the total value `x_1 + ⋯ + x_n` of `n` units with marginal values `x`.
* `allocWelfare x q`, `IsEfficientAlloc x q`: an allocation of the `K` units is efficient if no
  allocation of at most `K` units has a higher total value.
* `isEfficientAlloc_iff`: with decreasing nonnegative marginal values, an allocation is efficient
  iff the units go to the `K` highest marginal values.
* `isTop_sum_eq`: the sum of the members of a set of highest values is a sum of order statistics.
* `externality`: `∑_{k ≤ n} c_{K-k+1}` is what the others would gain from the `n` units that bidder
  `i` gets, if he were absent. This is the VCG principle of Chapter 5.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

/-! ### Sets of highest values -/

variable {α : Type*}

/-- No member of the family outside `S` is higher than one in `S`. -/
def IsTop (x : α → ℝ) (S : Finset α) : Prop := ∀ s ∈ S, ∀ t, t ∉ S → x t ≤ x s

/-- A set of highest values has the largest sum among the sets of at most this size, if the values
are nonnegative or the sizes are equal. -/
theorem IsTop.sum_le {x : α → ℝ} {S T : Finset α} (hS : IsTop x S)
    (h : T.card = S.card ∨ (T.card ≤ S.card ∧ ∀ a, 0 ≤ x a)) : ∑ a ∈ T, x a ≤ ∑ a ∈ S, x a := by
  classical
  have hc : T.card ≤ S.card := h.elim (fun h => h.le) fun h => h.1
  have h1 : (T \ S).card ≤ (S \ T).card := by
    have := Finset.card_sdiff_add_card_inter T S
    have := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at this
    omega
  rw [← Finset.sum_inter_add_sum_sdiff T S x, ← Finset.sum_inter_add_sum_sdiff S T x,
    Finset.inter_comm S T]
  refine add_le_add_right ?_ _
  rcases (S \ T).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at h1
    rw [h1, he]
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ x hne
    have h2 : ∑ a ∈ T \ S, x a ≤ (T \ S).card • x m :=
      Finset.sum_le_card_nsmul _ _ _ fun t ht =>
        hS m (Finset.mem_sdiff.1 hm).1 t (Finset.mem_sdiff.1 ht).2
    have h3 : (S \ T).card • x m ≤ ∑ a ∈ S \ T, x a := Finset.card_nsmul_le_sum _ _ _ hmin
    refine h2.trans (le_trans ?_ h3)
    rcases h with h | h
    · have : (T \ S).card = (S \ T).card := by
        have := Finset.card_sdiff_add_card_inter T S
        have := Finset.card_sdiff_add_card_inter S T
        rw [Finset.inter_comm] at this
        omega
      rw [this]
    · rw [nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (h.2 m)

/-- The sum of a set of `n` highest values is `Y₁ + ⋯ + Y_n`. -/
theorem isTop_sum_eq [Fintype α] {x : α → ℝ} {S : Finset α} (hS : IsTop x S) :
    ∑ a ∈ S, x a = ∑ k : Fin S.card, orderStat (k + 1) x := by
  classical
  obtain ⟨e, he⟩ := exists_antitone_equiv (rfl : Fintype.card α = _) x
  have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
  set T : Finset α := (Finset.univ : Finset (Fin S.card)).map
    ((Fin.castLEEmb hle).trans e.toEmbedding) with hT
  have hTc : T.card = S.card := by rw [hT, Finset.card_map]; simp
  have hmem : ∀ a, a ∈ T ↔ (e.symm a : ℕ) < S.card := fun a => by
    rw [hT, Finset.mem_map]
    constructor
    · rintro ⟨k, -, rfl⟩
      simp
    · intro h
      exact ⟨⟨e.symm a, h⟩, Finset.mem_univ _, by simp⟩
  have hTt : IsTop x T := fun s hs t ht => by
    rw [hmem] at hs ht
    have := he (show e.symm s ≤ e.symm t from Fin.le_def.2 (by omega))
    simpa using this
  rw [le_antisymm (hTt.sum_le (Or.inl hTc.symm)) (hS.sum_le (Or.inl hTc)), hT, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (orderStat_eq_of_antitone e he (Fin.castLE hle k)).symm

/-! ### Total values -/

variable {K : ℕ}

/-- Krishna, p. 185: the total value `x_1 + ⋯ + x_n` of `n` units with the marginal values `x`. For
a bid vector it is the amount that the bidder is willing to pay for `n` units (p. 174). -/
noncomputable def totalValue (x : Fin K → ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin K, if (k : ℕ) < n then x k else 0

theorem totalValue_zero (x : Fin K → ℝ) : totalValue x 0 = 0 := by simp [totalValue]

/-- One more unit adds its marginal value. -/
theorem totalValue_succ (x : Fin K → ℝ) (k : Fin K) :
    totalValue x (k + 1) = totalValue x k + x k := by
  have h : ∀ l : Fin K, (if (l : ℕ) < k + 1 then x l else 0) =
      (if (l : ℕ) < k then x l else 0) + if l = k then x l else 0 := by
    intro l
    by_cases hl : l = k
    · subst hl; simp
    · have : (l : ℕ) ≠ k := fun h => hl (Fin.ext h)
      by_cases h' : (l : ℕ) < k
      · simp [hl, h', Nat.lt_succ_of_lt h']
      · have h2 : ¬ (l : ℕ) < k + 1 := by omega
        simp [hl, h', h2]
  unfold totalValue
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem totalValue_eq_sum_filter (x : Fin K → ℝ) (n : ℕ) :
    totalValue x n = ∑ k ∈ Finset.univ.filter fun k : Fin K => (k : ℕ) < n, x k :=
  (Finset.sum_filter _ _).symm

/-- The total value as a sum over the units `1, …, n`. -/
theorem totalValue_eq_sum_fin (x : Fin K → ℝ) {n : ℕ} (hn : n ≤ K) :
    totalValue x n = ∑ k : Fin n, x (Fin.castLE hn k) := by
  rw [totalValue_eq_sum_filter]
  refine (Finset.sum_bij (fun k _ => Fin.castLE hn k) (fun k _ => ?_) (fun k _ l _ h => ?_)
    (fun k hk => ?_) fun k _ => rfl).symm
  · simp
  · exact Fin.castLE_injective hn h
  · exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩

theorem totalValue_mono_left {x y : Fin K → ℝ} (h : ∀ k, x k ≤ y k) (n : ℕ) :
    totalValue x n ≤ totalValue y n :=
  Finset.sum_le_sum fun k _ => by split_ifs; exacts [h k, le_rfl]

theorem totalValue_nonneg {x : Fin K → ℝ} (h : ∀ k, 0 ≤ x k) (n : ℕ) : 0 ≤ totalValue x n :=
  Finset.sum_nonneg fun k _ => by split_ifs; exacts [h k, le_rfl]

theorem measurable_totalValue (n : ℕ) : Measurable fun x : Fin K → ℝ => totalValue x n :=
  Finset.measurable_sum _ fun k _ => by
    split_ifs
    exacts [measurable_pi_apply k, measurable_const]

/-- The change in surplus from `m` to `n` units at the prices `p` for the units. -/
theorem totalValue_sub_totalValue (x p : Fin K → ℝ) (n : ℕ) :
    totalValue x n - totalValue p n = totalValue (fun k => x k - p k) n := by
  rw [totalValue, totalValue, totalValue, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The surplus from `n` units is maximal at a number `n` such that the marginal surplus is
nonnegative on the first `n` units and nonpositive on the others. -/
theorem totalValue_le_of_sign {y : Fin K → ℝ} {n : ℕ} (h1 : ∀ k : Fin K, (k : ℕ) < n → 0 ≤ y k)
    (h2 : ∀ k : Fin K, n ≤ (k : ℕ) → y k ≤ 0) (m : ℕ) : totalValue y m ≤ totalValue y n :=
  Finset.sum_le_sum fun k _ => by
    split_ifs with hm hn hn
    · exact le_rfl
    · exact h2 k (not_lt.1 hn)
    · exact h1 k hn
    · exact le_rfl

/-! ### Efficient allocations -/

variable {ι : Type*} [Fintype ι]

/-- The total value of the allocation in which bidder `i` gets `q i` units. -/
noncomputable def allocWelfare (x : ι → Fin K → ℝ) (q : ι → ℕ) : ℝ := ∑ i, totalValue (x i) (q i)

/-- Krishna, pp. 188-189: an allocation `q` of all `K` units is **efficient** at the marginal values
`x` if no allocation of at most `K` units has a higher total value. -/
structure IsEfficientAlloc (x : ι → Fin K → ℝ) (q : ι → ℕ) : Prop where
  sum_eq : ∑ i, q i = K
  opt : ∀ q' : ι → ℕ, ∑ i, q' i ≤ K → allocWelfare x q' ≤ allocWelfare x q

open Classical in
/-- The bids for the first `q i` units of every bidder `i`. -/
noncomputable def firstUnits (K : ℕ) (q : ι → ℕ) : Finset (ι × Fin K) :=
  Finset.univ.filter fun c => (c.2 : ℕ) < q c.1

theorem mem_firstUnits {q : ι → ℕ} {c : ι × Fin K} : c ∈ firstUnits K q ↔ (c.2 : ℕ) < q c.1 := by
  simp [firstUnits]

theorem sum_firstUnits (x : ι → Fin K → ℝ) (q : ι → ℕ) :
    ∑ c ∈ firstUnits K q, x c.1 c.2 = allocWelfare x q := by
  rw [firstUnits, Finset.sum_filter, Fintype.sum_prod_type]
  rfl

theorem units_firstUnits [DecidableEq ι] {q : ι → ℕ} {i : ι} (h : q i ≤ K) :
    units (firstUnits K q) i = q i := by
  rw [← card_wonUnits]
  have : wonUnits (firstUnits K q) i = Finset.univ.filter fun k : Fin K => (k : ℕ) < q i := by
    ext k; simp [wonUnits, mem_firstUnits]
  rw [this, Fin.card_filter_val_lt]
  omega

theorem card_firstUnits {q : ι → ℕ} (h : ∀ i, q i ≤ K) : (firstUnits K q).card = ∑ i, q i := by
  classical
  rw [← sum_units]
  exact Finset.sum_congr rfl fun i _ => units_firstUnits (h i)

theorem card_firstUnits_le (q : ι → ℕ) : (firstUnits K q).card ≤ ∑ i, q i := by
  classical
  rw [← sum_units]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← card_wonUnits]
  have : wonUnits (firstUnits K q) i = Finset.univ.filter fun k : Fin K => (k : ℕ) < q i := by
    ext k; simp [wonUnits, mem_firstUnits]
  rw [this, Fin.card_filter_val_lt]
  omega

/-- Awarding every bidder his first units instead of the units in `S` gives a set of winning bids
again, with the same number of units for everybody. -/
theorem IsWinning.firstUnits [DecidableEq ι] {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) : IsWinning b (firstUnits K (units S)) := by
  refine ⟨?_, fun s hs t ht => ?_⟩
  · rw [card_firstUnits (units_le S), sum_units, hS.card]
  · rw [mem_firstUnits] at hs ht
    obtain ⟨l, hl, hlS⟩ := exists_won_ge hs
    obtain ⟨l', hl', hlS'⟩ := exists_lost_le (not_lt.1 ht)
    exact (hb _ hl').trans ((hS.le _ hlS _ hlS').trans (hb _ hl))

/-- **p. 188** (Krishna): awarding the units to the `K` highest marginal values is efficient. -/
theorem IsWinning.isEfficientAlloc [DecidableEq ι] {x : ι → Fin K → ℝ}
    (hx : ∀ j, Antitone (x j)) (h0 : ∀ j k, 0 ≤ x j k) {S : Finset (ι × Fin K)}
    (hS : IsWinning x S) : IsEfficientAlloc x (units S) := by
  refine ⟨by rw [sum_units, hS.card], fun q hq => ?_⟩
  have h := hS.firstUnits hx
  rw [← sum_firstUnits, ← sum_firstUnits]
  refine IsTop.sum_le (x := fun c : ι × Fin K => x c.1 c.2) (fun s hs t ht => h.le s hs t ht)
    (Or.inr ⟨?_, fun c => h0 c.1 c.2⟩)
  rw [h.card]
  exact (card_firstUnits_le q).trans hq

/-- **p. 189** (Krishna): efficiency demands that the units go to the `K` highest marginal
values. -/
theorem IsEfficientAlloc.isWinning {x : ι → Fin K → ℝ} (hx : ∀ j, Antitone (x j)) {q : ι → ℕ}
    (h : IsEfficientAlloc x q) : IsWinning x (firstUnits K q) := by
  classical
  have hqK : ∀ i, q i ≤ K := fun i =>
    h.sum_eq ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
  refine ⟨by rw [card_firstUnits hqK, h.sum_eq], ?_⟩
  rintro ⟨i, k⟩ hs ⟨j, l⟩ ht
  rw [mem_firstUnits] at hs ht
  simp only [not_lt] at hs ht ⊢
  by_contra hlt
  rw [not_le] at hlt
  have hij : i ≠ j := fun hij => by
    subst hij
    exact absurd (hx i (show k ≤ l from Fin.le_def.2 (by omega))) (not_le.2 hlt)
  have hqj : q j < K := lt_of_le_of_lt ht l.2
  -- move one unit from `i` to `j`
  set q' : ι → ℕ := Function.update (Function.update q i (q i - 1)) j (q j + 1) with hq'
  have hi : q' i = q i - 1 := by rw [hq', Function.update_of_ne hij, Function.update_self]
  have hj : q' j = q j + 1 := by rw [hq', Function.update_self]
  have ho : ∀ m, m ≠ i → m ≠ j → q' m = q m := fun m hm hm' => by
    rw [hq', Function.update_of_ne hm', Function.update_of_ne hm]
  have hsplit : ∀ (M : Type) [AddCommMonoid M] (f : ι → M),
      ∑ m, f m = f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
    intro M _ f
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∀ m ∈ (Finset.univ.erase i).erase j, q' m = q m := fun m hm =>
    ho m (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
  have hsum : ∑ m, q' m ≤ K := by
    have h1 := hsplit ℕ q
    have h2 := hsplit ℕ q'
    have h3 : ∑ m ∈ (Finset.univ.erase i).erase j, q' m =
      ∑ m ∈ (Finset.univ.erase i).erase j, q m := Finset.sum_congr rfl hrest
    rw [hi, hj, h3] at h2
    have := h.sum_eq
    omega
  have hw := h.opt q' hsum
  rw [allocWelfare, allocWelfare, hsplit ℝ, hsplit ℝ, hi, hj,
    Finset.sum_congr rfl fun m hm => by rw [hrest m hm]] at hw
  have h1 := totalValue_succ (x i) ⟨q i - 1, by have := hqK i; omega⟩
  have h2 := totalValue_succ (x j) ⟨q j, hqj⟩
  simp only at h1 h2
  rw [show q i - 1 + 1 = q i by omega] at h1
  have h3 := hx i (show k ≤ ⟨q i - 1, by have := hqK i; omega⟩ from
    Fin.le_def.2 (by simp only; omega))
  have h4 := hx j (show (⟨q j, hqj⟩ : Fin K) ≤ l from Fin.le_def.2 ht)
  linarith

/-- **p. 189** (Krishna): with decreasing nonnegative marginal values, an allocation is efficient
iff the units go to the `K` highest marginal values, that is, iff it is what the bidders get at
some set of `K` highest values. -/
theorem isEfficientAlloc_iff [DecidableEq ι] {x : ι → Fin K → ℝ} (hx : ∀ j, Antitone (x j))
    (h0 : ∀ j k, 0 ≤ x j k) (q : ι → ℕ) :
    IsEfficientAlloc x q ↔ ∃ S, IsWinning x S ∧ units S = q := by
  constructor
  · intro h
    refine ⟨_, h.isWinning hx, funext fun i => units_firstUnits ?_⟩
    exact h.sum_eq ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
  · rintro ⟨S, hS, rfl⟩
    exact hS.isEfficientAlloc hx h0

/-! ### Externalities -/

variable [DecidableEq ι] [Nontrivial ι]

omit [Nontrivial ι] in
/-- What the others get in total at a set of winning bids: the sum of the `K - n` highest competing
bids, if bidder `i` gets `n` units. -/
theorem sum_others_eq {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {S : Finset (ι × Fin K)}
    (hS : IsWinning b S) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j) =
      totalValue (competing b i) (K - units S i) := by
  have hT := hS.firstUnits hb
  set T := firstUnits K (units S)
  have hui : units T i = units S i := units_firstUnits (units_le S i)
  have hc := card_rivalWins T i
  rw [hT.card, hui] at hc
  have h1 : ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j) =
      ∑ c ∈ rivalWins T i, b c.1 c.2 := by
    rw [rivalWins, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp)
        fun j => totalValue (b j) (units S j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold totalValue
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T, mem_firstUnits]
  have htop : IsTop (fun c : {j // j ≠ i} × Fin K => b c.1 c.2) (rivalWins T i) :=
    fun s hs t ht => hT.le _ (Finset.mem_filter.1 hs).2 (t.1.1, t.2)
      fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  rw [h1, isTop_sum_eq (x := fun c : {j // j ≠ i} × Fin K => b c.1 c.2) htop,
    totalValue_eq_sum_fin _ (Nat.sub_le K _)]
  have hc' : (rivalWins T i).card = K - units S i := by omega
  exact Fintype.sum_equiv (finCongr hc') _ _ fun k => rfl

/-- The highest total value that the others can derive from `K` units is the sum of the competing
bids. -/
theorem isGreatest_others {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (h0 : ∀ j k, 0 ≤ b j k)
    (i : ι) :
    IsGreatest {w | ∃ q : ι → ℕ, ∑ j ∈ Finset.univ.erase i, q j ≤ K ∧
      w = ∑ j ∈ Finset.univ.erase i, totalValue (b j) (q j)} (totalValue (competing b i) K) := by
  have hne : Nonempty {j // j ≠ i} := let ⟨j, hj⟩ := exists_ne i; ⟨⟨j, hj⟩⟩
  obtain ⟨R, hR⟩ := exists_isWinning fun (j : {j // j ≠ i}) => b j
  have hsub : ∀ (M : Type) [AddCommMonoid M] (f : ι → M),
      ∑ j ∈ Finset.univ.erase i, f j = ∑ j : {j // j ≠ i}, f j := fun M _ f =>
    Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp) f
  have hRe := IsWinning.isEfficientAlloc (x := fun j : {j // j ≠ i} => b j) (fun j => hb j)
    (fun j k => h0 j k) hR
  have hval : allocWelfare (fun j : {j // j ≠ i} => b j) (units R) =
      totalValue (competing b i) K := by
    have hR' := IsWinning.firstUnits (b := fun j : {j // j ≠ i} => b j) (fun j => hb j) hR
    rw [← sum_firstUnits, isTop_sum_eq (x := fun c : {j // j ≠ i} × Fin K => b c.1 c.2)
      (fun s hs t ht => hR'.le s hs t ht), totalValue_eq_sum_fin _ le_rfl]
    exact Fintype.sum_equiv (finCongr hR'.card) _ _ fun k => rfl
  constructor
  · have hq : ∀ j : {j // j ≠ i}, (if h : (j : ι) ≠ i then units R ⟨j, h⟩ else 0) = units R j :=
      fun j => dite_eq_left_of_eq_true (eq_true j.2)
    refine ⟨fun j => if h : j ≠ i then units R ⟨j, h⟩ else 0, ?_, ?_⟩
    · rw [hsub, Finset.sum_congr rfl fun j _ => hq j]
      exact hRe.sum_eq.le
    · rw [hsub, ← hval]
      exact Finset.sum_congr rfl fun j _ => congrArg (totalValue (b j)) (hq j).symm
  · rintro w ⟨q, hq, rfl⟩
    rw [hsub] at hq ⊢
    rw [← hval]
    exact hRe.opt (fun j => q j) hq

/-- **p. 179** (Krishna): suppose bidder `i` gets `n` units at the bids `b`. If he were absent, the
others could get a total value (according to their bids) of `W`. The amount
`c_K + c_{K-1} + ⋯ + c_{K-n+1}` is the difference between `W` and what the others get when `i` is
present: the externality that `i` exerts on them. -/
theorem externality {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (h0 : ∀ j k, 0 ≤ b j k)
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    IsGreatest {w | ∃ q : ι → ℕ, ∑ j ∈ Finset.univ.erase i, q j ≤ K ∧
      w = ∑ j ∈ Finset.univ.erase i, totalValue (b j) (q j)}
      (totalValue (fun k => competing b i (Fin.rev k)) (units S i) +
        ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j)) := by
  have hu := units_le S i
  have h : totalValue (fun k => competing b i (Fin.rev k)) (units S i) +
      totalValue (competing b i) (K - units S i) = totalValue (competing b i) K := by
    have h1 : totalValue (fun k => competing b i (Fin.rev k)) (units S i) =
        ∑ k : Fin K, if K - units S i ≤ (k : ℕ) then competing b i k else 0 := by
      unfold totalValue
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
      have hk := k.2
      have : (k : ℕ) < units S i ↔ K - units S i ≤ ((Fin.rev k : Fin K) : ℕ) := by
        rw [Fin.val_rev]; omega
      simp only [this, Fin.revPerm_apply]
    rw [h1, totalValue, totalValue, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    by_cases h' : (k : ℕ) < K - units S i
    · simp [h', not_le.2 h', hk]
    · simp [h', not_lt.1 h', hk]
  rw [sum_others_eq hb hS, h]
  exact isGreatest_others hb h0 i

end Krishna.MultiunitPrivate
