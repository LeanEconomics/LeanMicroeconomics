/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.ValueVectors

/-!
# Which bidding strategies allocate efficiently

Krishna, *Auction Theory*, §13.3 (pp. 189-190): Proposition 13.3 in the versions in which it is
true.

A strategy profile `β` is a family of functions `β i : X → ℝ^K` with decreasing values. It is
*efficient* at the values `x` if, however ties are broken, the `K` highest bids win an allocation
that maximizes total value (`EfficientAt`).

* `equation_13_4`: `β` is efficient at **all** values if and only if `x_k > y_l` implies
  `β^i_k(x) > β^j_l(y)`, for all bidders `i, j` (also `i = j`), units `k, l` and `x, y ∈ X`.
* `proposition_13_3_if`: if bids are `φ(x_k)` with one strictly increasing `φ`, the allocation is
  always efficient.
* `proposition_13_3_countable`: if `β` is efficient at all values, then there is a strictly
  increasing `φ` with `β^i_k(x) = φ(x_k)` unless `x_k` is in a countable set.
* `proposition_13_3_continuous`: for **continuous** strategies Proposition 13.3 holds as printed.

The version with probability one is in `EfficientAlmostSurely`, the counterexample to the printed
statement in `EfficientCounterexample`.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι]

/-! ### Marginal units -/

variable (β : ι → (Fin K → ℝ) → Fin K → ℝ) in
/-- The standard auction allocates **efficiently** at the values `x` if the bidders follow the
strategies `β`: however ties are broken, no allocation has a higher total value (Krishna,
p. 189). -/
def EfficientAt (x : ι → Fin K → ℝ) : Prop :=
  ∀ S, IsWinning (fun i => β i (x i)) S → IsEfficientAlloc x (units S)

/-- The `m`-th highest competing bid is at least the `m`-th bid of every rival. -/
theorem le_competing_of_ne {b : ι → Fin K → ℝ} {i j : ι} (hij : j ≠ i) (hb : Antitone (b j))
    (m : Fin K) : b j m ≤ competing b i m := by
  have : Nontrivial ι := ⟨j, i, hij⟩
  rw [competing, le_orderStat_iff (by omega) ((Nat.succ_le_of_lt m.2).trans (le_card_rivalBids i))]
  let e : Fin K ↪ {l // l ≠ i} × Fin K :=
    ⟨fun l => (⟨j, hij⟩, l), fun _ _ h => (Prod.ext_iff.1 h).2⟩
  calc (m : ℕ) + 1 = (Finset.Iic m).card := by rw [Fin.card_Iic]
    _ = ((Finset.Iic m).map e).card := (Finset.card_map e).symm
    _ ≤ _ := Finset.card_le_card fun c hc => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb (Finset.mem_Iic.1 hl)⟩

/-- If the bids of all other rivals are at most `b_m^j`, the `m`-th highest competing bid is
`b_m^j`. -/
theorem competing_eq_of_ne {b : ι → Fin K → ℝ} {i j : ι} (hij : j ≠ i) (hb : Antitone (b j))
    {m : Fin K} (h : ∀ l, l ≠ i → l ≠ j → ∀ k, b l k ≤ b j m) : competing b i m = b j m := by
  have : Nontrivial ι := ⟨j, i, hij⟩
  refine le_antisymm ?_ (le_competing_of_ne hij hb m)
  rw [competing, orderStat_le_iff (by omega)
    ((Nat.succ_le_of_lt m.2).trans (le_card_rivalBids i))]
  let e : Fin K ↪ {l // l ≠ i} × Fin K :=
    ⟨fun l => (⟨j, hij⟩, l), fun _ _ h => (Prod.ext_iff.1 h).2⟩
  refine Nat.lt_succ_of_le ?_
  calc _ ≤ ((Finset.Iio m).map e).card := Finset.card_le_card fun c hc => by
        have hc' := (Finset.mem_filter.1 hc).2
        have hj : (c.1 : ι) = j := by
          by_contra h'
          exact absurd hc' (not_lt.2 (h c.1 c.1.2 h' c.2))
        refine Finset.mem_map.2 ⟨c.2, Finset.mem_Iio.2 ?_, Prod.ext (Subtype.ext hj.symm) rfl⟩
        rw [hj] at hc'
        exact not_le.1 fun h' => absurd hc' (not_lt.2 (hb h'))
    _ = m := by rw [Finset.card_map, Fin.card_Iio]

variable [Nontrivial ι]

/-- If bidder `i`'s bid for the `k`-th unit does not exceed the bid to be defeated, ties can be
broken so that he does not get this unit. -/
theorem exists_isWinning_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι} {k : Fin K}
    (h : b i k ≤ competing b i (Fin.rev k)) : ∃ S, IsWinning b S ∧ units S i ≤ k := by
  obtain ⟨S, hS⟩ := exists_isWinning b
  by_cases hu : units S i ≤ k
  · exact ⟨S, hS, hu⟩
  · have heq := le_antisymm h (hS.competing_le hb (not_le.1 hu))
    have h1 : ∀ l : Fin K, (l : ℕ) < k → competing b i (Fin.rev l) ≤ b i l := fun l hl => by
      have h2 := competing_antitone b i (Fin.rev_le_rev.2 (Fin.le_def.2 hl.le))
      have h3 := hb i (Fin.le_def.2 hl.le)
      linarith
    have h4 : ∀ l : Fin K, (k : ℕ) ≤ l → b i l ≤ competing b i (Fin.rev l) := fun l hl => by
      have h2 := competing_antitone b i (Fin.rev_le_rev.2 (Fin.le_def.2 hl))
      have h3 := hb i (Fin.le_def.2 hl)
      linarith
    obtain ⟨T, hT, hTu⟩ := exists_isWinning_units b hb i k.2.le h1 h4
    exact ⟨T, hT, hTu.le⟩

/-- **p. 189** (Krishna): suppose the allocation at `x` is efficient. If bidder `i`'s value for the
`k`-th unit exceeds the value to be defeated, his bid for it exceeds the bid to be defeated. -/
theorem EfficientAt.marginal {β : ι → (Fin K → ℝ) → Fin K → ℝ} {x : ι → Fin K → ℝ}
    (h : EfficientAt β x) (hx : ∀ j, Antitone (x j)) (h0 : ∀ j k, 0 ≤ x j k)
    (hb : ∀ j, Antitone (β j (x j))) {i : ι} {k : Fin K}
    (hk : competing x i (Fin.rev k) < x i k) :
    competing (fun j => β j (x j)) i (Fin.rev k) < β i (x i) k := by
  by_contra hle
  obtain ⟨S, hS, hu⟩ := exists_isWinning_le hb (not_lt.1 hle)
  obtain ⟨T, hT, hTu⟩ := (isEfficientAlloc_iff hx h0 _).1 (h S hS)
  have h1 := hT.le_competing hx (i := i) (k := k) (by rw [hTu]; exact hu)
  linarith

/-! ### Efficiency at all values -/

variable {ω : ℝ} {β : ι → (Fin K → ℝ) → Fin K → ℝ}

theorem const_mem_valueSet {t : ℝ} (h0 : 0 ≤ t) (hω : t ≤ ω) :
    (fun _ => t : Fin K → ℝ) ∈ valueSet ω K := ⟨fun _ _ _ => le_rfl, fun _ => ⟨h0, hω⟩⟩

/-- Two different bidders and two units of which only one can be won in the end. -/
theorem efficient_step (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) {i j : ι} (hij : i ≠ j)
    {x y : Fin K → ℝ} (hx : x ∈ valueSet ω K) (hy : y ∈ valueSet ω K) {k : Fin K}
    (hk : y (Fin.rev k) < x k) : β j y (Fin.rev k) < β i x k := by
  have hω : 0 ≤ ω := (hx.2 k).1.trans (hx.2 k).2
  -- all other bidders have the value `0`
  set z : ι → Fin K → ℝ := fun l => if l = i then x else if l = j then y else fun _ => 0 with hz
  have hzi : z i = x := by simp [hz]
  have hzj : z j = y := by simp [hz, hij.symm]
  have hzl : ∀ l, l ≠ i → l ≠ j → z l = fun _ => 0 := fun l h1 h2 => by simp [hz, h1, h2]
  have hzm : ∀ l, z l ∈ valueSet ω K := fun l => by
    by_cases h1 : l = i
    · rw [h1, hzi]; exact hx
    · by_cases h2 : l = j
      · rw [h2, hzj]; exact hy
      · rw [hzl l h1 h2]; exact const_mem_valueSet le_rfl hω
  have h1 : competing z i (Fin.rev k) = y (Fin.rev k) := by
    rw [competing_eq_of_ne hij.symm (hzm j).1 fun l h1 h2 m => ?_, hzj]
    rw [hzl l h1 h2, hzj]
    exact (hy.2 _).1
  have h2 := (h z hzm).marginal (fun l => (hzm l).1) (fun l m => ((hzm l).2 m).1)
    (fun l => hβ l _ (hzm l)) (i := i) (k := k) (by rw [h1, hzi]; exact hk)
  rw [hzi] at h2
  refine lt_of_le_of_lt ?_ h2
  have h3 := le_competing_of_ne (b := fun l => β l (z l)) (i := i) hij.symm (hβ j _ (hzm j))
    (Fin.rev k)
  rwa [hzj] at h3

/-- Efficiency at all values implies that higher values lead to higher bids, for all bidders, units
and value vectors. -/
theorem efficient_lt (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) {i j : ι}
    {x y : Fin K → ℝ} (hx : x ∈ valueSet ω K) (hy : y ∈ valueSet ω K) {k l : Fin K}
    (hkl : y l < x k) : β j y l < β i x k := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) k.2
  set first : Fin K := ⟨0, hK⟩ with hfirst
  have hfl : Fin.rev (Fin.rev first) = first := Fin.rev_rev _
  have hle : ∀ m : Fin K, first ≤ m := fun m => Fin.le_def.2 (Nat.zero_le _)
  have hge : ∀ m : Fin K, m ≤ Fin.rev first := fun m => by
    rw [← Fin.rev_rev m]; exact Fin.rev_le_rev.2 (hle _)
  -- constant vectors
  have hcm : ∀ {t}, y l < t → t < x k → (fun _ => t : Fin K → ℝ) ∈ valueSet ω K :=
    fun h1 h2 => const_mem_valueSet ((hy.2 l).1.trans h1.le) (h2.le.trans (hx.2 k).2)
  have hstep : ∀ {a b : ι} {s t : ℝ}, a ≠ b → y l < s → s < t → t < x k →
      β b (fun _ => s) first < β a (fun _ => t) (Fin.rev first) :=
    fun hab h1 h2 h3 => by
      have := efficient_step hβ h hab (hcm (h1.trans h2) h3) (hcm h1 (h2.trans h3))
        (k := Fin.rev first) h2
      rwa [hfl] at this
  have hconst : ∀ (a b : ι) {s t : ℝ}, y l < s → s < t → t < x k →
      β b (fun _ => s) first < β a (fun _ => t) (Fin.rev first) := by
    intro a b s t h1 h2 h3
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hc⟩ := exists_ne a
      obtain ⟨u, hu1, hu2⟩ := exists_between h2
      have hu := hcm (h1.trans hu1) (hu2.trans h3)
      exact ((hstep hc h1 hu1 (hu2.trans h3)).trans_le (hβ c _ hu (hle _))).trans
        (hstep hc.symm (h1.trans hu1) hu2 h3)
    · exact hstep hab h1 h2 h3
  obtain ⟨s, hs1, hs2⟩ := exists_between hkl
  obtain ⟨t, ht1, ht2⟩ := exists_between hs2
  obtain ⟨a, ha⟩ := exists_ne i
  obtain ⟨b, hb⟩ := exists_ne j
  have hs := hcm hs1 hs2
  have ht := hcm (hs1.trans ht1) ht2
  have h1 : β a (fun _ => t) (Fin.rev k) < β i x k := efficient_step hβ h ha.symm hx ht ht2
  have h2 : β j y l < β b (fun _ => s) (Fin.rev l) := by
    have := efficient_step hβ h hb hs hy (k := Fin.rev l) (by rw [Fin.rev_rev]; exact hs1)
    rwa [Fin.rev_rev] at this
  calc β j y l < β b (fun _ => s) (Fin.rev l) := h2
    _ ≤ β b (fun _ => s) first := hβ b _ hs (hle _)
    _ < β a (fun _ => t) (Fin.rev first) := hconst a b hs1 ht1 ht2
    _ ≤ β a (fun _ => t) (Fin.rev k) := hβ a _ ht (hge _)
    _ < β i x k := h1

omit [Nontrivial ι] in
/-- If higher values lead to higher bids at the values `x`, the allocation at `x` is efficient. -/
theorem efficientAt_of_lt {x : ι → Fin K → ℝ} (hx : ∀ i, x i ∈ valueSet ω K)
    (h : ∀ i j k l, x j l < x i k → β j (x j) l < β i (x i) k) : EfficientAt β x := fun _ hS =>
  IsWinning.isEfficientAlloc (fun i => (hx i).1) (fun i k => ((hx i).2 k).1)
    ⟨hS.card, fun s hs t ht => not_lt.1 fun h' =>
      absurd (hS.le s hs t ht) (not_le.2 (h t.1 s.1 t.2 s.2 h'))⟩

/-- **Equation (13.4)** (Krishna, p. 189), corrected: a profile of strategies leads to an efficient
allocation for every realization of the values if and only if, for all bidders and all units, higher
values lead to higher bids. The text has "`x_k > y_l` if and only if `β_k(x) > β_l(y)`", but for
`x_k = y_l` efficiency does not require equal bids; see `equation_13_4_printed_false`. -/
theorem equation_13_4 (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x)) :
    (∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) ↔
      ∀ i j, ∀ x ∈ valueSet ω K, ∀ y ∈ valueSet ω K, ∀ k l, y l < x k → β j y l < β i x k :=
  ⟨fun h _ _ _ hx _ hy _ _ hkl => efficient_lt hβ h hx hy hkl,
    fun h x hx => efficientAt_of_lt hx fun i j k l => h i j (x i) (hx i) (x j) (hx j) k l⟩

/-! ### Proposition 13.3 -/

omit [Nontrivial ι] in
/-- **Proposition 13.3, "if"** (Krishna, p. 190): if values are mapped into bids by one strictly
increasing function `φ`, the allocation is efficient for every realization of the values. -/
theorem proposition_13_3_if {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Icc 0 ω))
    (h : ∀ i, ∀ x ∈ valueSet ω K, ∀ k, β i x k = φ (x k)) {x : ι → Fin K → ℝ}
    (hx : ∀ i, x i ∈ valueSet ω K) : EfficientAt β x :=
  efficientAt_of_lt hx fun i j k l hkl => by
    rw [h i _ (hx i), h j _ (hx j)]
    exact hφ ((hx j).2 l) ((hx i).2 k) hkl

/-- **Proposition 13.3, "only if"** (Krishna, p. 190), corrected: if the allocation is efficient for
every realization of the values, there is a strictly increasing function `φ` such that
`β^i_k(x) = φ(x_k)` for all bidders and units, except possibly when `x_k` is in a fixed countable
set (the points at which `φ` jumps). At these points the bids may depend on the bidder, the unit and
the other values; see `proposition_13_3_printed_false`. -/
theorem proposition_13_3_countable (hω : 0 ≤ ω) (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Icc 0 ω) ∧ ∃ D : Set ℝ, D.Countable ∧
      ∀ i, ∀ x ∈ valueSet ω K, ∀ k, x k ∉ D → β i x k = φ (x k) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    exact ⟨id, strictMono_id.strictMonoOn _, ∅, Set.countable_empty, fun _ _ _ k => k.elim0⟩
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  set φ : ℝ → ℝ := fun t => β i₀ (fun _ => t) ⟨0, hK⟩ with hφ
  have hlt : ∀ (i j : ι) {x y : Fin K → ℝ}, x ∈ valueSet ω K → y ∈ valueSet ω K →
      ∀ {k l : Fin K}, y l < x k → β j y l < β i x k :=
    fun i j _ _ hx hy _ _ hkl => efficient_lt hβ h hx hy hkl
  have hmono : StrictMonoOn φ (Set.Icc 0 ω) := fun s hs t ht hst =>
    hlt i₀ i₀ (const_mem_valueSet ht.1 ht.2) (const_mem_valueSet hs.1 hs.2) hst
  -- the monotone extension of `φ` to the real line
  set ψ : ℝ → ℝ := fun t => φ (max 0 (min ω t)) with hψ
  have hmem : ∀ t, max 0 (min ω t) ∈ Set.Icc 0 ω := fun t =>
    ⟨le_max_left _ _, max_le hω (min_le_left _ _)⟩
  have hψm : Monotone ψ := fun s t hst => hmono.monotoneOn (hmem s) (hmem t)
    (max_le_max le_rfl (min_le_min le_rfl hst))
  have hψeq : ∀ t ∈ Set.Icc 0 ω, ψ t = φ t := fun t ht => by
    simp only [hψ, min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨φ, hmono, {t | ¬ ContinuousAt ψ t} ∪ {0, ω},
    hψm.countable_not_continuousAt.union (Set.toFinite _).countable, fun i x hx k hk => ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    not_not] at hk
  obtain ⟨hcont, h0, h1⟩ := hk
  have hx0 : 0 < x k := lt_of_le_of_ne (hx.2 k).1 (Ne.symm h0)
  have hx1 : x k < ω := lt_of_le_of_ne (hx.2 k).2 h1
  rw [← hψeq _ (hx.2 k)]
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (x k)))) ?_
    filter_upwards [Ioo_mem_nhdsGT hx1] with t ht
    rw [hψeq t ⟨(hx0.trans ht.1).le, ht.2.le⟩]
    exact (hlt i₀ i (const_mem_valueSet (hx0.trans ht.1).le ht.2.le) hx ht.1).le
  · refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (x k)))) ?_
    filter_upwards [Ioo_mem_nhdsLT hx0] with t ht
    rw [hψeq t ⟨ht.1.le, (ht.2.trans hx1).le⟩]
    exact (hlt i i₀ hx (const_mem_valueSet ht.1.le (ht.2.trans hx1).le) ht.2).le

/-- Moving a value vector towards a constant vector stays in the set of value vectors. -/
theorem towards_const_mem {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 ω) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fun k => (1 - t) * x k + t * s) ∈ valueSet ω K := by
  refine ⟨fun k l hkl => ?_, fun k => ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (hx.1 hkl) (sub_nonneg.2 ht.2)
    simp only
    linarith
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hx.2 k).1) (mul_nonneg ht.1 hs.1)
  · have h1 := mul_le_mul_of_nonneg_left (hx.2 k).2 (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left hs.2 ht.1
    linarith

omit [DecidableEq ι] in
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- For a continuous strategy the bid at `x` is the limit of the bids at vectors moved slightly
towards a constant vector. -/
theorem tendsto_towards_const (hc : ∀ i, ContinuousOn (β i) (valueSet ω K)) (i : ι)
    {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {s : ℝ} (hs : s ∈ Set.Icc 0 ω) (k : Fin K) :
    Filter.Tendsto (fun t : ℝ => β i (fun k => (1 - t) * x k + t * s) k)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (β i x k)) := by
  classical
  have h1 : Continuous fun t : ℝ => fun k : Fin K => (1 - t) * x k + t * s := by fun_prop
  have h2 : Filter.Tendsto (fun t : ℝ => fun k : Fin K => (1 - t) * x k + t * s)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin x (valueSet ω K)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact towards_const_mem hx hs ⟨ht.1.le, ht.2.le⟩
  exact ((continuous_apply k).tendsto _).comp ((hc i x hx).tendsto.comp h2)

/-- **Proposition 13.3** (Krishna, p. 190) for **continuous** strategies: the allocation is
efficient for every realization of the values if and only if the strategies are separable and
symmetric across bidders and objects, that is, there is a strictly increasing function `φ` with
`β^i_k(x) = φ(x_k)`. -/
theorem proposition_13_3_continuous (hω : 0 < ω)
    (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (hc : ∀ i, ContinuousOn (β i) (valueSet ω K)) :
    (∀ x : ι → Fin K → ℝ, (∀ i, x i ∈ valueSet ω K) → EfficientAt β x) ↔
      ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Icc 0 ω) ∧
        ∀ i, ∀ x ∈ valueSet ω K, ∀ k, β i x k = φ (x k) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      exact ⟨id, strictMono_id.strictMonoOn _, fun _ _ _ k => k.elim0⟩
    have hlt : ∀ (i j : ι) {x y : Fin K → ℝ}, x ∈ valueSet ω K → y ∈ valueSet ω K →
        ∀ {k l : Fin K}, y l < x k → β j y l < β i x k :=
      fun i j _ _ hx hy _ _ hkl => efficient_lt hβ h hx hy hkl
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]
      infer_instance
    have key : ∀ i j, ∀ x ∈ valueSet ω K, ∀ y ∈ valueSet ω K, ∀ k l, x k = y l →
        β i x k ≤ β j y l := by
      intro i j x hx y hy k l hkl
      rcases (hy.2 l).2.eq_or_lt with h1 | h1
      · -- lower the values `x`
        refine le_of_tendsto (tendsto_towards_const hc i hx ⟨le_rfl, hω.le⟩ k) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        refine (hlt j i hy (towards_const_mem hx ⟨le_rfl, hω.le⟩ ⟨ht.1.le, ht.2.le⟩) ?_).le
        rw [hkl, h1]
        nlinarith [mul_pos ht.1 hω]
      · -- raise the values `y`
        refine ge_of_tendsto (tendsto_towards_const hc j hy ⟨hω.le, le_rfl⟩ l) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        refine (hlt j i (towards_const_mem hy ⟨hω.le, le_rfl⟩ ⟨ht.1.le, ht.2.le⟩) hx ?_).le
        rw [hkl]
        nlinarith [mul_pos ht.1 (sub_pos.2 h1)]
    obtain ⟨i₀⟩ : Nonempty ι := inferInstance
    refine ⟨fun t => β i₀ (fun _ => t) ⟨0, hK⟩, fun s hs t ht hst =>
      hlt i₀ i₀ (const_mem_valueSet ht.1 ht.2) (const_mem_valueSet hs.1 hs.2) hst,
      fun i x hx k => ?_⟩
    have hm := const_mem_valueSet (K := K) (hx.2 k).1 (hx.2 k).2
    exact le_antisymm (key i i₀ x hx _ hm k _ rfl) (key i₀ i _ hm x hx _ k rfl)
  · rintro ⟨φ, hφ, h⟩ x hx
    exact proposition_13_3_if hφ h hx

omit [Nontrivial ι] in
/-- **p. 190** (Krishna): in the Vickrey auction bids equal values, so values are mapped into bids
by the identity function, and the allocation is efficient. -/
theorem claim_13_vickrey_identity {x : ι → Fin K → ℝ} (hx : ∀ i, x i ∈ valueSet ω K) :
    EfficientAt (fun _ : ι => fun y => y) x :=
  proposition_13_3_if (φ := id) (strictMono_id.strictMonoOn _) (fun _ _ _ _ => rfl) hx

end Krishna.MultiunitPrivate
