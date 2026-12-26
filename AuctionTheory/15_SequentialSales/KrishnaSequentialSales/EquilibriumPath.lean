/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.SecondPriceSequential

/-!
# What happens in equilibrium

Krishna, *Auction Theory*, pp. 213, 220-221, 224. If the bids increase with the value, the objects
are sold in the order of decreasing values, and the `K` objects go to the `K` bidders with the
highest values.

* `IsRanking v w`: `w 0, w 1, …` lists the bidders in the order of decreasing values.
* `saleRecord w p k`: the record of `k` sales in which `w l` wins the `l + 1`-st auction at the
  price `p l`.
* `sold_in_order`: for every price rule and every symmetric strategy that is increasing in the value
  after each history, the record is `saleRecord w p K`; in particular the allocation is efficient.
* `first_path`, `second_path`: in the equilibria of Propositions 15.2 and 15.3 the price in auction
  `k` is `β^I_k(X_(k))` and `β^II_k(X_(k+1))`, where `X_(k)` is the `k`-th highest of all `N`
  values.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : PriceRule ι} {s : ι → List ℝ → ℝ}
  {Φ : List (ι × ℝ) → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- The record of the first `k` sales, if `w l` wins the `l + 1`-st auction at the price `p l`. -/
def saleRecord (w : ℕ → ι) (p : ℕ → ℝ) (k : ℕ) : List (ι × ℝ) :=
  (List.range k).map fun l => (w l, p l)

omit [Fintype ι] [DecidableEq ι] in
theorem saleRecord_succ (w : ℕ → ι) (p : ℕ → ℝ) (k : ℕ) :
    saleRecord w p (k + 1) = saleRecord w p k ++ [(w k, p k)] := by
  simp [saleRecord, List.range_succ]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem saleRecord_zero (w : ℕ → ι) (p : ℕ → ℝ) : saleRecord w p 0 = [] := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem length_saleRecord (w : ℕ → ι) (p : ℕ → ℝ) (k : ℕ) :
    (saleRecord w p k).length = k := by simp [saleRecord]

omit [Fintype ι] [DecidableEq ι] in
theorem saleRecord_congr (w : ℕ → ι) {p p' : ℕ → ℝ} {k : ℕ} (h : ∀ l < k, p l = p' l) :
    saleRecord w p k = saleRecord w p' k := by
  refine List.map_congr_left fun l hl => ?_
  rw [h l (List.mem_range.1 hl)]

theorem mem_active_saleRecord {w : ℕ → ι} {p : ℕ → ℝ} {k : ℕ} {j : ι} :
    j ∈ active (saleRecord w p k) ↔ ∀ l < k, w l ≠ j := by
  simp [mem_active, saleRecord]

/-- If in every auction `w k` bids more than all other active bidders and the price is `p k`, the
final record is `saleRecord w p K`, whatever happens in ties. -/
theorem expect_saleRecord {w : ℕ → ι} {p : ℕ → ℝ} {K : ℕ}
    (h : ∀ k < K, w k ∈ active (saleRecord w p k) ∧
      (∀ j ∈ active (saleRecord w p k), j ≠ w k → s j (announced (saleRecord w p k)) <
        s (w k) (announced (saleRecord w p k))) ∧
      R (active (saleRecord w p k)) (fun j => s j (announced (saleRecord w p k))) (w k) = p k) :
    expect R s Φ K [] = Φ (saleRecord w p K) := by
  have key : ∀ m k, k + m = K → expect R s Φ m (saleRecord w p k) = Φ (saleRecord w p K) := by
    intro m
    induction m with
    | zero => rintro k rfl; rfl
    | succ m ih =>
      intro k hk
      obtain ⟨h1, h2, h3⟩ := h k (by omega)
      rw [expect_succ_of_lt h1 h2, h3, ← saleRecord_succ]
      exact ih (k + 1) (by omega)
  exact key K 0 (by omega)

omit [DecidableEq ι] in
/-- `w` lists the bidders in the order of decreasing values. -/
def IsRanking (v : ι → ℝ) (w : ℕ → ι) : Prop :=
  ∃ e : Fin (Fintype.card ι) ≃ ι, (Antitone fun l => v (e l)) ∧
    ∀ l : Fin (Fintype.card ι), w l = e l

omit [DecidableEq ι] in
theorem exists_isRanking [Nonempty ι] (v : ι → ℝ) : ∃ w, IsRanking v w := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl v
  exact ⟨fun l => if h : l < Fintype.card ι then e ⟨l, h⟩ else Classical.arbitrary ι, e, he,
    fun l => by simp⟩

omit [DecidableEq ι] in
theorem IsRanking.value {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {l : ℕ}
    (hl : l < Fintype.card ι) : v (w l) = orderStat (l + 1) v := by
  obtain ⟨e, he, hw⟩ := h
  rw [orderStat_eq_of_antitone e he ⟨l, hl⟩, ← hw ⟨l, hl⟩]

omit [DecidableEq ι] in
theorem IsRanking.injOn {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {l l' : ℕ}
    (hl : l < Fintype.card ι) (hl' : l' < Fintype.card ι) (hw : w l = w l') : l = l' := by
  obtain ⟨e, -, hwe⟩ := h
  have h1 := hwe ⟨l, hl⟩
  have h2 := hwe ⟨l', hl'⟩
  simp only at h1 h2
  rw [h1, h2] at hw
  simpa using e.injective hw

omit [DecidableEq ι] in
/-- Every bidder has a rank. -/
theorem IsRanking.exists_rank {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) (j : ι) :
    ∃ l < Fintype.card ι, w l = j := by
  obtain ⟨e, -, hwe⟩ := h
  exact ⟨e.symm j, (e.symm j).2, by rw [hwe]; simp⟩

omit [DecidableEq ι] in
/-- Without ties, a bidder with a lower rank has a higher value. -/
theorem IsRanking.lt {v : ι → ℝ} (hv : Function.Injective v) {w : ℕ → ι} (h : IsRanking v w)
    {l l' : ℕ} (hll' : l < l') (hl' : l' < Fintype.card ι) : v (w l') < v (w l) := by
  have hne : v (w l') ≠ v (w l) := fun h' =>
    hll'.ne (h.injOn (hll'.trans hl') hl' (hv h').symm)
  obtain ⟨e, he, hw⟩ := h
  refine lt_of_le_of_ne ?_ hne
  have h1 := hw ⟨l, hll'.trans hl'⟩
  have h2 := hw ⟨l', hl'⟩
  simp only at h1 h2
  rw [h1, h2]
  exact he (Fin.mk_le_mk.2 hll'.le)

/-- The active bidders after `k` sales in the order of decreasing values: those of rank above
`k`. -/
theorem IsRanking.mem_active {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {p : ℕ → ℝ} {k : ℕ}
    {j : ι} (hj : j ∈ active (saleRecord w p k)) :
    ∃ l, k ≤ l ∧ l < Fintype.card ι ∧ w l = j := by
  obtain ⟨l, hl, hlj⟩ := h.exists_rank j
  exact ⟨l, not_lt.1 fun hlk => mem_active_saleRecord.1 hj l hlk hlj, hl, hlj⟩

theorem IsRanking.self_mem_active {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {p : ℕ → ℝ} {k : ℕ}
    {l : ℕ} (hkl : k ≤ l) (hl : l < Fintype.card ι) : w l ∈ active (saleRecord w p k) :=
  mem_active_saleRecord.2 fun l' hl' hw => by
    have := h.injOn (by omega) hl hw
    omega

/-- **Selling in the order of decreasing values** (Krishna, pp. 213, 221). Suppose that all bidders
follow a strategy that is increasing in the value after every history, and that no two values are
equal. Then in every sequential auction format the first object goes to the bidder with the highest
value, the second to the bidder with the second-highest value, and so on. -/
theorem sold_in_order {S : Set ℝ} {σ : Strategy} (hσ : ∀ h, StrictMonoOn (fun x => σ x h) S)
    {v : ι → ℝ} (hv : Function.Injective v) (hvS : ∀ j, v j ∈ S) {w : ℕ → ι} (hw : IsRanking v w)
    {K : ℕ} (hK : K ≤ Fintype.card ι) :
    ∃ p : ℕ → ℝ, ∀ Φ : List (ι × ℝ) → ℝ,
      expect R (fun j => σ (v j)) Φ K [] = Φ (saleRecord w p K) := by
  have hex : ∃ p : ℕ → ℝ, ∀ k < K, R (active (saleRecord w p k))
      (fun j => σ (v j) (announced (saleRecord w p k))) (w k) = p k := by
    clear hK
    induction K with
    | zero => exact ⟨fun _ => 0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ K ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨Function.update p K (R (active (saleRecord w p K))
        (fun j => σ (v j) (announced (saleRecord w p K))) (w K)), fun k hk => ?_⟩
      have hc : saleRecord w (Function.update p K (R (active (saleRecord w p K))
          (fun j => σ (v j) (announced (saleRecord w p K))) (w K))) k = saleRecord w p k :=
        saleRecord_congr w fun l hl => Function.update_of_ne (by omega) _ _
      rw [hc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · rw [Function.update_of_ne h.ne]; exact hp k h
      · rw [Function.update_self]
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, fun Φ => expect_saleRecord fun k hk => ⟨hw.self_mem_active le_rfl (by omega),
    fun j hj hne => ?_, hp k hk⟩⟩
  obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
  exact hσ _ (hvS _) (hvS _) (hw.lt hv (lt_of_le_of_ne hkl fun h => hne (by rw [h])) hl)

/-! ### The equilibrium of the first-price format -/

variable {D : ValueDist}

/-- **The equilibrium path of the first-price format** (Krishna, pp. 213, 220). At different values
in `[0, ω]`, the bidder with the `k + 1`-st highest value wins auction `k + 1` and pays his bid
`β^I_{k+1}`. -/
theorem first_path {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) {w : ℕ → ι} (hw : IsRanking v w)
    (Φ : List (ι × ℝ) → ℝ) :
    expect (firstRule ι) (fun j => firstStrategy D (Fintype.card ι) K (v j)) Φ K [] =
      Φ (saleRecord w (fun k => firstBid D (Fintype.card ι) K k (v (w k))) K) := by
  set N := Fintype.card ι
  set p : ℕ → ℝ := fun k => firstBid D N K k (v (w k)) with hp
  have hβ := fun k => (isBidFunction_firstBid D hK k).strict
  have hinv : ∀ k ≤ K, ∀ j ∈ active (saleRecord w p k),
      v j ∈ lowerBounds (revealed (firstBid D N K) D.ω (announced (saleRecord w p k))) := by
    intro k
    induction k with
    | zero => intro _ j _; simp
    | succ k ih =>
      intro hk j hj
      obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
      rw [saleRecord_succ, announced_append]
      have h1 := Iio_subset_lowerBounds_append hβ (hvω (w k))
        (ih (by omega) (w k) (hw.self_mem_active le_rfl (by omega)))
      have h2 : (announced (saleRecord w p k)).length = k := by simp
      rw [h2] at h1
      exact h1 (hw.lt hv (by omega) hl)
  have hbid : ∀ k < K, ∀ j ∈ active (saleRecord w p k),
      firstStrategy D N K (v j) (announced (saleRecord w p k)) = firstBid D N K k (v j) := by
    intro k hk j hj
    rw [firstStrategy, cappedStrategy_eq (hinv k hk.le j hj)]
    simp
  refine expect_saleRecord fun k hk => ?_
  have hmem := hw.self_mem_active (p := p) (le_refl k) (show k < N by omega)
  refine ⟨hmem, fun j hj hne => ?_, ?_⟩
  · simp only [hbid k hk j hj, hbid k hk _ hmem]
    obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
    exact hβ k (hvω _) (hvω _) (hw.lt hv (lt_of_le_of_ne hkl fun h => hne (by rw [h])) hl)
  · exact hbid k hk _ hmem

/-- **The equilibrium path of the second-price format** (Krishna, pp. 221-224). At different values
in `[0, ω]`, the bidder with the `k + 1`-st highest value wins auction `k + 1` and pays the bid
`β^II_{k+1}` of the bidder with the `k + 2`-nd highest value. -/
theorem second_path {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) {w : ℕ → ι} (hw : IsRanking v w)
    (Φ : List (ι × ℝ) → ℝ) :
    expect (secondRule ι) (fun j => secondStrategy D (Fintype.card ι) K (v j)) Φ K [] =
      Φ (saleRecord w (fun k => secondBid D (Fintype.card ι) K k (v (w (k + 1)))) K) := by
  set N := Fintype.card ι
  set p : ℕ → ℝ := fun k => secondBid D N K k (v (w (k + 1))) with hp
  have hβ := fun k => (isBidFunction_secondBid D hK k).strict
  have hbid : ∀ k, ∀ j, secondStrategy D N K (v j) (announced (saleRecord w p k)) =
      secondBid D N K k (v j) := fun k j => by simp [secondStrategy]
  refine expect_saleRecord fun k hk => ?_
  have hmem := hw.self_mem_active (p := p) (le_refl k) (show k < N by omega)
  have hmem' := hw.self_mem_active (p := p) (Nat.le_succ k) (show k + 1 < N by omega)
  refine ⟨hmem, fun j hj hne => ?_, ?_⟩
  · simp only [hbid k]
    obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
    exact hβ k (hvω _) (hvω _) (hw.lt hv (lt_of_le_of_ne hkl fun h => hne (by rw [h])) hl)
  · simp only [hbid k]
    refine secondRule_eq (l' := w (k + 1)) (b := fun j => secondBid D N K k (v j))
      (Finset.mem_erase.2 ⟨fun h => ?_, hmem'⟩) fun j hj => ?_
    · have := hw.injOn (show k + 1 < N by omega) (show k < N by omega) h
      omega
    · obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
      obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
      have hkl' : k + 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_ne hkl fun h => hne (by rw [h]))
      rcases hkl'.eq_or_lt with h | h
      · rw [h]
      · exact (hβ k (hvω _) (hvω _) (hw.lt hv h hl)).le

/-! ### Prices and efficiency -/

omit [Fintype ι] [DecidableEq ι] in
/-- The price in auction `k + 1` according to the record, `0` if there was no such auction. -/
def priceAt (k : ℕ) (r : List (ι × ℝ)) : ℝ := (r[k]?.map Prod.snd).getD 0

omit [Fintype ι] [DecidableEq ι] in
theorem priceAt_saleRecord (w : ℕ → ι) (p : ℕ → ℝ) {k K : ℕ} (hk : k < K) :
    priceAt k (saleRecord w p K) = p k := by
  simp [priceAt, saleRecord, hk]

/-- The price in auction `k + 1` at the values `v`, if all bidders follow `σ`. -/
noncomputable def pricePath (R : PriceRule ι) (σ : Strategy) (K k : ℕ) (v : ι → ℝ) : ℝ :=
  expect R (fun j => σ (v j)) (priceAt k) K []

/-- **p. 220** (Krishna): the price in auction `k + 1` of the first-price format is
`β^I_{k+1}(X_(k+1))`, almost surely. -/
theorem first_pricePath {K : ℕ} (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v =
        firstBid D (Fintype.card ι) K k (orderStat (k + 1) v) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_injective D.law, ae_mem_support (ι := ι) D] with v hv hvω
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [pricePath, first_path hK hv (fun j => openSupport_subset_closedSupport _ (hvω j)) hw,
    priceAt_saleRecord _ _ hk, hw.value (by omega)]

/-- **pp. 222, 224** (Krishna): the price in auction `k + 1` of the second-price format is
`β^II_{k+1}(X_(k+2))`, almost surely. -/
theorem second_pricePath {K : ℕ} (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v =
        secondBid D (Fintype.card ι) K k (orderStat (k + 2) v) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_injective D.law, ae_mem_support (ι := ι) D] with v hv hvω
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [pricePath, second_path hK hv (fun j => openSupport_subset_closedSupport _ (hvω j)) hw,
    priceAt_saleRecord _ _ hk, hw.value (by omega)]

omit [Fintype ι] in
/-- `1` if bidder `i` has won an object according to the record, `0` otherwise. -/
def wonBy (i : ι) (r : List (ι × ℝ)) : ℝ := if i ∈ r.map Prod.fst then 1 else 0

/-- `i` wins an object in `saleRecord w p K` iff fewer than `K` bidders have higher values. -/
theorem wonBy_saleRecord {v : ι → ℝ} (hv : Function.Injective v) {w : ℕ → ι} (hw : IsRanking v w)
    (p : ℕ → ℝ) {K : ℕ} (hK : K ≤ Fintype.card ι) (i : ι) :
    wonBy i (saleRecord w p K) =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  obtain ⟨l, hl, rfl⟩ := hw.exists_rank i
  have hc : (Finset.univ.filter fun j => v (w l) < v j).card = l := by
    have : (Finset.univ.filter fun j => v (w l) < v j) = (Finset.range l).image w := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        obtain ⟨l', hl', rfl⟩ := hw.exists_rank j
        refine ⟨l', not_le.1 fun hle => ?_, rfl⟩
        rcases hle.eq_or_lt with h' | h'
        · rw [h'] at h; exact lt_irrefl _ h
        · exact lt_asymm h (hw.lt hv h' hl')
      · rintro ⟨l', hl', rfl⟩
        exact hw.lt hv hl' hl
    rw [this, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hw.injOn ((Finset.mem_range.1 ha).trans hl) ((Finset.mem_range.1 hb).trans hl) hab
  rw [hc, wonBy]
  congr 1
  simp only [saleRecord, List.map_map, List.mem_map, List.mem_range, Function.comp_apply,
    eq_iff_iff]
  exact ⟨fun ⟨l', hl', h⟩ => hw.injOn (by omega) hl h ▸ hl', fun h => ⟨l, h, rfl⟩⟩

/-- **Efficiency** (Krishna, pp. 213, 221). If all bidders follow a strategy that is increasing in
the value after every history, then in every sequential format the `K` objects go to the `K` bidders
with the highest values. -/
theorem allocated_efficiently {S : Set ℝ} {σ : Strategy}
    (hσ : ∀ h, StrictMonoOn (fun x => σ x h) S) {v : ι → ℝ} (hv : Function.Injective v)
    (hvS : ∀ j, v j ∈ S) {K : ℕ} (hK : K ≤ Fintype.card ι) (i : ι) :
    expect R (fun j => σ (v j)) (wonBy i) K [] =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := exists_isRanking v
  obtain ⟨p, hp⟩ := sold_in_order (R := R) hσ hv hvS hw hK
  rw [hp, wonBy_saleRecord hv hw p hK]

/-- The equilibrium of the first-price format is efficient. -/
theorem first_efficient {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) (i : ι) :
    expect (firstRule ι) (fun j => firstStrategy D (Fintype.card ι) K (v j)) (wonBy i) K [] =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [first_path hK hv hvω hw, wonBy_saleRecord hv hw _ hK.le]

/-- The equilibrium of the second-price format is efficient. -/
theorem second_efficient {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) (i : ι) :
    expect (secondRule ι) (fun j => secondStrategy D (Fintype.card ι) K (v j)) (wonBy i) K [] =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [second_path hK hv hvω hw, wonBy_saleRecord hv hw _ hK.le]

end Krishna.SequentialSales
