/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.BidFunctions
import KrishnaSequentialSales.SequentialGame
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Strategies that use the announced prices

Krishna, *Auction Theory*, pp. 214-215. If the first-period strategy `β₁` is increasing, the price
`p₁ = β₁(y₁)` of a first-price auction reveals the value `y₁` of the winner, and the complete
strategy for the second period is to bid `β₂(x)` if `x ≤ y₁` and `β₂(y₁)` if `x > y₁`.

* `revealed β ω h`: the values that are revealed by the prices `h`; a price that is not a bid
  `β_k(t)` of any value `t ∈ [0, ω]` reveals nothing.
* `cappedStrategy β ω`: in period `k` bid `β_k(z)`, where `z` is the smallest of the own value and
  the values revealed so far.
* `lowerBounds (revealed β ω h)`: the values that a rival who is still active can have.
* `first_top_win`, `first_top_lose`: one first-price auction when the active rivals follow such a
  strategy, and rival `j` has the highest value `t`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℕ → ℝ → ℝ} {ω : EReal}

/-- The values revealed by the prices `h`, if the bid in period `k` is `β k`: all `t ∈ [0, ω]` such
that `β k t` is the price announced in period `k`, for some `k`. -/
def revealed (β : ℕ → ℝ → ℝ) (ω : EReal) (h : List ℝ) : Set ℝ :=
  {t | t ∈ closedSupport ω ∧ ∃ k, h[k]? = some (β k t)}

/-- The value that determines the bid: the smallest of the own value and the revealed values. -/
noncomputable def cap (β : ℕ → ℝ → ℝ) (ω : EReal) (x : ℝ) (h : List ℝ) : ℝ :=
  sInf (insert x (revealed β ω h))

/-- The strategy that bids `β_k` at the smallest of the own value and the revealed values. -/
noncomputable def cappedStrategy (β : ℕ → ℝ → ℝ) (ω : EReal) : Strategy :=
  fun x h => β h.length (cap β ω x h)

@[simp] theorem revealed_nil (β : ℕ → ℝ → ℝ) (ω : EReal) : revealed β ω [] = ∅ := by
  ext t; simp [revealed]

theorem cap_eq_self {x : ℝ} {h : List ℝ} (hx : x ∈ lowerBounds (revealed β ω h)) :
    cap β ω x h = x :=
  IsLeast.csInf_eq ⟨Set.mem_insert _ _, by
    rintro t (rfl | ht)
    · exact le_rfl
    · exact hx ht⟩

theorem bddBelow_insert_revealed (x : ℝ) (h : List ℝ) :
    BddBelow (insert x (revealed β ω h)) :=
  BddBelow.insert x ⟨0, fun _ ht => ht.1.1⟩

theorem cap_le (x : ℝ) (h : List ℝ) : cap β ω x h ≤ x :=
  csInf_le (bddBelow_insert_revealed x h) (Set.mem_insert _ _)

theorem cap_mem {x : ℝ} (hx : x ∈ closedSupport ω) (h : List ℝ) :
    cap β ω x h ∈ closedSupport ω := by
  refine ⟨le_csInf (Set.insert_nonempty _ _) ?_, le_trans (by exact_mod_cast cap_le x h) hx.2⟩
  rintro t (rfl | ht)
  · exact hx.1
  · exact ht.1.1

/-- Values below the cap are possible values of an active rival. -/
theorem Iio_cap_subset (x : ℝ) (h : List ℝ) :
    Set.Iio (cap β ω x h) ⊆ lowerBounds (revealed β ω h) := fun _ hz _ ht =>
  (le_of_lt hz).trans (csInf_le (bddBelow_insert_revealed x h) (Set.mem_insert_of_mem _ ht))

/-- If the own value is above a revealed value, no active rival has a value above the cap. -/
theorem lowerBounds_subset_Iic_cap {x : ℝ} {h : List ℝ}
    (hx : x ∉ lowerBounds (revealed β ω h)) :
    lowerBounds (revealed β ω h) ⊆ Set.Iic (cap β ω x h) := by
  intro z hz
  simp only [mem_lowerBounds, not_forall, not_le] at hx
  obtain ⟨t, ht, htx⟩ := hx
  change z ≤ sInf _
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro u (rfl | hu)
  · exact (hz ht).trans htx.le
  · exact hz hu

/-- After the price `β_k(t)` in period `k`, active rivals have values below `t`. -/
theorem Iio_subset_lowerBounds_append (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω))
    {h : List ℝ} {t : ℝ} (htω : t ∈ closedSupport ω) (ht : t ∈ lowerBounds (revealed β ω h)) :
    Set.Iio t ⊆ lowerBounds (revealed β ω (h ++ [β h.length t])) := by
  rintro z hz u ⟨huω, k, hk⟩
  refine (le_of_lt hz).trans ?_
  rcases lt_trichotomy k h.length with hlt | rfl | hgt
  · rw [List.getElem?_append_left hlt] at hk
    exact ht ⟨huω, k, hk⟩
  · simp only [List.getElem?_concat_length, Option.some.injEq] at hk
    exact ((hβ _).injOn htω huω hk).le
  · rw [List.getElem?_eq_none (by simp; omega)] at hk
    simp at hk

theorem cappedStrategy_eq {x : ℝ} {h : List ℝ} (hx : x ∈ lowerBounds (revealed β ω h)) :
    cappedStrategy β ω x h = β h.length x := by rw [cappedStrategy, cap_eq_self hx]

/-- The strategy is a measurable function of the value and the prices. -/
theorem isMeasurableStrategy_capped (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω))
    (hm : ∀ k, Measurable (β k)) : IsMeasurableStrategy (cappedStrategy β ω) := by
  intro n
  have hcap : Measurable fun q : ℝ × (Fin n → ℝ) => cap β ω q.1 (List.ofFn q.2) := by
    refine measurable_of_Iio fun a => ?_
    have hset : (fun q : ℝ × (Fin n → ℝ) => cap β ω q.1 (List.ofFn q.2)) ⁻¹' Set.Iio a =
        (Prod.fst ⁻¹' Set.Iio a) ∪ ⋃ k : Fin n, (fun q : ℝ × (Fin n → ℝ) => q.2 k) ⁻¹'
          (β k '' (closedSupport ω ∩ Set.Iio a)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_iUnion]
      rw [cap, csInf_lt_iff (bddBelow_insert_revealed _ _) (Set.insert_nonempty _ _)]
      constructor
      · rintro ⟨t, (rfl | ⟨htω, k, hk⟩), hta⟩
        · exact Or.inl hta
        · have hkn : k < n := by
            by_contra hkn
            rw [List.getElem?_eq_none (by simpa using hkn)] at hk
            simp at hk
          refine Or.inr ⟨⟨k, hkn⟩, t, ⟨htω, hta⟩, ?_⟩
          rw [List.getElem?_ofFn] at hk
          simpa [hkn, eq_comm] using hk
      · rintro (h | ⟨k, t, ⟨htω, hta⟩, ht⟩)
        · exact ⟨_, Set.mem_insert _ _, h⟩
        · refine ⟨t, Set.mem_insert_of_mem _ ⟨htω, k, ?_⟩, hta⟩
          rw [List.getElem?_ofFn]
          simp [ht]
    rw [hset]
    refine (measurable_fst measurableSet_Iio).union (MeasurableSet.iUnion fun k => ?_)
    refine ((measurable_pi_apply k).comp measurable_snd) ?_
    refine MeasurableSet.image_of_measurable_injOn ?_ (hm k)
      ((hβ k).injOn.mono Set.inter_subset_left)
    exact (ordConnected_closedSupport ω).measurableSet.inter measurableSet_Iio
  have : (fun q : ℝ × (Fin n → ℝ) => cappedStrategy β ω q.1 (List.ofFn q.2)) =
      fun q => β n (cap β ω q.1 (List.ofFn q.2)) := by
    funext q; simp [cappedStrategy]
  rw [this]
  exact (hm n).comp hcap

/-! ### One first-price auction -/

variable {i : ι} {x : ℝ} {a : List ℝ → ℝ} {m : ℕ} {r : List (ι × ℝ)} {j : ι} {t : ℝ} {w : ι → ℝ}

/-- The bids of the active rivals when `j` has the highest value `t`. -/
theorem rival_bid (hs : t ∈ lowerBounds (revealed β ω (announced r)))
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t)) {l : ι} (hl : l ∈ active r)
    (hli : l ≠ i) :
    plansAt (cappedStrategy β ω) i a (Function.update w j t) l (announced r) =
      β r.length (Function.update w j t l) := by
  rw [plansAt_of_ne _ _ _ hli, cappedStrategy_eq, length_announced]
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]; exact hs
  · rw [Function.update_of_ne hlj]
    intro u hu
    exact (le_of_lt (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))).trans (hs hu)

/-- If bidder `i` bids more than the bid `β_k(t)` of the rival with the highest value, he wins and
pays his bid. -/
theorem first_top_win (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω)) (hi : i ∈ active r)
    (hm : m + 1 ≤ (active r).card) (htω : t ∈ closedSupport ω)
    (hs : t ∈ lowerBounds (revealed β ω (announced r)))
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t))
    (hwω : ∀ l, w l ∈ closedSupport ω) (hb : β r.length t < a (announced r)) :
    expect (firstRule ι) (plansAt (cappedStrategy β ω) i a (Function.update w j t)) (profit i x)
      (m + 1) r = x - a (announced r) := by
  rw [expect_succ_of_lt hi fun l hl hli => ?_, firstRule, plansAt_self, expect_profit_win x hi hm]
  rw [rival_bid hs hw hl hli, plansAt_self]
  refine lt_of_le_of_lt ?_ hb
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]
  · rw [Function.update_of_ne hlj]
    exact ((hβ _) (hwω l) htω
      (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))).le

/-- If bidder `i` bids less than the bid `β_k(t)` of the rival `j` with the highest value, `j` wins,
`β_k(t)` is announced, and the sale continues without `j`. -/
theorem first_top_lose (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω))
    (hj : j ∈ (active r).erase i) (htω : t ∈ closedSupport ω)
    (hs : t ∈ lowerBounds (revealed β ω (announced r)))
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t))
    (hwω : ∀ l, w l ∈ closedSupport ω) (hb : a (announced r) < β r.length t) :
    expect (firstRule ι) (plansAt (cappedStrategy β ω) i a (Function.update w j t)) (profit i x)
      (m + 1) r =
    expect (firstRule ι) (plansAt (cappedStrategy β ω) i a w) (profit i x) m
      (r ++ [(j, β r.length t)]) := by
  obtain ⟨hji, hjr⟩ := Finset.mem_erase.1 hj
  have hbj : plansAt (cappedStrategy β ω) i a (Function.update w j t) j (announced r) =
      β r.length t := by rw [rival_bid hs hw hjr hji, Function.update_self]
  rw [expect_succ_of_lt hjr fun l hl hlj => ?_, firstRule, hbj]
  · refine expect_congr isLocalRule_first m _ fun l hl => ?_
    rw [active_append] at hl
    by_cases hli : l = i
    · rw [hli, plansAt_self, plansAt_self]
    · rw [plansAt_of_ne _ _ _ hli, plansAt_of_ne _ _ _ hli,
        Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  · rw [hbj]
    by_cases hli : l = i
    · rw [hli, plansAt_self]; exact hb
    · rw [rival_bid hs hw hl hli, Function.update_of_ne hlj]
      exact (hβ _) (hwω l) htω (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))

end Krishna.SequentialSales
