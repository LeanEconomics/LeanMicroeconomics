/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Step functions and their cutoffs

Krishna, *Auction Theory*, Appendix G, pp. 301-302. With finitely many possible bids
`b⁰ < b¹ < … < b^T`, a nondecreasing strategy on `[0, w]` is a step function. It is described by
the values `α¹ ≤ … ≤ α^T` at which the bid goes up: the bid is `b^t` between `α^t` and `α^{t+1}`,
where `α⁰ = 0` and `α^{T+1} = w`.

* `cutoffs T w`: the nondecreasing vectors in `[0, w]^T`. The entry with index `t : Fin T` is the
  book's `α^{t+1}`, and `cutoffAt w α t` is the book's `α^t` for `t = 0, …, T + 1`.
* `bidIndex α x`: the number `t` of the bid `b^t` at the value `x`. At a cutoff the lower bid is
  made.
* `exists_cutoffs`: every nondecreasing step function has such a description, apart from the
  cutoffs themselves.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology

variable {T : ℕ}

/-- Krishna, p. 301: the vectors of cutoffs `0 ≤ α¹ ≤ … ≤ α^T ≤ w`. -/
def cutoffs (T : ℕ) (w : ℝ) : Set (Fin T → ℝ) := {α | Monotone α ∧ ∀ t, α t ∈ Set.Icc 0 w}

/-- The number of the bid at the value `x`: the number of cutoffs below `x`. -/
noncomputable def bidIndex (α : Fin T → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun t => α t < x).card

/-- The book's `α^t`, including the conventions `α⁰ = 0` and `α^{T+1} = w` (p. 301). -/
noncomputable def cutoffAt (w : ℝ) (α : Fin T → ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else if h : t - 1 < T then α ⟨t - 1, h⟩ else w

theorem cutoffAt_zero (w : ℝ) (α : Fin T → ℝ) : cutoffAt w α 0 = 0 := by simp [cutoffAt]

theorem cutoffAt_succ (w : ℝ) (α : Fin T → ℝ) (t : Fin T) : cutoffAt w α (t + 1) = α t := by
  simp [cutoffAt]

theorem cutoffAt_last (w : ℝ) (α : Fin T → ℝ) : cutoffAt w α (T + 1) = w := by simp [cutoffAt]

theorem bidIndex_le (α : Fin T → ℝ) (x : ℝ) : bidIndex α x ≤ T :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The bid at `x` is above the `t`-th one iff `x` is above the corresponding cutoff. -/
theorem lt_bidIndex_iff {α : Fin T → ℝ} (hα : Monotone α) (x : ℝ) (t : Fin T) :
    (t : ℕ) < bidIndex α x ↔ α t < x := by
  constructor
  · intro h
    by_contra! hx
    have h1 : (Finset.univ.filter fun s => α s < x) ⊆ Finset.Iio t := fun s hs => by
      rw [Finset.mem_Iio]
      by_contra! hst
      exact absurd (Finset.mem_filter.1 hs).2 (not_lt.2 (hx.trans (hα hst)))
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iio] at h2
    exact absurd h (not_lt.2 h2)
  · intro h
    have h1 : Finset.Iic t ⊆ Finset.univ.filter fun s => α s < x := fun s hs =>
      Finset.mem_filter.2 ⟨Finset.mem_univ s, (hα (Finset.mem_Iic.1 hs)).trans_lt h⟩
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iic] at h2
    exact h2

/-- The strategy is nondecreasing. -/
theorem bidIndex_mono (α : Fin T → ℝ) : Monotone (bidIndex α) := fun _ _ hxy =>
  Finset.card_le_card fun _ hs =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2.trans_le hxy⟩

theorem bidIndex_eq_zero {w : ℝ} {α : Fin T → ℝ} (hα : α ∈ cutoffs T w) {x : ℝ} (hx : x ≤ 0) :
    bidIndex α x = 0 := by
  rw [bidIndex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun t _ => not_lt.2 (hx.trans (hα.2 t).1)

/-- A number of a bid is determined by the cutoffs below it. -/
theorem index_eq_of_forall {m n : ℕ} (hm : m ≤ T) (hn : n ≤ T)
    (h : ∀ t : Fin T, (t : ℕ) < m ↔ (t : ℕ) < n) : m = n := by
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact absurd ((h ⟨m, h1.trans_le hn⟩).2 h1) (lt_irrefl _)
  · exact h1
  · exact absurd ((h ⟨n, h1.trans_le hm⟩).1 h1) (lt_irrefl _)

/-- Between `α^t` and `α^{t+1}` the bid is the `t`-th one. -/
theorem bidIndex_eq_of_mem {w : ℝ} {α : Fin T → ℝ} (hα : α ∈ cutoffs T w) {t : ℕ} (ht : t ≤ T)
    {x : ℝ} (h1 : cutoffAt w α t < x) (h2 : x < cutoffAt w α (t + 1)) : bidIndex α x = t := by
  refine index_eq_of_forall (bidIndex_le α x) ht fun s => ?_
  rw [lt_bidIndex_iff hα.1]
  constructor
  · intro hs
    by_contra! hts
    have ht' : t < T := hts.trans_lt s.2
    have h3 := cutoffAt_succ w α ⟨t, ht'⟩
    rw [h3] at h2
    exact absurd (h2.trans_le (hα.1 (show (⟨t, ht'⟩ : Fin T) ≤ s from hts))) (not_lt.2 hs.le)
  · intro hs
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have h3 := cutoffAt_succ w α ⟨m, by omega⟩
    rw [h3] at h1
    exact (hα.1 (show s ≤ ⟨m, by omega⟩ from Nat.lt_succ_iff.1 hs)).trans_lt h1

/-- Every value in `(0, w)` that is not a cutoff lies strictly between two consecutive ones. -/
theorem mem_Ioo_cutoffAt {w : ℝ} {α : Fin T → ℝ} (hα : α ∈ cutoffs T w) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 w) (hr : x ∉ Set.range α) :
    x ∈ Set.Ioo (cutoffAt w α (bidIndex α x)) (cutoffAt w α (bidIndex α x + 1)) := by
  constructor
  · rcases Nat.eq_zero_or_pos (bidIndex α x) with h | h
    · rw [h, cutoffAt_zero]; exact hx.1
    · obtain ⟨m, hm⟩ : ∃ m, bidIndex α x = m + 1 := ⟨bidIndex α x - 1, by omega⟩
      have hmT : m < T := by have := bidIndex_le α x; omega
      rw [hm, show m + 1 = ((⟨m, hmT⟩ : Fin T) : ℕ) + 1 from rfl, cutoffAt_succ]
      exact (lt_bidIndex_iff hα.1 x _).1 (by rw [hm]; exact Nat.lt_succ_self m)
  · rcases (bidIndex_le α x).eq_or_lt with h | h
    · rw [h, cutoffAt_last]; exact hx.2
    · have h1 := cutoffAt_succ w α ⟨bidIndex α x, h⟩
      rw [h1]
      refine lt_of_le_of_ne ?_ fun h2 => hr ⟨_, h2.symm⟩
      exact not_lt.1 fun h2 => lt_irrefl _ ((lt_bidIndex_iff hα.1 x ⟨_, h⟩).2 h2)

/-- **Figure G.1** (Krishna, p. 302): two consecutive cutoffs coincide iff the bid between them is
not made at any value, apart from cutoffs. -/
theorem figure_G_1 {w : ℝ} {α : Fin T → ℝ} (hα : α ∈ cutoffs T w) {t : ℕ} (ht : t ≤ T)
    (hle : cutoffAt w α t ≤ cutoffAt w α (t + 1)) :
    cutoffAt w α t = cutoffAt w α (t + 1) ↔
      ∀ x ∈ Set.Ioo 0 w, x ∉ Set.range α → bidIndex α x ≠ t := by
  constructor
  · intro h x hx hr hxt
    have h1 := mem_Ioo_cutoffAt hα hx hr
    rw [hxt, h] at h1
    exact lt_irrefl _ (h1.1.trans h1.2)
  · intro h
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    obtain ⟨x, hx, hr⟩ : ∃ x ∈ Set.Ioo (cutoffAt w α t) (cutoffAt w α (t + 1)),
        x ∉ Set.range α := ((Set.Ioo_infinite hlt).sdiff (Set.finite_range α)).nonempty
    have h0 : ∀ s, cutoffAt w α s ∈ Set.Icc 0 w ∨ w < 0 := fun s => by
      by_cases hw : w < 0
      · exact Or.inr hw
      · refine Or.inl ?_
        unfold cutoffAt
        split_ifs
        · exact ⟨le_rfl, not_lt.1 hw⟩
        · exact hα.2 _
        · exact ⟨not_lt.1 hw, le_rfl⟩
    rcases h0 t with h1 | h1
    · rcases h0 (t + 1) with h2 | h2
      · exact h x ⟨h1.1.trans_lt hx.1, hx.2.trans_le h2.2⟩ hr
          (bidIndex_eq_of_mem hα ht hx.1 hx.2)
      · exact absurd (h1.1.trans h1.2) (not_le.2 h2)
    · have h3 : T = 0 := by
        by_contra hT
        have := hα.2 ⟨0, Nat.pos_of_ne_zero hT⟩
        exact absurd (this.1.trans this.2) (not_le.2 h1)
      subst h3
      obtain rfl : t = 0 := by omega
      rw [cutoffAt_zero, cutoffAt_last] at hlt
      exact absurd hlt (not_lt.2 h1.le)

/-- Just below a value the bid is the same as at the value. -/
theorem eventually_bidIndex_left (α : Fin T → ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, bidIndex α y = bidIndex α x := by
  have h : ∀ᶠ y in 𝓝[<] x, ∀ t, α t < y ↔ α t < x := by
    rw [eventually_all]
    intro t
    by_cases ht : α t < x
    · filter_upwards [Ioo_mem_nhdsLT ht] with y hy
      exact ⟨fun _ => ht, fun _ => hy.1⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨fun h => absurd (h.trans hy) ht, fun h => absurd h ht⟩
  filter_upwards [h] with y hy
  simp only [bidIndex, hy]

/-- Away from the cutoffs, a small change of the cutoffs does not affect the bid. -/
theorem eventually_bidIndex_eq (α : Fin T → ℝ) {x : ℝ} (hx : x ∉ Set.range α) :
    ∀ᶠ α' in 𝓝 α, bidIndex α' x = bidIndex α x := by
  have h : ∀ᶠ α' in 𝓝 α, ∀ t, α' t < x ↔ α t < x := by
    rw [eventually_all]
    intro t
    have hc : Tendsto (fun α' : Fin T → ℝ => α' t) (𝓝 α) (𝓝 (α t)) :=
      (continuous_apply t).continuousAt
    rcases lt_trichotomy (α t) x with ht | ht | ht
    · filter_upwards [hc.eventually_lt_const ht] with α' h'
      exact ⟨fun _ => ht, fun _ => h'⟩
    · exact absurd ⟨t, ht⟩ hx
    · filter_upwards [hc.eventually_const_lt ht] with α' h'
      exact ⟨fun h => absurd h (not_lt.2 h'.le), fun h => absurd h (not_lt.2 ht.le)⟩
  filter_upwards [h] with α' hα'
  simp only [bidIndex, hα']

/-- **(G.4)** (Krishna, p. 301), existence of the cutoffs: a nondecreasing function on `[0, w]` with
values in `{0, …, T}` is given by a vector of cutoffs, except perhaps at the cutoffs. -/
theorem exists_cutoffs {w : ℝ} (hw : 0 ≤ w) {g : ℝ → ℕ} (hg : MonotoneOn g (Set.Icc 0 w))
    (hT : ∀ x ∈ Set.Icc 0 w, g x ≤ T) :
    ∃ α ∈ cutoffs T w, ∀ x ∈ Set.Icc 0 w, x ∉ Set.range α → bidIndex α x = g x := by
  set S : Fin T → Set ℝ := fun t => {x | x ∈ Set.Icc 0 w ∧ (t : ℕ) < g x} ∪ {w} with hS
  have hne : ∀ t, (S t).Nonempty := fun t => ⟨w, Or.inr rfl⟩
  have hmem : ∀ t, ∀ x ∈ S t, x ∈ Set.Icc 0 w := by
    rintro t x (hx | rfl)
    · exact hx.1
    · exact ⟨hw, le_rfl⟩
  have hbd : ∀ t, BddBelow (S t) := fun t => ⟨0, fun x hx => (hmem t x hx).1⟩
  have hα : (fun t => sInf (S t)) ∈ cutoffs T w := by
    refine ⟨fun s t hst => csInf_le_csInf (hbd s) (hne t) ?_, fun t =>
      ⟨le_csInf (hne t) fun x hx => (hmem t x hx).1, csInf_le (hbd t) (Or.inr rfl)⟩⟩
    rintro x (hx | rfl)
    · exact Or.inl ⟨hx.1, lt_of_le_of_lt (show (s : ℕ) ≤ t from hst) hx.2⟩
    · exact Or.inr rfl
  refine ⟨_, hα, fun x hx hr => index_eq_of_forall (bidIndex_le _ x) (hT x hx) fun t => ?_⟩
  rw [lt_bidIndex_iff hα.1]
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt (hne t) h
    rcases hy with hy | rfl
    · exact hy.2.trans_le (hg hy.1 hx hyx.le)
    · exact absurd hyx (not_lt.2 hx.2)
  · intro h
    exact lt_of_le_of_ne (csInf_le (hbd t) (Or.inl ⟨hx, h⟩)) fun h' => hr ⟨t, h'⟩

/-! ### The set of cutoff vectors -/

theorem cutoffs_nonempty {w : ℝ} (hw : 0 ≤ w) : (cutoffs T w).Nonempty :=
  ⟨fun _ => 0, monotone_const, fun _ => ⟨le_rfl, hw⟩⟩

theorem convex_cutoffs (w : ℝ) : Convex ℝ (cutoffs T w) := by
  intro α hα α' hα' a b ha hb hab
  refine ⟨fun s t hst => ?_, fun t => (convex_Icc 0 w) (hα.2 t) (hα'.2 t) ha hb hab⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hα.1 hst) ha)
    (mul_le_mul_of_nonneg_left (hα'.1 hst) hb)

theorem isClosed_cutoffs (w : ℝ) : IsClosed (cutoffs T w) := by
  have : cutoffs T w = {α | Monotone α} ∩ Set.univ.pi fun _ => Set.Icc 0 w := by
    ext α
    exact and_congr_right fun _ => ⟨fun h t _ => h t, fun h t => h t (Set.mem_univ t)⟩
  rw [this]
  exact isClosed_monotone.inter (isClosed_set_pi fun _ _ => isClosed_Icc)

theorem isCompact_cutoffs (w : ℝ) : IsCompact (cutoffs T w) :=
  (isCompact_univ_pi fun _ : Fin T => isCompact_Icc (a := (0 : ℝ)) (b := w)).of_isClosed_subset
    (isClosed_cutoffs w) fun _ hα t _ => hα.2 t

open MeasureTheory in
/-- A property that holds at almost every value in `[0, w]` holds at values just below any given
value. -/
theorem frequently_left_of_ae {w : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioc 0 w → p x) {x : ℝ} (hx : x ∈ Set.Ioc 0 w) :
    ∃ᶠ y in 𝓝[<] x, y ∈ Set.Ioo 0 x ∧ p y := by
  intro hn
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hn
  have hlt : max a 0 < x := max_lt ha hx.1
  have h0 : volume (Set.Ioo (max a 0) x) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h)
    have h1 := hsub ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
    have h2 : y ∈ Set.Ioo 0 x := ⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩
    intro h3
    exact h1 ⟨h2, h3 ⟨h2.1, h2.2.le.trans hx.2⟩⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

end Krishna.EquilibriumExistence
