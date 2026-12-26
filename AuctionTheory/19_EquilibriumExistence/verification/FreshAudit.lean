import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import LeanEconomics.FixedPoint.Kakutani
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import KrishnaExtensions.AsymmetricAuctions
import KrishnaFoundations.DistributionExamples
import KrishnaExtensions.AsymmetricRegularity
import KrishnaExtensions.RiskAversion
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.Topology.UniformSpace.UniformConvergence
import KrishnaExtensions.AsymmetricInverseBids
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibria in step functions

Krishna, *Auction Theory*, Appendix G, pp. 301-303, for any payoffs. A player chooses one of the
actions `0, …, T`, and his payoff from the action `t` at the value `x` is `u t x`. In the auction
`u t x = H(b^t) (x - b^t)`.

* `IsCutoffReply T w u α`: the step function with cutoffs `α` is a best response at every value in
  `(0, w]`. It is enough to know this for values that are not cutoffs (`isCutoffReply_of_forall`).
* `convex_isCutoffReply`: if the gain from a higher action increases with the value, the set of
  best-response cutoff vectors is convex. The book derives this from the convexity of the set of
  values at which a given bid is optimal. That is not enough, because two best responses can make
  different bids. The proof here is that `α` is a best response iff it maximizes
  `∫₀ʷ u (bidIndex α x) x dx`, which is a sum of concave functions of the single cutoffs.
* `IsCutoffReply.of_tendsto`: best responses have a closed graph.
* `kakutani_fixed_point`: Kakutani's theorem as stated on pp. 302-303.
* `exists_cutoff_equilibrium`: there is a fixed point of the best-response correspondence. This is
  shown for payoffs with increasing differences (`exists_cutoff_equilibrium_of_differences`) and,
  as in Athey's work, whenever best responses are nondecreasing in the sense of Lemma G.1
  (`claim_G_n`). In the latter case the best response is unique.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory

variable {T : ℕ} {w : ℝ} {u : ℕ → ℝ → ℝ}

/-! ### Best responses as vectors of cutoffs -/

/-- Krishna, p. 302: the set `Γ` of best responses, as vectors of cutoffs. The action at every value
in `(0, w]` is optimal among the actions `0, …, T`. -/
def IsCutoffReply (T : ℕ) (w : ℝ) (u : ℕ → ℝ → ℝ) (α : Fin T → ℝ) : Prop :=
  α ∈ cutoffs T w ∧ ∀ x ∈ Set.Ioc 0 w, ∀ t ≤ T, u t x ≤ u (bidIndex α x) x

/-- **p. 301** (Krishna): the cutoffs themselves do not matter. If the step function is optimal at
almost every value, it is optimal at every value. -/
theorem isCutoffReply_of_ae (hu : ∀ t, Continuous (u t)) {α : Fin T → ℝ} (hα : α ∈ cutoffs T w)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioc 0 w → ∀ t ≤ T, u t x ≤ u (bidIndex α x) x) :
    IsCutoffReply T w u α := by
  refine ⟨hα, fun x hx t ht => ?_⟩
  by_contra! hlt
  have h1 : ∀ᶠ y in 𝓝[<] x, u (bidIndex α x) y < u t y :=
    (((hu _).tendsto x).eventually_lt ((hu t).tendsto x) hlt).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, ⟨-, hy1⟩, hy2, hy3⟩ :=
    ((frequently_left_of_ae h hx).and_eventually (h1.and (eventually_bidIndex_left α x))).exists
  have h2 := hy1 t ht
  rw [hy3] at h2
  exact absurd h2 (not_le.2 hy2)

theorem isCutoffReply_of_forall (hu : ∀ t, Continuous (u t)) {α : Fin T → ℝ}
    (hα : α ∈ cutoffs T w)
    (h : ∀ x ∈ Set.Ioc 0 w, x ∉ Set.range α → ∀ t ≤ T, u t x ≤ u (bidIndex α x) x) :
    IsCutoffReply T w u α := by
  refine isCutoffReply_of_ae hu hα ?_
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range α :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.finite_range α).measure_zero _)
  filter_upwards [h0] with x hx hxw using h x hxw hx

/-- A nondecreasing selection from the best responses gives a best-response vector of cutoffs. -/
theorem exists_isCutoffReply (hw : 0 ≤ w) (hu : ∀ t, Continuous (u t)) {g : ℝ → ℕ}
    (hg : MonotoneOn g (Set.Ioc 0 w)) (hT : ∀ x ∈ Set.Ioc 0 w, g x ≤ T)
    (hopt : ∀ x ∈ Set.Ioc 0 w, ∀ t ≤ T, u t x ≤ u (g x) x) : ∃ α, IsCutoffReply T w u α := by
  classical
  obtain ⟨α, hα, h⟩ := exists_cutoffs (T := T) hw (g := fun x => if 0 < x then g x else 0)
    (fun x hx y hy hxy => by
      by_cases h : 0 < x
      · simpa [h, h.trans_le hxy] using hg ⟨h, hx.2⟩ ⟨h.trans_le hxy, hy.2⟩ hxy
      · simp [h])
    (fun x hx => by
      by_cases h : 0 < x
      · simpa [h] using hT x ⟨h, hx.2⟩
      · simp [h])
  refine ⟨α, isCutoffReply_of_forall hu hα fun x hx hr t ht => ?_⟩
  rw [h x ⟨hx.1.le, hx.2⟩ hr, ite_eq_left hx.1]
  exact hopt x hx t ht

/-- There is a greatest optimal action at each value. -/
theorem exists_greatest_reply (T : ℕ) (u : ℕ → ℝ → ℝ) :
    ∃ g : ℝ → ℕ, ∀ x, g x ≤ T ∧ (∀ t ≤ T, u t x ≤ u (g x) x) ∧
      ∀ t ≤ T, u (g x) x ≤ u t x → t ≤ g x := by
  classical
  have h : ∀ x, ∃ k, k ≤ T ∧ (∀ t ≤ T, u t x ≤ u k x) ∧ ∀ t ≤ T, u k x ≤ u t x → t ≤ k := by
    intro x
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (T + 1)) (fun t => u t x)
      ⟨0, by simp⟩
    have hmT : m ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hmax' : ∀ t ≤ T, u t x ≤ u m x := fun t ht =>
      hmax t (Finset.mem_range.2 (Nat.lt_succ_iff.2 ht))
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image
      ((Finset.range (T + 1)).filter fun t => u m x ≤ u t x) (fun t => t)
      ⟨m, Finset.mem_filter.2 ⟨hm, le_rfl⟩⟩
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
    refine ⟨k, hk.1, fun t ht => (hmax' t ht).trans hk.2, fun t ht h => hkmax t ?_⟩
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨ht, hk.2.trans h⟩
  choose g hg using h
  exact ⟨g, hg⟩

/-! ### Convexity -/

/-- Increasing differences for consecutive actions imply increasing differences. -/
theorem monotoneOn_difference {s : Set ℝ}
    (hd : ∀ t < T, MonotoneOn (fun x => u (t + 1) x - u t x) s) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ T) : MonotoneOn (fun x => u b x - u a x) s := by
  induction b, hab using Nat.le_induction with
  | base => simpa using monotoneOn_const
  | succ n hn ih =>
    intro x hx y hy hxy
    have h1 := ih (by omega) hx hy hxy
    have h2 := hd n (by omega) hx hy hxy
    simp only at h1 h2 ⊢
    linarith

/-- With increasing differences some best response is nondecreasing. -/
theorem exists_isCutoffReply_of_differences (hw : 0 ≤ w) (hu : ∀ t, Continuous (u t))
    (hd : ∀ t < T, MonotoneOn (fun x => u (t + 1) x - u t x) (Set.Icc 0 w)) :
    ∃ α, IsCutoffReply T w u α := by
  obtain ⟨g, hg⟩ := exists_greatest_reply T u
  refine exists_isCutoffReply hw hu (g := g) (fun x hx y hy hxy => ?_) (fun x _ => (hg x).1)
    fun x _ => (hg x).2.1
  by_contra! hlt
  have h1 := monotoneOn_difference hd hlt.le (hg x).1 ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  have h2 := (hg x).2.1 _ (hg y).1
  simp only at h1
  exact absurd ((hg y).2.2 _ (hg x).1 (by linarith)) (not_le.2 hlt)

/-- The payoff of a step function as a sum over the cutoffs. -/
theorem payoff_bidIndex {α : Fin T → ℝ} (hα : Monotone α) (u : ℕ → ℝ → ℝ) (x : ℝ) :
    u (bidIndex α x) x = u 0 x + ∑ t : Fin T, if α t < x then u (t + 1) x - u t x else 0 := by
  have h1 : (∑ t : Fin T, if α t < x then u (t + 1) x - u t x else 0) =
      ∑ t : Fin T, if (t : ℕ) < bidIndex α x then u (t + 1) x - u t x else 0 :=
    Finset.sum_congr rfl fun t _ => by simp only [lt_bidIndex_iff hα]
  have h2 : (Finset.range T).filter (fun t => t < bidIndex α x) =
      Finset.range (bidIndex α x) := by
    have := bidIndex_le α x
    ext t
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  rw [h1, Fin.sum_univ_eq_sum_range (fun t => if t < bidIndex α x then u (t + 1) x - u t x else 0),
    ← Finset.sum_filter, h2, Finset.sum_range_sub (fun t => u t x)]
  ring

/-- The integral over the values of the payoff of a step function, as a function of its
cutoffs. -/
noncomputable def cutoffValue (T : ℕ) (w : ℝ) (u : ℕ → ℝ → ℝ) (α : Fin T → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..w, u 0 x) + ∑ t : Fin T, ∫ x in (α t)..w, (u (t + 1) x - u t x)

theorem cutoff_integral (hu : ∀ t, Continuous (u t)) {α : Fin T → ℝ}
    (hα : α ∈ cutoffs T w) (hw : 0 ≤ w) :
    IntervalIntegrable (fun x => u (bidIndex α x) x) volume 0 w ∧
      ∫ x in (0 : ℝ)..w, u (bidIndex α x) x = cutoffValue T w u α := by
  have hc : ∀ t : ℕ, Continuous fun x => u (t + 1) x - u t x := fun t => (hu _).sub (hu t)
  have h1 : ∀ t : Fin T, (fun x => if α t < x then u (t + 1) x - u t x else 0) =
      (Set.Ioi (α t)).indicator fun x => u (t + 1) x - u t x := fun t => by
    funext x; simp [Set.indicator_apply]
  have h2 : ∀ t : Fin T,
      IntervalIntegrable (fun x => if α t < x then u (t + 1) x - u t x else 0) volume 0 w := by
    intro t
    rw [h1]
    have := (hc t).intervalIntegrable (μ := volume) 0 w
    rw [intervalIntegrable_iff] at this ⊢
    exact this.indicator measurableSet_Ioi
  have h3 : ∀ t : Fin T, ∫ x in (0 : ℝ)..w, (if α t < x then u (t + 1) x - u t x else 0) =
      ∫ x in (α t)..w, (u (t + 1) x - u t x) := by
    intro t
    rw [h1, intervalIntegral.integral_of_le hw, intervalIntegral.integral_of_le (hα.2 t).2,
      setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hα.2 t).1.trans_lt h.1, h.2⟩, h.1⟩⟩
  have h4 : (fun x => u (bidIndex α x) x) =
      fun x => u 0 x + ∑ t : Fin T, if α t < x then u (t + 1) x - u t x else 0 :=
    funext fun x => payoff_bidIndex hα.1 u x
  have h5 : IntervalIntegrable
      (fun x => ∑ t : Fin T, if α t < x then u (t + 1) x - u t x else 0) volume 0 w := by
    have := IntervalIntegrable.sum Finset.univ fun t _ => h2 t
    convert this using 1
    funext x
    simp
  rw [h4]
  refine ⟨((hu 0).intervalIntegrable 0 w).add h5, ?_⟩
  rw [intervalIntegral.integral_add ((hu 0).intervalIntegrable 0 w) h5,
    intervalIntegral.integral_finsetSum fun t _ => h2 t, cutoffValue]
  simp only [h3]

/-- The tail integral of a nondecreasing function is concave in the lower limit. -/
theorem concaveOn_tail {g : ℝ → ℝ} (hg : Continuous g) (hm : MonotoneOn g (Set.Icc 0 w)) :
    ConcaveOn ℝ (Set.Icc 0 w) fun a => ∫ x in a..w, g x := by
  have hd : ∀ a, HasDerivAt (fun a => ∫ x in a..w, g x) (-g a) a := fun a =>
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 w)
    (fun a _ => (hd a).continuousAt.continuousWithinAt)
    (fun a _ => (hd a).differentiableAt.differentiableWithinAt) ?_
  intro a ha b hb hab
  rw [(hd a).deriv, (hd b).deriv]
  exact neg_le_neg (hm (interior_subset ha) (interior_subset hb) hab)

theorem concaveOn_cutoffValue (hu : ∀ t, Continuous (u t))
    (hd : ∀ t < T, MonotoneOn (fun x => u (t + 1) x - u t x) (Set.Icc 0 w)) :
    ConcaveOn ℝ (cutoffs T w) (cutoffValue T w u) := by
  refine ⟨convex_cutoffs w, fun α hα α' hα' a b ha hb hab => ?_⟩
  have h : ∀ t : Fin T, a * (∫ x in (α t)..w, (u (t + 1) x - u t x)) +
      b * (∫ x in (α' t)..w, (u (t + 1) x - u t x)) ≤
      ∫ x in ((a • α + b • α') t)..w, (u (t + 1) x - u t x) := fun t =>
    (concaveOn_tail ((hu _).sub (hu t)) (hd t t.2)).2 (hα.2 t) (hα'.2 t) ha hb hab
  have h2 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  simp only [cutoffValue, smul_eq_mul]
  have h3 : a * (∫ x in (0 : ℝ)..w, u 0 x) + b * (∫ x in (0 : ℝ)..w, u 0 x) =
      ∫ x in (0 : ℝ)..w, u 0 x := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Best responses maximize `cutoffValue`**: with `V(x)` the highest payoff at `x`, a vector of
cutoffs is a best response iff its value is at least `∫₀ʷ V`. -/
theorem isCutoffReply_iff (hu : ∀ t, Continuous (u t)) (hw : 0 ≤ w) {V : ℝ → ℝ}
    (hVc : Continuous V) (hV : ∀ x, ∀ t ≤ T, u t x ≤ V x) (hV' : ∀ x, ∃ t ≤ T, V x = u t x)
    (α : Fin T → ℝ) :
    IsCutoffReply T w u α ↔
      α ∈ cutoffs T w ∧ ∫ x in (0 : ℝ)..w, V x ≤ cutoffValue T w u α := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    obtain ⟨h1, h2⟩ := cutoff_integral hu h.1 hw
    rw [← h2]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hw (hVc.intervalIntegrable _ _) h1
      fun x hx => ?_
    obtain ⟨t, ht, hVt⟩ := hV' x
    rw [hVt]
    exact h.2 x ⟨hx.1, hx.2.le⟩ t ht
  · rintro ⟨hα, h⟩
    obtain ⟨h1, h2⟩ := cutoff_integral hu hα hw
    rw [← h2, ← sub_nonpos, ← intervalIntegral.integral_sub (hVc.intervalIntegrable _ _) h1,
      intervalIntegral.integral_of_le hw] at h
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 w)] fun x => V x - u (bidIndex α x) x :=
      Eventually.of_forall fun x => sub_nonneg.2 (hV x _ (bidIndex_le α x))
    have hint := (((hVc.intervalIntegrable (μ := volume) 0 w).sub h1)).1
    have h3 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1
      (le_antisymm h (integral_nonneg_of_ae hnn))
    refine isCutoffReply_of_ae hu hα ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h3] with x hx hxw t ht
    have := hx hxw
    simp only [Pi.zero_apply] at this
    linarith [hV x t ht]

/-- The highest payoff is a continuous function of the value. -/
theorem exists_value (T : ℕ) (hu : ∀ t, Continuous (u t)) :
    ∃ V : ℝ → ℝ, Continuous V ∧ (∀ x, ∀ t ≤ T, u t x ≤ V x) ∧ ∀ x, ∃ t ≤ T, V x = u t x := by
  have hne : (Finset.range (T + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨fun x => (Finset.range (T + 1)).sup' hne fun t => u t x,
    Continuous.finset_sup'_apply hne fun t _ => hu t, fun x t ht => ?_, fun x => ?_⟩
  · exact Finset.le_sup' (fun t => u t x) (Finset.mem_range.2 (Nat.lt_succ_iff.2 ht))
  · obtain ⟨t, ht, h⟩ := Finset.exists_mem_eq_sup' hne fun t => u t x
    exact ⟨t, Nat.lt_succ_iff.1 (Finset.mem_range.1 ht), h⟩

/-- **p. 302** (Krishna): the set of best-response vectors of cutoffs is convex, if the gain from a
higher action does not decrease with the value. -/
theorem convex_isCutoffReply (hu : ∀ t, Continuous (u t)) (hw : 0 ≤ w)
    (hd : ∀ t < T, MonotoneOn (fun x => u (t + 1) x - u t x) (Set.Icc 0 w)) :
    Convex ℝ {α | IsCutoffReply T w u α} := by
  obtain ⟨V, hVc, hV, hV'⟩ := exists_value T hu
  simp only [isCutoffReply_iff hu hw hVc hV hV']
  exact (concaveOn_cutoffValue hu hd).convex_ge _

/-! ### Closed graph -/

/-- **p. 302** (Krishna): best responses have a closed graph. If the vectors `α_n → α` are best
responses for payoffs that converge at each value, then `α` is one for the limiting payoffs. -/
theorem IsCutoffReply.of_tendsto {κ : Type*} {l : Filter κ} [l.NeBot] {v : κ → ℕ → ℝ → ℝ}
    {a : κ → Fin T → ℝ} {α : Fin T → ℝ} (hu : ∀ t, Continuous (u t))
    (hv : ∀ t ≤ T, ∀ x ∈ Set.Ioc 0 w, Tendsto (fun n => v n t x) l (𝓝 (u t x)))
    (ha : Tendsto a l (𝓝 α)) (h : ∀ᶠ n in l, IsCutoffReply T w (v n) (a n)) :
    IsCutoffReply T w u α := by
  have hα : α ∈ cutoffs T w := (isClosed_cutoffs w).mem_of_tendsto ha (h.mono fun n hn => hn.1)
  refine isCutoffReply_of_forall hu hα fun x hx hr t ht => ?_
  refine le_of_tendsto_of_tendsto (hv t ht x hx) (hv _ (bidIndex_le α x) x hx) ?_
  filter_upwards [h, ha.eventually (eventually_bidIndex_eq α hr)] with n hn hn'
  rw [← hn']
  exact hn.2 x hx t ht

/-! ### Fixed points -/

/-- **Kakutani's fixed point theorem** (Krishna, pp. 302-303): a correspondence from a nonempty,
compact and convex set `Z` to its nonempty subsets that is convex valued and has a closed graph has
a fixed point. Here `Z` is a subset of a normed space, and the closed graph is stated for
sequences. -/
theorem kakutani_fixed_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : Set E}
    (hne : Z.Nonempty) (hc : IsCompact Z) (hconv : Convex ℝ Z) {G : E → Set E}
    (hGZ : ∀ z ∈ Z, G z ⊆ Z) (hGne : ∀ z ∈ Z, (G z).Nonempty)
    (hGconv : ∀ z ∈ Z, Convex ℝ (G z))
    (hgraph : ∀ (y z : ℕ → E) (y₀ z₀ : E), (∀ n, z n ∈ Z) → Tendsto y atTop (𝓝 y₀) →
      Tendsto z atTop (𝓝 z₀) → (∀ n, y n ∈ G (z n)) → y₀ ∈ G z₀) : ∃ z ∈ Z, z ∈ G z := by
  refine LeanEconomics.FixedPoint.kakutani hc hconv hne hGne hGconv hGZ ?_
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  have h1 := (continuous_fst.tendsto q).comp hq
  have h2 := (continuous_snd.tendsto q).comp hq
  exact ⟨hc.isClosed.mem_of_tendsto h1 (Eventually.of_forall fun n => (hp n).1),
    hgraph _ _ _ _ (fun n => (hp n).1) h2 h1 fun n => (hp n).2⟩

variable {ι : Type*}

/-- The profiles of cutoff vectors, the book's `Z = ×_i [0, ω_i]^T` (p. 303) restricted to
nondecreasing vectors. -/
def cutoffProfiles (T : ℕ) (w : ι → ℝ) : Set (ι → Fin T → ℝ) :=
  Set.univ.pi fun i => cutoffs T (w i)

/-- **p. 303** (Krishna): a fixed point of the best-response correspondence. The payoff of player
`i` from the action `t` at the value `x` is `U α i t x` if the others use the cutoffs in `α`. It is
continuous in `x`, and in `α` at each `x`; best responses exist and form a convex set. -/
theorem exists_cutoff_equilibrium [Finite ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {U : (ι → Fin T → ℝ) → ι → ℕ → ℝ → ℝ} (hU : ∀ α i t, Continuous (U α i t))
    (hUα : ∀ α ∈ cutoffProfiles T w, ∀ i, ∀ t ≤ T, ∀ x ∈ Set.Ioc 0 (w i),
      Tendsto (fun α' => U α' i t x) (𝓝[cutoffProfiles T w] α) (𝓝 (U α i t x)))
    (hne : ∀ α ∈ cutoffProfiles T w, ∀ i, ∃ a, IsCutoffReply T (w i) (U α i) a)
    (hconv : ∀ α ∈ cutoffProfiles T w, ∀ i, Convex ℝ {a | IsCutoffReply T (w i) (U α i) a}) :
    ∃ α ∈ cutoffProfiles T w, ∀ i, IsCutoffReply T (w i) (U α i) (α i) := by
  have := Fintype.ofFinite ι
  have hcomp : IsCompact (cutoffProfiles T w) := isCompact_univ_pi fun i => isCompact_cutoffs (w i)
  suffices hgraph : ∀ (y z : ℕ → ι → Fin T → ℝ) (y₀ z₀ : ι → Fin T → ℝ),
      (∀ n, z n ∈ cutoffProfiles T w) → Tendsto y atTop (𝓝 y₀) → Tendsto z atTop (𝓝 z₀) →
      (∀ n, y n ∈ Set.univ.pi fun i => {a | IsCutoffReply T (w i) (U (z n) i) a}) →
      y₀ ∈ Set.univ.pi fun i => {a | IsCutoffReply T (w i) (U z₀ i) a} by
    obtain ⟨α, hα, h⟩ := kakutani_fixed_point (Z := cutoffProfiles T w)
      (G := fun α => Set.univ.pi fun i => {a | IsCutoffReply T (w i) (U α i) a})
      (Set.univ_pi_nonempty_iff.2 fun i => cutoffs_nonempty (hw i)) hcomp
      (convex_pi fun i _ => convex_cutoffs (w i))
      (fun α _ a ha i hi => (ha i hi).1)
      (fun α hα => Set.univ_pi_nonempty_iff.2 fun i => hne α hα i)
      (fun α hα => convex_pi fun i _ => hconv α hα i) hgraph
    exact ⟨α, hα, fun i => h i (Set.mem_univ i)⟩
  intro y z y₀ z₀ hz hy hz' hyz i _
  have hz₀ : z₀ ∈ cutoffProfiles T w :=
    hcomp.isClosed.mem_of_tendsto hz' (Eventually.of_forall hz)
  have hz'' : Tendsto z atTop (𝓝[cutoffProfiles T w] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hz', Eventually.of_forall hz⟩
  exact IsCutoffReply.of_tendsto (hU z₀ i) (fun t ht x hx => (hUα z₀ hz₀ i t ht x hx).comp hz'')
    ((continuous_apply i).continuousAt.tendsto.comp hy)
    (Eventually.of_forall fun n => hyz n i (Set.mem_univ i))

/-- An equilibrium in nondecreasing step functions exists if the gain from a higher action does not
decrease with the value. -/
theorem exists_cutoff_equilibrium_of_differences [Finite ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {U : (ι → Fin T → ℝ) → ι → ℕ → ℝ → ℝ} (hU : ∀ α i t, Continuous (U α i t))
    (hUα : ∀ α ∈ cutoffProfiles T w, ∀ i, ∀ t ≤ T, ∀ x ∈ Set.Ioc 0 (w i),
      Tendsto (fun α' => U α' i t x) (𝓝[cutoffProfiles T w] α) (𝓝 (U α i t x)))
    (hd : ∀ α ∈ cutoffProfiles T w, ∀ i, ∀ t < T,
      MonotoneOn (fun x => U α i (t + 1) x - U α i t x) (Set.Icc 0 (w i))) :
    ∃ α ∈ cutoffProfiles T w, ∀ i, IsCutoffReply T (w i) (U α i) (α i) :=
  exists_cutoff_equilibrium hw hU hUα
    (fun α hα i => exists_isCutoffReply_of_differences (hw i) (hU α i) (hd α hα i))
    fun α hα i => convex_isCutoffReply (hU α i) (hw i) (hd α hα i)

/-! ### Lemma G.1 is all that is needed -/

/-- If higher values have higher best responses, in the sense of the conclusion of Lemma G.1, there
is at most one best-response vector of cutoffs. -/
theorem isCutoffReply_unique
    (hm : ∀ x ∈ Set.Ioc 0 w, ∀ y ∈ Set.Ioc 0 w, x < y → ∀ s ≤ T, ∀ t ≤ T,
      (∀ r ≤ T, u r x ≤ u s x) → (∀ r ≤ T, u r y ≤ u t y) → s ≤ t)
    {α α' : Fin T → ℝ} (h : IsCutoffReply T w u α) (h' : IsCutoffReply T w u α') : α = α' := by
  have key : ∀ {α α' : Fin T → ℝ}, IsCutoffReply T w u α → IsCutoffReply T w u α' →
      ∀ t, α' t ≤ α t := by
    intro α α' h h' t
    by_contra! hlt
    obtain ⟨x, hx1, hx2⟩ := exists_between hlt
    obtain ⟨y, hy1, hy2⟩ := exists_between hx2
    have hx : x ∈ Set.Ioc 0 w := ⟨(h.1.2 t).1.trans_lt hx1, hx2.le.trans (h'.1.2 t).2⟩
    have hy : y ∈ Set.Ioc 0 w := ⟨hx.1.trans hy1, hy2.le.trans (h'.1.2 t).2⟩
    have h1 := (lt_bidIndex_iff h.1.1 x t).2 hx1
    have h2 := mt (lt_bidIndex_iff h'.1.1 y t).1 (not_lt.2 hy2.le)
    exact h2 (h1.trans_le (hm x hx y hy hy1 _ (bidIndex_le _ _) _ (bidIndex_le _ _)
      (h.2 x hx) (h'.2 y hy)))
  exact funext fun t => le_antisymm (key h' h t) (key h h' t)

/-- **Notes on Appendix G** (Krishna, p. 303; Athey, 2001): as long as the conclusion of Lemma G.1
holds, the argument for Proposition G.1 applies, and there is an equilibrium in nondecreasing step
functions, whatever the payoffs. -/
theorem claim_G_n [Finite ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {U : (ι → Fin T → ℝ) → ι → ℕ → ℝ → ℝ} (hU : ∀ α i t, Continuous (U α i t))
    (hUα : ∀ α ∈ cutoffProfiles T w, ∀ i, ∀ t ≤ T, ∀ x ∈ Set.Ioc 0 (w i),
      Tendsto (fun α' => U α' i t x) (𝓝[cutoffProfiles T w] α) (𝓝 (U α i t x)))
    (hm : ∀ α ∈ cutoffProfiles T w, ∀ i, ∀ x ∈ Set.Ioc 0 (w i), ∀ y ∈ Set.Ioc 0 (w i), x < y →
      ∀ s ≤ T, ∀ t ≤ T, (∀ r ≤ T, U α i r x ≤ U α i s x) → (∀ r ≤ T, U α i r y ≤ U α i t y) →
        s ≤ t) :
    ∃ α ∈ cutoffProfiles T w, ∀ i, IsCutoffReply T (w i) (U α i) (α i) := by
  refine exists_cutoff_equilibrium hw hU hUα (fun α hα i => ?_) fun α hα i => ?_
  · obtain ⟨g, hg⟩ := exists_greatest_reply T (U α i)
    refine exists_isCutoffReply (hw i) (hU α i) (g := g) (fun x hx y hy hxy => ?_)
      (fun x _ => (hg x).1) fun x _ => (hg x).2.1
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hm α hα i x hx y hy hlt _ (hg x).1 _ (hg y).1 (hg x).2.1 (hg y).2.1
  · exact Set.Subsingleton.convex fun a ha b hb => isCutoffReply_unique (hm α hα i) ha hb

end Krishna.EquilibriumExistence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first-price auction with discrete bids

Krishna, *Auction Theory*, Appendix G, pp. 299-302. The bidders have independent private values with
any laws `μ_j`, and only the bids `b^t = (t / T) ω`, `t = 0, …, T`, are allowed.

* `bidLevel ω T t = b^t`, `gridBids ω T = B^T`, `IsDiscreteEq`: a Bayesian-Nash equilibrium when
  all bids, including those of a deviating bidder, are restricted to a set `B`.
* The book's `H_i(b)` is `winChance 0 μ β i b`, the probability of winning with the bid `b`.
  `equation_G_1` is its formula. In the book's formula the number `k` of other bidders who make the
  same bid is a random variable outside of the probability. The second term is a sum over the values
  of `k`, and no fixed number `k` would do (`equation_G_1_printed_false`).
* `bestBids`: the set `BR_i(x)` of (G.2).
* `lemma_G_1`: higher values have higher best responses, provided that the lowest bid `0` wins with
  positive probability. Without this condition the lemma is false (`lemma_G_1_printed_false`): if
  the bids `0` and `b¹` never win, both are best responses at all low values. The same condition is
  needed for best responses to be nondecreasing (`claim_G_e`, `claim_G_e_printed_false`).
* `equation_G_4`: a nondecreasing strategy is represented by its cutoffs, and the bids at the
  cutoffs do not affect any winning probability (`claim_G_d`). The bid at a cutoff is one of
  the two neighbouring bids only if no cutoffs coincide there (`claim_G_cutoff`).
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Allowed bids -/

/-- Krishna, p. 300: the bid `b^t = (t / T) ω`. -/
noncomputable def bidLevel (ω : ℝ) (T t : ℕ) : ℝ := t / T * ω

/-- Krishna, p. 300: the finite set `B^T` of allowed bids. -/
def gridBids (ω : ℝ) (T : ℕ) : Set ℝ := {b | ∃ t ≤ T, b = bidLevel ω T t}

theorem bidLevel_zero (ω : ℝ) (T : ℕ) : bidLevel ω T 0 = 0 := by simp [bidLevel]

theorem bidLevel_mono {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) : Monotone (bidLevel ω T) := fun s t h => by
  unfold bidLevel
  have : (s : ℝ) ≤ t := by exact_mod_cast h
  gcongr

theorem bidLevel_strictMono {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) :
    StrictMono (bidLevel ω T) := fun s t h => by
  unfold bidLevel
  have : (s : ℝ) < t := by exact_mod_cast h
  have : (0 : ℝ) < T := by exact_mod_cast hT
  gcongr

theorem bidLevel_nonneg {ω : ℝ} (hω : 0 ≤ ω) (T t : ℕ) : 0 ≤ bidLevel ω T t := by
  unfold bidLevel; positivity

theorem zero_mem_gridBids (ω : ℝ) (T : ℕ) : 0 ∈ gridBids ω T :=
  ⟨0, Nat.zero_le _, (bidLevel_zero ω T).symm⟩

theorem gridBids_nonneg {ω : ℝ} (hω : 0 ≤ ω) {T : ℕ} {b : ℝ} (hb : b ∈ gridBids ω T) : 0 ≤ b := by
  obtain ⟨t, -, rfl⟩ := hb
  exact bidLevel_nonneg hω T t

/-- The grid has a bid in every interval of length `ω / T` in `[0, ω]`. -/
theorem exists_gridBid {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) {b : ℝ} (hb : b ∈ Set.Icc 0 ω) :
    ∃ c ∈ gridBids ω T, b ≤ c ∧ c ≤ b + ω / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h0 : 0 ≤ b / ω * T := by have := hb.1; positivity
  refine ⟨bidLevel ω T ⌈b / ω * T⌉₊, ⟨_, ?_, rfl⟩, ?_, ?_⟩
  · rw [Nat.ceil_le]
    have : b / ω ≤ 1 := (div_le_one hω).2 hb.2
    nlinarith
  · have h1 := Nat.le_ceil (b / ω * T)
    calc b = b / ω * T / T * ω := by field_simp
      _ ≤ _ := by unfold bidLevel; gcongr
  · have h1 := (Nat.ceil_lt_add_one h0).le
    calc bidLevel ω T ⌈b / ω * T⌉₊ ≤ (b / ω * T + 1) / T * ω := by unfold bidLevel; gcongr
      _ = b + ω / T := by field_simp

/-! ### The probability of winning -/

/-- A higher bid wins with a higher probability, whatever the others bid. -/
theorem winProb_update_mono (a : ι → ℝ) (i : ι) :
    Monotone fun b => winProb 0 (Function.update a i b) i := by
  intro b c hbc
  rcases hbc.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases h : i ∈ winners 0 (Function.update a i b)
  · obtain ⟨h0, h1⟩ := mem_winners.1 h
    rw [Function.update_self] at h0
    have h2 : winProb 0 (Function.update a i c) i = 1 := by
      refine winProb_of_forall_lt (by rw [Function.update_self]; exact h0.trans hbc) fun j hj => ?_
      have := h1 j
      rw [Function.update_self, Function.update_of_ne hj] at this
      rw [Function.update_self, Function.update_of_ne hj]
      exact this.trans_lt hlt
    simp only [h2]
    exact winProb_le_one _ _ _
  · simp only [winProb_of_notMem h]
    exact winProb_nonneg _ _ _

variable {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ}

theorem integrable_winProb (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    Integrable (fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i b) i)
      (Measure.pi μ) :=
  Integrable.of_bound ((measurable_winProb _ i).comp_aemeasurable
    (aemeasurable_bids hβ i b)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact winProb_le_one _ _ _)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem winChance_nonneg (i : ι) (b : ℝ) : 0 ≤ winChance 0 μ β i b :=
  integral_nonneg fun _ => winProb_nonneg _ _ _

theorem winChance_le_one (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    winChance 0 μ β i b ≤ 1 := by
  have h := integral_mono (integrable_winProb hβ i b) (integrable_const (1 : ℝ))
    fun _ => winProb_le_one _ _ _
  simpa [winChance] using h

/-- **p. 300** (Krishna): the probability `H_i` of winning is a nondecreasing function of the bid,
for any strategies of the others and any laws of the values, ties included. -/
theorem claim_G_b (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) :
    Monotone (winChance 0 μ β i) := fun _ _ hbc =>
  integral_mono (integrable_winProb hβ i _) (integrable_winProb hβ i _) fun _ =>
    winProb_update_mono _ i hbc

/-- Changing the strategies with probability zero does not change the chances of winning. -/
theorem winChance_congr {β' : ι → ℝ → ℝ} (h : ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t) (i : ι)
    (b : ℝ) : winChance 0 μ β i b = winChance 0 μ β' i b := by
  have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) = β' j (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (h j)
  refine integral_congr_ae (hall.mono fun y hy => ?_)
  simp only [hy]

/-- The number of other bidders who bid exactly `c`: the book's `k` (p. 300). -/
noncomputable def rivalsAt (a : ι → ℝ) (i : ι) (c : ℝ) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ a j = c).card

theorem winProb_eq_inv_rivalsAt [Nontrivial ι] {a : ι → ℝ} {i : ι} {c : ℝ} (hc : 0 ≤ c)
    (h : highestRival a i = c) :
    winProb 0 (Function.update a i c) i = 1 / ((rivalsAt a i c : ℝ) + 1) := by
  have hle : ∀ j, j ≠ i → a j ≤ c := (highestRival_le_iff a i c).1 h.le
  have hw : winners 0 (Function.update a i c) =
      insert i (Finset.univ.filter fun j => j ≠ i ∧ a j = c) := by
    ext j
    rw [mem_winners, Finset.mem_insert, Finset.mem_filter]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hc, true_and, true_or, iff_true]
      intro k
      by_cases hk : k = j
      · rw [hk, Function.update_self]
      · rw [Function.update_of_ne hk]; exact hle k hk
    · simp only [hj, Function.update_of_ne hj, false_or, Finset.mem_univ, true_and,
        not_false_eq_true, ne_eq]
      constructor
      · intro h1
        have := h1.2 i
        rw [Function.update_self] at this
        exact le_antisymm (hle j hj) this
      · intro h1
        refine ⟨h1 ▸ hc, fun k => ?_⟩
        by_cases hk : k = i
        · rw [hk, Function.update_self, h1]
        · rw [Function.update_of_ne hk, h1]; exact hle k hk
  rw [winProb_of_mem (by rw [hw]; exact Finset.mem_insert_self _ _), hw,
    Finset.card_insert_of_notMem (by simp), rivalsAt, one_div]
  push_cast
  rfl

theorem rivalsAt_mem [Nontrivial ι] {a : ι → ℝ} {i : ι} {c : ℝ} (h : highestRival a i = c) :
    rivalsAt a i c ∈ Finset.Icc 1 (Fintype.card ι - 1) := by
  rw [Finset.mem_Icc]
  constructor
  · obtain ⟨j, hj, h1⟩ := exists_highestRival_eq a i
    exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj, h1 ▸ h⟩⟩
  · have h1 : (Finset.univ.filter fun j => j ≠ i ∧ a j = c) ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hj).2.1, Finset.mem_univ j⟩
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h2

theorem measurable_rivalsAt (i : ι) (c : ℝ) : Measurable fun a : ι → ℝ => rivalsAt a i c := by
  have : (fun a : ι → ℝ => rivalsAt a i c) =
      fun a => ∑ j, if j ≠ i ∧ a j = c then 1 else 0 := by
    funext a; simp [rivalsAt]
  rw [this]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  by_cases hj : j = i
  · simp [hj]
  · simpa [hj] using measurableSet_eq_fun (measurable_pi_apply j) measurable_const

omit [DecidableEq ι] in
/-- The vector of bids is a measurable function of the values. -/
theorem aemeasurable_allBids (hβ : ∀ j, AEMeasurable (β j) (μ j)) :
    AEMeasurable (fun y : ι → ℝ => (fun j => β j (y j) : ι → ℝ)) (Measure.pi μ) :=
  aemeasurable_pi_iff.2 fun j =>
    (hβ j).comp_quasiMeasurePreserving (measurePreserving_eval μ j).quasiMeasurePreserving

/-- **(G.1)** (Krishna, p. 300): the probability that bidder `i` wins with the bid `b^t`, if the
others make bids in `B^T`. He wins for sure if the highest competing bid is at most `b^{t-1}`, and
with probability `1 / (k + 1)` if it is `b^t` and exactly `k` others bid `b^t`. The number `k` is
random, so the second term is a sum over its values `1, …, N - 1`. For `t = 0` the bid
`b^{-1} = -ω / T` stands for a bid that nobody makes. -/
theorem equation_G_1 [Nontrivial ι] {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T)
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (hB : ∀ j, ∀ᵐ x ∂(μ j), β j x ∈ gridBids ω T)
    (i : ι) (t : ℕ) :
    winChance 0 μ β i (bidLevel ω T t) =
      (Measure.pi μ).real
          {y | highestRival (fun j => β j (y j)) i ≤ ((t : ℝ) - 1) / T * ω} +
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι - 1), 1 / ((k : ℝ) + 1) *
          (Measure.pi μ).real {y | highestRival (fun j => β j (y j)) i = bidLevel ω T t ∧
            rivalsAt (fun j => β j (y j)) i (bidLevel ω T t) = k} := by
  set c := bidLevel ω T t with hc
  have hc0 : 0 ≤ c := bidLevel_nonneg hω.le T t
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hbids := aemeasurable_allBids hβ
  set P : Set (ι → ℝ) := {y | highestRival (fun j => β j (y j)) i ≤ ((t : ℝ) - 1) / T * ω}
  set Q : ℕ → Set (ι → ℝ) := fun k => {y | highestRival (fun j => β j (y j)) i = c ∧
    rivalsAt (fun j => β j (y j)) i c = k} with hQ
  have hP : NullMeasurableSet P (Measure.pi μ) :=
    hbids.nullMeasurableSet_preimage (s := {a | highestRival a i ≤ ((t : ℝ) - 1) / T * ω})
      (measurableSet_le (measurable_highestRival i) measurable_const)
  have hQm : ∀ k, NullMeasurableSet (Q k) (Measure.pi μ) := fun k =>
    hbids.nullMeasurableSet_preimage (s := {a | highestRival a i = c ∧ rivalsAt a i c = k})
      ((measurableSet_eq_fun (measurable_highestRival i) measurable_const).inter
        (measurableSet_eq_fun (measurable_rivalsAt i c) measurable_const))
  have hae : (fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i c) i) =ᵐ[
      Measure.pi μ] fun y => P.indicator (fun _ => (1 : ℝ)) y +
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι - 1),
          (Q k).indicator (fun _ => 1 / ((k : ℝ) + 1)) y := by
    have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) ∈ gridBids ω T :=
      ae_all_iff.2 fun j => ae_pi_of_ae (hB j)
    filter_upwards [hall] with y hy
    set a : ι → ℝ := fun j => β j (y j) with ha
    obtain ⟨j₀, hj₀, hj₀'⟩ := exists_highestRival_eq a i
    obtain ⟨s, -, hs⟩ := hy j₀
    have hs' : highestRival a i = bidLevel ω T s := hj₀'.trans hs
    have hsmall : highestRival a i ≤ ((t : ℝ) - 1) / T * ω ↔ s < t := by
      rw [hs', bidLevel, mul_le_mul_iff_left₀ hω, div_le_div_iff_of_pos_right hT',
        le_sub_iff_add_le]
      exact_mod_cast Nat.succ_le_iff
    have hQi : ∀ k, y ∈ Q k ↔ highestRival a i = c ∧ rivalsAt a i c = k := fun k => Iff.rfl
    have hPi : y ∈ P ↔ s < t := hsmall
    simp only [Set.indicator_apply, hPi, hQi]
    rcases lt_trichotomy s t with h | h | h
    · have h1 : highestRival a i < c := by rw [hs']; exact bidLevel_strictMono hω hT h
      rw [winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
        rw [Function.update_self, Function.update_of_ne hj]
        exact (highestRival_lt_iff a i c).1 h1 j hj]
      simp [h, h1.ne]
    · have h1 : highestRival a i = c := by rw [hs', h]
      rw [winProb_eq_inv_rivalsAt hc0 h1]
      simp only [h, lt_irrefl, ite_false, h1, true_and, zero_add]
      rw [Finset.sum_ite_eq, ite_eq_left (rivalsAt_mem h1)]
    · have h1 : c < highestRival a i := by rw [hs']; exact bidLevel_strictMono hω hT h
      rw [winProb_of_lt (j := j₀) (by
        rw [Function.update_self, Function.update_of_ne hj₀, ← hj₀']; exact h1)]
      simp [not_lt.2 h.le, h1.ne']
  have hint : ∀ k ∈ Finset.Icc 1 (Fintype.card ι - 1),
      Integrable ((Q k).indicator fun _ => 1 / ((k : ℝ) + 1)) (Measure.pi μ) := fun k _ =>
    (integrable_const _).indicator₀ (hQm k)
  unfold winChance
  rw [integral_congr_ae hae, integral_add ((integrable_const _).indicator₀ hP)
    (integrable_finsetSum _ hint), integral_finsetSum _ hint, integral_indicator₀ hP,
    setIntegral_const, smul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator₀ (hQm k), setIntegral_const, smul_eq_mul, mul_comm]

/-- **(G.1) is false if `k` is read as a number** (Krishna, p. 300). Three bidders have values
distributed uniformly on `[0, 1]`, and the bids `0` and `1` are allowed. Everybody bids `0` for
values up to `1/2` and `1` for higher values. Then the bid `1` wins with probability `7/12`, and
there is no `k` for which this is `1/4 + 3/4 × 1 / (k + 1)`. -/
theorem equation_G_1_printed_false :
    ∃ (D : ValueDist) (β : Fin 3 → ℝ → ℝ), (∀ j x, β j x ∈ gridBids 1 1) ∧ ∀ k : ℕ,
      winChance 0 (fun _ => D.law) β 0 (bidLevel 1 1 1) ≠
        (Measure.pi fun _ : Fin 3 => D.law).real
            {y | highestRival (fun j => β j (y j)) 0 ≤ bidLevel 1 1 0} +
          1 / ((k : ℝ) + 1) * (Measure.pi fun _ : Fin 3 => D.law).real
            {y | highestRival (fun j => β j (y j)) 0 = bidLevel 1 1 1} := by
  set D := ValueDist.uniformDist 1 one_pos with hD
  have hprob := D.isProbabilityMeasure_law
  set γ : ℝ → ℝ := fun x => if x ≤ 1 / 2 then 0 else 1 with hγ
  have hγm : Monotone γ := fun x y hxy => by
    simp only [hγ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | linarith
  have e0 : bidLevel 1 1 0 = 0 := bidLevel_zero 1 1
  have e1 : bidLevel 1 1 1 = 1 := by norm_num [bidLevel]
  have hgrid : ∀ x, γ x ∈ gridBids 1 1 := fun x => by
    by_cases h : x ≤ 1 / 2
    · exact ⟨0, by norm_num, by rw [e0]; exact ite_eq_left h⟩
    · exact ⟨1, le_rfl, by rw [e1]; exact ite_eq_right h⟩
  refine ⟨D, fun _ => γ, fun _ => hgrid, fun k => ?_⟩
  set P := Measure.pi fun _ : Fin 3 => D.law with hP
  have hL : D.law.real (Set.Iic (1 / 2)) = 1 / 2 := by
    rw [← D.F_eq_measureReal, hD, ValueDist.uniformDist_F one_pos ⟨by norm_num, by norm_num⟩]
    norm_num
  have hR : D.law.real (Set.Iic (1 / 2))ᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub measurableSet_Iic, hL]; norm_num
  have hbox : ∀ B : Set ℝ, P.real (Set.univ.pi fun j : Fin 3 => if j = 0 then Set.univ else B) =
      D.law.real B * D.law.real B := fun B => by
    rw [hP, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_three]
    simp [measureReal_def]
  have hlow : ∀ x, γ x ≤ 0 ↔ x ∈ Set.Iic (1 / 2 : ℝ) := fun x => by
    by_cases h : x ≤ 1 / 2
    · simp only [hγ, h, ite_true, le_refl, Set.mem_Iic]
    · simp only [hγ, h, ite_false, Set.mem_Iic, iff_false, not_le, zero_lt_one]
  have hhigh : ∀ x, γ x = 1 ↔ x ∈ (Set.Iic (1 / 2 : ℝ))ᶜ := fun x => by
    by_cases h : x ≤ 1 / 2
    · simp only [hγ, h, ite_true, Set.mem_compl_iff, Set.mem_Iic, not_true, iff_false]
      exact zero_ne_one
    · simp only [hγ, h, ite_false, Set.mem_compl_iff, Set.mem_Iic, not_false_eq_true]
  have h01 : ∀ y : Fin 3 → ℝ, highestRival (fun j => γ (y j)) 0 = 1 ↔
      ¬ highestRival (fun j => γ (y j)) 0 ≤ 0 := fun y => by
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun j => γ (y j)) 0
    rw [hj, hlow, hhigh]
    rfl
  have hA : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 ≤ 0} =
      Set.univ.pi fun j : Fin 3 => if j = 0 then Set.univ else Set.Iic (1 / 2) := by
    ext y
    simp only [Set.mem_ofPred_eq, highestRival_le_iff, Set.mem_univ_pi, hlow]
    refine forall_congr' fun j => ?_
    by_cases hj : j = 0 <;> simp [hj]
  have hAm : MeasurableSet (Set.univ.pi fun j : Fin 3 =>
      if j = 0 then Set.univ else Set.Iic (1 / 2 : ℝ)) := MeasurableSet.univ_pi fun j => by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iic
  have hBm : MeasurableSet (Set.univ.pi fun j : Fin 3 =>
      if j = 0 then Set.univ else (Set.Iic (1 / 2 : ℝ))ᶜ) := MeasurableSet.univ_pi fun j => by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iic.compl
  have pA : P.real {y | highestRival (fun j => γ (y j)) 0 ≤ 0} = 1 / 4 := by
    rw [hA, hbox, hL]; norm_num
  have pB : P.real {y | highestRival (fun j => γ (y j)) 0 = 1} = 3 / 4 := by
    have : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1} =
        {y | highestRival (fun j => γ (y j)) 0 ≤ 0}ᶜ := by ext y; exact h01 y
    rw [this, hA, probReal_compl_eq_one_sub hAm, ← hA, pA]
    norm_num
  have hC : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1 ∧
      rivalsAt (fun j => γ (y j)) 0 1 = 2} =
      Set.univ.pi fun j : Fin 3 => if j = 0 then Set.univ else (Set.Iic (1 / 2))ᶜ := by
    ext y
    have hcard : (Finset.univ.erase (0 : Fin 3)).card = 2 := by simp
    have hsub : (Finset.univ.filter fun j : Fin 3 => j ≠ 0 ∧ γ (y j) = 1) ⊆
        Finset.univ.erase 0 := fun j hj =>
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hj).2.1, Finset.mem_univ j⟩
    constructor
    · rintro ⟨-, h2⟩ j -
      have h3 := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact h2.ge)
      by_cases hj : j = 0
      · simp [hj]
      · have : j ∈ Finset.univ.erase (0 : Fin 3) := Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
        rw [← h3, Finset.mem_filter] at this
        simp only [hj, ite_false]
        exact (hhigh _).1 this.2.2
    · intro h
      have h1 : ∀ j : Fin 3, j ≠ 0 → γ (y j) = 1 := fun j hj => (hhigh _).2 (by
        have := h j (Set.mem_univ j)
        simpa only [hj, ite_false] using this)
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj, hj'⟩ := exists_highestRival_eq (fun j => γ (y j)) 0
        rw [hj']
        exact h1 j hj
      · have h3 : (Finset.univ.filter fun j : Fin 3 => j ≠ 0 ∧ γ (y j) = 1) =
            Finset.univ.erase 0 := hsub.antisymm fun j hj =>
          Finset.mem_filter.2 ⟨Finset.mem_univ j, Finset.ne_of_mem_erase hj,
            h1 j (Finset.ne_of_mem_erase hj)⟩
        exact (congrArg Finset.card h3).trans hcard
  have pC : P.real {y | highestRival (fun j => γ (y j)) 0 = 1 ∧
      rivalsAt (fun j => γ (y j)) 0 1 = 2} = 1 / 4 := by
    rw [hC, hbox, hR]; norm_num
  have pD : P.real {y | highestRival (fun j => γ (y j)) 0 = 1 ∧
      rivalsAt (fun j => γ (y j)) 0 1 = 1} = 1 / 2 := by
    have hun : {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1} =
        {y | highestRival (fun j => γ (y j)) 0 = 1 ∧ rivalsAt (fun j => γ (y j)) 0 1 = 1} ∪
        {y | highestRival (fun j => γ (y j)) 0 = 1 ∧ rivalsAt (fun j => γ (y j)) 0 1 = 2} := by
      ext y
      constructor
      · intro hy
        have h2 := rivalsAt_mem (i := (0 : Fin 3)) hy
        rw [Finset.mem_Icc, Fintype.card_fin] at h2
        rcases (show rivalsAt (fun j => γ (y j)) 0 1 = 1 ∨ rivalsAt (fun j => γ (y j)) 0 1 = 2 by
          omega) with h3 | h3
        · exact Or.inl ⟨hy, h3⟩
        · exact Or.inr ⟨hy, h3⟩
      · rintro (hy | hy) <;> exact hy.1
    have hd : Disjoint
        {y : Fin 3 → ℝ | highestRival (fun j => γ (y j)) 0 = 1 ∧
          rivalsAt (fun j => γ (y j)) 0 1 = 1}
        {y | highestRival (fun j => γ (y j)) 0 = 1 ∧ rivalsAt (fun j => γ (y j)) 0 1 = 2} :=
      Set.disjoint_left.2 fun y h1 h2 => by
        have := h1.2.symm.trans h2.2
        omega
    have h3 := measureReal_union (μ := P) hd (by rw [hC]; exact hBm)
    rw [← hun, pB, pC] at h3
    linarith
  have hH : winChance 0 (fun _ : Fin 3 => D.law) (fun _ => γ) 0 (bidLevel 1 1 1) = 7 / 12 := by
    rw [equation_G_1 one_pos one_pos (fun _ => hγm.measurable.aemeasurable)
      (fun _ => Eventually.of_forall hgrid) 0 1]
    have hI : Finset.Icc 1 (Fintype.card (Fin 3) - 1) = {1, 2} := by decide
    have hz : (((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ) * 1 = 0 := by norm_num
    rw [hI, Finset.sum_pair (by norm_num), hz, e1, pA, pD, pC]
    norm_num
  rw [hH, e0, e1, pA, pB]
  intro h
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  field_simp at h
  have h' : 4 * k = 5 := by
    have : (4 : ℝ) * k = 5 := by linarith
    exact_mod_cast this
  omega

/-! ### Best responses -/

/-- **(G.2)** (Krishna, p. 300): the set `BR_i(x)` of best responses to the strategies `β_j`,
`j ≠ i`, at the value `x`, if the bids are restricted to `B`. -/
def bestBids (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (B : Set ℝ) (x : ℝ) : Set ℝ :=
  {b | b ∈ B ∧ ∀ c ∈ B, winChance 0 μ β i c * (x - c) ≤ winChance 0 μ β i b * (x - b)}

/-- **Equilibrium with restricted bids** (Krishna, pp. 300-301): the values are independent with
laws `μ_i`, all bids must lie in `B`, and at every value `x ∈ S_i` the bid `β_i(x)` is optimal among
the allowed bids when the others follow `β_j`. -/
def IsDiscreteEq (A : Format ι) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (S : ι → Set ℝ) (B : Set ℝ) (β : ι → ℝ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ S i, β i x ∈ B ∧ ∀ b ∈ B,
    (A.game (SignalStructure.indep μ)).interim β i x b ≤
      (A.game (SignalStructure.indep μ)).interim β i x (β i x)

/-- If all bids are allowed, this is the equilibrium of §4.3. -/
theorem isDiscreteEq_univ {A : Format ι} {S : ι → Set ℝ} :
    IsDiscreteEq A μ S Set.univ β ↔ IsAsymmetricEq A μ S β := by
  constructor
  · intro h i x hx b
    exact (h i x hx).2 b (Set.mem_univ b)
  · intro h i x hx
    exact ⟨Set.mem_univ _, fun b _ => h i x hx b⟩

/-- In the first-price auction an equilibrium consists of best responses in the sense of (G.2). -/
theorem isDiscreteEq_iff (hβ : ∀ j, AEMeasurable (β j) (μ j)) {S : ι → Set ℝ} {B : Set ℝ} :
    IsDiscreteEq (firstPrice ι 0) μ S B β ↔ ∀ i, ∀ x ∈ S i, β i x ∈ bestBids μ β i B x := by
  have h : ∀ i x b, ((firstPrice ι 0).game (SignalStructure.indep μ)).interim β i x b =
      winChance 0 μ β i b * (x - b) := fun i x b => by
    rw [Format.interim_eq_interimPayoff (firstPrice_isMeasurable 0) hβ, firstPrice_interimPayoff]
  simp only [IsDiscreteEq, bestBids, h, Set.mem_ofPred_eq]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **(G.3)** (Krishna, p. 301): optimality of `b'` at `x'`, rearranged. -/
theorem equation_G_3 {i : ι} {B : Set ℝ} {x' b' : ℝ} (hb' : b' ∈ B) :
    b' ∈ bestBids μ β i B x' ↔ ∀ b ∈ B,
      winChance 0 μ β i b' * b' - winChance 0 μ β i b * b ≤
        (winChance 0 μ β i b' - winChance 0 μ β i b) * x' := by
  constructor
  · intro h b hb
    linarith [h.2 b hb]
  · intro h
    exact ⟨hb', fun b hb => by linarith [h b hb]⟩

/-- **p. 301** (Krishna): a bid below a best response wins with a strictly lower probability. This
needs a positive chance of winning. -/
theorem claim_G_c (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {B : Set ℝ}
    (hpos : ∀ b ∈ B, 0 < winChance 0 μ β i b) {x' b' b : ℝ} (hb' : b' ∈ bestBids μ β i B x')
    (hb : b ∈ B) (hlt : b < b') : winChance 0 μ β i b < winChance 0 μ β i b' := by
  refine lt_of_le_of_ne (claim_G_b hβ i hlt.le) fun he => ?_
  have h1 := hb'.2 b hb
  rw [he] at h1
  nlinarith [hpos b' hb'.1]

/-- Higher values have higher best responses, if a positive profit is possible at the higher
value. -/
theorem bestBids_le (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {B : Set ℝ} {x' x'' b' b'' : ℝ}
    (hx : x' < x'') (hb' : b' ∈ bestBids μ β i B x') (hb'' : b'' ∈ bestBids μ β i B x'')
    (hpos : 0 < winChance 0 μ β i b'' * (x'' - b'')) : b' ≤ b'' := by
  by_contra! hlt
  have h1 := hb'.2 b'' hb''.1
  have h2 := hb''.2 b' hb'.1
  have h3 := claim_G_b hβ i hlt.le
  have h4 : winChance 0 μ β i b' = winChance 0 μ β i b'' := by nlinarith
  rw [h4] at h1
  have h5 : 0 < winChance 0 μ β i b'' := by
    refine lt_of_le_of_ne (winChance_nonneg i b'') fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  nlinarith

/-- **Lemma G.1** (Krishna, p. 301), corrected: if every allowed bid wins with positive probability,
then for `0 < x' < x''` every best response at `x''` is at least as large as every best response at
`x'`, that is, `min BR(x'') ≥ max BR(x')`. The smallest allowed bid is `0`; the condition is
`H_i(0) > 0`. -/
theorem lemma_G_1 (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {ω : ℝ} {T : ℕ}
    (hpos : 0 < winChance 0 μ β i 0) {x' x'' : ℝ} (hx' : 0 < x') (hx : x' < x'') :
    ∀ b' ∈ bestBids μ β i (gridBids ω T) x', ∀ b'' ∈ bestBids μ β i (gridBids ω T) x'',
      b' ≤ b'' := by
  intro b' hb' b'' hb''
  refine bestBids_le hβ hx hb' hb'' ?_
  have h1 := hb''.2 0 (zero_mem_gridBids ω T)
  have h2 : 0 < winChance 0 μ β i 0 * (x'' - 0) := by
    rw [sub_zero]; exact mul_pos hpos (hx'.trans hx)
  exact h2.trans_le h1

/-- **Lemma G.1 is false as printed** (Krishna, p. 301), which has no condition on `β_{-i}`. Two
bidders have values distributed uniformly on `[0, 1]`, the allowed bids are `0`, `1/2` and `1`, and
the other bidder always bids `1`. Then `0` and `1/2` never win, `1/2` is a best response at the
value `1/4`, and `0` is a best response at the value `1/2`. -/
theorem lemma_G_1_printed_false :
    ∃ (D : ValueDist) (β : Fin 2 → ℝ → ℝ), (∀ j, Monotone (β j)) ∧
      (∀ j x, β j x ∈ gridBids 1 2) ∧ ∃ b' ∈ bestBids (fun _ => D.law) β 0 (gridBids 1 2) (1 / 4),
        ∃ b'' ∈ bestBids (fun _ => D.law) β 0 (gridBids 1 2) (1 / 2), b'' < b' := by
  refine ⟨ValueDist.uniformDist 1 one_pos, fun _ _ => 1, fun _ => monotone_const, fun _ _ =>
    ⟨2, le_rfl, by norm_num [bidLevel]⟩, 1 / 2, ?_, 0, ?_, by norm_num⟩
  all_goals
    have := (ValueDist.uniformDist 1 one_pos).isProbabilityMeasure_law
    have hw : ∀ b : ℝ, 0 ≤ b → winChance 0 (fun _ : Fin 2 => (ValueDist.uniformDist 1 one_pos).law)
        (fun _ _ => 1) 0 b = if 1 < b then 1 else if 1 = b then 1 / 2 else 0 := fun b hb => by
      rw [winChance_two (fun _ => aemeasurable_const) 0 hb]
      rcases lt_trichotomy 1 b with h | h | h
      · simp [h, h.ne]
      · simp [← h]
      · simp [not_lt.2 h.le, h.ne']
  · refine ⟨⟨1, by norm_num, by norm_num [bidLevel]⟩, ?_⟩
    rintro c ⟨t, ht, rfl⟩
    rw [hw _ (bidLevel_nonneg zero_le_one 2 t), hw _ (by norm_num)]
    interval_cases t <;> norm_num [bidLevel]
  · refine ⟨⟨0, by norm_num, by norm_num [bidLevel]⟩, ?_⟩
    rintro c ⟨t, ht, rfl⟩
    rw [hw _ (bidLevel_nonneg zero_le_one 2 t), hw _ (by norm_num)]
    interval_cases t <;> norm_num [bidLevel]

/-- **p. 301** (Krishna): a strategy that is a best response at all values is nondecreasing. The
condition is that of `lemma_G_1`. -/
theorem claim_G_e (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {ω : ℝ} (hω : 0 ≤ ω)
    {T : ℕ} (hpos : 0 < winChance 0 μ β i 0) {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x)
    (h : ∀ x ∈ S, β i x ∈ bestBids μ β i (gridBids ω T) x) : MonotoneOn (β i) S := by
  intro x hx y hy hxy
  rcases (hS x hx).eq_or_lt with h0 | h0
  · have h1 := (h x hx).2 0 (zero_mem_gridBids ω T)
    have h2 := hpos.trans_le (claim_G_b hβ i (gridBids_nonneg hω (h x hx).1))
    rw [← h0] at h1 h2 ⊢
    have h3 : β i 0 ≤ 0 := by nlinarith
    exact h3.trans (gridBids_nonneg hω (h y hy).1)
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact lemma_G_1 hβ hpos h0 hlt _ (h x hx) _ (h y hy)

/-- **The monotonicity of best responses is false as printed** (Krishna, p. 301), without a positive
chance of winning. In the example of `lemma_G_1_printed_false` the bidder who bids `1/2` at the
value `1/4` and `0` at all other values makes a best response at every value. -/
theorem claim_G_e_printed_false :
    ∃ (D : ValueDist) (β : Fin 2 → ℝ → ℝ), D.ω = ((1 : ℝ) : EReal) ∧
      (∀ x, β 0 x ∈ gridBids 1 2) ∧ (∀ x, β 1 x ∈ gridBids 1 2) ∧
      (∀ x ∈ Set.Icc 0 1, β 0 x ∈ bestBids (fun _ => D.law) β 0 (gridBids 1 2) x) ∧
      ¬ MonotoneOn (β 0) (Set.Icc 0 1) := by
  set β : Fin 2 → ℝ → ℝ := ![fun x => if x = 1 / 4 then 1 / 2 else 0, fun _ => 1] with hβ
  have hm : ∀ j, Measurable (β j) := fun j => by
    fin_cases j
    · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
    · exact measurable_const
  have hprob := (ValueDist.uniformDist 1 one_pos).isProbabilityMeasure_law
  have h0 : (0 : ℝ) ∈ gridBids 1 2 := zero_mem_gridBids 1 2
  have h1 : (1 / 2 : ℝ) ∈ gridBids 1 2 := ⟨1, by norm_num, by norm_num [bidLevel]⟩
  have hy1 : ∀ x, x = 1 / 4 → β 0 x = 1 / 2 := fun x hx => ite_eq_left hx
  have hy0 : ∀ x, ¬ x = 1 / 4 → β 0 x = 0 := fun x hx => ite_eq_right hx
  have hg : ∀ x, β 0 x ∈ gridBids 1 2 := fun x => by
    by_cases hx : x = 1 / 4
    · exact (hy1 x hx).symm ▸ h1
    · exact (hy0 x hx).symm ▸ h0
  have hw : ∀ b : ℝ, 0 ≤ b → winChance 0 (fun _ : Fin 2 => (ValueDist.uniformDist 1 one_pos).law)
      β 0 b = if 1 < b then 1 else if 1 = b then 1 / 2 else 0 := fun b hb => by
    rw [winChance_two (fun j => (hm j).aemeasurable) 0 hb]
    have hr : β (rival 0) = fun _ => 1 := rfl
    rw [hr]
    rcases lt_trichotomy 1 b with h | h | h
    · simp [h, h.ne]
    · simp [← h]
    · simp [not_lt.2 h.le, h.ne']
  refine ⟨ValueDist.uniformDist 1 one_pos, β, rfl, hg, fun x => ⟨2, le_rfl, ?_⟩,
    fun x hx => ⟨hg x, ?_⟩, fun hmono => ?_⟩
  · norm_num [bidLevel, hβ]
  · have hz : winChance 0 (fun _ : Fin 2 => (ValueDist.uniformDist 1 one_pos).law) β 0 (β 0 x) *
        (x - β 0 x) = 0 := by
      have hv : β 0 x = 1 / 2 ∨ β 0 x = 0 := by
        by_cases hx : x = 1 / 4
        · exact Or.inl (hy1 x hx)
        · exact Or.inr (hy0 x hx)
      rcases hv with hv | hv <;> rw [hv, hw _ (by norm_num)] <;> norm_num
    rw [hz]
    rintro c ⟨t, ht, rfl⟩
    rw [hw _ (bidLevel_nonneg zero_le_one 2 t)]
    interval_cases t <;> norm_num [bidLevel]
    linarith [hx.2]
  · have := hmono (a := 1 / 4) (b := 1 / 2) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    norm_num [hβ] at this

/-! ### Representation by cutoffs -/

/-- Krishna, pp. 301-302: the step function `α ↔ β` that belongs to a vector of cutoffs. At a
cutoff the lower bid is made. -/
noncomputable def stepBid (ω : ℝ) (T : ℕ) (α : Fin T → ℝ) (x : ℝ) : ℝ :=
  bidLevel ω T (bidIndex α x)

/-- Krishna, p. 301: `α ↔ β`, that is, (G.4) holds: `β(x) = b^t` for `α^t < x < α^{t+1}`. -/
def Represents (ω : ℝ) (T : ℕ) (w : ℝ) (α : Fin T → ℝ) (β : ℝ → ℝ) : Prop :=
  α ∈ cutoffs T w ∧ ∀ t ≤ T, ∀ x ∈ Set.Ioo (cutoffAt w α t) (cutoffAt w α (t + 1)),
    β x = bidLevel ω T t

theorem stepBid_mem (ω : ℝ) (T : ℕ) (α : Fin T → ℝ) (x : ℝ) : stepBid ω T α x ∈ gridBids ω T :=
  ⟨_, bidIndex_le α x, rfl⟩

theorem stepBid_mono {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) (α : Fin T → ℝ) : Monotone (stepBid ω T α) :=
  (bidLevel_mono hω T).comp (bidIndex_mono α)

theorem represents_stepBid (ω : ℝ) {T : ℕ} {w : ℝ} {α : Fin T → ℝ} (hα : α ∈ cutoffs T w) :
    Represents ω T w α (stepBid ω T α) :=
  ⟨hα, fun t ht x hx => by rw [stepBid, bidIndex_eq_of_mem hα ht hx.1 hx.2]⟩

/-- **(G.4)** (Krishna, p. 301): every nondecreasing strategy with bids in `B^T`, in particular
every nondecreasing best response, is a step function that is represented by a vector of cutoffs. -/
theorem equation_G_4 {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) {w : ℝ} (hw : 0 ≤ w) {β : ℝ → ℝ}
    (hβ : MonotoneOn β (Set.Icc 0 w)) (hB : ∀ x ∈ Set.Icc 0 w, β x ∈ gridBids ω T) :
    ∃ α, Represents ω T w α β := by
  classical
  choose! g hgT hg using hB
  have hgm : MonotoneOn g (Set.Icc 0 w) := fun x hx y hy hxy => by
    have := hβ hx hy hxy
    rw [hg x hx, hg y hy] at this
    exact (bidLevel_strictMono hω hT).le_iff_le.1 this
  obtain ⟨α, hα, h⟩ := exists_cutoffs hw hgm hgT
  refine ⟨α, hα, fun t ht x hx => ?_⟩
  have hidx := bidIndex_eq_of_mem hα ht hx.1 hx.2
  have h0 : ∀ s, cutoffAt w α s ∈ Set.Icc 0 w := fun s => by
    unfold cutoffAt
    split_ifs
    · exact ⟨le_rfl, hw⟩
    · exact hα.2 _
    · exact ⟨hw, le_rfl⟩
  have hxw : x ∈ Set.Icc 0 w := ⟨(h0 t).1.trans hx.1.le, hx.2.le.trans (h0 (t + 1)).2⟩
  have hr : x ∉ Set.range α := by
    rintro ⟨s, rfl⟩
    rcases lt_or_ge (s : ℕ) t with hs | hs
    · have h1 := (lt_bidIndex_iff hα.1 (α s) s).1 (by rw [hidx]; exact hs)
      exact lt_irrefl _ h1
    · have h1 := cutoffAt_succ w α ⟨t, hs.trans_lt s.2⟩
      have h2 := hx.2
      rw [h1] at h2
      exact absurd (hα.1 (show (⟨t, hs.trans_lt s.2⟩ : Fin T) ≤ s from hs)) (not_le.2 h2)
  rw [hg x hxw, ← h x hxw hr, hidx]

/-- Two strategies with the same cutoffs differ at most at the cutoffs and at the ends. -/
theorem Represents.eq_stepBid {ω : ℝ} {T : ℕ} {w : ℝ} {α : Fin T → ℝ} {β : ℝ → ℝ}
    (h : Represents ω T w α β) {x : ℝ} (hx : x ∈ Set.Ioo 0 w) (hr : x ∉ Set.range α) :
    β x = stepBid ω T α x :=
  h.2 _ (bidIndex_le α x) x (mem_Ioo_cutoffAt h.1 hx hr)

/-- **p. 301** (Krishna): the bids at the cutoffs do not affect the chances of winning, and hence
the expected payoffs, if the values have no atoms: they depend only on the vectors `α_j`. -/
theorem claim_G_d {ω : ℝ} {T : ℕ} {w : ι → ℝ} (hatom : ∀ j x, μ j {x} = 0)
    (hmem : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Ioc 0 (w j)) {α : ι → Fin T → ℝ}
    (h : ∀ j, Represents ω T (w j) (α j) (β j)) (i : ι) (b : ℝ) :
    winChance 0 μ β i b = winChance 0 μ (fun j => stepBid ω T (α j)) i b := by
  refine winChance_congr (fun j => ?_) i b
  have h1 : ∀ᵐ x ∂(μ j), x ∉ Set.range (α j) := by
    have : ∀ᵐ x ∂(μ j), ∀ t, x ≠ α j t :=
      ae_all_iff.2 fun t => measure_eq_zero_iff_ae_notMem.1 (hatom j (α j t))
    exact this.mono fun x hx ⟨t, ht⟩ => hx t ht.symm
  have h2 : ∀ᵐ x ∂(μ j), x ≠ w j := measure_eq_zero_iff_ae_notMem.1 (hatom j (w j))
  filter_upwards [hmem j, h1, h2] with x hx hx1 hx2
  exact (h j).eq_stepBid ⟨hx.1, lt_of_le_of_ne hx.2 hx2⟩ hx1

/-- **p. 301** (Krishna): at a cutoff that differs from the neighbouring ones the bid is one of the
two neighbouring bids. -/
theorem claim_G_cutoff {ω : ℝ} (hω : 0 < ω) {T : ℕ} (hT : 0 < T) {w : ℝ} {α : Fin T → ℝ}
    {β : ℝ → ℝ} (h : Represents ω T w α β) (hβ : MonotoneOn β (Set.Icc 0 w))
    (hB : ∀ x ∈ Set.Icc 0 w, β x ∈ gridBids ω T) {t : ℕ} (ht : t + 1 ≤ T)
    (h1 : cutoffAt w α t < cutoffAt w α (t + 1))
    (h2 : cutoffAt w α (t + 1) < cutoffAt w α (t + 2)) :
    β (cutoffAt w α (t + 1)) = bidLevel ω T t ∨
      β (cutoffAt w α (t + 1)) = bidLevel ω T (t + 1) := by
  have hc : ∀ x ∈ Set.Icc 0 w, ∀ s, cutoffAt w α s ∈ Set.Icc 0 w := fun x hx s => by
    unfold cutoffAt
    split_ifs
    · exact ⟨le_rfl, hx.1.trans hx.2⟩
    · exact h.1.2 _
    · exact ⟨hx.1.trans hx.2, le_rfl⟩
  have hI := hc _ (h.1.2 ⟨t, ht⟩)
  obtain ⟨y, hy1, hy2⟩ := exists_between h1
  obtain ⟨z, hz1, hz2⟩ := exists_between h2
  have hyI : y ∈ Set.Icc 0 w := ⟨(hI t).1.trans hy1.le, hy2.le.trans (hI _).2⟩
  have hzI : z ∈ Set.Icc 0 w := ⟨(hI (t + 1)).1.trans hz1.le, hz2.le.trans (hI _).2⟩
  have k1 := hβ hyI (hI (t + 1)) hy2.le
  have k2 := hβ (hI (t + 1)) hzI hz1.le
  rw [h.2 t (by omega) y ⟨hy1, hy2⟩] at k1
  rw [h.2 (t + 1) ht z ⟨hz1, hz2⟩] at k2
  obtain ⟨s, -, hs⟩ := hB _ (hI (t + 1))
  rw [hs] at k1 k2 ⊢
  have k3 := (bidLevel_strictMono hω hT).le_iff_le.1 k1
  have k4 := (bidLevel_strictMono hω hT).le_iff_le.1 k2
  rcases (show s = t ∨ s = t + 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **False as printed** (Krishna, p. 301): the bid at the cutoff `α^t` need not be `b^{t-1}` or
`b^t`. If a bid is never made, two cutoffs coincide, and there the bid can jump by more than one
step. In the example the allowed bids are `0`, `1/2` and `1`, and `α¹ = α² = 1/2`, but
`β(α¹) = b²`. -/
theorem claim_G_cutoff_printed_false :
    ∃ (α : Fin 2 → ℝ) (β : ℝ → ℝ), Represents 1 2 1 α β ∧ Monotone β ∧
      (∀ x, β x ∈ gridBids 1 2) ∧ β (cutoffAt 1 α 1) ≠ bidLevel 1 2 0 ∧
      β (cutoffAt 1 α 1) ≠ bidLevel 1 2 1 := by
  have e0 : bidLevel 1 2 0 = 0 := bidLevel_zero 1 2
  have e1 : bidLevel 1 2 1 = 1 / 2 := by norm_num [bidLevel]
  have e2 : bidLevel 1 2 2 = 1 := by norm_num [bidLevel]
  have c0 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 = 0 := cutoffAt_zero _ _
  have c1 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 = 1 / 2 := cutoffAt_succ 1 _ (0 : Fin 2)
  have c2 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 1 / 2 := cutoffAt_succ 1 _ (1 : Fin 2)
  have c3 : cutoffAt 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) 3 = 1 := cutoffAt_last _ _
  refine ⟨fun _ => 1 / 2, fun x => if x < 1 / 2 then 0 else 1,
    ⟨⟨monotone_const, fun _ => ⟨by norm_num, by norm_num⟩⟩, fun t ht x hx => ?_⟩,
    fun x y hxy => ?_, fun x => ?_, ?_, ?_⟩
  · interval_cases t
    · rw [c0, c1] at hx
      rw [e0]; simp only [hx.2, ite_true]
    · rw [c1, c2] at hx
      exact absurd (hx.1.trans hx.2) (lt_irrefl _)
    · rw [c2, c3] at hx
      rw [e2]; simp only [not_lt.2 hx.1.le, ite_false]
  · dsimp only
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | linarith
  · by_cases h : x < 1 / 2
    · exact ⟨0, by norm_num, by rw [e0]; simp only [h, ite_true]⟩
    · exact ⟨2, le_rfl, by rw [e2]; simp only [h, ite_false]⟩
  · rw [c1, e0]; norm_num
  · rw [c1, e1]; norm_num

end Krishna.EquilibriumExistence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium with discrete bids

Krishna, *Auction Theory*, Appendix G, pp. 300-303. If all bids must lie in the finite set `B^T`,
the first-price auction with asymmetric independent private values has an equilibrium in
nondecreasing strategies.

* `claim_G_g`, `claim_G_h`: the best-response correspondence of a bidder, in terms of cutoffs, has
  convex values and a closed graph.
* `proposition_G_1`: Proposition G.1. In the general form `claim_G_o` the values have any laws
  without atoms, and the bidders maximize the expectation of a common concave utility of their
  profit.
* `IsValueLaw ν w`: a law without atoms on `(0, w]` under which arbitrarily low values are possible.
* `discreteEq_winChance_zero_pos`: in *every* equilibrium with discrete bids, the bid `0` wins with
  positive probability. So the condition of the corrected Lemma G.1 holds in equilibrium, and every
  equilibrium is nondecreasing (`proposition_G_1_nondecreasing`), with bids below the values
  (`discreteEq_bounds`).
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Laws of the values -/

/-- A law of values on `(0, w]` without atoms, under which values below any `ε > 0` have positive
probability. No density is needed. -/
structure IsValueLaw (ν : Measure ℝ) (w : ℝ) : Prop where
  atomless : ∀ x, ν {x} = 0
  mem : ∀ᵐ x ∂ν, x ∈ Set.Ioc 0 w
  low : ∀ ε, 0 < ε → ν (Set.Ioo 0 ε) ≠ 0

/-- The distributions of Appendix A with a finite highest value have such laws. -/
theorem isValueLaw_law {D : ValueDist} {w : ℝ} (hw : D.ω = (w : EReal)) : IsValueLaw D.law w := by
  have := D.isProbabilityMeasure_law
  have hatom := D.noAtoms_law
  have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
  refine ⟨fun x => measure_singleton x, ?_, fun ε hε h0 => ?_⟩
  · filter_upwards [D.ae_mem_openSupport] with x hx
    rw [hw, openSupport_coe] at hx
    exact ⟨hx.1, hx.2.le⟩
  · obtain ⟨x, hx, hx'⟩ := exists_mem_Ioo_of_ae hw (measure_eq_zero_iff_ae_notMem.1 h0) le_rfl
      (lt_min hε hw0) (min_le_right _ _)
    exact hx' ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩

/-- An event of positive probability contains a value with any property that holds almost surely. -/
theorem exists_mem_of_ae {ν : Measure ℝ} {p : ℝ → Prop} (h : ∀ᵐ x ∂ν, p x) {s : Set ℝ}
    (hs : ν s ≠ 0) : ∃ x ∈ s, p x := by
  by_contra! hn
  exact hs (measure_mono_null (fun x hx => hn x hx) (ae_iff.1 h))

/-! ### The best-response correspondence -/

variable {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ}

/-- The expected utility of bidder `i` with value `x` from the bid `b^t` if the others use the step
functions with cutoffs `α_j`. For risk-neutral bidders `u(z) = z`. -/
noncomputable def cutoffPayoff (μ : ι → Measure ℝ) (u : ℝ → ℝ) (ω : ℝ) (T : ℕ)
    (α : ι → Fin T → ℝ) (i : ι) (t : ℕ) (x : ℝ) : ℝ :=
  winChance 0 μ (fun j => stepBid ω T (α j)) i (bidLevel ω T t) * u (x - bidLevel ω T t)

theorem aemeasurable_stepBid {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) (α : Fin T → ℝ) (ν : Measure ℝ) :
    AEMeasurable (stepBid ω T α) ν := (stepBid_mono hω T α).measurable.aemeasurable

/-- **p. 302** (Krishna): `H_i^n → H_i` at every bid. The chances of winning are continuous
functions of the cutoffs of the others if the values have no atoms. -/
theorem tendsto_winChance_stepBid (hatom : ∀ j x, μ j {x} = 0) {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ)
    (α : ι → Fin T → ℝ) (i : ι) (b : ℝ) :
    Tendsto (fun α' : ι → Fin T → ℝ => winChance 0 μ (fun j => stepBid ω T (α' j)) i b) (𝓝 α)
      (𝓝 (winChance 0 μ (fun j => stepBid ω T (α j)) i b)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun α' =>
      (integrable_winProb (fun j => aemeasurable_stepBid hω T (α' j) _) i b).1)
    (Eventually.of_forall fun α' => Eventually.of_forall fun y => ?_) (integrable_const _) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
    exact winProb_le_one _ _ _
  · have h1 : ∀ᵐ y ∂(Measure.pi μ), ∀ j, y j ∉ Set.range (α j) := by
      refine ae_all_iff.2 fun j => ?_
      have : ∀ᵐ x ∂(μ j), ∀ t, x ≠ α j t :=
        ae_all_iff.2 fun t => measure_eq_zero_iff_ae_notMem.1 (hatom j (α j t))
      have h2 : ∀ᵐ x ∂(μ j), x ∉ Set.range (α j) := this.mono fun x hx ⟨t, ht⟩ => hx t ht.symm
      exact ae_pi_of_ae h2
    filter_upwards [h1] with y hy
    refine tendsto_nhds_of_eventually_eq ?_
    have h2 : ∀ᶠ α' : ι → Fin T → ℝ in 𝓝 α, ∀ j, bidIndex (α' j) (y j) = bidIndex (α j) (y j) :=
      eventually_all.2 fun j => ((continuous_apply j).tendsto α).eventually
        (eventually_bidIndex_eq (α j) (hy j))
    filter_upwards [h2] with α' hα'
    simp only [stepBid, hα']

/-- The increments of a concave function decrease. -/
theorem concave_increment {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {s t h : ℝ} (hst : s ≤ t)
    (hh : 0 ≤ h) : u (t + h) - u t ≤ u (s + h) - u s := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
  have hd : 0 < t + h - s := by linarith
  have ha : 0 ≤ h / (t + h - s) := by positivity
  have hb : 0 ≤ (t - s) / (t + h - s) := div_nonneg (sub_nonneg.2 hst) hd.le
  have hab : (t - s) / (t + h - s) + h / (t + h - s) = 1 := by field_simp; ring
  have h1 := hu.2 (Set.mem_univ s) (Set.mem_univ (t + h)) hb ha hab
  have h2 := hu.2 (Set.mem_univ s) (Set.mem_univ (t + h)) ha hb (by rw [add_comm]; exact hab)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (t - s) / (t + h - s) * s + h / (t + h - s) * (t + h) = s + h := by field_simp; ring
  have e2 : h / (t + h - s) * s + (t - s) / (t + h - s) * (t + h) = t := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ((t - s) / (t + h - s) + h / (t + h - s)) * (u s + u (t + h)) = u s + u (t + h) := by
    rw [hab, one_mul]
  linarith

theorem continuous_of_concave {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) : Continuous u :=
  continuousOn_univ.1 (hu.continuousOn isOpen_univ)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem continuous_cutoffPayoff {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (ω : ℝ) (T : ℕ)
    (α : ι → Fin T → ℝ) (i : ι) (t : ℕ) : Continuous (cutoffPayoff μ u ω T α i t) :=
  continuous_const.mul ((continuous_of_concave hu).comp (continuous_id.sub continuous_const))

/-- The gain from a higher bid does not decrease with the value. This is the monotonicity behind
Lemma G.1. It holds without any condition on the chances of winning, and it holds for every concave
utility function. -/
theorem cutoffPayoff_differences {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (hm : Monotone u)
    {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) (α : ι → Fin T → ℝ) (i : ι) (t : ℕ) :
    Monotone fun x => cutoffPayoff μ u ω T α i (t + 1) x - cutoffPayoff μ u ω T α i t x := by
  intro x y hxy
  have hβ : ∀ j, AEMeasurable (stepBid ω T (α j)) (μ j) := fun j => aemeasurable_stepBid hω T _ _
  set H := winChance 0 μ (fun j => stepBid ω T (α j)) i with hH
  have h1 : bidLevel ω T t ≤ bidLevel ω T (t + 1) := bidLevel_mono hω T (Nat.le_succ t)
  have h2 : H (bidLevel ω T t) ≤ H (bidLevel ω T (t + 1)) := claim_G_b hβ i h1
  have h3 := concave_increment hu (s := x - bidLevel ω T (t + 1)) (t := x - bidLevel ω T t)
    (h := y - x) (by linarith) (by linarith)
  have h4 : u (x - bidLevel ω T t) ≤ u (y - bidLevel ω T t) := hm (by linarith)
  have h5 := winChance_nonneg (μ := μ) (β := fun j => stepBid ω T (α j)) i (bidLevel ω T t)
  rw [show x - bidLevel ω T t + (y - x) = y - bidLevel ω T t by ring,
    show x - bidLevel ω T (t + 1) + (y - x) = y - bidLevel ω T (t + 1) by ring] at h3
  simp only [cutoffPayoff, ← hH]
  have h6 : H (bidLevel ω T t) * (u (y - bidLevel ω T t) - u (x - bidLevel ω T t)) ≤
      H (bidLevel ω T (t + 1)) * (u (y - bidLevel ω T (t + 1)) - u (x - bidLevel ω T (t + 1))) :=
    mul_le_mul h2 h3 (by linarith) (h5.trans h2)
  linarith

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **p. 302** (Krishna): if a bid is a best response at two values, it is one at all values in
between. -/
theorem claim_G_f (i : ι) (B : Set ℝ) (b : ℝ) : Convex ℝ {x | b ∈ bestBids μ β i B x} := by
  intro x hx y hy p q hp hq hpq
  refine ⟨hx.1, fun c hc => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hx.2 c hc) hp
  have h2 := mul_le_mul_of_nonneg_left (hy.2 c hc) hq
  obtain rfl : p = 1 - q := by linarith
  simp only [smul_eq_mul]
  linarith

/-- **p. 302** (Krishna): the set `Γ_i(α_{-i})` of the best responses of bidder `i`, as vectors of
cutoffs, is convex. No condition on the chances of winning is needed. -/
theorem claim_G_g {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) {w : ℝ} (hw : 0 ≤ w) (α : ι → Fin T → ℝ) (i : ι) :
    Convex ℝ {a | IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T α i) a} :=
  convex_isCutoffReply (continuous_cutoffPayoff (concaveOn_id convex_univ) ω T α i) hw
    fun t _ => (cutoffPayoff_differences (concaveOn_id convex_univ) monotone_id hω T α i
      t).monotoneOn _

/-- **p. 302** (Krishna): the best-response correspondence `Γ_i` has a closed graph: if
`(α_i^n, α_{-i}^n) → (α_i, α_{-i})` and `α_i^n ∈ Γ_i(α_{-i}^n)` for all `n`, then
`α_i ∈ Γ_i(α_{-i})`. -/
theorem claim_G_h (hatom : ∀ j x, μ j {x} = 0) {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) {w : ℝ} (i : ι)
    {α : ι → Fin T → ℝ} {αn : ℕ → ι → Fin T → ℝ} (hlim : Tendsto αn atTop (𝓝 α))
    (h : ∀ n, IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T (αn n) i) (αn n i)) :
    IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T α i) (α i) :=
  IsCutoffReply.of_tendsto (continuous_cutoffPayoff (concaveOn_id convex_univ) ω T α i)
    (fun _ _ _ _ => ((tendsto_winChance_stepBid hatom hω T α i _).comp hlim).mul_const _)
    (((continuous_apply i).tendsto α).comp hlim) (Eventually.of_forall h)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **`α ↔ β`** (Krishna, p. 302): the vectors in `Γ_i(α_{-i})` are exactly the cutoffs of
strategies that are best responses at every value in `(0, w]`. -/
theorem isCutoffReply_iff_bestBids {ω : ℝ} {T : ℕ} {w : ℝ} (α : ι → Fin T → ℝ) (i : ι)
    (a : Fin T → ℝ) :
    IsCutoffReply T w (cutoffPayoff μ (fun z => z) ω T α i) a ↔ a ∈ cutoffs T w ∧
      ∀ x ∈ Set.Ioc 0 w,
        stepBid ω T a x ∈ bestBids μ (fun j => stepBid ω T (α j)) i (gridBids ω T) x := by
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  constructor
  · intro h
    refine ⟨stepBid_mem ω T a x, ?_⟩
    rintro c ⟨t, ht, rfl⟩
    exact h t ht
  · intro h t ht
    exact h.2 _ ⟨t, ht, rfl⟩

/-! ### Proposition G.1 -/

/-- **Existence of an equilibrium with discrete bids**, for all laws of the values without atoms and
for every concave, nondecreasing utility function `u` of the profit with `u(0) = 0`. This includes
risk-averse bidders, one of the cases mentioned in the **Notes on Appendix G** (Krishna, p. 304).
The utility function is concave on the whole line, so that `u'(0)` is finite. -/
theorem claim_G_o (hatom : ∀ j x, μ j {x} = 0) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (hm : Monotone u)
    (h0 : u 0 = 0) :
    ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧ (∀ i x, β i x ∈ gridBids ω T) ∧
      ∀ i, ∀ x ∈ Set.Icc 0 (w i), ∀ b ∈ gridBids ω T,
        (utilityGame (firstPrice ι 0) u (SignalStructure.indep μ)).interim β i x b ≤
          (utilityGame (firstPrice ι 0) u (SignalStructure.indep μ)).interim β i x (β i x) := by
  obtain ⟨α, hα, h⟩ := exists_cutoff_equilibrium_of_differences (T := T) hw
    (U := cutoffPayoff μ u ω T) (fun α i t => continuous_cutoffPayoff hu ω T α i t)
    (fun α _ i t _ x _ => ((tendsto_winChance_stepBid hatom hω T α i _).mono_left
      nhdsWithin_le_nhds).mul_const _)
    fun α _ i t _ => (cutoffPayoff_differences hu hm hω T α i t).monotoneOn _
  refine ⟨fun i => stepBid ω T (α i), fun i => stepBid_mono hω T _, fun i => stepBid_mem ω T _, ?_⟩
  have hβ : ∀ j, AEMeasurable (stepBid ω T (α j)) (μ j) := fun j => aemeasurable_stepBid hω T _ _
  rintro i x hx b ⟨t, ht, rfl⟩
  rw [interim_eq_interimUtility (firstPrice_isMeasurable 0) hm.measurable hβ,
    interim_eq_interimUtility (firstPrice_isMeasurable 0) hm.measurable hβ,
    firstPrice_interimUtility h0, firstPrice_interimUtility h0]
  beta_reduce
  rcases hx.1.eq_or_lt with hx0 | hx0
  · have h1 : stepBid ω T (α i) x = 0 := by
      rw [stepBid, bidIndex_eq_zero (hα i (Set.mem_univ i)) hx0.ge, bidLevel_zero]
    rw [h1, ← hx0, sub_zero, h0, mul_zero, zero_sub]
    refine mul_nonpos_of_nonneg_of_nonpos (winChance_nonneg i _) ?_
    rw [← h0]
    exact hm (neg_nonpos.2 (bidLevel_nonneg hω T t))
  · exact (h i).2 x ⟨hx0, hx.2⟩ t ht

/-- **Proposition G.1**, for laws of the values without atoms: if all bids must lie in `B^T`, the
first-price auction has an equilibrium in nondecreasing strategies. -/
theorem proposition_G_1_general (hatom : ∀ j x, μ j {x} = 0) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {ω : ℝ} (hω : 0 ≤ ω) (T : ℕ) :
    ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧ (∀ i x, β i x ∈ gridBids ω T) ∧
      IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β := by
  obtain ⟨β, h1, h2, h3⟩ := claim_G_o hatom hw hω T (concaveOn_id convex_univ)
    monotone_id rfl
  exact ⟨β, h1, h2, fun i x hx => ⟨h2 i x, h3 i x hx⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The highest values are positive. -/
theorem highestValue_pos {D : ι → ValueDist} {w : ι → ℝ} (hw : ∀ i, (D i).ω = (w i : EReal))
    (i : ι) : 0 < w i := by
  have := (D i).ω_pos
  rw [hw] at this
  exact_mod_cast this

/-- **Proposition G.1** (Krishna, p. 303). There are `N` bidders whose independent values have the
distributions `F_i` with densities on `[0, ω_i]`, and `ω = max_i ω_i`. If all bids must lie in the
set `B^T`, there is an equilibrium of the first-price auction in which all bidders follow
nondecreasing strategies. -/
theorem proposition_G_1 [Nonempty ι] {D : ι → ValueDist} {w : ι → ℝ}
    (hw : ∀ i, (D i).ω = (w i : EReal)) (T : ℕ) :
    ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧
      @IsDiscreteEq ι _ _ (firstPrice ι 0) (fun i => (D i).law)
        (fun i => (D i).isProbabilityMeasure_law) (fun i => closedSupport (D i).ω)
        (gridBids (Finset.univ.sup' Finset.univ_nonempty w) T) β := by
  have hp : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have hω : 0 ≤ Finset.univ.sup' Finset.univ_nonempty w :=
    (highestValue_pos hw (Classical.arbitrary ι)).le.trans
      (Finset.le_sup' w (Finset.mem_univ (Classical.arbitrary ι)))
  obtain ⟨β, h1, -, h3⟩ := proposition_G_1_general (μ := fun i => (D i).law)
    (fun j => (isValueLaw_law (hw j)).atomless) (fun i => (highestValue_pos hw i).le) hω T
  refine ⟨β, h1, ?_⟩
  simpa only [hw, closedSupport_coe] using h3

/-! ### Every equilibrium with discrete bids is nondecreasing -/

/-- A bid wins with positive probability if every other bidder bids no more with positive
probability. -/
theorem winChance_pos (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, j ≠ i → μ j {x | β j x ≤ b} ≠ 0) : 0 < winChance 0 μ β i b := by
  refine lt_of_le_of_ne (winChance_nonneg i b) fun he => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => winProb_nonneg _ _ _)
    (integrable_winProb hβ i b)).1 he.symm
  have h2 : Measure.pi μ (Set.univ.pi fun j => if j = i then Set.univ else {x | β j x ≤ b}) ≠
      0 := by
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using h j hj
  refine h2 (measure_mono_null (fun y hy => ?_) (ae_iff.1 h1))
  have h3 : i ∈ winners 0 (Function.update (fun j => β j (y j)) i b) := by
    refine mem_winners.2 ⟨by rwa [Function.update_self], fun j => ?_⟩
    rw [Function.update_self]
    by_cases hj : j = i
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
      have := hy j (Set.mem_univ j)
      simpa [hj] using this
  exact (winProb_pos_iff.2 h3).ne'

variable {w : ι → ℝ} {ω : ℝ} {T : ℕ}

/-- **The lowest bid wins with positive probability in every equilibrium** with discrete bids. If
all bids of some bidder were at least `m > 0`, take the bidder with the highest such `m`. When his
value is below `m` he bids more than his value and wins with positive probability. -/
theorem discreteEq_winChance_zero_pos (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hω : 0 ≤ ω)
    (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (h : IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β) (i : ι) :
    0 < winChance 0 μ β i 0 := by
  have hbest := (isDiscreteEq_iff hβ).1 h
  have hgrid : ∀ j, ∀ᵐ x ∂(μ j), β j x ∈ gridBids ω T := fun j =>
    (hμ j).mem.mono fun x hx => (hbest j x ⟨hx.1.le, hx.2⟩).1
  have hlow : ∀ j, ∃ m, μ j {x | β j x ≤ m} ≠ 0 ∧ ∀ᵐ x ∂(μ j), m ≤ β j x := by
    intro j
    classical
    have hex : ∃ t, μ j {x | β j x ≤ bidLevel ω T t} ≠ 0 := by
      refine ⟨T, fun h0 => ?_⟩
      obtain ⟨x, hx1, t, ht, hx2⟩ := ((measure_eq_zero_iff_ae_notMem.1 h0).and (hgrid j)).exists
      exact hx1 (hx2.trans_le (bidLevel_mono hω T ht))
    refine ⟨_, Nat.find_spec hex, ?_⟩
    have h1 : ∀ᵐ x ∂(μ j), ∀ s, s < Nat.find hex → ¬ β j x ≤ bidLevel ω T s := by
      rw [ae_all_iff]
      intro s
      by_cases hs : s < Nat.find hex
      · have := not_not.1 (Nat.find_min hex hs)
        exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h2 => absurd h2 hs
    filter_upwards [h1, hgrid j] with x hx ⟨t, _, ht⟩
    rw [ht] at hx ⊢
    exact bidLevel_mono hω T (not_lt.1 fun h2 => hx t h2 le_rfl)
  choose m hm1 hm2 using hlow
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max m
  have hk0 : m k ≤ 0 := by
    by_contra! hpos
    obtain ⟨x, hx, hxw, hxm⟩ := exists_mem_of_ae ((hμ k).mem.and (hm2 k)) ((hμ k).low _ hpos)
    have h1 : 0 < winChance 0 μ β k (β k x) := by
      refine winChance_pos hβ (hpos.le.trans hxm) fun j _ h0 => hm1 j ?_
      exact measure_mono_null (fun y (hy : β j y ≤ m j) => hy.trans ((hk j).trans hxm)) h0
    have h2 := (hbest k x ⟨hxw.1.le, hxw.2⟩).2 0 (zero_mem_gridBids ω T)
    have h3 := winChance_nonneg (μ := μ) (β := β) k 0
    have h4 : x < β k x := hx.2.trans_le hxm
    have h5 := hx.1
    nlinarith [mul_nonneg h3 h5.le, mul_pos h1 (sub_pos.2 h4)]
  refine winChance_pos hβ le_rfl fun j _ h0 => hm1 j ?_
  exact measure_mono_null (fun y (hy : β j y ≤ m j) => hy.trans ((hk j).trans hk0)) h0

/-- **Every equilibrium with discrete bids is nondecreasing.** The condition of the corrected
Lemma G.1 holds automatically in equilibrium. -/
theorem proposition_G_1_nondecreasing (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hω : 0 ≤ ω)
    (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (h : IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β) (i : ι) :
    MonotoneOn (β i) (Set.Icc 0 (w i)) :=
  claim_G_e hβ hω (discreteEq_winChance_zero_pos hμ hω hβ h i) (fun _ hx => hx.1)
    ((isDiscreteEq_iff hβ).1 h i)

/-- In an equilibrium with discrete bids nobody bids more than his value. -/
theorem discreteEq_bounds (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hω : 0 ≤ ω)
    (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (h : IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω T) β) {i : ι}
    {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) : 0 ≤ β i x ∧ β i x ≤ x := by
  have h1 := (isDiscreteEq_iff hβ).1 h i x hx
  have h0 := gridBids_nonneg hω h1.1
  have h2 := discreteEq_winChance_zero_pos hμ hω hβ h i
  have h3 := h2.trans_le (claim_G_b hβ i h0)
  have h4 := h1.2 0 (zero_mem_gridBids ω T)
  refine ⟨h0, ?_⟩
  by_contra! hn
  nlinarith [mul_nonneg h2.le hx.1, mul_pos h3 (sub_pos.2 hn)]

end Krishna.EquilibriumExistence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Convergent subsequences of nondecreasing functions

The selection theorem behind Krishna, *Auction Theory*, Appendix G, p. 303: a sequence of vectors of
nondecreasing strategies has a convergent subsequence.

* `helly_selection`: Helly's theorem. The limit exists at *every* point, not only outside of a
  countable set, because a second subsequence takes care of the discontinuities of the limit.
* `uniform_off_small`: the convergence is uniform outside of sets of arbitrarily small probability
  (Egorov's theorem).
* `uniform_of_continuousOn`: it is uniform on the whole interval if the limit is continuous.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory

/-- Tychonoff's theorem for sequences: countably many bounded sequences have a common subsequence
along which all of them converge. -/
theorem exists_common_subseq {I : Type*} [Countable I] {M : ℝ} {F : ℕ → I → ℝ}
    (hF : ∀ n i, F n i ∈ Set.Icc 0 M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : I → ℝ, ∀ i, Tendsto (fun n => F (φ n) i) atTop (𝓝 (L i)) := by
  obtain ⟨L, -, φ, hφ, hL⟩ := (isCompact_univ_pi fun _ : I =>
    isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq (x := F) fun n i _ => hF n i
  exact ⟨φ, hφ, L, fun i => ((continuous_apply i).tendsto L).comp hL⟩

/-- **Helly's selection theorem** for countably many sequences of nondecreasing functions on the
real line with values in `[0, M]`: along a common subsequence they converge at every point. -/
theorem helly_selection_real {κ : Type*} [Countable κ] {M : ℝ} {F : ℕ → κ → ℝ → ℝ}
    (hm : ∀ n k, Monotone (F n k)) (hF : ∀ n k x, F n k x ∈ Set.Icc 0 M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : κ → ℝ → ℝ,
      ∀ k x, Tendsto (fun n => F (φ n) k x) atTop (𝓝 (g k x)) := by
  obtain ⟨φ, hφ, L, hL⟩ := exists_common_subseq (I := κ × ℚ) (F := fun n p => F n p.1 p.2)
    fun n p => hF n p.1 p.2
  have hLM : ∀ p, L p ∈ Set.Icc 0 M := fun p =>
    isClosed_Icc.mem_of_tendsto (hL p) (Eventually.of_forall fun n => hF _ _ _)
  set G : κ → ℝ → ℝ := fun k x => sSup {l | ∃ q : ℚ, (q : ℝ) < x ∧ l = L (k, q)} with hG
  have hbd : ∀ k x, BddAbove {l | ∃ q : ℚ, (q : ℝ) < x ∧ l = L (k, q)} := fun k x =>
    ⟨M, by rintro l ⟨q, -, rfl⟩; exact (hLM _).2⟩
  have hne : ∀ k x, {l | ∃ q : ℚ, (q : ℝ) < x ∧ l = L (k, q)}.Nonempty := fun k x => by
    obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨_, q, hq, rfl⟩
  have hGm : ∀ k, Monotone (G k) := fun k x y hxy =>
    csSup_le_csSup (hbd k y) (hne k x) (by rintro l ⟨q, hq, rfl⟩; exact ⟨q, hq.trans_le hxy, rfl⟩)
  have hcont : ∀ k x, ContinuousAt (G k) x → Tendsto (fun n => F (φ n) k x) atTop (𝓝 (G k x)) := by
    intro k x hc
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨l, ⟨q, hq, rfl⟩, hal⟩ := exists_lt_of_lt_csSup (hne k x) ha
      filter_upwards [(hL (k, q)).eventually_const_lt hal] with n hn
      exact hn.trans_le (hm _ k hq.le)
    · intro a ha
      have h1 : ∀ᶠ y in 𝓝[>] x, G k y < a :=
        (hc.tendsto.eventually_lt_const ha).filter_mono nhdsWithin_le_nhds
      obtain ⟨y, hy1, hy2⟩ := (h1.and self_mem_nhdsWithin).exists
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < y from hy2)
      have h2 : L (k, q) < a := (le_csSup (hbd k y) ⟨q, hq2, rfl⟩).trans_lt hy1
      filter_upwards [(hL (k, q)).eventually_lt_const h2] with n hn
      exact (hm _ k hq1.le).trans_lt hn
  have hD : ∀ k, Countable {x | ¬ ContinuousAt (G k) x} := fun k =>
    (hGm k).countable_not_continuousAt.to_subtype
  obtain ⟨ψ, hψ, L', hL'⟩ := exists_common_subseq
    (I := (k : κ) × {x | ¬ ContinuousAt (G k) x}) (F := fun n p => F (φ n) p.1 p.2)
    fun n p => hF _ _ _
  have hall : ∀ k x, ∃ l, Tendsto (fun n => F (φ (ψ n)) k x) atTop (𝓝 l) := fun k x => by
    by_cases hc : ContinuousAt (G k) x
    · exact ⟨_, (hcont k x hc).comp hψ.tendsto_atTop⟩
    · exact ⟨_, hL' ⟨k, x, hc⟩⟩
  choose g hg using hall
  exact ⟨φ ∘ ψ, hφ.comp hψ, g, hg⟩

/-- **Helly's selection theorem** for functions that are nondecreasing on intervals `[0, w_k]`. -/
theorem helly_selection {κ : Type*} [Countable κ] {M : ℝ} {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {f : ℕ → κ → ℝ → ℝ} (hm : ∀ n k, MonotoneOn (f n k) (Set.Icc 0 (w k)))
    (hf : ∀ n k, ∀ x ∈ Set.Icc 0 (w k), f n k x ∈ Set.Icc 0 M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : κ → ℝ → ℝ, ∀ k, MonotoneOn (g k) (Set.Icc 0 (w k)) ∧
      ∀ x ∈ Set.Icc 0 (w k), Tendsto (fun n => f (φ n) k x) atTop (𝓝 (g k x)) := by
  have hc : ∀ k x, max 0 (min x (w k)) ∈ Set.Icc 0 (w k) := fun k x =>
    ⟨le_max_left _ _, max_le (hw k) (min_le_right _ _)⟩
  obtain ⟨φ, hφ, g, hg⟩ := helly_selection_real (M := M)
    (F := fun n k x => f n k (max 0 (min x (w k))))
    (fun n k x y hxy => hm n k (hc k x) (hc k y) (max_le_max le_rfl (min_le_min hxy le_rfl)))
    fun n k x => hf n k _ (hc k x)
  have hlim : ∀ k, ∀ x ∈ Set.Icc 0 (w k), Tendsto (fun n => f (φ n) k x) atTop (𝓝 (g k x)) :=
    fun k x hx => by
      have := hg k x
      rwa [min_eq_left hx.2, max_eq_right hx.1] at this
  exact ⟨φ, hφ, g, fun k => ⟨fun x hx y hy hxy =>
    le_of_tendsto_of_tendsto' (hlim k x hx) (hlim k y hy) fun n => hm _ k hx hy hxy, hlim k⟩⟩

/-- Convergence of nondecreasing functions on `[0, w]` is uniform outside of a set of arbitrarily
small probability. -/
theorem uniform_off_small {ν : Measure ℝ} [IsFiniteMeasure ν] {w : ℝ} {f : ℕ → ℝ → ℝ}
    {g : ℝ → ℝ} (hf : ∀ n, MonotoneOn (f n) (Set.Icc 0 w)) (hg : MonotoneOn g (Set.Icc 0 w))
    (hlim : ∀ x ∈ Set.Icc 0 w, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {ε : ENNReal}
    (hε : 0 < ε) :
    ∃ t, MeasurableSet t ∧ ν t ≤ ε ∧ TendstoUniformlyOn f g atTop (Set.Icc 0 w \ t) := by
  rcases lt_or_ge w 0 with hw | hw
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    rw [Set.Icc_eq_empty (not_le.2 hw), Set.empty_sdiff]
    exact tendstoUniformlyOn_empty
  have hc : ∀ x, max 0 (min x w) ∈ Set.Icc 0 w := fun x =>
    ⟨le_max_left _ _, max_le hw (min_le_right _ _)⟩
  have hm : ∀ h : ℝ → ℝ, MonotoneOn h (Set.Icc 0 w) → Measurable fun x => h (max 0 (min x w)) :=
    fun h hh => Monotone.measurable fun x y hxy =>
      hh (hc x) (hc y) (max_le_max le_rfl (min_le_min hxy le_rfl))
  obtain ⟨t, -, ht, hνt, hu⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := ν)
    (fun n => (hm _ (hf n)).stronglyMeasurable) (hm g hg).stronglyMeasurable
    (measurableSet_Icc (a := (0 : ℝ)) (b := w)) (measure_ne_top _ _)
    (Eventually.of_forall fun x _ => hlim _ (hc x)) hε
  refine ⟨t, ht, hνt, ?_⟩
  have he : ∀ h : ℝ → ℝ, Set.EqOn (fun x => h (max 0 (min x w))) h (Set.Icc 0 w \ t) :=
    fun h x hx => by simp only [min_eq_left hx.1.2, max_eq_right hx.1.1]
  exact (hu.congr (Eventually.of_forall fun n => he (f n))).congr_right (he g)

/-- Convergence of nondecreasing functions on `[0, w]` to a continuous function is uniform. -/
theorem uniform_of_continuousOn {w : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, MonotoneOn (f n) (Set.Icc 0 w)) (hg : MonotoneOn g (Set.Icc 0 w))
    (hc : ContinuousOn g (Set.Icc 0 w))
    (hlim : ∀ x ∈ Set.Icc 0 w, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop (Set.Icc 0 w) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousWithinAt_iff.1 (hc x hx) (ε / 4) (by positivity)
  set a := max 0 (x - δ / 2) with ha
  set b := min w (x + δ / 2) with hb
  have haI : a ∈ Set.Icc 0 w := ⟨le_max_left _ _, max_le (hx.1.trans hx.2) (by linarith [hx.2])⟩
  have hbI : b ∈ Set.Icc 0 w := ⟨le_min (hx.1.trans hx.2) (by linarith [hx.1]), min_le_left _ _⟩
  have hax : a ≤ x := max_le hx.1 (by linarith)
  have hxb : x ≤ b := le_min hx.2 (by linarith)
  have h1 := hcδ haI (by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right 0 (x - δ / 2)])
  have h2 := hcδ hbI (by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [min_le_right w (x + δ / 2)])
  refine ⟨Set.Icc a b, ?_, ?_⟩
  · refine mem_nhdsWithin.2 ⟨Set.Ioo (x - δ / 2) (x + δ / 2), isOpen_Ioo,
      ⟨by linarith, by linarith⟩, fun y hy => ⟨max_le hy.2.1 hy.1.1.le, le_min hy.2.2 hy.1.2.le⟩⟩
  · filter_upwards [Metric.tendsto_nhds.1 (hlim a haI) (ε / 4) (by positivity),
      Metric.tendsto_nhds.1 (hlim b hbI) (ε / 4) (by positivity)] with n hna hnb y hy
    have hyI : y ∈ Set.Icc 0 w := ⟨haI.1.trans hy.1, hy.2.trans hbI.2⟩
    have k1 := hf n haI hyI hy.1
    have k2 := hf n hyI hbI hy.2
    have k3 := hg haI hyI hy.1
    have k4 := hg hyI hbI hy.2
    rw [Real.dist_eq, abs_sub_lt_iff] at h1 h2 hna hnb ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hna.1, hna.2, hnb.1, hnb.2]

end Krishna.EquilibriumExistence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Limits of equilibria with discrete bids: payoffs

Krishna, *Auction Theory*, Appendix G, p. 303 ("Taking limits"). The book gives no proof of the
passage to the limit. This module and the next one contain it.

`IsGridLimit μ w ω T βn β` says that `βn n` is an equilibrium of the first-price auction with bids
in `B^{T n}`, where `T n → ∞`, and that `βn n` converges to `β` at every value.

The payoffs are not continuous, because in the limit there may be ties that do not occur in the
sequence. Let `capLe μ β i b` be the probability that all others bid at most `b`, which would be the
probability of winning if bidder `i` won all ties. Then

* `IsGridLimit.optimal`: `β_i(x)` maximizes `capLe μ β i b * (x - b)`;
* `IsGridLimit.tendsto_winChance`: along the sequence the probability of winning of bidder `i` with
  value `x` converges to `capLe μ β i (β_i(x))`. In the limit he wins all ties;
* `IsGridLimit.unique_winner`: as the probabilities of winning add up to one, there is almost surely
  only one highest bid under `β`.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

/-! ### Convergence of probabilities -/

/-- If almost every point is eventually in `A n` iff it is in `S`, the probabilities converge. -/
theorem tendsto_real_of_eventually_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A : ℕ → Set Ω} {S : Set Ω} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hS : NullMeasurableSet S ν) (h : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, (y ∈ A n ↔ y ∈ S)) :
    Tendsto (fun n => ν.real (A n)) atTop (𝓝 (ν.real S)) := by
  have he : ∀ {B : Set Ω}, NullMeasurableSet B ν →
      ν.real B = ∫ y, B.indicator (fun _ => (1 : ℝ)) y ∂ν := fun hB => by
    rw [integral_indicator₀ hB, setIntegral_const, smul_eq_mul, mul_one]
  rw [he hS]
  simp only [fun n => he (hA n)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((integrable_const (1 : ℝ)).indicator₀ (hA n)).1) (integrable_const _)
    (fun n => Eventually.of_forall fun y => ?_) ?_
  · by_cases hy : y ∈ A n <;> simp [hy]
  · filter_upwards [h] with y hy
    refine tendsto_nhds_of_eventually_eq (hy.mono fun n hn => ?_)
    by_cases hyS : y ∈ S <;> simp [hn, hyS]

theorem eventually_real_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A : ℕ → Set Ω} {S : Set Ω} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hS : NullMeasurableSet S ν) (h : ∀ᵐ y ∂ν, y ∉ S → ∀ᶠ n in atTop, y ∉ A n) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ν.real (A n) ≤ ν.real S + ε := by
  have h1 := tendsto_real_of_eventually_iff (A := fun n => S ∪ A n) (fun n => hS.union (hA n)) hS
    (h.mono fun y hy => by
      by_cases hyS : y ∈ S
      · exact Eventually.of_forall fun n => by simp [hyS]
      · exact (hy hyS).mono fun n hn => by simp [hyS, hn])
  filter_upwards [h1.eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
  exact (measureReal_mono Set.subset_union_right).trans hn.le

theorem eventually_le_real {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A : ℕ → Set Ω} {S : Set Ω} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hS : NullMeasurableSet S ν) (h : ∀ᵐ y ∂ν, y ∈ S → ∀ᶠ n in atTop, y ∈ A n) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ν.real S - ε ≤ ν.real (A n) := by
  have h1 := tendsto_real_of_eventually_iff (A := fun n => S ∩ A n) (fun n => hS.inter (hA n)) hS
    (h.mono fun y hy => by
      by_cases hyS : y ∈ S
      · exact (hy hyS).mono fun n hn => by simp [hyS, hn]
      · exact Eventually.of_forall fun n => by simp [hyS])
  filter_upwards [h1.eventually_const_lt (sub_lt_self _ hε)] with n hn
  exact hn.le.trans (measureReal_mono Set.inter_subset_right)

/-! ### The probability that all others bid at most `b` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that all bidders other than `i` bid at most `b`. -/
noncomputable def capLe (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  (Measure.pi μ).real {y | ∀ j, j ≠ i → β j (y j) ≤ b}

variable {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ}

omit [DecidableEq ι] in
theorem nullMeasurableSet_others {I : Set ℝ} (hI : MeasurableSet I)
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) :
    NullMeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ I} (Measure.pi μ) := by
  have : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ I} =
      ⋂ j, ⋂ _ : j ≠ i, (fun y : ι → ℝ => β j (y j)) ⁻¹' I := by ext y; simp
  rw [this]
  exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ =>
    ((hβ j).comp_quasiMeasurePreserving
      (measurePreserving_eval μ j).quasiMeasurePreserving).nullMeasurableSet_preimage hI

theorem capLe_eq_prod (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) :
    capLe μ β i b = ∏ j ∈ Finset.univ.erase i, (μ j).real {x | β j x ≤ b} := by
  have hset : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ≤ b} =
      Set.univ.pi fun j => if j = i then Set.univ else {x | β j x ≤ b} := by
    ext y
    simp only [Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i <;> simp [hj]
  rw [capLe, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  rfl

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)] in
theorem capLe_nonneg (i : ι) (b : ℝ) : 0 ≤ capLe μ β i b := measureReal_nonneg

omit [DecidableEq ι] in
theorem capLe_le_one (i : ι) (b : ℝ) : capLe μ β i b ≤ 1 := measureReal_le_one

omit [DecidableEq ι] in
theorem capLe_mono (i : ι) : Monotone (capLe μ β i) := fun _ _ hbc =>
  measureReal_mono fun _ hy j hj => (hy j hj).trans hbc

omit [DecidableEq ι] in
/-- All others bid at most `b` with positive probability iff each of them does. -/
theorem capLe_pos_iff {i : ι} {b : ℝ} :
    0 < capLe μ β i b ↔ ∀ j, j ≠ i → 0 < (μ j).real {x | β j x ≤ b} := by
  classical
  rw [capLe_eq_prod]
  constructor
  · intro h j hj
    refine measureReal_nonneg.lt_of_ne fun h0 => h.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) h0.symm
  · intro h
    exact Finset.prod_pos fun j hj => h j (Finset.ne_of_mem_erase hj)

/-- A bid cannot win when somebody else bids more. -/
theorem winChance_le_capLe (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    winChance 0 μ β i b ≤ capLe μ β i b := by
  have hm := nullMeasurableSet_others (I := Set.Iic b) measurableSet_Iic hβ i
  have h1 : capLe μ β i b = ∫ y, {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iic b}.indicator
      (fun _ => (1 : ℝ)) y ∂(Measure.pi μ) := by
    rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [h1]
  refine integral_mono (integrable_winProb hβ i b)
    ((integrable_const (1 : ℝ)).indicator₀ hm) fun y => ?_
  by_cases hy : ∀ j, j ≠ i → β j (y j) ≤ b
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iic b}
      from hy)]
    exact winProb_le_one _ _ _
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iic b}
      from hy)]
    push Not at hy
    obtain ⟨j, hj, hlt⟩ := hy
    refine (winProb_of_lt (j := j) ?_).le
    rwa [Function.update_self, Function.update_of_ne hj]

/-- A bid wins when all others bid less. -/
theorem lt_real_le_winChance (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi μ).real {y | ∀ j, j ≠ i → β j (y j) < b} ≤ winChance 0 μ β i b := by
  have hm := nullMeasurableSet_others (I := Set.Iio b) measurableSet_Iio hβ i
  have h1 : (Measure.pi μ).real {y | ∀ j, j ≠ i → β j (y j) < b} =
      ∫ y, {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iio b}.indicator
        (fun _ => (1 : ℝ)) y ∂(Measure.pi μ) := by
    rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [h1]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator₀ hm) (integrable_winProb hβ i b)
    fun y => ?_
  by_cases hy : ∀ j, j ≠ i → β j (y j) < b
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iio b}
      from hy)]
    refine (winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => ?_).ge
    rw [Function.update_self, Function.update_of_ne hj]
    exact hy j hj
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iio b}
      from hy)]
    exact winProb_nonneg _ _ _

/-! ### Limits of equilibria -/

variable (μ) (w : ι → ℝ) in
/-- Krishna, p. 303: for every `n` the strategies `βn n` are an equilibrium of the first-price
auction with bids in `B^{T n}`, the number `T n` of steps goes to infinity, and `βn n → β` at every
value. The bid increment of the `n`-th auction is `ω / T n`, where `ω` is at least the highest
value of every bidder. -/
structure IsGridLimit (ω : ℝ) (T : ℕ → ℕ) (βn : ℕ → ι → ℝ → ℝ) (β : ι → ℝ → ℝ) : Prop where
  law : ∀ i, IsValueLaw (μ i) (w i)
  le : ∀ i, w i ≤ ω
  meas : ∀ n j, AEMeasurable (βn n j) (μ j)
  eq : ∀ n, IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω (T n)) (βn n)
  steps : Tendsto T atTop atTop
  lim : ∀ i, ∀ x ∈ Set.Icc 0 (w i), Tendsto (fun n => βn n i x) atTop (𝓝 (β i x))

variable {w : ι → ℝ} {ω : ℝ} {T : ℕ → ℕ} {βn : ℕ → ι → ℝ → ℝ}

theorem IsValueLaw.width_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}
    (h : IsValueLaw ν c) : 0 < c := by
  obtain ⟨x, hx⟩ := h.mem.exists
  exact hx.1.trans_le hx.2

namespace IsGridLimit

variable (h : IsGridLimit μ w ω T βn β)

include h

theorem omega_pos (i : ι) : 0 < ω := (h.law i).width_pos.trans_le (h.le i)

theorem bounds {i : ι} {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) : 0 ≤ β i x ∧ β i x ≤ x :=
  ⟨ge_of_tendsto' (h.lim i x hx) fun n =>
      (discreteEq_bounds h.law (h.omega_pos i).le (h.meas n) (h.eq n) hx).1,
    le_of_tendsto' (h.lim i x hx) fun n =>
      (discreteEq_bounds h.law (h.omega_pos i).le (h.meas n) (h.eq n) hx).2⟩

/-- **p. 303** (Krishna): the limits of the strategies are nondecreasing. -/
theorem monotoneOn (i : ι) : MonotoneOn (β i) (Set.Icc 0 (w i)) := fun x hx y hy hxy =>
  le_of_tendsto_of_tendsto' (h.lim i x hx) (h.lim i y hy) fun n =>
    proposition_G_1_nondecreasing h.law (h.omega_pos i).le (h.meas n) (h.eq n) i hx hy hxy

theorem aemeasurable (j : ι) : AEMeasurable (β j) (μ j) := by
  have h1 := aemeasurable_restrict_of_monotoneOn (μ := μ j) measurableSet_Icc (h.monotoneOn j)
  have h2 : ∀ᵐ x ∂(μ j), x ∈ Set.Icc 0 (w j) :=
    (h.law j).mem.mono fun x hx => ⟨hx.1.le, hx.2⟩
  rwa [Measure.restrict_eq_self_of_ae_mem h2] at h1

theorem ae_tendsto :
    ∀ᵐ y ∂(Measure.pi μ), ∀ j, Tendsto (fun n => βn n j (y j)) atTop (𝓝 (β j (y j))) := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ x ∂(μ j), Tendsto (fun n => βn n j x) atTop (𝓝 (β j x)) :=
    (h.law j).mem.mono fun x hx => h.lim j x ⟨hx.1.le, hx.2⟩
  exact ae_pi_of_ae h1

/-- Upper bound for the chances of winning along the sequence. -/
theorem winChance_upper (i : ι) {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 b)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, winChance 0 μ (βn n) i (c n) ≤ capLe μ β i b + ε := by
  have h1 := eventually_real_le (ν := Measure.pi μ)
    (A := fun n => {y | ∀ j, j ≠ i → βn n j (y j) ≤ c n})
    (S := {y | ∀ j, j ≠ i → β j (y j) ≤ b})
    (fun n => nullMeasurableSet_others (I := Set.Iic (c n)) measurableSet_Iic (h.meas n) i)
    (nullMeasurableSet_others (I := Set.Iic b) measurableSet_Iic h.aemeasurable i)
    (h.ae_tendsto.mono fun y hy hyS => by
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hyS
      obtain ⟨j, hj, hlt⟩ := hyS
      exact (hc.eventually_lt (hy j) hlt).mono fun n hn hA => absurd (hA j hj) (not_le.2 hn)) hε
  exact h1.mono fun n hn => (winChance_le_capLe (h.meas n) i _).trans hn

/-- Lower bound for the chances of winning along the sequence, for bids with a limit above `b`. -/
theorem winChance_lower (i : ι) {c : ℕ → ℝ} {b b' : ℝ} (hc : Tendsto c atTop (𝓝 b'))
    (hb : b < b') (hc0 : ∀ᶠ n in atTop, 0 ≤ c n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, capLe μ β i b - ε ≤ winChance 0 μ (βn n) i (c n) := by
  have h1 := eventually_le_real (ν := Measure.pi μ)
    (A := fun n => {y | ∀ j, j ≠ i → βn n j (y j) < c n})
    (S := {y | ∀ j, j ≠ i → β j (y j) ≤ b})
    (fun n => nullMeasurableSet_others (I := Set.Iio (c n)) measurableSet_Iio (h.meas n) i)
    (nullMeasurableSet_others (I := Set.Iic b) measurableSet_Iic h.aemeasurable i)
    (h.ae_tendsto.mono fun y hy hyS => by
      have h2 : ∀ᶠ n in atTop, ∀ j, j ≠ i → βn n j (y j) < c n := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : j = i
        · exact Eventually.of_forall fun n hn => absurd hj hn
        · exact ((hy j).eventually_lt hc ((hyS j hj).trans_lt hb)).mono fun n hn _ => hn
      exact h2) hε
  filter_upwards [h1, hc0] with n hn hn0
  exact hn.trans (lt_real_le_winChance (h.meas n) i hn0)

/-- Allowed bids of the sequence of auctions that converge to a given bid. -/
theorem exists_bids {i : ι} {b : ℝ} (hb : b ∈ Set.Icc 0 ω) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 b) ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧ c n ∈ gridBids ω (T n) := by
  have hω := h.omega_pos i
  have hT : ∀ᶠ n in atTop, 0 < T n := h.steps.eventually_gt_atTop 0
  have hex : ∀ n, ∃ c, 0 < T n → c ∈ gridBids ω (T n) ∧ b ≤ c ∧ c ≤ b + ω / T n := fun n => by
    by_cases hn : 0 < T n
    · obtain ⟨c, hc⟩ := exists_gridBid hω hn hb
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose c hc using hex
  refine ⟨c, ?_, hT.mono fun n hn => ⟨hb.1.trans (hc n hn).2.1, (hc n hn).1⟩⟩
  have h1 : Tendsto (fun n => b + ω / (T n : ℝ)) atTop (𝓝 (b + 0)) :=
    tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat ω).comp h.steps)
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (hT.mono fun n hn => (hc n hn).2.1) (hT.mono fun n hn => (hc n hn).2.2)

/-- Optimality along the sequence, compared with bids that converge to `b' > b`. -/
theorem payoff_lower {i : ι} {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) {b b' : ℝ} (hb : 0 ≤ b)
    (hbb' : b < b') (hb' : b' < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 b') ∧ ∀ᶠ n in atTop,
      (capLe μ β i b - ε) * (x - c n) ≤
        winChance 0 μ (βn n) i (βn n i x) * (x - βn n i x) := by
  obtain ⟨c, hc, hc'⟩ := h.exists_bids (i := i) (b := b')
    ⟨hb.trans hbb'.le, hb'.le.trans (hx.2.trans (h.le i))⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hc', h.winChance_lower i hc hbb' (hc'.mono fun n hn => hn.1) hε,
    hc.eventually_lt_const hb'] with n hn1 hn2 hn3
  exact (mul_le_mul_of_nonneg_right hn2 (sub_nonneg.2 hn3.le)).trans
    (((isDiscreteEq_iff (h.meas n)).1 (h.eq n) i x hx).2 _ hn1.2)

/-- **The limiting strategies are optimal if every bidder wins all ties**: `β_i(x)` maximizes the
probability that all others bid at most `b`, times `x - b`. -/
theorem optimal {i : ι} {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) {b : ℝ} (hb : 0 ≤ b) :
    capLe μ β i b * (x - b) ≤ capLe μ β i (β i x) * (x - β i x) := by
  obtain ⟨h0, h1⟩ := h.bounds hx
  have hr : 0 ≤ capLe μ β i (β i x) * (x - β i x) :=
    mul_nonneg (capLe_nonneg i _) (sub_nonneg.2 h1)
  rcases le_or_gt x b with hxb | hxb
  · exact (mul_nonpos_of_nonneg_of_nonpos (capLe_nonneg i b) (sub_nonpos.2 hxb)).trans hr
  have key : ∀ ε, 0 < ε → b + ε < x →
      (capLe μ β i b - ε) * (x - (b + ε)) ≤ (capLe μ β i (β i x) + ε) * (x - β i x) := by
    intro ε hε hεx
    obtain ⟨c, hc, hc'⟩ := h.payoff_lower hx hb (lt_add_of_pos_right b hε) hεx hε
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub hc))
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.lim i x hx))) ?_
    filter_upwards [hc', h.winChance_upper i (h.lim i x hx) hε] with n hn1 hn2
    refine hn1.trans (mul_le_mul_of_nonneg_right hn2 (sub_nonneg.2 ?_))
    exact (discreteEq_bounds h.law (h.omega_pos i).le (h.meas n) (h.eq n) hx).2
  have hL : Tendsto (fun ε => (capLe μ β i b - ε) * (x - (b + ε))) (𝓝[>] 0)
      (𝓝 ((capLe μ β i b - 0) * (x - (b + 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ε => (capLe μ β i (β i x) + ε) * (x - β i x)) (𝓝[>] 0)
      (𝓝 ((capLe μ β i (β i x) + 0) * (x - β i x))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hxb)] with ε hε
    exact key ε hε.1 (by linarith [hε.2]))
  simpa using h3

/-- Positive bids win with positive probability. -/
theorem capLe_pos (i : ι) {b : ℝ} (hb : 0 < b) : 0 < capLe μ β i b := by
  refine capLe_pos_iff.2 fun j _ => measureReal_nonneg.lt_of_ne fun h0 => ?_
  rw [eq_comm, measureReal_eq_zero_iff] at h0
  obtain ⟨x, hx, hx1, hx2⟩ := exists_mem_of_ae
    ((measure_eq_zero_iff_ae_notMem.1 h0).and (h.law j).mem) ((h.law j).low b hb)
  exact hx1 ((h.bounds ⟨hx2.1.le, hx2.2⟩).2.trans hx.2.le)

/-- At a positive value the limiting bid is below the value, and the limiting profit is positive. -/
theorem profit_pos {i : ι} {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) :
    0 < capLe μ β i (β i x) ∧ β i x < x := by
  have h1 := h.optimal ⟨hx.1.le, hx.2⟩ (half_pos hx.1).le
  have h2 := mul_pos (h.capLe_pos i (half_pos hx.1)) (sub_pos.2 (half_lt_self hx.1))
  have h3 := h2.trans_le h1
  have h4 := capLe_nonneg (μ := μ) (β := β) i (β i x)
  have h5 := (h.bounds ⟨hx.1.le, hx.2⟩).2
  refine ⟨h4.lt_of_ne fun h6 => ?_, h5.lt_of_ne fun h6 => ?_⟩
  · rw [← h6, zero_mul] at h3; exact lt_irrefl _ h3
  · rw [h6, sub_self, mul_zero] at h3; exact lt_irrefl _ h3

/-- **In the limit all ties are won**: the probability of winning in equilibrium converges to the
probability that all others bid at most `β_i(x)`. -/
theorem tendsto_winChance {i : ι} {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) :
    Tendsto (fun n => winChance 0 μ (βn n) i (βn n i x)) atTop (𝓝 (capLe μ β i (β i x))) := by
  have hx' : x ∈ Set.Icc 0 (w i) := ⟨hx.1.le, hx.2⟩
  obtain ⟨-, hlt⟩ := h.profit_pos hx
  have h0 := (h.bounds hx').1
  set P := capLe μ β i (β i x) with hP
  rw [tendsto_order]
  constructor
  · intro a ha
    -- a small `ε` for which the bound along the sequence has a limit above `a`
    have h1 : Tendsto (fun ε => (P - ε) * (x - (β i x + ε)) - a * (x - β i x)) (𝓝[>] 0)
        (𝓝 ((P - 0) * (x - (β i x + 0)) - a * (x - β i x))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h2 : 0 < (P - 0) * (x - (β i x + 0)) - a * (x - β i x) := by
      have := mul_pos (sub_pos.2 ha) (sub_pos.2 hlt)
      linarith
    obtain ⟨ε, hε1, hε2⟩ :=
      ((h1.eventually_const_lt h2).and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
    obtain ⟨c, hc, hc'⟩ := h.payoff_lower hx' h0 (lt_add_of_pos_right (β i x) hε2.1)
      (by linarith [hε2.2]) hε2.1
    have h3 : Tendsto (fun n => (P - ε) * (x - c n) - a * (x - βn n i x)) atTop
        (𝓝 ((P - ε) * (x - (β i x + ε)) - a * (x - β i x))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hc)).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.lim i x hx')))
    filter_upwards [h3.eventually_const_lt hε1, hc',
      (h.lim i x hx').eventually_lt_const hlt] with n hn1 hn2 hn3
    have h4 : 0 < (winChance 0 μ (βn n) i (βn n i x) - a) * (x - βn n i x) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_left h4 (sub_pos.2 hn3).le)
  · intro a ha
    filter_upwards [h.winChance_upper i (h.lim i x hx') (half_pos (sub_pos.2 ha))] with n hn
    linarith

end IsGridLimit

/-! ### Only one bidder makes the highest bid -/

/-- An auxiliary auction in which a winner pays `1`: the expected payment is the probability of
winning. -/
def unitFormat (ι : Type*) : Format ι where
  reserve := 0
  payWin _ _ := 1
  payLose _ _ := 0

/-- An auxiliary auction in which a winner pays the number of highest bidders: the expected payment
is `1` for each highest bidder. -/
noncomputable def countFormat (ι : Type*) [Fintype ι] : Format ι where
  reserve := 0
  payWin b _ := (winners 0 b).card
  payLose _ _ := 0

omit [DecidableEq ι] in
theorem unitFormat_payment (b : ι → ℝ) (i : ι) : (unitFormat ι).payment b i = winProb 0 b i := by
  simp [Format.payment, unitFormat]

theorem countFormat_payment (b : ι → ℝ) (i : ι) :
    (countFormat ι).payment b i = if i ∈ winners 0 b then 1 else 0 := by
  by_cases h : i ∈ winners 0 b
  · have h1 : ((winners 0 b).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨i, h⟩).ne'
    simp [Format.payment, countFormat, winProb_of_mem h, h, h1]
  · simp [Format.payment, countFormat, winProb_of_notMem h, h]

omit [Fintype ι] [DecidableEq ι] in
theorem unitFormat_isMeasurable : (unitFormat ι).IsMeasurable :=
  ⟨fun _ => measurable_const, fun _ => measurable_const⟩

omit [DecidableEq ι] in
theorem measurable_card_winners : Measurable fun b : ι → ℝ => ((winners 0 b).card : ℝ) := by
  classical
  have hs : ∀ j : ι, MeasurableSet {b : ι → ℝ | j ∈ winners 0 b} := by
    intro j
    have : {b : ι → ℝ | j ∈ winners 0 b} = {b | 0 ≤ b j} ∩ ⋂ k, {b : ι → ℝ | b k ≤ b j} := by
      ext b; simp [mem_winners]
    rw [this]
    exact (measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (MeasurableSet.iInter fun k =>
        measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j))
  have : (fun b : ι → ℝ => ((winners 0 b).card : ℝ)) =
      fun b => ∑ j, if j ∈ winners 0 b then (1 : ℝ) else 0 := by
    funext b; simp
  rw [this]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (hs j) measurable_const measurable_const

omit [DecidableEq ι] in
theorem countFormat_isMeasurable : (countFormat ι).IsMeasurable :=
  ⟨fun _ => measurable_card_winners, fun _ => measurable_const⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem countFormat_interimPayment (i : ι) {b : ℝ} (hb : 0 ≤ b)
    (hm : NullMeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ≤ b} (Measure.pi μ)) :
    (countFormat ι).interimPayment μ β i b = capLe μ β i b := by
  have h1 : ∀ y : ι → ℝ,
      (countFormat ι).payment (Function.update (fun j => β j (y j)) i b) i =
        {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ≤ b}.indicator (fun _ => (1 : ℝ)) y := by
    intro y
    have h2 : i ∈ winners 0 (Function.update (fun j => β j (y j)) i b) ↔
        ∀ j, j ≠ i → β j (y j) ≤ b := by
      rw [mem_winners, Function.update_self]
      constructor
      · intro h j hj
        have := h.2 j
        rwa [Function.update_of_ne hj] at this
      · intro h
        refine ⟨hb, fun j => ?_⟩
        by_cases hj : j = i
        · rw [hj, Function.update_self]
        · rw [Function.update_of_ne hj]; exact h j hj
    rw [countFormat_payment, Set.indicator_apply]
    simp only [h2, Set.mem_ofPred_eq]
  unfold Format.interimPayment
  simp only [h1]
  rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one, capLe]

/-- **There is almost surely only one highest bid in the limit.** The probabilities of winning add
up to one along the sequence. In the limit they are the probabilities of making the highest bid,
and these add up to the expected number of highest bids. -/
theorem IsGridLimit.unique_winner [Nonempty ι] (h : IsGridLimit μ w ω T βn β) :
    ∀ᵐ y ∂(Measure.pi μ), (winners 0 fun j => β j (y j)).card = 1 := by
  have hω := (h.omega_pos (Classical.arbitrary ι)).le
  have hmem : ∀ᵐ y ∂(Measure.pi μ), ∀ j, y j ∈ Set.Ioc 0 (w j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (h.law j).mem
  -- along the sequence
  have hb : ∀ {γ : ι → ℝ → ℝ}, (∀ j, AEMeasurable (γ j) (μ j)) → ∀ i,
      Integrable (fun y : ι → ℝ => (unitFormat ι).payment (fun j => γ j (y j)) i)
        (Measure.pi μ) := fun hγ i => by
    refine Integrable.of_bound ((unitFormat_isMeasurable.payment i).comp_aemeasurable
      (aemeasurable_allBids hγ)).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    rw [unitFormat_payment, Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
    exact winProb_le_one _ _ _
  have hseq : ∀ n, ∑ i, ∫ x, winChance 0 μ (βn n) i (βn n i x) ∂(μ i) = 1 := by
    intro n
    have h1 : ∀ i, ∫ x, winChance 0 μ (βn n) i (βn n i x) ∂(μ i) =
        ∫ y, winProb 0 (fun j => βn n j (y j)) i ∂(Measure.pi μ) := fun i => by
      have h2 := (Format.integral_payment_eq unitFormat_isMeasurable (h.meas n) i
        (hb (h.meas n) i)).2
      simp only [Format.interimPayment, unitFormat_payment] at h2
      exact h2.symm
    simp only [h1]
    rw [← integral_finsetSum _ fun i _ => by
      simpa only [unitFormat_payment] using hb (h.meas n) i]
    have h3 : (fun y : ι → ℝ => ∑ i, winProb 0 (fun j => βn n j (y j)) i) =ᵐ[Measure.pi μ]
        fun _ => 1 := by
      filter_upwards [hmem] with y hy
      refine sum_winProb ⟨Classical.arbitrary ι, ?_⟩
      exact (discreteEq_bounds h.law hω (h.meas n) (h.eq n)
        ⟨(hy _).1.le, (hy _).2⟩).1
    rw [integral_congr_ae h3]
    simp
  have hlim : ∀ i, Tendsto (fun n => ∫ x, winChance 0 μ (βn n) i (βn n i x) ∂(μ i)) atTop
      (𝓝 (∫ x, capLe μ β i (β i x) ∂(μ i))) := by
    intro i
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_)
      ((h.law i).mem.mono fun x hx => h.tendsto_winChance hx)
    · have h2 := (Format.integral_payment_eq unitFormat_isMeasurable (h.meas n) i
        (hb (h.meas n) i)).1
      simp only [Format.interimPayment, unitFormat_payment] at h2
      exact h2.1
    · rw [Real.norm_eq_abs, abs_of_nonneg (winChance_nonneg _ _)]
      exact winChance_le_one (h.meas n) _ _
  have hsum : ∑ i, ∫ x, capLe μ β i (β i x) ∂(μ i) = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => hlim i)
      (by simp only [hseq]; exact tendsto_const_nhds)
  -- in the limit
  have hc : ∀ i, Integrable (fun y : ι → ℝ => (countFormat ι).payment (fun j => β j (y j)) i)
      (Measure.pi μ) := fun i => by
    refine Integrable.of_bound ((countFormat_isMeasurable.payment i).comp_aemeasurable
      (aemeasurable_allBids h.aemeasurable)).aestronglyMeasurable 1
      (Eventually.of_forall fun y => ?_)
    rw [countFormat_payment]
    split_ifs <;> simp
  have h4 : ∀ i, ∫ x, capLe μ β i (β i x) ∂(μ i) =
      ∫ y, (countFormat ι).payment (fun j => β j (y j)) i ∂(Measure.pi μ) := fun i => by
    rw [(Format.integral_payment_eq countFormat_isMeasurable h.aemeasurable i (hc i)).2]
    refine integral_congr_ae ((h.law i).mem.mono fun x hx => ?_)
    exact (countFormat_interimPayment i (h.bounds ⟨hx.1.le, hx.2⟩).1
      (nullMeasurableSet_others (I := Set.Iic (β i x)) measurableSet_Iic h.aemeasurable i)).symm
  simp only [h4] at hsum
  rw [← integral_finsetSum _ fun i _ => hc i] at hsum
  have h5 : ∀ y : ι → ℝ, ∑ i, (countFormat ι).payment (fun j => β j (y j)) i =
      ((winners 0 fun j => β j (y j)).card : ℝ) := fun y => by
    simp [countFormat_payment]
  have hint : Integrable (fun y : ι → ℝ => ((winners 0 fun j => β j (y j)).card : ℝ))
      (Measure.pi μ) := by
    have := integrable_finsetSum Finset.univ fun i _ => hc i
    simpa only [h5] using this
  simp only [h5] at hsum
  have hge : ∀ᵐ y ∂(Measure.pi μ), (1 : ℝ) ≤ (winners 0 fun j => β j (y j)).card := by
    filter_upwards [hmem] with y hy
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => β j (y j)
    have : i ∈ winners 0 fun j => β j (y j) :=
      mem_winners.2 ⟨(h.bounds ⟨(hy i).1.le, (hy i).2⟩).1, hi⟩
    exact_mod_cast Finset.card_pos.2 ⟨i, this⟩
  have h6 : ∫ y, (((winners 0 fun j => β j (y j)).card : ℝ) - 1) ∂(Measure.pi μ) = 0 := by
    rw [integral_sub hint (integrable_const _), hsum]
    simp
  have h7 := (integral_eq_zero_iff_of_nonneg_ae (hge.mono fun y hy => sub_nonneg.2 hy)
    (hint.sub (integrable_const _))).1 h6
  filter_upwards [h7] with y hy
  have : (((winners 0 fun j => β j (y j)).card : ℝ)) = 1 := sub_eq_zero.1 hy
  exact_mod_cast this

end Krishna.EquilibriumExistence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Limits of equilibria with discrete bids are equilibria

Krishna, *Auction Theory*, Appendix G, p. 303 ("Taking limits"), with complete proofs of the steps
that the book only describes.

* `claim_G_i`: every sequence of equilibria with discrete bids whose increments shrink to zero has a
  subsequence that converges at every value to nondecreasing strategies.
* `claim_G_j`: the convergence is uniform outside of sets of arbitrarily small probability.
* `claim_G_k`: if the limiting strategies are strictly increasing, they are an equilibrium of the
  auction in which all bids are allowed.
* `IsGridLimit.no_atoms`: with at least two bidders no bid is made with positive probability under
  the limiting strategies, so that they are strictly increasing (`claim_G_l`).
* `claim_G_m`: the limiting strategies are an equilibrium, against all bids.

The proof of `no_atoms`. Two bidders cannot both make the bid `b` with positive probability, because
each of them would win such ties for sure in the limit. If only bidder `j` does, then no other
bidder makes a bid slightly below `b`, because he would do better with the bid `b`. But then bidder
`j` could lower his bid without reducing his chance of winning.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ} {w : ι → ℝ} {ω : ℝ} {T : ℕ → ℕ}
  {βn : ℕ → ι → ℝ → ℝ}

/-! ### Convergence -/

/-- **p. 303** (Krishna): a sequence `β*(T)` of equilibria with discrete bids has a subsequence that
converges to a vector of strategies `β*`. The convergence is at every value. By
`IsGridLimit.monotoneOn` the strategies in `β*` are nondecreasing. -/
theorem claim_G_i (hμ : ∀ i, IsValueLaw (μ i) (w i)) (hle : ∀ i, w i ≤ ω)
    (hmeas : ∀ n j, AEMeasurable (βn n j) (μ j))
    (heq : ∀ n, IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω (T n))
      (βn n)) (hT : Tendsto T atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ β : ι → ℝ → ℝ,
      IsGridLimit μ w ω (T ∘ φ) (fun n => βn (φ n)) β := by
  have hw : ∀ i, 0 < w i := fun i => (hμ i).width_pos
  have hω : ∀ i : ι, 0 ≤ ω := fun i => (hw i).le.trans (hle i)
  obtain ⟨φ, hφ, β, hβ⟩ := helly_selection (M := ω) (fun i => (hw i).le) (f := βn)
    (fun n i => proposition_G_1_nondecreasing hμ (hω i) (hmeas n) (heq n) i)
    fun n i x hx => by
      obtain ⟨h1, h2⟩ := discreteEq_bounds hμ (hω i) (hmeas n) (heq n) hx
      exact ⟨h1, h2.trans (hx.2.trans (hle i))⟩
  exact ⟨φ, hφ, β, hμ, hle, fun n => hmeas _, fun n => heq _, hT.comp hφ.tendsto_atTop,
    fun i => (hβ i).2⟩

/-- **p. 303** (Krishna): the convergence to `β*` is uniform almost everywhere, in the sense that it
is uniform outside of a set of arbitrarily small probability. -/
theorem claim_G_j (h : IsGridLimit μ w ω T βn β) (i : ι) {ε : ENNReal} (hε : 0 < ε) :
    ∃ t, MeasurableSet t ∧ μ i t ≤ ε ∧
      TendstoUniformlyOn (fun n => βn n i) (β i) atTop (Set.Icc 0 (w i) \ t) :=
  uniform_off_small (fun n => proposition_G_1_nondecreasing h.law (h.omega_pos i).le (h.meas n)
    (h.eq n) i) (h.monotoneOn i) (h.lim i) hε

/-! ### Without ties the limit is an equilibrium -/

namespace IsGridLimit

variable (h : IsGridLimit μ w ω T βn β)

include h

/-- If no rival makes any bid with positive probability, the probability of winning is the
probability that all others bid at most `b`. -/
theorem winChance_eq_capLe {i : ι} {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ j, j ≠ i → μ j {x | β j x = b} = 0) : winChance 0 μ β i b = capLe μ β i b := by
  rw [winChance_eq_prod h.aemeasurable hb h0, capLe_eq_prod]
  refine Finset.prod_congr rfl fun j hj => measureReal_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h0 j (Finset.ne_of_mem_erase hj))] with x hx
  exact propext ⟨fun h1 => le_of_lt h1, fun h1 => lt_of_le_of_ne h1 hx⟩

/-- If ties have probability zero, the limiting strategies are an equilibrium of the auction with
unrestricted bids. -/
theorem isAsymmetricEq_of_no_atoms (h0 : ∀ i j, j ≠ i → ∀ b, μ j {x | β j x = b} = 0) :
    IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β := by
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 0) h.aemeasurable]
  intro i x hx b
  obtain ⟨h1, h2⟩ := h.bounds hx
  rw [firstPrice_interimPayoff, firstPrice_interimPayoff,
    h.winChance_eq_capLe h1 fun j hj => h0 i j hj _]
  rcases lt_or_ge b 0 with hb | hb
  · rw [winChance_of_lt_reserve _ _ _ hb, zero_mul]
    exact mul_nonneg (capLe_nonneg _ _) (sub_nonneg.2 h2)
  · rw [h.winChance_eq_capLe hb fun j hj => h0 i j hj _]
    exact h.optimal hx hb

/-! ### There are no ties -/

/-- Two bidders do not make the same bid with positive probability, if it can win. -/
theorem no_common_atom {i j : ι} (hij : j ≠ i) {b : ℝ} (hb : 0 ≤ b)
    (hall : ∀ k, μ k {x | β k x ≤ b} ≠ 0) (hi : μ i {x | β i x = b} ≠ 0) :
    μ j {x | β j x = b} = 0 := by
  by_contra hj
  have : Nonempty ι := ⟨i⟩
  have h1 : Measure.pi μ (Set.univ.pi fun k =>
      if k = i ∨ k = j then {x | β k x = b} else {x | β k x ≤ b}) ≠ 0 := by
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    by_cases hk : k = i ∨ k = j
    · rw [ite_eq_left hk]
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    · rw [ite_eq_right hk]
      exact hall k
  refine h1 (measure_mono_null (fun y hy => ?_) (ae_iff.1 h.unique_winner))
  have h2 : ∀ k, β k (y k) ≤ b := fun k => by
    have := hy k (Set.mem_univ k)
    by_cases hk : k = i ∨ k = j
    · simp only [hk, ite_true] at this
      exact le_of_eq this
    · simpa only [hk, ite_false, Set.mem_ofPred_eq] using this
  have h3 : ∀ k, k = i ∨ k = j → k ∈ winners 0 fun j => β j (y j) := fun k hk => by
    have := hy k (Set.mem_univ k)
    simp only [hk, ite_true] at this
    have h4 : β k (y k) = b := this
    exact mem_winners.2 ⟨h4 ▸ hb, fun l => h4 ▸ h2 l⟩
  have h5 : 1 < (winners 0 fun j => β j (y j)).card :=
    Finset.one_lt_card.2 ⟨i, h3 i (Or.inl rfl), j, h3 j (Or.inr rfl), hij.symm⟩
  exact h5.ne'

/-- If bidder `j` bids `b` with positive probability, then no other bidder makes a bid just below
`b`: he would rather bid `b` and win against the bids `b` of bidder `j`. -/
theorem gap_below {j k : ι} (hjk : j ≠ k) {b : ℝ} (hb : 0 < b)
    (hj : μ j {x | β j x = b} ≠ 0) :
    ∀ᶠ c in 𝓝[<] b, ∀ x ∈ Set.Ioc 0 (w k), ¬ (c < β k x ∧ β k x < b) := by
  classical
  -- the gain in the probability of winning
  set q := (Measure.pi μ).real {y | (∀ l, l ≠ k → β l (y l) ≤ b) ∧ β j (y j) = b} with hq
  have hq0 : 0 < q := by
    refine measureReal_nonneg.lt_of_ne fun h0 => ?_
    rw [eq_comm, measureReal_eq_zero_iff] at h0
    have h1 : Measure.pi μ (Set.univ.pi fun l =>
        if l = j then {x | β l x = b} else if l = k then Set.univ else {x | β l x ≤ b}) ≠ 0 := by
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
      by_cases hl : l = j
      · subst hl; simpa using hj
      · by_cases hl' : l = k
        · rw [ite_eq_right hl, ite_eq_left hl']; simp
        · simp only [hl, hl', ite_false]
          intro h2
          have := capLe_pos_iff.1 (h.capLe_pos k hb) l hl'
          rw [measureReal_def, h2] at this
          simp at this
    refine h1 (measure_mono_null (fun y hy => ?_) h0)
    have h3 : β j (y j) = b := by simpa using hy j (Set.mem_univ j)
    refine ⟨fun l hl => ?_, h3⟩
    by_cases hlj : l = j
    · rw [hlj, h3]
    · have := hy l (Set.mem_univ l)
      simpa only [hlj, hl, ite_false, Set.mem_ofPred_eq] using this
  have hgain : ∀ a, a < b → capLe μ β k a + q ≤ capLe μ β k b := by
    intro a ha
    have hm : NullMeasurableSet {y : ι → ℝ | ∀ l, l ≠ k → β l (y l) ≤ a} (Measure.pi μ) :=
      nullMeasurableSet_others (I := Set.Iic a) measurableSet_Iic h.aemeasurable k
    have hd : Disjoint {y : ι → ℝ | (∀ l, l ≠ k → β l (y l) ≤ b) ∧ β j (y j) = b}
        {y : ι → ℝ | ∀ l, l ≠ k → β l (y l) ≤ a} :=
      Set.disjoint_left.2 fun y hy1 hy2 => by
        have := hy2 j hjk
        rw [hy1.2] at this
        exact absurd ha (not_lt.2 this)
    rw [capLe, capLe, add_comm, hq, ← measureReal_union₀ hm hd.aedisjoint]
    refine measureReal_mono fun y hy => ?_
    rcases hy with hy | hy
    · exact hy.1
    · exact fun l hl => (hy l hl).trans ha.le
  -- the profit of a bidder who bids more than `b / 2`
  set v := capLe μ β k (b / 4) * (b / 4) with hv
  have hv0 : 0 < v := mul_pos (h.capLe_pos k (by positivity)) (by positivity)
  have hlt : max (b / 2) (b - q * v / (1 + q)) < b :=
    max_lt (half_lt_self hb) (sub_lt_self _ (by positivity))
  filter_upwards [Ioo_mem_nhdsLT hlt] with c hc x hx hxb
  obtain ⟨h1, h2⟩ := hxb
  set a := β k x with ha
  have hx' : x ∈ Set.Icc 0 (w k) := ⟨hx.1.le, hx.2⟩
  have hax : a < x := (h.profit_pos hx).2
  have hab : b / 2 < a := (le_max_left _ _).trans_lt (hc.1.trans h1)
  have k1 := h.optimal hx' (b := b / 4) (by positivity)
  have k2 := h.optimal hx' hb.le
  have k3 := hgain a h2
  have k4 := capLe_le_one (μ := μ) (β := β) k a
  have k5 := capLe_nonneg (μ := μ) (β := β) k a
  rw [← ha] at k1 k2
  have k6 : v ≤ x - a := by
    have e1 : v ≤ capLe μ β k (b / 4) * (x - b / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (capLe_nonneg _ _)
    have e2 : capLe μ β k a * (x - a) ≤ 1 * (x - a) :=
      mul_le_mul_of_nonneg_right k4 (by linarith)
    linarith
  have k7 : b - a < q * v / (1 + q) := by
    have := (le_max_right (b / 2) (b - q * v / (1 + q))).trans_lt (hc.1.trans h1)
    linarith
  rw [lt_div_iff₀ (by positivity)] at k7
  have k8 : (capLe μ β k a + q) * (x - b) ≤ capLe μ β k a * (x - a) := by
    rcases le_or_gt 0 (x - b) with e | e
    · exact (mul_le_mul_of_nonneg_right k3 e).trans k2
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) e.le).trans
        (mul_nonneg k5 (by linarith))
  have k9 : capLe μ β k a * (b - a) ≤ 1 * (b - a) :=
    mul_le_mul_of_nonneg_right k4 (by linarith)
  have k10 : q * v ≤ q * (x - a) := mul_le_mul_of_nonneg_left k6 hq0.le
  linarith [mul_comm q (b - a)]

/-- **No bid is made with positive probability** under the limiting strategies, if there are at
least two bidders. -/
theorem no_atoms {j k : ι} (hkj : k ≠ j) (b : ℝ) : μ j {x | β j x = b} = 0 := by
  by_contra hj
  obtain ⟨x, hxb, hx⟩ := exists_mem_of_ae (h.law j).mem hj
  have hxb' : β j x = b := hxb
  obtain ⟨h1, h2⟩ := h.profit_pos hx
  have hb : 0 ≤ b := hxb' ▸ (h.bounds ⟨hx.1.le, hx.2⟩).1
  rw [hxb'] at h1 h2
  have hall : ∀ l, μ l {x | β l x ≤ b} ≠ 0 := fun l => by
    by_cases hl : l = j
    · subst hl
      exact fun h0 => hj (measure_mono_null (fun y (hy : β l y = b) => hy.le) h0)
    · intro h0
      have := capLe_pos_iff.1 h1 l hl
      rw [measureReal_def, h0] at this
      simp at this
  have hother : ∀ l, l ≠ j → μ l {x | β l x = b} = 0 := fun l hl =>
    h.no_common_atom hl hb hall hj
  rcases hb.eq_or_lt with hb0 | hb0
  · -- a bid of `0`: the others bid `0` with positive probability as well
    refine hall k (measure_mono_null (t := {x | β k x = b} ∪ (Set.Ioc 0 (w k))ᶜ) (fun y hy => ?_)
      (measure_union_null (hother k hkj) (ae_iff.1 (h.law k).mem)))
    by_cases hyI : y ∈ Set.Ioc 0 (w k)
    · refine Or.inl (le_antisymm hy ?_)
      rw [← hb0]
      exact (h.bounds ⟨hyI.1.le, hyI.2⟩).1
    · exact Or.inr hyI
  · have hgap : ∀ᶠ c in 𝓝[<] b, ∀ l, l ≠ j → ∀ x ∈ Set.Ioc 0 (w l),
        ¬ (c < β l x ∧ β l x < b) := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : l = j
      · exact Eventually.of_forall fun c hn => absurd hl hn
      · exact (h.gap_below (Ne.symm hl) hb0 hj).mono fun c hc _ => hc
    obtain ⟨c, hc, hc0, hcb⟩ := (hgap.and (Ioo_mem_nhdsLT hb0)).exists
    have h3 : capLe μ β j b ≤ capLe μ β j c := by
      rw [capLe_eq_prod, capLe_eq_prod]
      refine le_of_eq (Finset.prod_congr rfl fun l hl => measureReal_congr ?_)
      have hl' := Finset.ne_of_mem_erase hl
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hother l hl'), (h.law l).mem] with y hy hyI
      refine propext ⟨fun (h4 : β l y ≤ b) => ?_, fun (h4 : β l y ≤ c) => h4.trans hcb.le⟩
      exact not_lt.1 fun h5 => hc l hl' y hyI ⟨h5, lt_of_le_of_ne h4 hy⟩
    have h4 := h.optimal (i := j) ⟨hx.1.le, hx.2⟩ hc0.le
    rw [hxb'] at h4
    have h5 : capLe μ β j b * (x - c) ≤ capLe μ β j b * (x - b) :=
      (mul_le_mul_of_nonneg_right h3 (by linarith)).trans h4
    have := le_of_mul_le_mul_left h5 h1
    linarith

end IsGridLimit

/-! ### The limit is an equilibrium -/

/-- **p. 303** (Krishna): if the limiting strategies are strictly increasing, it follows immediately
that they are an equilibrium of the auction with unrestricted bids, because ties occur with
probability zero. -/
theorem claim_G_k (h : IsGridLimit μ w ω T βn β)
    (hs : ∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i))) :
    IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β := by
  refine h.isAsymmetricEq_of_no_atoms fun i j _ b => ?_
  by_cases hex : ∃ x ∈ Set.Icc 0 (w j), β j x = b
  · obtain ⟨x, hx, hxb⟩ := hex
    refine measure_mono_null (t := {x} ∪ (Set.Ioc 0 (w j))ᶜ) (fun y hy => ?_)
      (measure_union_null ((h.law j).atomless x) (ae_iff.1 (h.law j).mem))
    by_cases hyI : y ∈ Set.Ioc 0 (w j)
    · exact Or.inl ((hs j).injOn ⟨hyI.1.le, hyI.2⟩ hx (hxb ▸ hy))
    · exact Or.inr hyI
  · refine measure_mono_null (t := (Set.Ioc 0 (w j))ᶜ) (fun y hy hyI => ?_)
      (ae_iff.1 (h.law j).mem)
    exact hex ⟨y, ⟨hyI.1.le, hyI.2⟩, hy⟩

/-- **p. 303** (Krishna): the limiting strategies are indeed strictly increasing, if there are at
least two bidders and every interval of values in `[0, ω_i]` has positive probability. -/
theorem claim_G_l [Nontrivial ι] (h : IsGridLimit μ w ω T βn β) (i : ι)
    (hpos : ∀ a b, 0 ≤ a → a < b → b ≤ w i → μ i (Set.Ioo a b) ≠ 0) :
    StrictMonoOn (β i) (Set.Icc 0 (w i)) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (h.monotoneOn i hx hy hxy.le) fun he => ?_
  obtain ⟨k, hk⟩ := exists_ne i
  refine hpos x y hx.1 hxy hy.2 (measure_mono_null (fun z hz => ?_) (h.no_atoms hk (β i x)))
  have hzI : z ∈ Set.Icc 0 (w i) := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  exact le_antisymm ((h.monotoneOn i hzI hy hz.2.le).trans he.ge)
    (h.monotoneOn i hx hzI hz.1.le)

/-- **p. 303** (Krishna): the limit `β*` of equilibria with discrete bids is an equilibrium of the
auction with unrestricted bids. At every value the bid `β_i*(x)` is optimal against every real
bid. -/
theorem claim_G_m (h : IsGridLimit μ w ω T βn β) :
    IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β :=
  h.isAsymmetricEq_of_no_atoms fun _ _ hij b => h.no_atoms hij.symm b

end Krishna.EquilibriumExistence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of equilibrium in asymmetric first-price auctions

Krishna, *Auction Theory*, Appendix G, pp. 299-304: the results of the two steps together.

* `claim_G_a`: payoffs are discontinuous in the bids, the difficulty described on p. 299.
* `firstPrice_equilibrium_exists_general`: an equilibrium of the first-price auction with any number
  of bidders whose values are independent with any laws without atoms, possibly on different
  intervals `[0, ω_i]`, if values close to `0` are possible for everybody. The bid `β_i(x)` is
  optimal at every `x ∈ [0, ω_i]` against every real bid.
* `firstPrice_equilibrium_exists`: for the distributions of the book, with strictly increasing
  strategies; `firstPrice_equilibrium_exists_two`: for two bidders, in the terms of Chapter 4, so
  that Propositions 4.4 and 4.5 are not about an empty set of equilibria.
* `equation_G_5`, `claim_G_p`, `claim_G_q`: the differential equations (4.18) as necessary
  conditions, their singularity at `b = 0`, and a solution of the boundary value problem.
* Examples: power distributions, and three bidders with uniform values on different intervals.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

/-! ### Discontinuous payoffs -/

/-- **p. 299** (Krishna): the payoffs in a first-price auction are discontinuous in the bids. If
bidder 1 bids `b₁`, his payoff is zero if `b₂ > b₁` and half of `x - b₁` if `b₂ = b₁`. -/
theorem claim_G_a {b₁ x : ℝ} (hb : 0 ≤ b₁) (hx : x ≠ b₁) :
    (∀ b₂, b₁ < b₂ → (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x = 0) ∧
      (firstPrice (Fin 2) 0).payoff ![b₁, b₁] 0 x = 1 / 2 * (x - b₁) ∧
      ¬ ContinuousAt (fun b₂ => (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x) b₁ := by
  have hpay : ∀ b₂, (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x =
      pairWin 0 b₁ b₂ * (x - b₁) := fun b₂ => by
    rw [firstPrice_payoff, winProb_eq_pairWin]; simp
  have h1 : ∀ b₂, b₁ < b₂ → (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x = 0 := fun b₂ h => by
    rw [hpay, pairWin_of_lt h, zero_mul]
  have h2 : (firstPrice (Fin 2) 0).payoff ![b₁, b₁] 0 x = 1 / 2 * (x - b₁) := by
    rw [hpay, pairWin_self hb]
  refine ⟨h1, h2, fun hc => hx ?_⟩
  have h3 : Tendsto (fun b₂ => (firstPrice (Fin 2) 0).payoff ![b₁, b₂] 0 x) (𝓝[>] b₁) (𝓝 0) :=
    tendsto_nhds_of_eventually_eq (by
      filter_upwards [self_mem_nhdsWithin] with b₂ hb₂ using h1 b₂ hb₂)
  have h4 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h3
  simp only [h2] at h4
  linarith

/-! ### Existence -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Existence of equilibrium with unrestricted bids**, for all laws of the values without atoms on
`[0, w_i]` under which values close to `0` have positive probability. The strategies are
nondecreasing, nobody with a positive value bids his value or more, and no rival makes any bid with
positive probability. They are the limit of equilibria with discrete bids. -/
theorem firstPrice_equilibrium_exists_general {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {w : ι → ℝ} (hμ : ∀ i, IsValueLaw (μ i) (w i)) :
    ∃ (ω : ℝ) (T : ℕ → ℕ) (βn : ℕ → ι → ℝ → ℝ) (β : ι → ℝ → ℝ), IsGridLimit μ w ω T βn β ∧
      (∀ i, MonotoneOn (β i) (Set.Icc 0 (w i))) ∧
      (∀ i, ∀ x ∈ Set.Icc 0 (w i), 0 ≤ β i x ∧ β i x ≤ x) ∧
      (∀ i, ∀ x ∈ Set.Ioc 0 (w i), β i x < x) ∧
      (∀ i j, j ≠ i → ∀ b, μ j {x | β j x = b} = 0) ∧
      IsAsymmetricEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) β := by
  have hw : ∀ i, 0 < w i := fun i => (hμ i).width_pos
  set ω := ∑ i, w i with hω
  have hω0 : 0 ≤ ω := Finset.sum_nonneg fun i _ => (hw i).le
  have hle : ∀ i, w i ≤ ω := fun i =>
    Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
  have hex : ∀ n : ℕ, ∃ β : ι → ℝ → ℝ, (∀ i, Monotone (β i)) ∧ (∀ i x, β i x ∈ gridBids ω n) ∧
      IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω n) β := fun n =>
    proposition_G_1_general (fun j => (hμ j).atomless) (fun i => (hw i).le) hω0 n
  choose βn hm _ heq using hex
  obtain ⟨φ, -, β, h⟩ := claim_G_i (T := fun n => n) hμ hle
    (fun n j => (hm n j).measurable.aemeasurable) heq tendsto_id
  exact ⟨ω, _, _, β, h, h.monotoneOn, fun i x hx => h.bounds hx, fun i x hx => (h.profit_pos hx).2,
    fun i j hij b => h.no_atoms hij.symm b, claim_G_m h⟩

/-- Every interval of values has positive probability under a distribution of Appendix A. -/
theorem law_Ioo_ne_zero {D : ValueDist} {w : ℝ} (hw : D.ω = (w : EReal)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ w) : D.law (Set.Ioo a b) ≠ 0 := fun h0 => by
  obtain ⟨x, hx, hx'⟩ :=
    exists_mem_Ioo_of_ae hw (measure_eq_zero_iff_ae_notMem.1 h0) ha hab hb
  exact hx' hx

/-- **Existence of equilibrium in asymmetric first-price auctions** (Krishna, pp. 299, 303). There
are `N ≥ 2` bidders, whose values are independent with distributions `F_i` on `[0, ω_i]`. The
distributions and the `ω_i` can all be different, and the only regularity is that of Appendix A: a
density that is continuous and positive on `(0, ω_i)`. Then the auction with unrestricted bids has
an equilibrium in strictly increasing strategies with `β_i(0) = 0` and `0 < β_i(x) < x` for
`x > 0`. -/
theorem firstPrice_equilibrium_exists [Nontrivial ι] {D : ι → ValueDist} {w : ι → ℝ}
    (hw : ∀ i, (D i).ω = (w i : EReal)) :
    ∃ β : ι → ℝ → ℝ, (∀ i, StrictMonoOn (β i) (closedSupport (D i).ω)) ∧ (∀ i, β i 0 = 0) ∧
      (∀ i, ∀ x ∈ Set.Ioc 0 (w i), 0 < β i x ∧ β i x < x) ∧
      @IsAsymmetricEq ι _ _ (firstPrice ι 0) (fun i => (D i).law)
        (fun i => (D i).isProbabilityMeasure_law) (fun i => closedSupport (D i).ω) β := by
  have hp : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  obtain ⟨ω, T, βn, β, h, -, h2, h3, -, h5⟩ :=
    firstPrice_equilibrium_exists_general (μ := fun i => (D i).law) fun i => isValueLaw_law (hw i)
  have hs : ∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i)) := fun i =>
    claim_G_l h i fun a b ha hab hb => law_Ioo_ne_zero (hw i) ha hab hb
  have h0 : ∀ i, (0 : ℝ) ∈ Set.Icc 0 (w i) := fun i => ⟨le_rfl, (highestValue_pos hw i).le⟩
  have hz : ∀ i, β i 0 = 0 := fun i => le_antisymm (h2 i 0 (h0 i)).2 (h2 i 0 (h0 i)).1
  refine ⟨β, fun i => ?_, hz, fun i x hx => ⟨?_, h3 i x hx⟩, ?_⟩
  · simpa only [hw, closedSupport_coe] using hs i
  · have := hs i (h0 i) ⟨hx.1.le, hx.2⟩ hx.1
    rwa [hz i] at this
  · simpa only [hw, closedSupport_coe] using h5

/-- **Existence with two bidders**, for the equilibrium notion `IsFirstPriceEq` of §4.3. By the
results of Chapter 4 the strategies are also continuous. -/
theorem firstPrice_equilibrium_exists_two {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ}
    (hw : ∀ i, (D i).ω = (w i : EReal)) :
    ∃ β : Fin 2 → ℝ → ℝ, IsFirstPriceEq D β ∧ (∀ i, AEMeasurable (β i) (D i).law) ∧
      ∀ i, β i 0 = 0 ∧ StrictMonoOn (β i) (Set.Icc 0 (w i)) ∧
        ContinuousOn (β i) (Set.Icc 0 (w i)) := by
  obtain ⟨β, h1, h2, -, h4⟩ := firstPrice_equilibrium_exists hw
  have hm : ∀ i, AEMeasurable (β i) (D i).law := fun i =>
    aemeasurable_of_monotoneOn (h1 i).monotoneOn
  exact ⟨β, h4, hm, fun i => firstPriceEq_closed hw hm h4 i (h2 i).ge⟩

/-- **p. 303** (Krishna), for two bidders: the convergence of the equilibria with discrete bids to
`β*` is uniform on all of `[0, ω_i]`, because the limiting strategies are continuous. -/
theorem claim_G_j_two {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ}
    [∀ i, IsProbabilityMeasure (D i).law] (hw : ∀ i, (D i).ω = (w i : EReal)) {ω : ℝ}
    {T : ℕ → ℕ} {βn : ℕ → Fin 2 → ℝ → ℝ} {β : Fin 2 → ℝ → ℝ}
    (h : IsGridLimit (fun i => (D i).law) w ω T βn β) (i : Fin 2) :
    TendstoUniformlyOn (fun n => βn n i) (β i) atTop (Set.Icc 0 (w i)) := by
  have h1 : IsFirstPriceEq D β := by
    have := claim_G_m h
    unfold IsFirstPriceEq
    simpa only [hw, closedSupport_coe] using this
  have h0 : 0 ≤ β i 0 := (h.bounds ⟨le_rfl, (highestValue_pos hw i).le⟩).1
  exact uniform_of_continuousOn (fun n => proposition_G_1_nondecreasing h.law (h.omega_pos i).le
    (h.meas n) (h.eq n) i) (h.monotoneOn i)
    (firstPriceEq_closed hw h.aemeasurable h1 i h0).2.2 (h.lim i)

/-! ### The differential equations -/

/-- **(G.5)** (Krishna, p. 304): in every equilibrium with two bidders the inverse bidding
strategies satisfy `φ_j'(b) = F_j(φ_j(b)) / f_j(φ_j(b)) × 1 / (φ_i(b) - b)` for all bids `b` between
`0` and the highest bid. The differentiability of `φ_j` is a conclusion. -/
theorem equation_G_5 {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}
    {φ : Fin 2 → ℝ → ℝ} (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (φ j) ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b :=
  equation_4_18 hw hβ h hφ hij hb

/-- **p. 304** (Krishna): at `b = 0`, where the boundary condition `φ_i(0) = 0` holds, the
right-hand side of (G.5) has the form `0 / 0`. -/
theorem claim_G_p (D : Fin 2 → ValueDist) {φ : Fin 2 → ℝ → ℝ} (h0 : ∀ i, φ i 0 = 0)
    (i j : Fin 2) : (D j).F (φ j 0) = 0 ∧ (D j).f (φ j 0) * (φ i 0 - 0) = 0 := by
  rw [h0, h0, sub_zero, mul_zero]
  exact ⟨(D j).F_zero, rfl⟩

/-- **p. 304** (Krishna): these difficulties can be overcome. The system (G.5) has a solution
with the boundary conditions `φ_i(0) = 0`, continuous and strictly increasing on `[0, b̄]`, and with
`φ_i(b̄) = ω_i` at a common highest bid `b̄`. The proof uses the existence of an equilibrium,
not the theory of differential equations. -/
theorem claim_G_q {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ} (hw : ∀ i, (D i).ω = (w i : EReal)) :
    ∃ (φ : Fin 2 → ℝ → ℝ) (top : ℝ), 0 < top ∧
      (∀ i, φ i 0 = 0 ∧ φ i top = w i ∧ StrictMonoOn (φ i) (Set.Icc 0 top) ∧
        ContinuousOn (φ i) (Set.Icc 0 top)) ∧
      ∀ i j, j ≠ i → ∀ b ∈ Set.Ioo 0 top,
        b < φ i b ∧
        HasDerivAt (φ j) ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b := by
  obtain ⟨β, h, hβ, -⟩ := firstPrice_equilibrium_exists_two hw
  obtain ⟨ψ, hψ⟩ := firstPriceEq_exists_inverse hw hβ h
  have hw0 : ∀ i, w i ∈ Set.Ioc 0 (w i) := fun i => ⟨highestValue_pos hw i, le_rfl⟩
  have htop : ∀ i, β i (w i) = β 0 (w 0) := fun i => equation_4_16 hw hβ h i 0
  set φ : Fin 2 → ℝ → ℝ := fun i b => if b ≤ 0 then 0 else ψ i b with hφd
  have hφ0 : ∀ i, φ i 0 = 0 := fun i => by simp [hφd]
  have hφpos : ∀ i b, 0 < b → φ i b = ψ i b := fun i b hb => by simp [hφd, not_le.2 hb]
  have hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x := fun i x hx => by
    rw [hφpos i _ (firstPriceEq_bid_pos hw hβ h i hx)]
    exact hψ i x hx
  have hpos : 0 < β 0 (w 0) := firstPriceEq_bid_pos hw hβ h 0 (hw0 0)
  refine ⟨φ, β 0 (w 0), hpos, fun i => ⟨hφ0 i, ?_, ?_, ?_⟩, fun i j hij b hb => ⟨?_, ?_⟩⟩
  · rw [← htop i]
    exact hφ i _ (hw0 i)
  · have h1 := firstPriceEq_inverse_strictMonoOn hw hβ h hφ i
    rw [htop i] at h1
    intro b hb c hc hbc
    have hc0 : c ∈ Set.Ioc 0 (β 0 (w 0)) := ⟨hb.1.trans_lt hbc, hc.2⟩
    rcases hb.1.eq_or_lt with h2 | h2
    · rw [← h2, hφ0]
      exact (firstPriceEq_inverse_mem hw hβ h hφ i (htop i ▸ hc0)).1.1
    · exact h1 ⟨h2, hb.2⟩ hc0 hbc
  · have h1 := firstPriceEq_inverse_continuousOn hw hβ h hφ i
    rw [htop i] at h1
    intro b hb
    rcases hb.1.eq_or_lt with h2 | h2
    · subst h2
      have h3 := firstPriceEq_inverse_tendsto_zero hw hβ h hφ i
      have h4 : ContinuousWithinAt (φ i) (Set.Ioi 0) 0 := by
        rw [ContinuousWithinAt, hφ0]; exact h3
      exact (continuousWithinAt_Ioi_iff_Ici.1 h4).mono Set.Icc_subset_Ici_self
    · have h3 : ContinuousWithinAt (φ i) (Set.Ioc 0 (β 0 (w 0))) b := h1 b ⟨h2, hb.2⟩
      refine h3.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2)]
        with c hc hc' using ⟨hc', hc.2⟩
  · exact firstPriceEq_lt_inverse hw hβ h hφ i (by rw [htop i]; exact ⟨hb.1, hb.2.le⟩)
  · exact equation_G_5 hw hβ h hφ hij (by rw [htop i]; exact hb)

/-! ### Examples -/

/-- Two bidders with values on `[0, 1]` distributed according to `x` and `x²`: the auction has an
equilibrium in strictly increasing, continuous strategies. The two distributions differ. -/
theorem firstPrice_example_power :
    (ValueDist.powerDist 1 one_pos).F (1 / 2) ≠ (ValueDist.powerDist 2 two_pos).F (1 / 2) ∧
      ∃ β : Fin 2 → ℝ → ℝ,
        IsFirstPriceEq ![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] β ∧
          ∀ i, StrictMonoOn (β i) (Set.Icc 0 1) ∧ ContinuousOn (β i) (Set.Icc 0 1) := by
  constructor
  · rw [ValueDist.powerDist_F one_pos ⟨by norm_num, by norm_num⟩,
      ValueDist.powerDist_F two_pos ⟨by norm_num, by norm_num⟩]
    norm_num
  · obtain ⟨β, h, -, h2⟩ := firstPrice_equilibrium_exists_two
      (D := ![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos]) (w := fun _ => 1)
      (fun i => by fin_cases i <;> rfl)
    exact ⟨β, h, fun i => (h2 i).2⟩

/-- The hypotheses `IsGridLimit` of the results on limits can be met: with the two distributions of
`firstPrice_example_power` there is a convergent sequence of equilibria with discrete bids. -/
theorem isGridLimit_example :
    ∃ (ω : ℝ) (T : ℕ → ℕ) (βn : ℕ → Fin 2 → ℝ → ℝ) (β : Fin 2 → ℝ → ℝ),
      @IsGridLimit (Fin 2) _ _
        (fun i => (![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] i).law)
        (fun _ => ValueDist.isProbabilityMeasure_law _) (fun _ => 1) ω T βn β := by
  have hp : ∀ i : Fin 2, IsProbabilityMeasure
      (![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] i).law :=
    fun _ => ValueDist.isProbabilityMeasure_law _
  obtain ⟨ω, T, βn, β, h, -⟩ := firstPrice_equilibrium_exists_general
    (μ := fun i : Fin 2 =>
      (![ValueDist.powerDist 1 one_pos, ValueDist.powerDist 2 two_pos] i).law) (w := fun _ => 1)
    fun i => isValueLaw_law (by fin_cases i <;> rfl)
  exact ⟨ω, T, βn, β, h⟩

/-- Three bidders with values distributed uniformly on `[0, 1]`, `[0, 2]` and `[0, 3]`: the auction
has an equilibrium in strictly increasing strategies. -/
theorem firstPrice_example_uniform :
    ∃ β : Fin 3 → ℝ → ℝ, (∀ i : Fin 3, StrictMonoOn (β i) (Set.Icc 0 ((i : ℕ) + 1 : ℝ))) ∧
      @IsAsymmetricEq (Fin 3) _ _ (firstPrice (Fin 3) 0)
        (fun i => (ValueDist.uniformDist ((i : ℕ) + 1 : ℝ) (by positivity)).law)
        (fun _ => ValueDist.isProbabilityMeasure_law _)
        (fun i => Set.Icc 0 ((i : ℕ) + 1 : ℝ)) β := by
  obtain ⟨β, h1, -, -, h4⟩ := firstPrice_equilibrium_exists
    (D := fun i : Fin 3 => ValueDist.uniformDist ((i : ℕ) + 1 : ℝ) (by positivity))
    (w := fun i => ((i : ℕ) + 1 : ℝ)) fun _ => rfl
  simp only [ValueDist.uniformDist_ω, closedSupport_coe] at h1 h4
  exact ⟨β, h1, h4⟩

end Krishna.EquilibriumExistence

set_option linter.style.longLine false
#print axioms Krishna.EquilibriumExistence.cutoffs
#print axioms Krishna.EquilibriumExistence.bidIndex
#print axioms Krishna.EquilibriumExistence.cutoffAt
#print axioms Krishna.EquilibriumExistence.cutoffAt_zero
#print axioms Krishna.EquilibriumExistence.cutoffAt_succ
#print axioms Krishna.EquilibriumExistence.cutoffAt_last
#print axioms Krishna.EquilibriumExistence.bidIndex_le
#print axioms Krishna.EquilibriumExistence.lt_bidIndex_iff
#print axioms Krishna.EquilibriumExistence.bidIndex_mono
#print axioms Krishna.EquilibriumExistence.bidIndex_eq_zero
#print axioms Krishna.EquilibriumExistence.index_eq_of_forall
#print axioms Krishna.EquilibriumExistence.bidIndex_eq_of_mem
#print axioms Krishna.EquilibriumExistence.mem_Ioo_cutoffAt
#print axioms Krishna.EquilibriumExistence.figure_G_1
#print axioms Krishna.EquilibriumExistence.eventually_bidIndex_left
#print axioms Krishna.EquilibriumExistence.eventually_bidIndex_eq
#print axioms Krishna.EquilibriumExistence.exists_cutoffs
#print axioms Krishna.EquilibriumExistence.cutoffs_nonempty
#print axioms Krishna.EquilibriumExistence.convex_cutoffs
#print axioms Krishna.EquilibriumExistence.isClosed_cutoffs
#print axioms Krishna.EquilibriumExistence.isCompact_cutoffs
#print axioms Krishna.EquilibriumExistence.frequently_left_of_ae
#print axioms Krishna.EquilibriumExistence.IsCutoffReply
#print axioms Krishna.EquilibriumExistence.isCutoffReply_of_ae
#print axioms Krishna.EquilibriumExistence.isCutoffReply_of_forall
#print axioms Krishna.EquilibriumExistence.exists_isCutoffReply
#print axioms Krishna.EquilibriumExistence.exists_greatest_reply
#print axioms Krishna.EquilibriumExistence.monotoneOn_difference
#print axioms Krishna.EquilibriumExistence.exists_isCutoffReply_of_differences
#print axioms Krishna.EquilibriumExistence.payoff_bidIndex
#print axioms Krishna.EquilibriumExistence.cutoffValue
#print axioms Krishna.EquilibriumExistence.cutoff_integral
#print axioms Krishna.EquilibriumExistence.concaveOn_tail
#print axioms Krishna.EquilibriumExistence.concaveOn_cutoffValue
#print axioms Krishna.EquilibriumExistence.isCutoffReply_iff
#print axioms Krishna.EquilibriumExistence.exists_value
#print axioms Krishna.EquilibriumExistence.convex_isCutoffReply
#print axioms Krishna.EquilibriumExistence.IsCutoffReply.of_tendsto
#print axioms Krishna.EquilibriumExistence.kakutani_fixed_point
#print axioms Krishna.EquilibriumExistence.cutoffProfiles
#print axioms Krishna.EquilibriumExistence.exists_cutoff_equilibrium
#print axioms Krishna.EquilibriumExistence.exists_cutoff_equilibrium_of_differences
#print axioms Krishna.EquilibriumExistence.isCutoffReply_unique
#print axioms Krishna.EquilibriumExistence.claim_G_n
#print axioms Krishna.EquilibriumExistence.bidLevel
#print axioms Krishna.EquilibriumExistence.gridBids
#print axioms Krishna.EquilibriumExistence.bidLevel_zero
#print axioms Krishna.EquilibriumExistence.bidLevel_mono
#print axioms Krishna.EquilibriumExistence.bidLevel_strictMono
#print axioms Krishna.EquilibriumExistence.bidLevel_nonneg
#print axioms Krishna.EquilibriumExistence.zero_mem_gridBids
#print axioms Krishna.EquilibriumExistence.gridBids_nonneg
#print axioms Krishna.EquilibriumExistence.exists_gridBid
#print axioms Krishna.EquilibriumExistence.winProb_update_mono
#print axioms Krishna.EquilibriumExistence.integrable_winProb
#print axioms Krishna.EquilibriumExistence.winChance_nonneg
#print axioms Krishna.EquilibriumExistence.winChance_le_one
#print axioms Krishna.EquilibriumExistence.claim_G_b
#print axioms Krishna.EquilibriumExistence.winChance_congr
#print axioms Krishna.EquilibriumExistence.rivalsAt
#print axioms Krishna.EquilibriumExistence.winProb_eq_inv_rivalsAt
#print axioms Krishna.EquilibriumExistence.rivalsAt_mem
#print axioms Krishna.EquilibriumExistence.measurable_rivalsAt
#print axioms Krishna.EquilibriumExistence.aemeasurable_allBids
#print axioms Krishna.EquilibriumExistence.equation_G_1
#print axioms Krishna.EquilibriumExistence.equation_G_1_printed_false
#print axioms Krishna.EquilibriumExistence.bestBids
#print axioms Krishna.EquilibriumExistence.IsDiscreteEq
#print axioms Krishna.EquilibriumExistence.isDiscreteEq_univ
#print axioms Krishna.EquilibriumExistence.isDiscreteEq_iff
#print axioms Krishna.EquilibriumExistence.equation_G_3
#print axioms Krishna.EquilibriumExistence.claim_G_c
#print axioms Krishna.EquilibriumExistence.bestBids_le
#print axioms Krishna.EquilibriumExistence.lemma_G_1
#print axioms Krishna.EquilibriumExistence.lemma_G_1_printed_false
#print axioms Krishna.EquilibriumExistence.claim_G_e
#print axioms Krishna.EquilibriumExistence.claim_G_e_printed_false
#print axioms Krishna.EquilibriumExistence.stepBid
#print axioms Krishna.EquilibriumExistence.Represents
#print axioms Krishna.EquilibriumExistence.stepBid_mem
#print axioms Krishna.EquilibriumExistence.stepBid_mono
#print axioms Krishna.EquilibriumExistence.represents_stepBid
#print axioms Krishna.EquilibriumExistence.equation_G_4
#print axioms Krishna.EquilibriumExistence.Represents.eq_stepBid
#print axioms Krishna.EquilibriumExistence.claim_G_d
#print axioms Krishna.EquilibriumExistence.claim_G_cutoff
#print axioms Krishna.EquilibriumExistence.claim_G_cutoff_printed_false
#print axioms Krishna.EquilibriumExistence.IsValueLaw
#print axioms Krishna.EquilibriumExistence.IsValueLaw.mk
#print axioms Krishna.EquilibriumExistence.IsValueLaw.atomless
#print axioms Krishna.EquilibriumExistence.IsValueLaw.mem
#print axioms Krishna.EquilibriumExistence.IsValueLaw.low
#print axioms Krishna.EquilibriumExistence.isValueLaw_law
#print axioms Krishna.EquilibriumExistence.exists_mem_of_ae
#print axioms Krishna.EquilibriumExistence.cutoffPayoff
#print axioms Krishna.EquilibriumExistence.aemeasurable_stepBid
#print axioms Krishna.EquilibriumExistence.tendsto_winChance_stepBid
#print axioms Krishna.EquilibriumExistence.concave_increment
#print axioms Krishna.EquilibriumExistence.continuous_of_concave
#print axioms Krishna.EquilibriumExistence.continuous_cutoffPayoff
#print axioms Krishna.EquilibriumExistence.cutoffPayoff_differences
#print axioms Krishna.EquilibriumExistence.claim_G_f
#print axioms Krishna.EquilibriumExistence.claim_G_g
#print axioms Krishna.EquilibriumExistence.claim_G_h
#print axioms Krishna.EquilibriumExistence.isCutoffReply_iff_bestBids
#print axioms Krishna.EquilibriumExistence.claim_G_o
#print axioms Krishna.EquilibriumExistence.proposition_G_1_general
#print axioms Krishna.EquilibriumExistence.highestValue_pos
#print axioms Krishna.EquilibriumExistence.proposition_G_1
#print axioms Krishna.EquilibriumExistence.winChance_pos
#print axioms Krishna.EquilibriumExistence.discreteEq_winChance_zero_pos
#print axioms Krishna.EquilibriumExistence.proposition_G_1_nondecreasing
#print axioms Krishna.EquilibriumExistence.discreteEq_bounds
#print axioms Krishna.EquilibriumExistence.exists_common_subseq
#print axioms Krishna.EquilibriumExistence.helly_selection_real
#print axioms Krishna.EquilibriumExistence.helly_selection
#print axioms Krishna.EquilibriumExistence.uniform_off_small
#print axioms Krishna.EquilibriumExistence.uniform_of_continuousOn
#print axioms Krishna.EquilibriumExistence.tendsto_real_of_eventually_iff
#print axioms Krishna.EquilibriumExistence.eventually_real_le
#print axioms Krishna.EquilibriumExistence.eventually_le_real
#print axioms Krishna.EquilibriumExistence.capLe
#print axioms Krishna.EquilibriumExistence.nullMeasurableSet_others
#print axioms Krishna.EquilibriumExistence.capLe_eq_prod
#print axioms Krishna.EquilibriumExistence.capLe_nonneg
#print axioms Krishna.EquilibriumExistence.capLe_le_one
#print axioms Krishna.EquilibriumExistence.capLe_mono
#print axioms Krishna.EquilibriumExistence.capLe_pos_iff
#print axioms Krishna.EquilibriumExistence.winChance_le_capLe
#print axioms Krishna.EquilibriumExistence.lt_real_le_winChance
#print axioms Krishna.EquilibriumExistence.IsGridLimit
#print axioms Krishna.EquilibriumExistence.IsGridLimit.mk
#print axioms Krishna.EquilibriumExistence.IsGridLimit.law
#print axioms Krishna.EquilibriumExistence.IsGridLimit.le
#print axioms Krishna.EquilibriumExistence.IsGridLimit.meas
#print axioms Krishna.EquilibriumExistence.IsGridLimit.eq
#print axioms Krishna.EquilibriumExistence.IsGridLimit.steps
#print axioms Krishna.EquilibriumExistence.IsGridLimit.lim
#print axioms Krishna.EquilibriumExistence.IsValueLaw.width_pos
#print axioms Krishna.EquilibriumExistence.IsGridLimit.omega_pos
#print axioms Krishna.EquilibriumExistence.IsGridLimit.bounds
#print axioms Krishna.EquilibriumExistence.IsGridLimit.monotoneOn
#print axioms Krishna.EquilibriumExistence.IsGridLimit.aemeasurable
#print axioms Krishna.EquilibriumExistence.IsGridLimit.ae_tendsto
#print axioms Krishna.EquilibriumExistence.IsGridLimit.winChance_upper
#print axioms Krishna.EquilibriumExistence.IsGridLimit.winChance_lower
#print axioms Krishna.EquilibriumExistence.IsGridLimit.exists_bids
#print axioms Krishna.EquilibriumExistence.IsGridLimit.payoff_lower
#print axioms Krishna.EquilibriumExistence.IsGridLimit.optimal
#print axioms Krishna.EquilibriumExistence.IsGridLimit.capLe_pos
#print axioms Krishna.EquilibriumExistence.IsGridLimit.profit_pos
#print axioms Krishna.EquilibriumExistence.IsGridLimit.tendsto_winChance
#print axioms Krishna.EquilibriumExistence.unitFormat
#print axioms Krishna.EquilibriumExistence.countFormat
#print axioms Krishna.EquilibriumExistence.unitFormat_payment
#print axioms Krishna.EquilibriumExistence.countFormat_payment
#print axioms Krishna.EquilibriumExistence.unitFormat_isMeasurable
#print axioms Krishna.EquilibriumExistence.measurable_card_winners
#print axioms Krishna.EquilibriumExistence.countFormat_isMeasurable
#print axioms Krishna.EquilibriumExistence.countFormat_interimPayment
#print axioms Krishna.EquilibriumExistence.IsGridLimit.unique_winner
#print axioms Krishna.EquilibriumExistence.claim_G_i
#print axioms Krishna.EquilibriumExistence.claim_G_j
#print axioms Krishna.EquilibriumExistence.IsGridLimit.winChance_eq_capLe
#print axioms Krishna.EquilibriumExistence.IsGridLimit.isAsymmetricEq_of_no_atoms
#print axioms Krishna.EquilibriumExistence.IsGridLimit.no_common_atom
#print axioms Krishna.EquilibriumExistence.IsGridLimit.gap_below
#print axioms Krishna.EquilibriumExistence.IsGridLimit.no_atoms
#print axioms Krishna.EquilibriumExistence.claim_G_k
#print axioms Krishna.EquilibriumExistence.claim_G_l
#print axioms Krishna.EquilibriumExistence.claim_G_m
#print axioms Krishna.EquilibriumExistence.claim_G_a
#print axioms Krishna.EquilibriumExistence.firstPrice_equilibrium_exists_general
#print axioms Krishna.EquilibriumExistence.law_Ioo_ne_zero
#print axioms Krishna.EquilibriumExistence.firstPrice_equilibrium_exists
#print axioms Krishna.EquilibriumExistence.firstPrice_equilibrium_exists_two
#print axioms Krishna.EquilibriumExistence.claim_G_j_two
#print axioms Krishna.EquilibriumExistence.equation_G_5
#print axioms Krishna.EquilibriumExistence.claim_G_p
#print axioms Krishna.EquilibriumExistence.claim_G_q
#print axioms Krishna.EquilibriumExistence.firstPrice_example_power
#print axioms Krishna.EquilibriumExistence.isGridLimit_example
#print axioms Krishna.EquilibriumExistence.firstPrice_example_uniform
