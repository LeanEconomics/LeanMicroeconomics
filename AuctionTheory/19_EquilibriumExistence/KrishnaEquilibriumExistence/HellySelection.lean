/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.UniformConvergence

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
