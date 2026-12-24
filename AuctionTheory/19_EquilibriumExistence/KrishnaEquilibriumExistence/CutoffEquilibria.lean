/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEquilibriumExistence.CutoffStrategies
import LeanEconomics.FixedPoint.Kakutani
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
