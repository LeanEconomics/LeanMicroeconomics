/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenLocal
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.LeftRightLim

/-!
# Break-even paths

Krishna, *Auction Theory*, Section 9.5, pp. 137-140.

`IsBreakEvenPath V c T z`: the curve `z` is continuous on `[0, T]` and satisfies the break-even
conditions with caps `c` at every price in `[0, T]`.

* `averageCrossing_hasBreakEvenPaths`: under the average crossing condition there is exactly one
  such curve for all caps `c` and all `T`, and it is nondecreasing (`HasBreakEvenPaths`).
* `breakEvenPath V c`: this curve, defined for all prices `p ≥ 0`. A bidder's coordinate increases
  strictly until it reaches his cap (`breakEvenPath_strict`); after that his value stays strictly
  below the price (`IsBreakEvenPath.lt_of_eq`).
* `breakEven_unique`: a stronger form of uniqueness. At each price there is only one point that
  satisfies the break-even conditions, whether or not it is reached along a curve. This is the
  inference that the book makes after (9.7) on p. 138.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-- A continuous curve of solutions of the break-even conditions for the prices in `[0, T]`. -/
def IsBreakEvenPath (V : Valuations ι) (c : ι → ℝ) (T : ℝ) (z : ℝ → ι → ℝ) : Prop :=
  ContinuousOn z (Set.Icc 0 T) ∧ ∀ p ∈ Set.Icc 0 T, BreakEvenAt V c p (z p)

/-- **Existence and uniqueness of increasing break-even paths** (Krishna, the hypothesis of
Lemma 9.1, p. 137), for all caps `c`: the signals of the bidders who have dropped out, and the
highest signals of the active ones. -/
def HasBreakEvenPaths (V : Valuations ι) : Prop :=
  ∀ c ∈ V.box, ∀ T, 0 ≤ T →
    (∃ z, IsBreakEvenPath V c T z ∧ MonotoneOn z (Set.Icc 0 T)) ∧
      ∀ z z', IsBreakEvenPath V c T z → MonotoneOn z (Set.Icc 0 T) →
        IsBreakEvenPath V c T z' → MonotoneOn z' (Set.Icc 0 T) → Set.EqOn z z' (Set.Icc 0 T)

variable {V : Valuations ι} {c : ι → ℝ}

/-- A shorter piece of a path is a path. -/
theorem IsBreakEvenPath.restrict {T T' : ℝ} {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z)
    (hT : T' ≤ T) : IsBreakEvenPath V c T' z :=
  ⟨h.1.mono (Set.Icc_subset_Icc_right hT), fun p hp => h.2 p ⟨hp.1, hp.2.trans hT⟩⟩

/-- At the price zero the only solution is the zero profile. -/
theorem breakEvenAt_zero (hc : c ∈ V.box) {z : ι → ℝ} : BreakEvenAt V c 0 z ↔ z = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hz := h.mem_box hc
    have h1 := V.v_strict i V.zero_mem hz hz.1 (lt_of_le_of_ne (hz.1 i) (Ne.symm hi))
    rw [V.v_zero] at h1
    exact absurd h1 (not_lt.2 (h.2.2 i).1)
  · rintro rfl
    exact ⟨le_rfl, hc.1, fun i => ⟨(V.v_zero i).le, fun _ => V.v_zero i⟩⟩

/-- The break-even conditions are preserved in limits. -/
theorem breakEvenAt_of_tendsto (hc : c ∈ V.box) {α : Type*} {l : Filter α} [l.NeBot] {p : α → ℝ}
    {z : α → ι → ℝ} {p₀ : ℝ} {z₀ : ι → ℝ} (hp : Filter.Tendsto p l (nhds p₀))
    (hz : Filter.Tendsto z l (nhds z₀)) (h : ∀ᶠ a in l, BreakEvenAt V c (p a) (z a)) :
    BreakEvenAt V c p₀ z₀ := by
  have h0 : 0 ≤ z₀ := ge_of_tendsto hz (h.mono fun a ha => ha.1)
  have h1 : z₀ ≤ c := le_of_tendsto hz (h.mono fun a ha => ha.2.1)
  have hbox : z₀ ∈ V.box := ⟨h0, h1.trans hc.2⟩
  have hv : ∀ i, Filter.Tendsto (fun a => V.v i (z a)) l (nhds (V.v i z₀)) := fun i =>
    (V.v_cont i z₀ hbox).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hz, h.mono fun a ha => ha.mem_box hc⟩)
  refine ⟨h0, h1, fun i => ⟨le_of_tendsto_of_tendsto (hv i) hp
    (h.mono fun a ha => (ha.2.2 i).1), fun hi => ?_⟩⟩
  refine tendsto_nhds_unique (hv i) (hp.congr' ?_)
  filter_upwards [h, (tendsto_pi_nhds.1 hz i).eventually_lt_const hi] with a ha hai
  exact ((ha.2.2 i).2 hai).symm

/-- Near a solution at the price `p₀`, solutions are nondecreasing in the price, and a bidder whose
coordinate does not move between the prices `p < q` has a value below `q`. -/
theorem breakEven_local (hV : V.AverageCrossing) (hc : c ∈ V.box) {p₀ : ℝ} {x₀ : ι → ℝ}
    (h₀ : BreakEvenAt V c p₀ x₀) : ∃ δ > 0, ∀ p q : ℝ, ∀ y z : ι → ℝ, |p - p₀| < δ → p ≤ q →
      dist y x₀ < δ → dist z x₀ < δ → BreakEvenAt V c p y → BreakEvenAt V c q z →
        y ≤ z ∧ ∀ i, p < q → y i = z i → V.v i z < q := by
  have hx := h₀.mem_box hc
  obtain ⟨ε, hε, hN⟩ := crossingNear hV hx fun i => (h₀.2.2 i).1
  have hev : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k, V.v k x₀ < p₀ →
      ∀ u ∈ V.box, dist u x₀ < e → V.v k u < p₀ - e := by
    rw [Filter.eventually_all]; intro k
    by_cases hk : V.v k x₀ < p₀
    · obtain ⟨m, hm1, hm2⟩ := exists_between hk
      obtain ⟨e, he, hb⟩ := Metric.mem_nhdsWithin_iff.1
        ((V.v_cont k x₀ hx).eventually_lt continuousWithinAt_const hm1)
      have h1 : ∀ᶠ e' : ℝ in nhdsWithin 0 (Set.Ioi 0), e' < min e (p₀ - m) :=
        nhdsWithin_le_nhds (eventually_lt_nhds (lt_min he (sub_pos.2 hm2)))
      filter_upwards [h1] with e' he' _ u hu hd
      have h2 : V.v k u < m := hb ⟨hd.trans (he'.trans_le (min_le_left _ _)), hu⟩
      linarith [he'.trans_le (min_le_right _ _)]
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  obtain ⟨δ, ⟨hδv, hδε⟩, hδ0⟩ := ((hev.and (nhdsWithin_le_nhds (eventually_lt_nhds hε))).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, fun p q y z hp hpq hy hz hby hbz => ?_⟩
  have hyb := hby.mem_box hc
  have hzb := hbz.mem_box hc
  have hp' := (abs_lt.1 hp).1
  have hval : ∀ i, ∀ u ∈ V.box, dist u x₀ < δ → p ≤ V.v i u → V.v i x₀ = p₀ := by
    intro i u hu hd hle
    by_contra hne
    have := hδv i (lt_of_le_of_ne (h₀.2.2 i).1 hne) u hu hd
    linarith
  have h1 : ∀ i, y i < z i → V.v i y = p ∧ V.v i z ≤ q ∧ V.v i x₀ = p₀ := fun i hi => by
    have h := (hby.2.2 i).2 (hi.trans_le (hbz.2.1 i))
    exact ⟨h, (hbz.2.2 i).1, hval i y hyb hy h.ge⟩
  have hyz : y ≤ z := by
    refine hN.le hyb hzb (hy.trans hδε) (hz.trans hδε) hpq (fun i hi => ?_) h1
    have h := (hbz.2.2 i).2 (hi.trans_le (hby.2.1 i))
    exact ⟨h, (hby.2.2 i).1, hval i z hzb hz (hpq.trans h.ge)⟩
  refine ⟨hyz, fun i hlt hi => ?_⟩
  by_cases hi₀ : V.v i x₀ = p₀
  · exact hN.lt hyb hzb (hy.trans hδε) (hz.trans hδε) hlt hyz h1 hi hi₀ (hby.2.2 i).1
  · have := hδv i (lt_of_le_of_ne (h₀.2.2 i).1 hi₀) z hzb hz
    linarith

/-- Near each price, a break-even path stays close to its value at that price. -/
theorem IsBreakEvenPath.near {T : ℝ} {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, η ≤ δ ∧ ∀ p ∈ Set.Icc 0 T, |p - p₀| < η → dist (z p) (z p₀) < δ := by
  obtain ⟨η, hη, hd⟩ := Metric.continuousOn_iff.1 h.1 p₀ hp₀ δ hδ
  exact ⟨min η δ, lt_min hη hδ, min_le_right _ _, fun p hp hpp =>
    hd p hp (hpp.trans_le (min_le_left _ _))⟩

/-- **Break-even paths are nondecreasing.** -/
theorem IsBreakEvenPath.monotoneOn (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ}
    {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) : MonotoneOn z (Set.Icc 0 T) := by
  intro p hp q hq hpq
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp.1 hq.2
  have key : Set.Icc p q ⊆ {r | z p ≤ z r} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (le_refl (z p)) ?_
    · rw [Set.inter_comm]
      exact (h.1.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    · rintro r ⟨hr, hr'⟩
      have hrT := hsub (Set.Ico_subset_Icc_self hr')
      obtain ⟨δ, hδ, hloc⟩ := breakEven_local hV hc (h.2 r hrT)
      obtain ⟨η, hη, hηδ, hnear⟩ := h.near hrT hδ
      have h1 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), s ∈ Set.Ioc r q := Ioc_mem_nhdsGT hr'.2
      have h2 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), |s - r| < η :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds r hη)
      filter_upwards [h1, h2] with s hs hsη
      have hsT : s ∈ Set.Icc 0 T := hsub ⟨hr'.1.trans hs.1.le, hs.2⟩
      exact le_trans hr (hloc r s (z r) (z s) (by simpa using hδ) hs.1.le (by simpa using hδ)
        (hnear s hsT hsη) (h.2 r hrT) (h.2 s hsT)).1
  exact key ⟨hpq, le_rfl⟩

/-- **Break-even paths are unique.** -/
theorem IsBreakEvenPath.eqOn (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ}
    {z z' : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) (h' : IsBreakEvenPath V c T z') :
    Set.EqOn z z' (Set.Icc 0 T) := by
  intro q hq
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hq.1.trans hq.2⟩
  have key : Set.Icc 0 T ⊆ {r | z r = z' r} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have : {r | z r = z' r} ∩ Set.Icc 0 T =
          Set.Icc 0 T ∩ (fun r => (z r, z' r)) ⁻¹' {x | x.1 = x.2} := by
        rw [Set.inter_comm]; rfl
      rw [this]
      exact (h.1.prodMk h'.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    · exact ((breakEvenAt_zero hc).1 (h.2 0 h0)).trans
        ((breakEvenAt_zero hc).1 (h'.2 0 h0)).symm
    · rintro r ⟨hr, hr'⟩
      have hrT := Set.Ico_subset_Icc_self hr'
      obtain ⟨δ, hδ, hloc⟩ := breakEven_local hV hc (h.2 r hrT)
      obtain ⟨η, hη, hηδ, hnear⟩ := h.near hrT hδ
      obtain ⟨η', hη', -, hnear'⟩ := h'.near hrT hδ
      rw [← show z r = z' r from hr] at hnear'
      have h1 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), s ∈ Set.Ioc r T := Ioc_mem_nhdsGT hr'.2
      have h2 : ∀ᶠ s in nhdsWithin r (Set.Ioi r), |s - r| < min η η' :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds r (lt_min hη hη'))
      filter_upwards [h1, h2] with s hs hsη
      have hsT : s ∈ Set.Icc 0 T := ⟨hr'.1.trans hs.1.le, hs.2⟩
      have hs1 := hsη.trans_le (min_le_left _ _)
      have hs2 := hsη.trans_le (min_le_right _ _)
      exact le_antisymm
        (hloc s s _ _ (hs1.trans_le hηδ) le_rfl (hnear s hsT hs1) (hnear' s hsT hs2)
          (h.2 s hsT) (h'.2 s hsT)).1
        (hloc s s _ _ (hs1.trans_le hηδ) le_rfl (hnear' s hsT hs2) (hnear s hsT hs1)
          (h'.2 s hsT) (h.2 s hsT)).1
  exact key hq

/-- **Strictness along a path.** If the coordinate of bidder `i` is the same at two prices `p < q`,
then his value at the price `q` is below `q`. -/
theorem IsBreakEvenPath.lt_of_eq (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ}
    {z : ℝ → ι → ℝ} (h : IsBreakEvenPath V c T z) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) {i : ι} (hi : z p i = z q i) : V.v i (z q) < q := by
  have hmono := h.monotoneOn hV hc
  have hqT : q ∈ Set.Icc 0 T := ⟨hp.trans hpq.le, hq⟩
  obtain ⟨δ, hδ, hloc⟩ := breakEven_local hV hc (h.2 q hqT)
  obtain ⟨η, hη, hηδ, hnear⟩ := h.near hqT hδ
  have hr1 : max p (q - η / 2) < q := max_lt hpq (by linarith)
  have hrT : max p (q - η / 2) ∈ Set.Icc 0 T :=
    ⟨hp.trans (le_max_left _ _), hr1.le.trans hq⟩
  have hrd : |max p (q - η / 2) - q| < η := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hr1)]
    linarith [le_max_right p (q - η / 2)]
  refine (hloc _ q _ _ (hrd.trans_le hηδ) hr1.le (hnear _ hrT hrd) (by simpa using hδ)
    (h.2 _ hrT) (h.2 q hqT)).2 i hr1 (le_antisymm (hmono hrT hqT hr1.le i) ?_)
  rw [← hi]
  exact hmono ⟨hp, hpq.le.trans hq⟩ hrT (le_max_left _ _) i

/-- **Existence of break-even paths** (Krishna, Lemma 9.2, pp. 139-140). Under the average crossing
condition there is a break-even path up to every price `T`. -/
theorem exists_breakEvenPath (hV : V.AverageCrossing) (hc : c ∈ V.box) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z, IsBreakEvenPath V c T z := by
  classical
  set S : Set ℝ := {t | t ∈ Set.Icc 0 T ∧ ∃ z, IsBreakEvenPath V c t z} with hS
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT⟩, fun _ => 0, continuousOn_const, fun p hp => ?_⟩
    rw [le_antisymm hp.2 hp.1]
    exact (breakEvenAt_zero hc).2 rfl
  have hbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  set b := sSup S with hb
  have hb0 : 0 ≤ b := le_csSup hbdd h0S
  have hbT : b ≤ T := csSup_le ⟨0, h0S⟩ fun t ht => ht.1.2
  -- paths exist below the supremum
  have hlt : ∀ t, 0 ≤ t → t < b → ∃ z, IsBreakEvenPath V c t z := by
    intro t ht0 htb
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ htb
    obtain ⟨z, hz⟩ := hs.2
    exact ⟨z, hz.restrict hts.le⟩
  -- and at the supremum
  have hbS : ∃ z, IsBreakEvenPath V c b z := by
    rcases hb0.eq_or_lt with hb0' | hb0'
    · rw [← hb0']; exact h0S.2
    choose! Z hZ using hlt
    have hZeq : ∀ t s, 0 ≤ t → t ≤ s → s < b → Z s t = Z t t := fun t s ht hts hsb =>
      ((hZ s (ht.trans hts) hsb).restrict hts).eqOn hV hc (hZ t ht (hts.trans_lt hsb))
        ⟨ht, le_rfl⟩
    have hmono : ∀ i, MonotoneOn (fun t => Z t t i) (Set.Ioo 0 b) := by
      intro i t ht s hs hts
      change Z t t i ≤ Z s s i
      rw [← hZeq t s ht.1.le hts hs.2]
      exact (hZ s hs.1.le hs.2).monotoneOn hV hc ⟨ht.1.le, hts⟩ ⟨hs.1.le, le_rfl⟩ hts i
    have hbd : ∀ i, BddAbove ((fun t => Z t t i) '' Set.Ioo 0 b) := by
      rintro i
      refine ⟨c i, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact ((hZ t ht.1.le ht.2).2 t ⟨ht.1.le, le_rfl⟩).2.1 i
    set L : ι → ℝ := fun i => sSup ((fun t => Z t t i) '' Set.Ioo 0 b) with hL
    have hlim : Filter.Tendsto (fun t => Z t t) (nhdsWithin b (Set.Iio b)) (nhds L) :=
      tendsto_pi_nhds.2 fun i => (hmono i).tendsto_nhdsWithin_Ioo_left
        (Set.nonempty_Ioo.2 hb0') (hbd i)
    have hLb : BreakEvenAt V c b L := by
      have : (nhdsWithin b (Set.Iio b)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hb0'⟩
      refine breakEvenAt_of_tendsto hc (p := fun t => t)
        (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) hlim ?_
      have : ∀ᶠ t in nhdsWithin b (Set.Iio b), t ∈ Set.Ioo 0 b := Ioo_mem_nhdsLT hb0'
      filter_upwards [this] with t ht
      exact (hZ t ht.1.le ht.2).2 t ⟨ht.1.le, le_rfl⟩
    refine ⟨Function.update (fun t => Z t t) b L, fun t ht => ?_, fun t ht => ?_⟩
    · rcases ht.2.lt_or_eq with htb | rfl
      · obtain ⟨s, hts, hsb⟩ := exists_between htb
        have hs0 := ht.1.trans hts.le
        have h1 := (hZ s hs0 hsb).1 t ⟨ht.1, hts.le⟩
        have h2 : nhdsWithin t (Set.Icc 0 b) ≤ nhdsWithin t (Set.Icc 0 s) := by
          refine nhdsWithin_le_of_mem ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hts)] with r hr hr'
          exact ⟨hr.1, le_of_lt hr'⟩
        have h3 : ContinuousWithinAt (Z s) (Set.Icc 0 b) t := h1.mono_left h2
        refine h3.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hts)] with r hr hr'
          rw [Function.update_of_ne (ne_of_lt (lt_trans hr' hsb))]
          exact (hZeq r s hr.1 (le_of_lt hr') hsb).symm
        · rw [Function.update_of_ne htb.ne]
          exact (hZeq t s ht.1 hts.le hsb).symm
      · rw [continuousWithinAt_update_same]
        refine hlim.mono_left (nhdsWithin_mono _ fun r hr => ?_)
        exact lt_of_le_of_ne hr.1.2 hr.2
    · rcases ht.2.lt_or_eq with htb | rfl
      · rw [Function.update_of_ne htb.ne]
        exact (hZ t ht.1 htb).2 t ⟨ht.1, le_rfl⟩
      · rw [Function.update_self]; exact hLb
  rcases hbT.eq_or_lt with hbT' | hbT'
  · rw [← hbT']; exact hbS
  -- otherwise the path could be extended
  exfalso
  obtain ⟨z, hz⟩ := hbS
  obtain ⟨δ, hδ, ζ, hζ0, hζc, hζ⟩ := breakEven_extend hV hc (hz.2 b ⟨hb0, le_rfl⟩)
  have hglue : IsBreakEvenPath V c (b + δ) (fun t => if t ≤ b then z t else ζ t) := by
    have h1 : Set.EqOn (fun t => if t ≤ b then z t else ζ t) z (Set.Icc 0 b) := fun t ht => by
      simp only [ht.2, ↓reduceIte]
    have h2 : Set.EqOn (fun t => if t ≤ b then z t else ζ t) ζ (Set.Icc b (b + δ)) := by
      intro t ht
      rcases ht.1.eq_or_lt with h | h
      · simp only [← h, le_refl, ↓reduceIte, hζ0]
      · simp only [not_le.2 h, ↓reduceIte]
    constructor
    · rw [← Set.Icc_union_Icc_eq_Icc hb0 (by linarith : b ≤ b + δ)]
      exact (hz.1.congr h1).union_of_isClosed (hζc.congr h2) isClosed_Icc isClosed_Icc
    · intro t ht
      by_cases htb : t ≤ b
      · simp only [htb, ↓reduceIte]; exact hz.2 t ⟨ht.1, htb⟩
      · simp only [htb, ↓reduceIte]; exact hζ t ⟨(not_le.1 htb).le, ht.2⟩
  have hmem : min (b + δ) T ∈ S :=
    ⟨⟨le_min (by linarith) hT, min_le_right _ _⟩, _, hglue.restrict (min_le_left _ _)⟩
  have := le_csSup hbdd hmem
  rw [← hb] at this
  exact absurd this (not_le.2 (lt_min (by linarith) hbT'))

/-- **Lemma 9.2, for all prices and all caps** (Krishna, p. 139): under the average crossing
condition the break-even conditions have exactly one continuous solution, and it is
nondecreasing. -/
theorem averageCrossing_hasBreakEvenPaths (hV : V.AverageCrossing) : HasBreakEvenPaths V := by
  intro c hc T hT
  obtain ⟨z, hz⟩ := exists_breakEvenPath hV hc hT
  exact ⟨⟨z, hz, hz.monotoneOn hV hc⟩, fun z z' h _ h' _ => h.eqOn hV hc h'⟩

/-! ### The break-even path for all prices -/

open Classical in
/-- The break-even path with caps `c`, as a function of the price `p ≥ 0`. For the subauction
`Γ(A, x_{N∖A})` the caps are `c_i = ω_i` for `i ∈ A` and `c_i = x_i` for `i ∉ A`; the coordinates in
`A` are then the inverse bidding strategies `φ_i` of the book. -/
noncomputable def breakEvenPath (V : Valuations ι) (c : ι → ℝ) (p : ℝ) : ι → ℝ :=
  if h : ∃ z, IsBreakEvenPath V c p z ∧ MonotoneOn z (Set.Icc 0 p) then h.choose p else 0

/-- `breakEvenPath` agrees with every nondecreasing break-even path. -/
theorem breakEvenPath_eq (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {T : ℝ} {z : ℝ → ι → ℝ}
    (hz : IsBreakEvenPath V c T z) (hm : MonotoneOn z (Set.Icc 0 T)) {p : ℝ}
    (hp : p ∈ Set.Icc 0 T) : breakEvenPath V c p = z p := by
  have h := (H c hc p hp.1).1
  simp only [breakEvenPath, h, ↓reduceDIte]
  exact (H c hc p hp.1).2 _ _ h.choose_spec.1 h.choose_spec.2 (hz.restrict hp.2)
    (hm.mono (Set.Icc_subset_Icc_right hp.2)) ⟨hp.1, le_rfl⟩

/-- `breakEvenPath` is a break-even path. -/
theorem breakEvenPath_isPath (H : HasBreakEvenPaths V) (hc : c ∈ V.box) (T : ℝ) :
    IsBreakEvenPath V c T (breakEvenPath V c) ∧ MonotoneOn (breakEvenPath V c) (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [IsBreakEvenPath, Set.Icc_eq_empty (not_le.2 hT)]
    exact ⟨⟨continuousOn_empty _, fun p hp => absurd hp (Set.notMem_empty p)⟩,
      fun p hp => absurd hp (Set.notMem_empty p)⟩
  obtain ⟨z, hz, hm⟩ := (H c hc T hT).1
  have heq : Set.EqOn (breakEvenPath V c) z (Set.Icc 0 T) := fun p hp =>
    breakEvenPath_eq H hc hz hm hp
  exact ⟨⟨hz.1.congr heq, fun p hp => by rw [heq hp]; exact hz.2 p hp⟩, hm.congr heq.symm⟩

/-- The break-even conditions hold along the path. -/
theorem breakEvenPath_spec (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p : ℝ} (hp : 0 ≤ p) :
    BreakEvenAt V c p (breakEvenPath V c p) :=
  (breakEvenPath_isPath H hc p).1.2 p ⟨hp, le_rfl⟩

/-- The path consists of signal profiles. -/
theorem breakEvenPath_mem (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p : ℝ} (hp : 0 ≤ p) :
    breakEvenPath V c p ∈ V.box := (breakEvenPath_spec H hc hp).mem_box hc

/-- The path starts at the zero profile (Krishna, p. 139). -/
theorem breakEvenPath_zero (H : HasBreakEvenPaths V) (hc : c ∈ V.box) :
    breakEvenPath V c 0 = 0 := (breakEvenAt_zero hc).1 (breakEvenPath_spec H hc le_rfl)

/-- The path is nondecreasing. -/
theorem breakEvenPath_mono (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) : breakEvenPath V c p ≤ breakEvenPath V c q :=
  (breakEvenPath_isPath H hc q).2 ⟨hp, hpq⟩ ⟨hp.trans hpq, le_rfl⟩ hpq

/-- The path is continuous in the price. -/
theorem breakEvenPath_cont (H : HasBreakEvenPaths V) (hc : c ∈ V.box) :
    ContinuousOn (breakEvenPath V c) (Set.Ici 0) := by
  intro p hp
  have h := (breakEvenPath_isPath H hc (p + 1)).1.1 p ⟨hp, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  have hI : ∀ᶠ r in nhdsWithin p (Set.Ici 0), r < p + 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one p))
  filter_upwards [self_mem_nhdsWithin, hI] with r hr hr'
  exact ⟨hr, le_of_lt hr'⟩

/-- A bidder has reached his cap once the price exceeds his value at the caps. -/
theorem breakEvenPath_eq_cap (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {p : ℝ} {i : ι}
    (hp : V.v i c < p) : breakEvenPath V c p i = c i := by
  have hp0 : 0 ≤ p := (V.v_nonneg i hc).trans hp.le
  have h := breakEvenPath_spec H hc hp0
  by_contra hne
  have h1 := (h.2.2 i).2 (lt_of_le_of_ne (h.2.1 i) hne)
  have h2 := V.v_mono i (h.mem_box hc) hc h.2.1
  linarith

/-- **Paths with different caps agree** as long as both leave room: if the path with caps `c` stays
below both caps in every coordinate in which `c` and `c'` differ, at all prices below `T`, then
the two paths are the same up to `T`. This is why the strategies in successive subauctions fit
together (Krishna, (9.8), p. 139). -/
theorem breakEvenPath_agree (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {c' : ι → ℝ}
    (hc' : c' ∈ V.box) {T : ℝ} (hroom : ∀ p, 0 ≤ p → p < T → ∀ i, c i ≠ c' i →
      breakEvenPath V c p i < c i ∧ breakEvenPath V c p i < c' i) {p : ℝ} (hp : p ∈ Set.Icc 0 T) :
    breakEvenPath V c' p = breakEvenPath V c p := by
  have hpath := breakEvenPath_isPath H hc T
  have hlt : ∀ q, 0 ≤ q → q < T → BreakEvenAt V c' q (breakEvenPath V c q) := by
    intro q hq hqT
    have h := breakEvenPath_spec H hc hq
    refine ⟨h.1, fun i => ?_, fun i => ⟨(h.2.2 i).1, fun hi => ?_⟩⟩
    · by_cases hi : c i = c' i
      · rw [← hi]; exact h.2.1 i
      · exact (hroom q hq hqT i hi).2.le
    · by_cases hi' : c i = c' i
      · exact (h.2.2 i).2 (hi' ▸ hi)
      · exact (h.2.2 i).2 (hroom q hq hqT i hi').1
  refine breakEvenPath_eq H hc' (z := breakEvenPath V c) ⟨hpath.1.1, fun q hq => ?_⟩ hpath.2 hp
  rcases hq.2.lt_or_eq with hqT | rfl
  · exact hlt q hq.1 hqT
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0, breakEvenPath_zero H hc]; exact (breakEvenAt_zero hc').2 rfl
  have : (nhdsWithin q (Set.Iio q)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hI : ∀ᶠ t in nhdsWithin q (Set.Iio q), t ∈ Set.Ioo 0 q := Ioo_mem_nhdsLT h0
  refine breakEvenAt_of_tendsto hc' (p := fun t => t) (l := nhdsWithin q (Set.Iio q))
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) ?_ (hI.mono fun t ht => hlt t ht.1.le ht.2)
  refine (hpath.1.1 q hq).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
  exact hI.mono fun t ht => ⟨ht.1.le, ht.2.le⟩

/-! ### Exit prices -/

/-- The price at which coordinate `i` of the path with caps `c` reaches the signal `t`: the inverse
of the strategy `φ_i` (Krishna, p. 137). -/
noncomputable def exitTime (V : Valuations ι) (c : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  sInf {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i}

/-- The set of prices in the definition of `exitTime` is nonempty. -/
theorem exitTime_nonempty (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ}
    (ht : t ≤ c i) : {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i}.Nonempty :=
  ⟨V.v i c + 1, by linarith [V.v_nonneg i hc], by
    rw [breakEvenPath_eq_cap H hc (lt_add_one _)]; exact ht⟩

/-- Exit prices are nonnegative. -/
theorem exitTime_nonneg (i : ι) (t : ℝ) : 0 ≤ exitTime V c i t :=
  Real.sInf_nonneg fun _ hp => hp.1

/-- `φ_i(p) ≥ t` exactly for the prices `p` from the exit price of the signal `t` on. -/
theorem exitTime_le_iff (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ} (ht : t ≤ c i)
    {p : ℝ} (hp : 0 ≤ p) : exitTime V c i t ≤ p ↔ t ≤ breakEvenPath V c p i := by
  have hbdd : BddBelow {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i} := ⟨0, fun _ h => h.1⟩
  refine ⟨fun h => ?_, fun h => csInf_le hbdd ⟨hp, h⟩⟩
  have hclosed : IsClosed {p | 0 ≤ p ∧ t ≤ breakEvenPath V c p i} :=
    ((continuous_apply i).comp_continuousOn (breakEvenPath_cont H hc)).preimage_isClosed_of_isClosed
      isClosed_Ici (isClosed_Ici (a := t))
  have hmem := hclosed.csInf_mem (exitTime_nonempty H hc ht) hbdd
  exact hmem.2.trans (breakEvenPath_mono H hc hmem.1 h i)

/-- Before the exit price of `t` the path is below `t`. -/
theorem lt_exitTime_iff (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ} (ht : t ≤ c i)
    {p : ℝ} (hp : 0 ≤ p) : p < exitTime V c i t ↔ breakEvenPath V c p i < t := by
  rw [← not_le, exitTime_le_iff H hc ht hp, not_le]

/-- At a positive exit price, limits from the left can be taken along the path. -/
theorem tendsto_left (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {q : ℝ} (hq : 0 < q) :
    (nhdsWithin q (Set.Iio q)).NeBot ∧ (∀ᶠ t in nhdsWithin q (Set.Iio q), t ∈ Set.Ioo 0 q) ∧
      Filter.Tendsto (breakEvenPath V c) (nhdsWithin q (Set.Iio q))
        (nhds (breakEvenPath V c q)) := by
  have hI : ∀ᶠ t in nhdsWithin q (Set.Iio q), t ∈ Set.Ioo 0 q := Ioo_mem_nhdsLT hq
  exact ⟨nhdsLT_neBot_of_exists_lt ⟨0, hq⟩, hI, (breakEvenPath_cont H hc q hq.le).tendsto.mono_left
    (nhdsWithin_le_of_mem (hI.mono fun t ht => ht.1.le))⟩

/-- At the exit price of the signal `t` the path is at `t`. -/
theorem breakEvenPath_exitTime (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ c i) : breakEvenPath V c (exitTime V c i t) i = t := by
  have h0 := exitTime_nonneg (V := V) (c := c) i t
  refine le_antisymm ?_ ((exitTime_le_iff H hc ht h0).1 le_rfl)
  rcases h0.eq_or_lt with h | h
  · rw [← h, breakEvenPath_zero H hc]; exact ht0
  · obtain ⟨hne, hI, hlim⟩ := tendsto_left H hc h
    exact le_of_tendsto (tendsto_pi_nhds.1 hlim i)
      (hI.mono fun p hp => ((lt_exitTime_iff H hc ht hp.1.le).1 hp.2).le)

/-- **Break-even at the exit price** (Krishna, p. 132): when the price reaches the exit price of his
signal, bidder `i`'s value at the signals `φ(p)` equals the price. -/
theorem v_exitTime (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ} (ht : t ≤ c i) :
    V.v i (breakEvenPath V c (exitTime V c i t)) = exitTime V c i t := by
  have h0 := exitTime_nonneg (V := V) (c := c) i t
  rcases h0.eq_or_lt with h | h
  · rw [← h, breakEvenPath_zero H hc, V.v_zero]
  · obtain ⟨hne, hI, hlim⟩ := tendsto_left H hc h
    have h1 : Filter.Tendsto (fun p => V.v i (breakEvenPath V c p))
        (nhdsWithin (exitTime V c i t) (Set.Iio (exitTime V c i t)))
        (nhds (V.v i (breakEvenPath V c (exitTime V c i t)))) :=
      (V.v_cont i _ (breakEvenPath_mem H hc h0)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, hI.mono fun p hp => breakEvenPath_mem H hc hp.1.le⟩)
    refine tendsto_nhds_unique h1
      ((Filter.tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hI] with p hp
    exact (((breakEvenPath_spec H hc hp.1.le).2.2 i).2
      (((lt_exitTime_iff H hc ht hp.1.le).1 hp.2).trans_le ht)).symm

/-- Up to the exit price of a signal of bidder `i`, his value equals the price. -/
theorem v_eq_of_le_exitTime (H : HasBreakEvenPaths V) (hc : c ∈ V.box) {i : ι} {t : ℝ}
    (ht : t ≤ c i) {p : ℝ} (hp : 0 ≤ p) (hpt : p ≤ exitTime V c i t) :
    V.v i (breakEvenPath V c p) = p := by
  rcases hpt.eq_or_lt with rfl | h
  · exact v_exitTime H hc ht
  · exact ((breakEvenPath_spec H hc hp).2.2 i).2 (((lt_exitTime_iff H hc ht hp).1 h).trans_le ht)

/-! ### Strict monotonicity and pointwise uniqueness -/

/-- A coordinate below its cap increases strictly with the price. -/
theorem breakEvenPath_strict (hV : V.AverageCrossing) (hc : c ∈ V.box) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p < q) {i : ι} (hi : breakEvenPath V c p i < c i) :
    breakEvenPath V c p i < breakEvenPath V c q i := by
  have H := averageCrossing_hasBreakEvenPaths hV
  refine lt_of_le_of_ne (breakEvenPath_mono H hc hp hpq.le i) fun heq => ?_
  have h1 := (breakEvenPath_isPath H hc q).1.lt_of_eq hV hc hp hpq le_rfl heq
  have h2 := ((breakEvenPath_spec H hc (hp.trans hpq.le)).2.2 i).2 (heq ▸ hi)
  linarith

/-- **Pointwise uniqueness.** At every price `p ≥ 0` the break-even conditions with caps `c` have
exactly one solution, namely the point of the break-even path. The book uses this on p. 138 to
conclude that the inverse strategies of consecutive subauctions agree at the price where a bidder
drops out. -/
theorem breakEven_unique (hV : V.AverageCrossing) (hc : c ∈ V.box) {p : ℝ} (hp : 0 ≤ p)
    {z : ι → ℝ} (hz : BreakEvenAt V c p z) : z = breakEvenPath V c p := by
  have H := averageCrossing_hasBreakEvenPaths hV
  have hzb := hz.mem_box hc
  -- the path with caps `z` has reached `z` at the price `p`
  have h1 : breakEvenPath V z p = z := by
    have h := breakEvenPath_spec H hzb hp
    funext i
    by_contra hne
    have hlt := lt_of_le_of_ne (h.2.1 i) hne
    have h2 := V.v_strict i (h.mem_box hzb) hzb h.2.1 hlt
    linarith [(h.2.2 i).2 hlt, (hz.2.2 i).1]
  -- a bidder below his cap `c_i` does not reach `z_i` earlier
  have h2 := breakEvenPath_agree H hzb hc (T := p) (fun q hq hqp i hi => ?_)
    (p := p) ⟨hp, le_rfl⟩
  · rw [h2, h1]
  · have hzc : z i < c i := lt_of_le_of_ne (hz.2.1 i) hi
    have hlt : breakEvenPath V z q i < z i := by
      refine lt_of_le_of_ne ((breakEvenPath_spec H hzb hq).2.1 i) fun heq => ?_
      have h3 := (breakEvenPath_isPath H hzb p).1.lt_of_eq hV hzb hq hqp le_rfl
        (i := i) (by rw [heq, h1])
      rw [h1] at h3
      linarith [(hz.2.2 i).2 hzc]
    exact ⟨hlt, hlt.trans hzc⟩

end Krishna.EnglishEfficiency
