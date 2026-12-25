/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import StrzaleckiPerturbedUtility.SingleCrossing

/-!
# Regularity and Centrality characterize single-crossing random utility

Strzalecki, *Stochastic Choice Theory*, Theorem 3.41 and the last paragraph of Section 3.9 (p. 43).

The proof of sufficiency is our own. Draw `t` uniformly from `[0, 1)` and let `R_t` be the relation
that ranks `y` above `x > y` iff `t < ρ(y, {x, y})`. The main step is `central_cumulative`: if
`ρ(x, B) > 0` and `y ∈ B`, `y > x`, then the cumulative probability `∑_{z ≤ x} ρ(z, B)` is at most
`ρ(x, {x, y})`. With the mirror image of this inequality, the `t`-quantile of `ρ(·, B)` is the best
element of `B` for `R_t`. So `R_t` has a best element on every menu, it is a strict preference, and
the distribution of `R_t` represents `ρ`. The preferences `R_t` are in single-crossing order.
-/

namespace Strzalecki.PerturbedUtility

open MeasureTheory Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility IsPreferenceDistribution)

universe u

variable {X : Type u}

/-! ### The cumulative probabilities -/

/-- **The main inequality**, for a strict linear order `r` on a finite set: the probability in `B`
of all alternatives up to `x` is at most `ρ(x, {x, y})`, if `x` has positive probability and `y ∈ B`
is after `x`. It is stated for a relation, to be used for the order of `X` and for its reverse. -/
theorem central_cumulative [Finite X] [DecidableEq X] {ρ : SCF X} (hreg : Regularity ρ)
    (r : X → X → Prop) [DecidableRel r] [IsStrictTotalOrder X r]
    (hc : ∀ a b c, r a b → r b c → 0 < ρ.P {a, b, c} b →
      ρ.P {a, b, c} a = ρ.P {a, b} a ∧ ρ.P {a, b, c} c = ρ.P {b, c} c)
    {B : Finset X} (x : X) : x ∈ B → 0 < ρ.P B x → ∀ y ∈ B, r x y →
      ∑ z ∈ B with r z x ∨ z = x, ρ.P B z ≤ ρ.P {x, y} x := by
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  have hwf' : WellFounded (Function.swap r) := by
    have h1 : IsTrans X (Function.swap r) := ⟨fun _ _ _ h1 h2 => _root_.trans (r := r) h2 h1⟩
    have h2 : Std.Irrefl (Function.swap r) := ⟨fun a h => _root_.irrefl (r := r) a h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction x using hwf.induction with
  | _ x ih =>
    intro hx hpos y hy hxy
    have hne : x ≠ y := fun he => _root_.irrefl (r := r) y (he ▸ hxy)
    have hpair : ({x, y} : Finset X) ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · exact Finset.mem_singleton.1 hz ▸ hy
    by_cases hW : ∃ w, w ∈ B ∧ 0 < ρ.P B w ∧ r w x
    · obtain ⟨w, ⟨hw, hw0, hwx⟩, hmax⟩ := hwf'.has_min {w | w ∈ B ∧ 0 < ρ.P B w ∧ r w x} hW
      have hwy : r w y := _root_.trans hwx hxy
      have hwx' : w ≠ x := fun he => _root_.irrefl (r := r) x (he ▸ hwx)
      have hwy' : w ≠ y := fun he => _root_.irrefl (r := r) y (he ▸ hwy)
      -- the step from `w` to `x`
      have h2 : ∑ z ∈ B with r z x ∨ z = x, ρ.P B z =
          ∑ z ∈ B with r z w ∨ z = w, ρ.P B z + ρ.P B x := by
        have h3 : ρ.P B x = ∑ z ∈ B, if z = x then ρ.P B z else 0 := by
          rw [Finset.sum_ite_eq' B x, ite_eq_left hx]
        rw [Finset.sum_filter, Finset.sum_filter]
        conv_rhs => rw [h3]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        by_cases hzx : z = x
        · subst hzx
          have h4 : ¬ (r z w ∨ z = w) := fun h => h.elim
            (fun h => _root_.asymm (r := r) h hwx) fun h => hwx' h.symm
          rw [ite_eq_left (Or.inr rfl), ite_eq_right h4, ite_eq_left rfl, zero_add]
        · rw [ite_eq_right hzx, add_zero]
          by_cases hzr : r z x
          · rw [ite_eq_left (Or.inl hzr)]
            by_cases hz0 : 0 < ρ.P B z
            · have h4 : ¬ r w z := hmax z ⟨hz, hz0, hzr⟩
              have h5 : r z w ∨ z = w := by
                by_contra hn
                obtain ⟨n1, n2⟩ := not_or.1 hn
                exact n2 (Std.Trichotomous.trichotomous (r := r) z w n1 h4)
              rw [ite_eq_left h5]
            · have h4 : ρ.P B z = 0 := le_antisymm (not_lt.1 hz0) (ρ.nonneg B z)
              rw [h4, ite_self]
          · have h4 : ¬ (r z w ∨ z = w) := fun h => h.elim
              (fun h => hzr (_root_.trans h hwx)) fun h => hzr (h ▸ hwx)
            rw [ite_eq_right h4, ite_eq_right (not_or.2 ⟨hzr, hzx⟩)]
      have htri : ({w, x, y} : Finset X) ⊆ B := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hw
        · exact hpair hz
      have h3 := hreg _ _ htri x (by simp)
      have h4 := hc w x y hwx hxy (hpos.trans_le h3)
      have h5 := ρ.sum_eq_one {w, x, y} ⟨w, by simp⟩
      rw [Finset.sum_insert (by simp [hwx', hwy']), Finset.sum_pair hne, h4.1, h4.2] at h5
      have h6 := ρ.pair_add hne
      have h7 : ∑ z ∈ B with r z w ∨ z = w, ρ.P B z ≤ ρ.P {w, x} w := ih w hwx hw hw0 x hx hwx
      rw [h2]
      linarith
    · have h1 : ∑ z ∈ B with r z x ∨ z = x, ρ.P B z = ρ.P B x := by
        refine Finset.sum_eq_single_of_mem x (Finset.mem_filter.2 ⟨hx, .inr rfl⟩) fun z hz hzx => ?_
        obtain ⟨hzB, hz1⟩ := Finset.mem_filter.1 hz
        by_contra h0
        exact hW ⟨z, hzB, lt_of_le_of_ne (ρ.nonneg B z) (Ne.symm h0), hz1.resolve_right hzx⟩
      rw [h1]
      exact hreg _ _ hpair x (Finset.mem_insert_self _ _)

variable [LinearOrder X]

/-- `P(z < x)` for the choice from `B`. -/
def cumBelow (ρ : SCF X) (B : Finset X) (x : X) : ℝ := ∑ z ∈ B with z < x, ρ.P B z

theorem cumBelow_nonneg (ρ : SCF X) (B : Finset X) (x : X) : 0 ≤ cumBelow ρ B x :=
  Finset.sum_nonneg fun z _ => ρ.nonneg B z

theorem sum_le_eq (ρ : SCF X) {B : Finset X} {x : X} (hx : x ∈ B) :
    ∑ z ∈ B with z < x ∨ z = x, ρ.P B z = cumBelow ρ B x + ρ.P B x := by
  classical
  have h1 : (B.filter fun z => z < x ∨ z = x) = insert x (B.filter fun z => z < x) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inl h2
    · rintro (h | h)
      · exact ⟨h ▸ hx, .inr h⟩
      · exact ⟨h.1, .inl h.2⟩
  rw [h1, Finset.sum_insert (by simp), cumBelow, add_comm]

theorem sum_ge_eq (ρ : SCF X) {B : Finset X} {x : X} (hx : x ∈ B) :
    ∑ z ∈ B with x < z ∨ z = x, ρ.P B z = 1 - cumBelow ρ B x := by
  have h1 := Finset.sum_filter_add_sum_filter_not B (fun z => z < x) (ρ.P B)
  rw [ρ.sum_eq_one B ⟨x, hx⟩] at h1
  have h2 : (B.filter fun z => x < z ∨ z = x) = B.filter fun z => ¬ z < x := by
    refine Finset.filter_congr fun z _ => ?_
    rw [not_lt, le_iff_lt_or_eq]
    exact or_congr_right eq_comm
  rw [h2, cumBelow]
  linarith

/-- `P(z ≤ x)` is at most `ρ(x, {x, y})` for `y > x`. -/
theorem cum_le_pair [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {B : Finset X} {x y : X} (hx : x ∈ B) (hy : y ∈ B) (hpos : 0 < ρ.P B x) (hxy : x < y) :
    cumBelow ρ B x + ρ.P B x ≤ ρ.P {x, y} x := by
  have h := central_cumulative hreg (fun a b : X => a < b) (fun a b c hab hbc h0 => by
    have e : ({c, b, a} : Finset X) = {a, b, c} := by ext z; simp; tauto
    have h1 := hc c b a hbc hab (by rwa [e])
    rw [e, Finset.pair_comm c b, Finset.pair_comm b a] at h1
    exact h1.symm) x hx hpos y hy hxy
  rw [← sum_le_eq ρ hx]
  convert h

/-- `P(z ≥ x)` is at most `ρ(x, {x, y})` for `y < x`. -/
theorem pair_le_cum [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {B : Finset X} {x y : X} (hx : x ∈ B) (hy : y ∈ B) (hpos : 0 < ρ.P B x) (hxy : y < x) :
    1 - cumBelow ρ B x ≤ ρ.P {x, y} x := by
  have h := central_cumulative hreg (fun a b : X => b < a) (fun a b c hab hbc h0 =>
    hc a b c hab hbc h0) x hx hpos y hy hxy
  rw [← sum_ge_eq ρ hx]
  convert h

/-! ### The random preference -/

/-- The relation `R_t`: for `x < y`, `x` is better than `y` iff `t < ρ(x, {x, y})`. -/
def Wins (ρ : SCF X) (t : ℝ) (x y : X) : Prop :=
  (x < y ∧ t < ρ.P {x, y} x) ∨ (y < x ∧ ρ.P {y, x} y ≤ t)

theorem Wins.ne {ρ : SCF X} {t : ℝ} {x y : X} (h : Wins ρ t x y) : x ≠ y := by
  rcases h with h | h
  · exact h.1.ne
  · exact h.1.ne'

theorem Wins.asymm {ρ : SCF X} {t : ℝ} {x y : X} (h : Wins ρ t x y) : ¬ Wins ρ t y x := by
  rintro (h' | h') <;> rcases h with h | h
  · exact lt_asymm h.1 h'.1
  · exact absurd h'.2 (not_lt.2 h.2)
  · exact absurd h.2 (not_lt.2 h'.2)
  · exact lt_asymm h.1 h'.1

theorem wins_total (ρ : SCF X) (t : ℝ) {x y : X} (h : x ≠ y) : Wins ρ t x y ∨ Wins ρ t y x := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rcases lt_or_ge t (ρ.P {x, y} x) with h2 | h2
    · exact .inl (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h1, h2⟩)
  · rcases lt_or_ge t (ρ.P {y, x} y) with h2 | h2
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inl (.inr ⟨h1, h2⟩)

/-- The `t`-quantile of `ρ(·, B)` exists. -/
theorem exists_quantile (ρ : SCF X) {B : Finset X} (hB : B.Nonempty) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) : ∃ x ∈ B, cumBelow ρ B x ≤ t ∧ t < cumBelow ρ B x + ρ.P B x := by
  let S : Finset X := B.filter fun x => t < cumBelow ρ B x + ρ.P B x
  have hS : S.Nonempty := by
    refine ⟨B.max' hB, Finset.mem_filter.2 ⟨B.max'_mem hB, ?_⟩⟩
    rw [← sum_le_eq ρ (B.max'_mem hB), Finset.filter_true_of_mem fun z hz =>
      (B.le_max' z hz).lt_or_eq, ρ.sum_eq_one B hB]
    exact h1
  let x := S.min' hS
  obtain ⟨hxB, hx⟩ := Finset.mem_filter.1 (S.min'_mem hS)
  refine ⟨x, hxB, ?_, hx⟩
  by_cases hL : (B.filter fun z => z < x).Nonempty
  · let w := (B.filter fun z => z < x).max' hL
    obtain ⟨hwB, hwx⟩ := Finset.mem_filter.1 ((B.filter fun z => z < x).max'_mem hL)
    have h2 : ¬ t < cumBelow ρ B w + ρ.P B w := fun h =>
      absurd (S.min'_le w (Finset.mem_filter.2 ⟨hwB, h⟩)) (not_le.2 hwx)
    rw [← sum_le_eq ρ hwB] at h2
    have h3 : (B.filter fun z => z < x) = B.filter fun z => z < w ∨ z = w := by
      refine Finset.filter_congr fun z hz => ⟨fun h => ?_, fun h => ?_⟩
      · exact ((B.filter fun z => z < x).le_max' z (Finset.mem_filter.2 ⟨hz, h⟩)).lt_or_eq
      · rcases h with h | h
        · exact h.trans hwx
        · exact h ▸ hwx
    rw [cumBelow, h3]
    exact not_lt.1 h2
  · rw [cumBelow, Finset.not_nonempty_iff_eq_empty.1 hL, Finset.sum_empty]
    exact h0

/-- **The quantile is the best alternative for `R_t`.** -/
theorem quantile_wins [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {B : Finset X} {x : X} (hx : x ∈ B) {t : ℝ} (h1 : cumBelow ρ B x ≤ t)
    (h2 : t < cumBelow ρ B x + ρ.P B x) {y : X}
    (hy : y ∈ B) (hne : y ≠ x) : Wins ρ t x y := by
  have hpos : 0 < ρ.P B x := by linarith
  rcases lt_or_gt_of_ne hne with h | h
  · refine .inr ⟨h, ?_⟩
    have h3 := pair_le_cum hreg hc hx hy hpos h
    have h4 := ρ.pair_add hne
    rw [Finset.pair_comm x y] at h3
    linarith
  · exact .inl ⟨h, h2.trans_le (cum_le_pair hreg hc hx hy hpos h)⟩

/-- `R_t` is a strict total order for `0 ≤ t < 1`. -/
theorem isStrictTotalOrder_wins [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : IsStrictTotalOrder X (Wins ρ t) where
  irrefl x h := h.ne rfl
  trichotomous x y hxy hyx := by
    by_contra hne
    exact (wins_total ρ t hne).elim hxy hyx
  trans x y z hxy hyz := by
    obtain ⟨a, ha, h2, h3⟩ := exists_quantile ρ (B := {x, y, z}) ⟨x, by simp⟩ h0 h1
    have hw : ∀ b ∈ ({x, y, z} : Finset X), b ≠ a → Wins ρ t a b := fun b hb hne =>
      quantile_wins hreg hc ha h2 h3 hb hne
    have hxz : x ≠ z := fun he => hxy.asymm (he ▸ hyz)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hw z (by simp) hxz.symm
    · exact absurd (hw x (by simp) hxy.ne) hxy.asymm
    · exact absurd (hw y (by simp) hyz.ne) hyz.asymm

variable [Fintype X]

/-- The relations `R_t` as strict preferences. -/
theorem exists_threshold_preference {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ) :
    ∃ o : ℝ → StrictUtility X, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x y, Wins ρ t x y ↔ o t y < o t x := by
  have h : ∀ t : ℝ, ∃ o : StrictUtility X, t ∈ Set.Ico (0 : ℝ) 1 →
      ∀ x y, Wins ρ t x y ↔ o y < o x := by
    intro t
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
    · have := isStrictTotalOrder_wins hreg hc ht.1 ht.2
      obtain ⟨o, ho, -⟩ := CE.StochasticChoice.claim_7_1_strict_preferences (Wins ρ t)
      exact ⟨o, fun _ => ho⟩
    · obtain ⟨o⟩ := CE.StochasticChoice.strictUtility_nonempty (X := X)
      exact ⟨o, fun h => absurd h ht⟩
  choose o ho using h
  exact ⟨o, ho⟩

omit [Fintype X] in
theorem measurableSet_wins (ρ : SCF X) (x y : X) : MeasurableSet {t : ℝ | Wins ρ t x y} := by
  have h : {t : ℝ | Wins ρ t x y} = (if x < y then Set.Iio (ρ.P {x, y} x) else ∅) ∪
      if y < x then Set.Ici (ρ.P {y, x} y) else ∅ := by
    ext t
    by_cases h1 : x < y <;> by_cases h2 : y < x <;> simp [Wins, h1, h2]
  rw [h]
  refine MeasurableSet.union ?_ ?_ <;> split_ifs
  exacts [measurableSet_Iio, MeasurableSet.empty, measurableSet_Ici, MeasurableSet.empty]

/-- **Theorem 3.41, existence** (Strzalecki, p. 43): Regularity and Centrality give a
single-crossing random utility representation. -/
theorem theorem_3_41_exists {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ) :
    ∃ μ, SCRURep μ ρ := by
  classical
  obtain ⟨o, ho⟩ := exists_threshold_preference hreg hc
  let E : StrictUtility X → Set ℝ := fun σ => {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ o t = σ}
  have hE : ∀ σ, E σ ⊆ Set.Ico (0 : ℝ) 1 := fun σ t ht => ht.1
  have hfin : ∀ σ, volume (E σ) ≠ ⊤ := fun σ =>
    ((measure_mono (hE σ)).trans_lt measure_Ico_lt_top).ne
  have hmeas : ∀ σ, MeasurableSet (E σ) := by
    intro σ
    have h1 : E σ = Set.Ico (0 : ℝ) 1 ∩ ⋂ x : X, ⋂ y : X,
        if σ y < σ x then {t | Wins ρ t x y} else {t | Wins ρ t x y}ᶜ := by
      ext t
      simp only [E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine and_congr_right fun ht => ⟨fun he x y => ?_, fun h => ?_⟩
      · split_ifs with hs
        · exact (ho t ht x y).2 (he ▸ hs)
        · exact fun hw => hs (he ▸ (ho t ht x y).1 hw)
      · refine CE.StochasticChoice.strictUtility_ext_of_lt fun y x => ?_
        rw [← ho t ht x y]
        have h2 := h x y
        split_ifs at h2 with hs
        · exact ⟨fun _ => hs, fun _ => h2⟩
        · exact ⟨fun hw => absurd hw h2, fun h => absurd h hs⟩
    rw [h1]
    refine measurableSet_Ico.inter (MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_)
    split_ifs
    · exact measurableSet_wins ρ x y
    · exact (measurableSet_wins ρ x y).compl
  have hsum : ∀ (q : StrictUtility X → Prop) [DecidablePred q],
      ∑ σ with q σ, volume.real (E σ) = volume.real {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ q (o t)} := by
    intro q _
    rw [← measureReal_biUnion_finset (fun σ _ τ _ hne => Set.disjoint_left.2 fun t h1 h2 =>
      hne (h1.2.symm.trans h2.2)) (fun σ _ => hmeas σ) fun σ _ => hfin σ]
    congr 1
    ext t
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, E,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨σ, h1, h2, h3⟩ => ⟨h2, h3 ▸ h1⟩, fun ⟨h1, h2⟩ => ⟨o t, h2, h1, rfl⟩⟩
  refine ⟨fun σ => volume.real (E σ), scruRep_iff_chain.2 ⟨⟨⟨fun σ => measureReal_nonneg, ?_⟩,
    fun B _ x hx => ?_⟩, fun σ τ hσ hτ => ?_⟩⟩
  · have h1 := hsum fun _ => True
    simp only [Finset.filter_true, and_true] at h1
    rw [h1]
    exact (Real.volume_real_Ico_of_le zero_le_one).trans (sub_zero 1)
  · rw [hsum fun σ => ∀ y ∈ B, σ y ≤ σ x]
    have h1 : {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ y ∈ B, o t y ≤ o t x} =
        Set.Ico (cumBelow ρ B x) (cumBelow ρ B x + ρ.P B x) := by
      ext t
      constructor
      · rintro ⟨ht, hb⟩
        obtain ⟨a, ha, h2, h3⟩ := exists_quantile ρ ⟨x, hx⟩ ht.1 ht.2
        by_cases hax : x = a
        · exact hax ▸ ⟨h2, h3⟩
        · have h4 := (ho t ht a x).1 (quantile_wins hreg hc ha h2 h3 hx hax)
          exact absurd (hb a ha) (not_le.2 h4)
      · rintro ⟨h2, h3⟩
        have h4 : cumBelow ρ B x + ρ.P B x ≤ 1 := by
          rw [← sum_le_eq ρ hx, ← ρ.sum_eq_one B ⟨x, hx⟩]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun z _ _ => ρ.nonneg B z
        have ht : t ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨(cumBelow_nonneg ρ B x).trans h2, h3.trans_le h4⟩
        refine ⟨ht, fun y hy => ?_⟩
        by_cases hyx : y = x
        · rw [hyx]
        · exact ((ho t ht x y).1 (quantile_wins hreg hc hx h2 h3 hy hyx)).le
    rw [h1, Real.volume_real_Ico_of_le (by linarith [ρ.nonneg B x])]
    ring
  · have hne : ∀ {σ}, volume.real (E σ) ≠ 0 → ∃ t, t ∈ E σ := by
      intro σ h
      by_contra hn
      refine h ?_
      rw [Set.eq_empty_iff_forall_notMem.2 fun t ht => hn ⟨t, ht⟩, measureReal_empty]
    have key : ∀ {s t : ℝ}, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 → s ≤ t →
        Shifts (o s) (o t) := by
      intro s t hs ht hst x y hxy h
      refine (ho t ht x y).1 ?_
      rcases (ho s hs x y).2 h with h1 | h1
      · exact absurd h1.1 (lt_asymm hxy)
      · exact .inr ⟨h1.1, h1.2.trans hst⟩
    obtain ⟨s, hs, rfl⟩ := hne hσ
    obtain ⟨t, ht, rfl⟩ := hne hτ
    exact (le_total s t).imp (key hs ht) (key ht hs)

/-- **Theorem 3.41** (Apesteguia, Ballester and Lu; Strzalecki, p. 43). Let `X` be finite and
linearly ordered. A stochastic choice function `ρ` has a single-crossing random utility
representation iff it satisfies Regularity and Centrality. -/
theorem theorem_3_41 (ρ : SCF X) : (∃ μ, SCRURep μ ρ) ↔ Regularity ρ ∧ Centrality ρ :=
  ⟨fun ⟨_, h⟩ => ⟨h.regularity, h.centrality⟩, fun h => theorem_3_41_exists h.1 h.2⟩

/-- **Theorem 3.41 with uniqueness** (Strzalecki, p. 43): under Regularity and Centrality there is
exactly one single-crossing random utility representation. -/
theorem theorem_3_41_existsUnique (ρ : SCF X) :
    (∃! μ, SCRURep μ ρ) ↔ Regularity ρ ∧ Centrality ρ := by
  rw [← theorem_3_41]
  exact ⟨fun ⟨μ, h, _⟩ => ⟨μ, h⟩, fun ⟨μ, h⟩ => ⟨μ, h, fun _ h' => theorem_3_41_unique h' h⟩⟩

/-! ### Single-peaked preferences -/

/-- The preference `o` is **single-peaked**: there is a best alternative `p`, and closer to `p` on
the same side is better. -/
def SinglePeaked (o : StrictUtility X) : Prop := ∃ p : X,
  (∀ x y, x < y → y ≤ p → o x < o y) ∧ ∀ x y, p ≤ y → y < x → o x < o y

/-- **Strong Centrality** (Strzalecki, p. 43): Axiom 3.40 without the premise
`ρ(y, {x, y, z}) > 0`. -/
def StrongCentrality (ρ : SCF X) : Prop := ∀ x y z : X, y < x → z < y →
  ρ.P {x, y, z} x = ρ.P {x, y} x ∧ ρ.P {x, y, z} z = ρ.P {y, z} z

omit [Fintype X] in
theorem StrongCentrality.centrality {ρ : SCF X} (h : StrongCentrality ρ) : Centrality ρ :=
  fun x y z h1 h2 _ => h x y z h1 h2

/-- A strict preference is single-peaked iff the middle one of three alternatives is never the
worst. -/
theorem singlePeaked_iff [Nonempty X] (o : StrictUtility X) :
    SinglePeaked o ↔ ∀ x y z : X, y < x → z < y → ¬ (o y < o x ∧ o y < o z) := by
  constructor
  · rintro ⟨p, h1, h2⟩ x y z hyx hzy ⟨h3, h4⟩
    rcases le_total y p with h | h
    · exact lt_asymm h4 (h1 z y hzy h)
    · exact lt_asymm h3 (h2 x y h hyx)
  · intro h
    obtain ⟨p, hp⟩ := Finite.exists_max o
    have hp' : ∀ x, x ≠ p → o x < o p := fun x hx =>
      lt_of_le_of_ne (hp x) fun he => hx (o.injective he)
    refine ⟨p, fun x y hxy hy => ?_, fun x y hy hxy => ?_⟩
    · rcases hy.eq_or_lt with rfl | hy
      · exact hp' x hxy.ne
      · refine (not_rank_lt_iff hxy.ne).1 fun h1 => ?_
        exact h p y x hy hxy ⟨hp' y hy.ne, h1⟩
    · rcases hy.eq_or_lt with rfl | hy
      · exact hp' x hxy.ne'
      · refine (not_rank_lt_iff hxy.ne').1 fun h1 => ?_
        exact h x y p hxy hy ⟨h1, hp' y hy.ne'⟩

/-- A random utility model with single-peaked preferences satisfies Strong Centrality. -/
theorem strongCentrality_of_singlePeaked [Nonempty X] {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (hr : PreferenceRep μ ρ) (hs : ∀ o, μ o ≠ 0 → SinglePeaked o) : StrongCentrality ρ := by
  intro x y z hyx hzy
  constructor
  · rw [hr.2 _ trivial x (by simp), hr.2 _ trivial x (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair]
    refine ⟨fun h => h.2.1, fun h => ⟨le_rfl, h, not_lt.1 fun h1 => ?_⟩⟩
    have h2 : o y < o x := lt_of_le_of_ne h fun he => hyx.ne (o.injective he)
    exact (singlePeaked_iff o).1 (hs o ho) x y z hyx hzy ⟨h2, h2.trans h1⟩
  · rw [hr.2 _ trivial z (by simp), hr.2 _ trivial z (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair_right]
    refine ⟨fun h => h.2.1, fun h => ⟨not_lt.1 fun h1 => ?_, h, le_rfl⟩⟩
    have h2 : o y < o z := lt_of_le_of_ne h fun he => hzy.ne' (o.injective he)
    exact (singlePeaked_iff o).1 (hs o ho) x y z hyx hzy ⟨h2.trans h1, h2⟩

/-- Under Strong Centrality every random utility representation is on single-peaked preferences. -/
theorem singlePeaked_of_strongCentrality [Nonempty X] {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (hr : PreferenceRep μ ρ) (hc : StrongCentrality ρ) : ∀ o, μ o ≠ 0 → SinglePeaked o := by
  -- a preference in a larger event with the same probability has probability zero
  have key : ∀ (p q : StrictUtility X → Prop) [DecidablePred p] [DecidablePred q],
      (∀ o, p o → q o) → ∑ o with p o, μ o = ∑ o with q o, μ o → ∀ o, q o → ¬ p o → μ o = 0 := by
    intro p q _ _ hpq he o hq hp
    rw [Finset.sum_filter, Finset.sum_filter] at he
    have h1 : ∀ σ ∈ Finset.univ, (if p σ then μ σ else 0) ≤ if q σ then μ σ else 0 := by
      intro σ _
      by_cases h2 : p σ
      · rw [ite_eq_left h2, ite_eq_left (hpq σ h2)]
      · rw [ite_eq_right h2]
        split_ifs
        · exact hr.1.1 σ
        · exact le_rfl
    have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 he o (Finset.mem_univ o)
    rw [ite_eq_right hp, ite_eq_left hq] at h2
    exact h2.symm
  refine fun o ho => (singlePeaked_iff o).2 fun x y z hyx hzy ⟨h1, h2⟩ => ho ?_
  obtain ⟨c1, c2⟩ := hc x y z hyx hzy
  rw [hr.2 _ trivial x (by simp), hr.2 _ trivial x (by simp)] at c1
  rw [hr.2 _ trivial z (by simp), hr.2 _ trivial z (by simp)] at c2
  rcases lt_or_gt_of_ne (fun he => (hzy.trans hyx).ne' (o.injective he) : o x ≠ o z) with h3 | h3
  · exact key _ _ (fun σ h => best_pair.2 (best_triple.1 h).2.1) c1 o (best_pair.2 h1.le)
      fun h => absurd (best_triple.1 h).2.2 (not_le.2 h3)
  · exact key _ _ (fun σ h => best_pair_right.2 (best_triple.1 h).2.1) c2 o
      (best_pair_right.2 h2.le) fun h => absurd (best_triple.1 h).1 (not_le.2 h3)

/-- **Strong Centrality and single-peaked preferences** (Apesteguia, Ballester and Lu; Strzalecki,
p. 43): for a finite, nonempty, linearly ordered `X` the following are equivalent: Regularity and
Strong Centrality; random utility with single-peaked preferences; single-crossing random utility
with single-peaked preferences. -/
theorem claim_3_9_single_peaked [Nonempty X] (ρ : SCF X) :
    List.TFAE [Regularity ρ ∧ StrongCentrality ρ,
      ∃ μ, PreferenceRep μ ρ ∧ ∀ o, μ o ≠ 0 → SinglePeaked o,
      ∃ μ, SCRURep μ ρ ∧ ∀ o, μ o ≠ 0 → SinglePeaked o] := by
  tfae_have 1 → 3 := fun ⟨h1, h2⟩ => by
    obtain ⟨μ, h⟩ := theorem_3_41_exists h1 h2.centrality
    exact ⟨μ, h, singlePeaked_of_strongCentrality h.rep h2⟩
  tfae_have 3 → 2 := fun ⟨μ, h1, h2⟩ => ⟨μ, h1.rep, h2⟩
  tfae_have 2 → 1 := fun ⟨μ, h1, h2⟩ =>
    ⟨CE.StochasticChoice.observation_7_1 ⟨μ, h1⟩, strongCentrality_of_singlePeaked h1 h2⟩
  tfae_finish

/-- The preferences `2 ≻ 1 ≻ 0` and `0 ≻ 1 ≻ 2` on three alternatives. -/
def peakOrder : Fin 2 → StrictUtility (Fin 3) := ![Equiv.refl _, Equiv.swap 0 2]

theorem peakOrder_singlePeaked (i : Fin 2) : SinglePeaked (peakOrder i) := by
  have key : ∀ i : Fin 2, ∀ x y z : Fin 3, y < x → z < y →
      ¬ (peakOrder i y < peakOrder i x ∧ peakOrder i y < peakOrder i z) := by decide
  exact (singlePeaked_iff _).2 (key i)

/-- A model with two single-peaked preferences on three alternatives, `2 ≻ 1 ≻ 0` and `0 ≻ 1 ≻ 2`,
with probability one half each. -/
theorem claim_3_9_single_peaked_instance : ∃ ρ : SCF (Fin 3), Regularity ρ ∧ StrongCentrality ρ ∧
    ρ.P {0, 1, 2} 0 = 1 / 2 ∧ ρ.P {0, 1, 2} 2 = 1 / 2 := by
  have hd : IsPreferenceDistribution (mixPreference (fun _ : Fin 2 => (1 / 2 : ℝ)) peakOrder) :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  obtain ⟨ρ, hr⟩ : ∃ ρ : SCF (Fin 3),
      PreferenceRep (mixPreference (fun _ : Fin 2 => (1 / 2 : ℝ)) peakOrder) ρ :=
    ⟨_, CE.StochasticChoice.inducedSystem_rationalizes _ hd⟩
  have key : ∀ x ∈ ({0, 1, 2} : Finset (Fin 3)), (Finset.univ.filter fun i : Fin 2 =>
      ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)), peakOrder i y ≤ peakOrder i x).card = 1 →
        ρ.P {0, 1, 2} x = 1 / 2 := by
    intro x hx hc
    have h1 : ∑ i : Fin 2 with ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)),
        peakOrder i y ≤ peakOrder i x, (1 / 2 : ℝ) = 1 / 2 := by
      rw [Finset.sum_const, hc, one_smul]
    refine (hr.2 _ trivial x hx).trans (Eq.trans ?_ h1)
    convert sum_mixPreference (fun _ => (1 / 2 : ℝ)) peakOrder
      fun o => ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)), o y ≤ o x
  have hs : ∀ o, mixPreference (fun _ : Fin 2 => (1 / 2 : ℝ)) peakOrder o ≠ 0 →
      SinglePeaked o := by
    intro o ho
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
    have hi' : peakOrder i = o := by
      by_contra hc
      exact hi (ite_eq_right hc)
    exact hi' ▸ peakOrder_singlePeaked i
  exact ⟨ρ, CE.StochasticChoice.observation_7_1 ⟨_, hr⟩, strongCentrality_of_singlePeaked hr hs,
    key 0 (by decide) (by decide), key 2 (by decide) (by decide)⟩

/-- **Strong Centrality is stronger than Centrality** (Strzalecki, p. 43): the single-crossing
representation of Example 2.14 is not on single-peaked preferences. -/
theorem claim_3_9_strong_is_stronger : ∃ ρ : SCF (Fin 4),
    Regularity ρ ∧ Centrality ρ ∧ ¬ StrongCentrality ρ := by
  obtain ⟨ρ, h, -⟩ := claim_3_9_other_representation
  refine ⟨ρ, h.regularity, h.centrality, fun hs => ?_⟩
  have h1 : fishburnLaw₁ (fishburnOrder 0) ≠ 0 := by
    have h2 : fishburnOrder 1 ≠ fishburnOrder 0 := by decide
    have h3 : fishburnLaw₁ (fishburnOrder 0) = ∑ i : Fin 2, if (![fishburnOrder 0,
      fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i = fishburnOrder 0 then (1 / 2 : ℝ)
        else 0 := rfl
    rw [h3, Fin.sum_univ_two]
    simp [h2]
  have h4 := (singlePeaked_iff _).1 (singlePeaked_of_strongCentrality h.rep hs _ h1) 3 2 1
    (by decide) (by decide)
  exact h4 (by decide)

end Strzalecki.PerturbedUtility
