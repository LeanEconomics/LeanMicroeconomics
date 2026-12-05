/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.StableExamples

/-!
# The stable sets of a three-player market game (O&R, Exercise 280.3, p. 280)

The game (`sellerBuyersGame β`, players `1, 2, 3` of the book are `0, 1, 2` here):
`v({1, 2}) = β`, `v({1, 3}) = v(N) = 1`, `v(S) = 0` otherwise — a seller (player 1) and two
buyers with reservation values `β` and `1`. The book asks for "the general form of a stable
set" (to be found with the triangle diagram); we give and prove the full classification for
`0 ≤ β < 1`.

* Imputations are the nonnegative profiles summing to `1` (`sellerBuyers_mem_imputations`);
  `y` dominates `z` iff `y₁ > z₁` and either `y₃ > z₃` (via `{1, 3}`) or `y₂ > z₂` with
  `y₁ + y₂ ≤ β` (via `{1, 2}`) (`sellerBuyers_dominates_iff`).
* The core is `{(t, 0, 1 - t) : β ≤ t ≤ 1}` (`exercise_280_3_core`).
* **(a)** For every `g` with `g(β) = 0`, `g` nonincreasing on `[0, β]` and `a ↦ a + g(a)`
  nondecreasing on `[0, β]` (`SellerBuyersAdmissible`), the set
  `Y_g = core ∪ {(a, g(a), 1 - a - g(a)) : 0 ≤ a ≤ β}` is a stable set (`exercise_280_3_a`).
* **(b)** Every stable set is of this form (`exercise_280_3_b`); together,
  `exercise_280_3`. Proof: the core lies in `Y`; an imputation with `x₁ + x₂ > β` outside the
  core is dominated by the core, so the rest of `Y` lies in `R = {x₁ + x₂ ≤ β}`, where
  domination is `y₁ > z₁ ∧ (y₂ > z₂ ∨ y₁ + y₂ < z₁ + z₂)` and the core dominates nothing.
  External stability then forces exactly one point of `Y ∩ R` above every `a ∈ [0, β]`
  (two points above `a` leave `(a + ε, lower x₂)` undominated; a gap at `a` leaves
  `(a, sup of the x₂ to the right)` undominated), and internal stability gives the
  monotonicity of `g` and of `a + g(a)`.
* For `β > 0` there are infinitely many stable sets (`exercise_280_3_infinite`); for `β ≤ 0`
  (outside the market reading, which has `β ≥ 0`) the coalition `{1, 2}` never objects and the
  core `{(t, 0, 1 - t) : 0 ≤ t ≤ 1}` of the `β = 0` game is the unique stable set
  (`exercise_280_3_nonpos`).
* The equilateral-triangle representation of the imputations (claim 14.2 h) and the market
  interpretation of the stable sets are verbal/graphical (see the source map).
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-- **Exercise 280.3** (O&R, p. 280). The three-player game with `v({1, 2}) = β`,
`v({1, 3}) = v(N) = 1` and `v(S) = 0` otherwise (book players `1, 2, 3` are `0, 1, 2`). -/
def sellerBuyersGame (β : ℝ) : TUGame (Fin 3) where
  N := Finset.univ
  v S := if 0 ∈ S ∧ 2 ∈ S then 1 else if 0 ∈ S ∧ 1 ∈ S then β else 0
  v_empty := by simp

/-- The profile `(a, b, 1 - a - b)`. -/
def sbPt (a b : ℝ) : Fin 3 → ℝ := ![a, b, 1 - a - b]

/-- First coordinate of `sbPt a b`. -/
theorem sbPt_zero (a b : ℝ) : sbPt a b 0 = a := rfl

/-- Second coordinate of `sbPt a b`. -/
theorem sbPt_one (a b : ℝ) : sbPt a b 1 = b := rfl

/-- Third coordinate of `sbPt a b`. -/
theorem sbPt_two (a b : ℝ) : sbPt a b 2 = 1 - a - b := rfl

/-- The imputations of `sellerBuyersGame β`: nonnegative profiles summing to `1`. -/
theorem sellerBuyers_mem_imputations {β : ℝ} {x : Fin 3 → ℝ} :
    x ∈ imputations (sellerBuyersGame β) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  have hN : (sellerBuyersGame β).v Finset.univ = 1 := by simp [sellerBuyersGame]
  have h0 : (sellerBuyersGame β).v {0} = 0 := by simp [sellerBuyersGame]
  have h1 : (sellerBuyersGame β).v {1} = 0 := by simp [sellerBuyersGame]
  have h2 : (sellerBuyersGame β).v {2} = 0 := by simp [sellerBuyersGame]
  change (∑ i ∈ Finset.univ, x i = (sellerBuyersGame β).v Finset.univ ∧
    ∀ i ∈ Finset.univ, (sellerBuyersGame β).v {i} ≤ x i) ↔ _
  rw [Fin.sum_univ_three, hN]
  constructor
  · rintro ⟨hs, hi⟩
    have a := hi 0 (Finset.mem_univ _)
    have b := hi 1 (Finset.mem_univ _)
    have c := hi 2 (Finset.mem_univ _)
    rw [h0] at a
    rw [h1] at b
    rw [h2] at c
    exact ⟨a, b, c, hs⟩
  · rintro ⟨a, b, c, hs⟩
    refine ⟨hs, fun i _ => ?_⟩
    rcases stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) i with
      rfl | rfl | rfl
    · rwa [h0]
    · rwa [h1]
    · rwa [h2]

/-- Domination in `sellerBuyersGame β` (for imputations `y`, `z`): via `{1, 3}` (`y₁ > z₁`,
`y₃ > z₃`) or via `{1, 2}` (`y₁ > z₁`, `y₂ > z₂`, `y₁ + y₂ ≤ β`); no other coalition can
object. -/
theorem sellerBuyers_dominates_iff {β : ℝ} {y z : Fin 3 → ℝ}
    (hy : y ∈ imputations (sellerBuyersGame β)) (hz : z ∈ imputations (sellerBuyersGame β)) :
    (∃ S, Dominates (sellerBuyersGame β) S y z) ↔
      (z 0 < y 0 ∧ z 2 < y 2) ∨ (z 0 < y 0 ∧ z 1 < y 1 ∧ y 0 + y 1 ≤ β) := by
  obtain ⟨hy0, hy1, hy2, hys⟩ := sellerBuyers_mem_imputations.1 hy
  obtain ⟨hz0, hz1, hz2, -⟩ := sellerBuyers_mem_imputations.1 hz
  have h3 := stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hynn : ∀ i, 0 ≤ y i := fun i => by rcases h3 i with rfl | rfl | rfl <;> assumption
  have hznn : ∀ i, 0 ≤ z i := fun i => by rcases h3 i with rfl | rfl | rfl <;> assumption
  constructor
  · rintro ⟨S, hS, -, -, hlt, hle⟩
    by_cases h02 : (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
    · exact Or.inl ⟨hlt 0 h02.1, hlt 2 h02.2⟩
    by_cases h01 : (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S
    · have h2S : (2 : Fin 3) ∉ S := fun h => h02 ⟨h01.1, h⟩
      have hv : (sellerBuyersGame β).v S = β := by simp [sellerBuyersGame, h01, h2S]
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h01.1
        · exact h01.2
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := y) hsub fun i _ _ => hynn i
      rw [Finset.sum_pair (by decide)] at h
      rw [hv] at hle
      exact Or.inr ⟨hlt 0 h01.1, hlt 1 h01.2, by linarith⟩
    · exfalso
      have hv : (sellerBuyersGame β).v S = 0 := by
        simp only [sellerBuyersGame, h02, h01, ↓reduceIte]
      have hpos : 0 < ∑ i ∈ S, y i :=
        Finset.sum_pos (fun i hi => (hznn i).trans_lt (hlt i hi)) hS.1
      linarith
  · rintro (⟨h0, h2⟩ | ⟨h0, h1, hle⟩)
    · refine ⟨{0, 2}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hy, hz, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h0
        · exact h2
      · have hv : (sellerBuyersGame β).v {0, 2} = 1 := by simp [sellerBuyersGame]
        rw [Finset.sum_pair (by decide), hv]
        linarith
    · refine ⟨{0, 1}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hy, hz, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h0
        · exact h1
      · have hv : (sellerBuyersGame β).v {0, 1} = β := by simp [sellerBuyersGame]
        rw [Finset.sum_pair (by decide), hv]
        exact hle

/-- Domination by an imputation `y` with `y₁ + y₂ ≤ β`: `y₁ > z₁` and either `y₂ > z₂` or
`y₁ + y₂ < z₁ + z₂`. -/
theorem sellerBuyers_dominates_iff_R {β : ℝ} {y z : Fin 3 → ℝ}
    (hy : y ∈ imputations (sellerBuyersGame β)) (hz : z ∈ imputations (sellerBuyersGame β))
    (hyR : y 0 + y 1 ≤ β) :
    (∃ S, Dominates (sellerBuyersGame β) S y z) ↔
      z 0 < y 0 ∧ (z 1 < y 1 ∨ y 0 + y 1 < z 0 + z 1) := by
  rw [sellerBuyers_dominates_iff hy hz]
  have hys := (sellerBuyers_mem_imputations.1 hy).2.2.2
  have hzs := (sellerBuyers_mem_imputations.1 hz).2.2.2
  constructor
  · rintro (⟨h0, h2⟩ | ⟨h0, h1, -⟩)
    · exact ⟨h0, Or.inr (by linarith)⟩
    · exact ⟨h0, Or.inl h1⟩
  · rintro ⟨h0, h1 | h2⟩
    · exact Or.inr ⟨h0, h1, hyR⟩
    · exact Or.inl ⟨h0, by linarith⟩

/-- **Exercise 280.3** (O&R, p. 280). The core of the game: `{(t, 0, 1 - t) : β ≤ t ≤ 1}`
(for `0 ≤ β`). -/
theorem exercise_280_3_core {β : ℝ} (hβ0 : 0 ≤ β) :
    (sellerBuyersGame β).core = {x | β ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 1 - x 0} := by
  ext x
  rw [TUGame.mem_core_iff]
  have hN : (sellerBuyersGame β).N = Finset.univ := rfl
  have hcoal : ∀ S : Finset (Fin 3), S.Nonempty → IsCoalition (sellerBuyersGame β).N S :=
    fun S hS => ⟨hS, Finset.subset_univ S⟩
  constructor
  · rintro ⟨hs, hS⟩
    rw [hN, Fin.sum_univ_three] at hs
    have hv : (sellerBuyersGame β).v Finset.univ = 1 := by simp [sellerBuyersGame]
    rw [hv] at hs
    have h02 := hS {0, 2} (hcoal _ (Finset.insert_nonempty _ _))
    have h01 := hS {0, 1} (hcoal _ (Finset.insert_nonempty _ _))
    have h1 := hS {1} (hcoal _ (Finset.singleton_nonempty _))
    have h2 := hS {2} (hcoal _ (Finset.singleton_nonempty _))
    simp only [sellerBuyersGame] at h02 h01 h1 h2
    norm_num [Finset.sum_pair] at h02 h01 h1 h2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hβt, ht1, hx1, hx2⟩
    have hnn : ∀ i, 0 ≤ x i := fun i => by
      rcases stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) i with
        rfl | rfl | rfl
      · linarith
      · rw [hx1]
      · rw [hx2]
        linarith
    refine ⟨?_, fun S hS => ?_⟩
    · rw [hN, Fin.sum_univ_three]
      simp only [sellerBuyersGame, Finset.mem_univ, and_self, ↓reduceIte]
      linarith
    · by_cases h02 : (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ S := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact h02.1
          · exact h02.2
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub fun i _ _ => hnn i
        rw [Finset.sum_pair (by decide)] at h
        simp only [sellerBuyersGame, h02, and_self, ↓reduceIte]
        linarith
      by_cases h01 : (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S
      · have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact h01.1
          · exact h01.2
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub fun i _ _ => hnn i
        rw [Finset.sum_pair (by decide)] at h
        have h2S : (2 : Fin 3) ∉ S := fun h => h02 ⟨h01.1, h⟩
        have hv : (sellerBuyersGame β).v S = β := by simp [sellerBuyersGame, h01, h2S]
        rw [hv]
        linarith
      · simp only [sellerBuyersGame, h02, h01, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ => hnn i

/-- The points `(t, 0, 1 - t)`, `β ≤ t ≤ 1`, are in the core. -/
theorem sbPt_mem_core {β t : ℝ} (hβ0 : 0 ≤ β) (hβt : β ≤ t) (ht1 : t ≤ 1) :
    sbPt t 0 ∈ (sellerBuyersGame β).core := by
  rw [exercise_280_3_core hβ0]
  refine ⟨hβt, ht1, rfl, ?_⟩
  rw [sbPt_two, sbPt_zero]
  ring

/-- The profile `(a, b, 1 - a - b)` is an imputation iff `a, b ≥ 0` and `a + b ≤ 1`. -/
theorem sbPt_mem_imputations {β a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    sbPt a b ∈ imputations (sellerBuyersGame β) := by
  rw [sellerBuyers_mem_imputations, sbPt_zero, sbPt_one, sbPt_two]
  exact ⟨ha, hb, by linarith, by ring⟩

/-- No core point dominates an imputation `z` with `z₁ + z₂ ≤ β`. -/
theorem sellerBuyers_core_not_dom_R {β : ℝ} (hβ0 : 0 ≤ β) {c z : Fin 3 → ℝ}
    (hc : c ∈ (sellerBuyersGame β).core) (hz : z ∈ imputations (sellerBuyersGame β))
    (hzR : z 0 + z 1 ≤ β) : ¬ ∃ S, Dominates (sellerBuyersGame β) S c z := by
  have hcX := core_subset_imputations _ hc
  rw [sellerBuyers_dominates_iff hcX hz]
  have hc' := hc
  rw [exercise_280_3_core hβ0] at hc'
  obtain ⟨hβt, -, hc1, hc2⟩ := hc'
  obtain ⟨-, hz1, -, hzs⟩ := sellerBuyers_mem_imputations.1 hz
  rintro (⟨h0, h2⟩ | ⟨-, h1, -⟩)
  · linarith
  · linarith

/-- An imputation `z` outside the core with `z₁ + z₂ > β` is dominated (via `{1, 3}`) by a core
point `(t, 0, 1 - t)` with `max(z₁, β) < t < z₁ + z₂`. -/
theorem sellerBuyers_core_dom_out {β : ℝ} (hβ0 : 0 ≤ β) {z : Fin 3 → ℝ}
    (hz : z ∈ imputations (sellerBuyersGame β)) (hzc : z ∉ (sellerBuyersGame β).core)
    (hzR : β < z 0 + z 1) :
    ∃ c ∈ (sellerBuyersGame β).core, ∃ S, Dominates (sellerBuyersGame β) S c z := by
  obtain ⟨hz0, hz1, hz2, hzs⟩ := sellerBuyers_mem_imputations.1 hz
  have hz1pos : 0 < z 1 := by
    rcases lt_or_eq_of_le hz1 with h | h
    · exact h
    · exfalso
      refine hzc ?_
      rw [exercise_280_3_core hβ0]
      exact ⟨by linarith, by linarith, h.symm, by linarith⟩
  have hmax : max (z 0) β < z 0 + z 1 := max_lt (by linarith) hzR
  set t : ℝ := (max (z 0) β + (z 0 + z 1)) / 2 with ht
  have ht1 : max (z 0) β < t := by rw [ht]; linarith
  have ht2 : t < z 0 + z 1 := by rw [ht]; linarith
  have hβt : β < t := (le_max_right _ _).trans_lt ht1
  have hzt : z 0 < t := (le_max_left _ _).trans_lt ht1
  have hc := sbPt_mem_core hβ0 hβt.le (by linarith)
  refine ⟨sbPt t 0, hc, (sellerBuyers_dominates_iff (core_subset_imputations _ hc) hz).2
    (Or.inl ⟨by rw [sbPt_zero]; exact hzt, by rw [sbPt_two]; linarith⟩)⟩

/-- **Exercise 280.3** (O&R, p. 280). The admissible functions `g` (on `[0, β]`): `g(β) = 0`,
`g` nonincreasing and `a ↦ a + g(a)` nondecreasing. -/
def SellerBuyersAdmissible (β : ℝ) (g : ℝ → ℝ) : Prop :=
  g β = 0 ∧ AntitoneOn g (Set.Icc 0 β) ∧ MonotoneOn (fun a => a + g a) (Set.Icc 0 β)

/-- **Exercise 280.3** (O&R, p. 280). The curve `{(a, g(a), 1 - a - g(a)) : 0 ≤ a ≤ β}`. -/
def sellerBuyersCurve (β : ℝ) (g : ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Set.Icc 0 β ∧ x 1 = g (x 0) ∧ x 2 = 1 - x 0 - g (x 0)}

/-- **Exercise 280.3** (O&R, p. 280). The candidate stable set `Y_g = core ∪ curve`. -/
def sellerBuyersY (β : ℝ) (g : ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  (sellerBuyersGame β).core ∪ sellerBuyersCurve β g

/-- Admissible functions exist: `g = 0` (the corresponding `Y_g` is the core together with the
segment `{(a, 0, 1 - a) : 0 ≤ a ≤ β}`). -/
theorem sellerBuyersAdmissible_zero (β : ℝ) : SellerBuyersAdmissible β (fun _ => 0) :=
  ⟨rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ h => by simpa using h⟩

/-- `g(a) = c (β - a)` is admissible for `0 ≤ c ≤ 1`. -/
theorem sellerBuyersAdmissible_linear (β : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SellerBuyersAdmissible β (fun a => c * (β - a)) := by
  refine ⟨by ring, fun a _ b _ hab => ?_, fun a _ b _ hab => ?_⟩
  · simp only
    nlinarith
  · simp only
    nlinarith

/-- Properties of an admissible `g` on `[0, β]`: `0 ≤ g(a)` and `a + g(a) ≤ β`. -/
theorem SellerBuyersAdmissible.bounds {β : ℝ} {g : ℝ → ℝ} (hg : SellerBuyersAdmissible β g)
    {a : ℝ} (ha : a ∈ Set.Icc 0 β) : 0 ≤ g a ∧ a + g a ≤ β := by
  have hβ : β ∈ Set.Icc 0 β := ⟨ha.1.trans ha.2, le_rfl⟩
  have h1 := hg.2.1 ha hβ ha.2
  have h2 := hg.2.2 ha hβ ha.2
  simp only [hg.1, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- Points of the curve are imputations with `x₁ + x₂ ≤ β`. -/
theorem sellerBuyersCurve_facts {β : ℝ} (hβ1 : β < 1) {g : ℝ → ℝ}
    (hg : SellerBuyersAdmissible β g) {x : Fin 3 → ℝ} (hx : x ∈ sellerBuyersCurve β g) :
    x ∈ imputations (sellerBuyersGame β) ∧ x 0 + x 1 ≤ β := by
  obtain ⟨ha, h1, h2⟩ := hx
  obtain ⟨hg0, hgβ⟩ := hg.bounds ha
  refine ⟨sellerBuyers_mem_imputations.2 ⟨ha.1, by rw [h1]; exact hg0, by
    rw [h2]; linarith, by rw [h1, h2]; ring⟩, by rw [h1]; exact hgβ⟩

/-- The curve point above `a ∈ [0, β]`. -/
theorem sbPt_mem_curve {β : ℝ} {g : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Icc 0 β) :
    sbPt a (g a) ∈ sellerBuyersCurve β g :=
  ⟨ha, rfl, rfl⟩

/-- **Exercise 280.3 (a)** (O&R, p. 280). For `0 ≤ β < 1` and every admissible `g`, the set
`Y_g = core ∪ {(a, g(a), 1 - a - g(a)) : 0 ≤ a ≤ β}` is a stable set. -/
theorem exercise_280_3_a {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {g : ℝ → ℝ}
    (hg : SellerBuyersAdmissible β g) : IsStableSet (sellerBuyersGame β) (sellerBuyersY β g) := by
  have hsub : sellerBuyersY β g ⊆ imputations (sellerBuyersGame β) := by
    rintro x (hx | hx)
    · exact core_subset_imputations _ hx
    · exact (sellerBuyersCurve_facts hβ1 hg hx).1
  refine ⟨hsub, ?_, ?_⟩
  · rintro y (hy | hy) z hz S hd
    · exact not_dominates_of_mem_core hy S z hd
    obtain ⟨hyX, hyR⟩ := sellerBuyersCurve_facts hβ1 hg hy
    rcases hz with hz | hz
    · exact sellerBuyers_core_not_dom_R hβ0 hz hyX hyR ⟨S, hd⟩
    obtain ⟨hzX, hzR⟩ := sellerBuyersCurve_facts hβ1 hg hz
    obtain ⟨h0, h1⟩ := (sellerBuyers_dominates_iff_R hzX hyX hzR).1 ⟨S, hd⟩
    obtain ⟨hya, hy1, -⟩ := hy
    obtain ⟨hza, hz1, -⟩ := hz
    have hanti := hg.2.1 hya hza h0.le
    have hmono := hg.2.2 hya hza h0.le
    simp only at hmono
    rcases h1 with h1 | h1
    · rw [hy1, hz1] at h1
      linarith
    · rw [hy1, hz1] at h1
      linarith
  · intro z hz hzY
    obtain ⟨hz0, hz1, hz2, hzs⟩ := sellerBuyers_mem_imputations.1 hz
    have hzc : z ∉ (sellerBuyersGame β).core := fun h => hzY (Or.inl h)
    rcases lt_or_ge β (z 0 + z 1) with hR | hR
    · obtain ⟨c, hc, S, hd⟩ := sellerBuyers_core_dom_out hβ0 hz hzc hR
      exact ⟨c, Or.inl hc, S, hd⟩
    set a := z 0 with hadef
    have ha : a ∈ Set.Icc 0 β := ⟨hz0, by linarith⟩
    obtain ⟨hga0, hgaβ⟩ := hg.bounds ha
    have hne : z 1 ≠ g a := fun h => hzY (Or.inr ⟨ha, h, by rw [← h]; linarith⟩)
    have haβ : a < β := by
      rcases lt_or_eq_of_le ha.2 with h | h
      · exact h
      · exfalso
        have hg0 : g a = 0 := by rw [h]; exact hg.1
        refine hne ?_
        rw [hg0]
        linarith
    -- the dominating curve point lies just to the right of `a`
    have key : ∀ a' ∈ Set.Icc 0 β, a < a' →
        (z 1 < g a' ∨ a' + g a' < a + z 1) →
        ∃ y ∈ sellerBuyersY β g, ∃ S, Dominates (sellerBuyersGame β) S y z := by
      intro a' ha' haa' hor
      have hy := sbPt_mem_curve (g := g) ha'
      obtain ⟨hyX, hyR⟩ := sellerBuyersCurve_facts hβ1 hg hy
      refine ⟨sbPt a' (g a'), Or.inr hy, (sellerBuyers_dominates_iff_R hyX hz hyR).2
        ⟨by rw [sbPt_zero]; exact haa', ?_⟩⟩
      rw [sbPt_zero, sbPt_one]
      exact hor
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set δ : ℝ := min (β - a) (g a - z 1) / 2 with hδ
      have hmin : 0 < min (β - a) (g a - z 1) := lt_min (by linarith) (by linarith)
      have hδ1 : δ < β - a := by
        rw [hδ]
        linarith [min_le_left (β - a) (g a - z 1)]
      have hδ2 : δ < g a - z 1 := by
        rw [hδ]
        linarith [min_le_right (β - a) (g a - z 1)]
      have hδpos : 0 < δ := by rw [hδ]; linarith
      have ha' : a + δ ∈ Set.Icc 0 β := ⟨by linarith, by linarith⟩
      have hmono := hg.2.2 ha ha' (by linarith)
      simp only at hmono
      exact key (a + δ) ha' (by linarith) (Or.inl (by linarith))
    · set δ : ℝ := min (β - a) (z 1 - g a) / 2 with hδ
      have hmin : 0 < min (β - a) (z 1 - g a) := lt_min (by linarith) (by linarith)
      have hδ1 : δ < β - a := by
        rw [hδ]
        linarith [min_le_left (β - a) (z 1 - g a)]
      have hδ2 : δ < z 1 - g a := by
        rw [hδ]
        linarith [min_le_right (β - a) (z 1 - g a)]
      have hδpos : 0 < δ := by rw [hδ]; linarith
      have ha' : a + δ ∈ Set.Icc 0 β := ⟨by linarith, by linarith⟩
      have hanti := hg.2.1 ha ha' (by linarith)
      exact key (a + δ) ha' (by linarith) (Or.inr (by linarith))

/-- **Exercise 280.3 (b)** (O&R, p. 280). For `0 ≤ β < 1`, every stable set is `Y_g` for some
admissible `g`. -/
theorem exercise_280_3_b {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Y : Set (Fin 3 → ℝ)}
    (hY : IsStableSet (sellerBuyersGame β) Y) :
    ∃ g, SellerBuyersAdmissible β g ∧ Y = sellerBuyersY β g := by
  obtain ⟨hYX, hint, hext⟩ := hY
  have hcore : (sellerBuyersGame β).core ⊆ Y := proposition_279_2_a ⟨hYX, hint, hext⟩
  -- every member of `Y` is in the core or in `R = {x₁ + x₂ ≤ β}`
  have hB1 : ∀ y ∈ Y, y ∈ (sellerBuyersGame β).core ∨ y 0 + y 1 ≤ β := by
    intro y hy
    by_contra h
    push Not at h
    obtain ⟨c, hc, S, hd⟩ := sellerBuyers_core_dom_out hβ0 (hYX hy) h.1 h.2
    exact hint y hy c (hcore hc) S hd
  -- a member `u ∈ Y` that dominates `w ∈ R` lies in `R`
  have hdomR : ∀ u ∈ Y, ∀ w ∈ imputations (sellerBuyersGame β), w 0 + w 1 ≤ β →
      (∃ S, Dominates (sellerBuyersGame β) S u w) → u 0 + u 1 ≤ β := by
    intro u hu w hw hwR hd
    rcases hB1 u hu with huc | huR
    · exact absurd hd (sellerBuyers_core_not_dom_R hβ0 huc hw hwR)
    · exact huR
  -- internal stability within `R`
  have hintR : ∀ y ∈ Y, ∀ u ∈ Y, u 0 + u 1 ≤ β → y 0 < u 0 →
      u 1 ≤ y 1 ∧ y 0 + y 1 ≤ u 0 + u 1 := by
    intro y hy u hu huR hlt
    have hnd : ¬ ∃ S, Dominates (sellerBuyersGame β) S u y := fun ⟨S, hd⟩ => hint y hy u hu S hd
    rw [sellerBuyers_dominates_iff_R (hYX hu) (hYX hy) huR] at hnd
    push Not at hnd
    exact hnd hlt
  have hnn : ∀ y ∈ Y, 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 = 1 := fun y hy =>
    sellerBuyers_mem_imputations.1 (hYX hy)
  -- (B2) at most one point of `Y ∩ R` above each `a`
  have hfib : ∀ y ∈ Y, ∀ y' ∈ Y, y 0 + y 1 ≤ β → y' 0 + y' 1 ≤ β → y 0 = y' 0 →
      y 1 = y' 1 := by
    have half : ∀ y ∈ Y, ∀ y' ∈ Y, y 0 + y 1 ≤ β → y' 0 + y' 1 ≤ β → y 0 = y' 0 →
        ¬ y 1 < y' 1 := by
      intro y hy y' hy' hyR hy'R h0 hlt
      obtain ⟨hy0, hy1, -, -⟩ := hnn y hy
      set ε : ℝ := (y' 1 - y 1) / 2 with hε
      have hεpos : 0 < ε := by rw [hε]; linarith
      have hεlt : ε < y' 1 - y 1 := by rw [hε]; linarith
      have hwX : sbPt (y 0 + ε) (y 1) ∈ imputations (sellerBuyersGame β) :=
        sbPt_mem_imputations (by linarith) hy1 (by linarith)
      have hwR : sbPt (y 0 + ε) (y 1) 0 + sbPt (y 0 + ε) (y 1) 1 ≤ β := by
        rw [sbPt_zero, sbPt_one]
        linarith
      have hwY : sbPt (y 0 + ε) (y 1) ∉ Y := by
        intro hw
        have hd : ∃ S, Dominates (sellerBuyersGame β) S (sbPt (y 0 + ε) (y 1)) y' := by
          rw [sellerBuyers_dominates_iff_R hwX (hYX hy') hwR, sbPt_zero, sbPt_one]
          exact ⟨by linarith, Or.inr (by linarith)⟩
        obtain ⟨S, hd⟩ := hd
        exact hint y' hy' _ hw S hd
      obtain ⟨u, hu, S, hd⟩ := hext _ hwX hwY
      have huR := hdomR u hu _ hwX hwR ⟨S, hd⟩
      obtain ⟨h0', h1'⟩ := (sellerBuyers_dominates_iff_R (hYX hu) hwX huR).1 ⟨S, hd⟩
      rw [sbPt_zero] at h0'
      rw [sbPt_zero, sbPt_one] at h1'
      obtain ⟨hu1, hus⟩ := hintR y hy u hu huR (by linarith)
      obtain ⟨-, hus'⟩ := hintR y' hy' u hu huR (by linarith)
      rcases h1' with h | h
      · linarith
      · linarith
    intro y hy y' hy' hyR hy'R h0
    exact le_antisymm (not_lt.1 (half y' hy' y hy hy'R hyR h0.symm))
      (not_lt.1 (half y hy y' hy' hyR hy'R h0))
  -- the point `(β, 0, 1 - β)` is in the core and in `R`
  have hpstar : sbPt β 0 ∈ Y := hcore (sbPt_mem_core hβ0 le_rfl hβ1.le)
  -- (B3) a point of `Y ∩ R` above every `a ∈ [0, β]`
  have hcover : ∀ a ∈ Set.Icc 0 β, ∃ y ∈ Y, y 0 + y 1 ≤ β ∧ y 0 = a := by
    intro a ha
    by_contra hno
    push Not at hno
    have haβ : a < β := by
      rcases lt_or_eq_of_le ha.2 with h | h
      · exact h
      · exfalso
        exact hno _ hpstar (by rw [sbPt_zero, sbPt_one]; linarith) (by rw [sbPt_zero, h])
    set Rt : Set (Fin 3 → ℝ) := {y | y ∈ Y ∧ y 0 + y 1 ≤ β ∧ a < y 0} with hRt
    have hpRt : sbPt β 0 ∈ Rt :=
      ⟨hpstar, by rw [sbPt_zero, sbPt_one]; linarith, by rw [sbPt_zero]; exact haβ⟩
    set V : Set ℝ := (fun y => y 1) '' Rt with hV
    have hVne : V.Nonempty := ⟨_, Set.mem_image_of_mem _ hpRt⟩
    have hVbdd : BddAbove V := by
      refine ⟨β, ?_⟩
      rintro _ ⟨y, ⟨hy, hyR, -⟩, rfl⟩
      linarith [(hnn y hy).1]
    set b0 : ℝ := sSup V with hb0
    have hle_b0 : ∀ y ∈ Rt, y 1 ≤ b0 := fun y hy => le_csSup hVbdd (Set.mem_image_of_mem _ hy)
    have hpair : ∀ y ∈ Rt, ∀ y' ∈ Rt, y 1 ≤ y' 1 + y' 0 - a := by
      rintro y ⟨hy, hyR, hya⟩ y' ⟨hy', hy'R, hy'a⟩
      rcases lt_trichotomy (y 0) (y' 0) with h | h | h
      · obtain ⟨-, h2⟩ := hintR y hy y' hy' hy'R h
        linarith
      · have := hfib y hy y' hy' hyR hy'R h
        linarith
      · obtain ⟨h1, -⟩ := hintR y' hy' y hy hyR h
        linarith
    have hb0_le : ∀ y' ∈ Rt, b0 ≤ y' 1 + y' 0 - a := by
      intro y' hy'
      refine csSup_le hVne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hpair y hy y' hy'
    have hb0nn : 0 ≤ b0 := by
      have := hle_b0 _ hpRt
      rwa [sbPt_one] at this
    have hb0β : a + b0 ≤ β := by
      have := hb0_le _ hpRt
      rw [sbPt_zero, sbPt_one] at this
      linarith
    have hwX : sbPt a b0 ∈ imputations (sellerBuyersGame β) :=
      sbPt_mem_imputations ha.1 hb0nn (by linarith)
    have hwR : sbPt a b0 0 + sbPt a b0 1 ≤ β := by rw [sbPt_zero, sbPt_one]; exact hb0β
    have hwY : sbPt a b0 ∉ Y := fun hw => hno _ hw hwR (sbPt_zero a b0)
    obtain ⟨u, hu, S, hd⟩ := hext _ hwX hwY
    have huR := hdomR u hu _ hwX hwR ⟨S, hd⟩
    obtain ⟨h0, h1⟩ := (sellerBuyers_dominates_iff_R (hYX hu) hwX huR).1 ⟨S, hd⟩
    rw [sbPt_zero] at h0
    rw [sbPt_zero, sbPt_one] at h1
    have huRt : u ∈ Rt := ⟨hu, huR, h0⟩
    have h2 := hle_b0 u huRt
    have h3 := hb0_le u huRt
    rcases h1 with h | h
    · linarith
    · linarith
  -- the function `g`
  have hex : ∀ a : ℝ, ∃ b : ℝ, a ∈ Set.Icc 0 β → ∃ y ∈ Y, y 0 + y 1 ≤ β ∧ y 0 = a ∧ y 1 = b := by
    intro a
    by_cases ha : a ∈ Set.Icc 0 β
    · obtain ⟨y, hy, hyR, hya⟩ := hcover a ha
      exact ⟨y 1, fun _ => ⟨y, hy, hyR, hya, rfl⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using hex
  have hgβ : g β = 0 := by
    obtain ⟨y, hy, hyR, hy0, hy1⟩ := hg β ⟨hβ0, le_rfl⟩
    have := (hnn y hy).2.1
    linarith
  have hgmono : ∀ a ∈ Set.Icc 0 β, ∀ a' ∈ Set.Icc 0 β, a < a' →
      g a' ≤ g a ∧ a + g a ≤ a' + g a' := by
    intro a ha a' ha' hlt
    obtain ⟨y, hy, hyR, hy0, hy1⟩ := hg a ha
    obtain ⟨y', hy', hy'R, hy'0, hy'1⟩ := hg a' ha'
    obtain ⟨h1, h2⟩ := hintR y hy y' hy' hy'R (by rw [hy0, hy'0]; exact hlt)
    rw [hy0, hy1, hy'0, hy'1] at h2
    rw [hy1, hy'1] at h1
    exact ⟨h1, h2⟩
  have hadm : SellerBuyersAdmissible β g := by
    refine ⟨hgβ, fun a ha a' ha' hle => ?_, fun a ha a' ha' hle => ?_⟩
    · rcases lt_or_eq_of_le hle with h | h
      · exact (hgmono a ha a' ha' h).1
      · rw [h]
    · rcases lt_or_eq_of_le hle with h | h
      · exact (hgmono a ha a' ha' h).2
      · rw [h]
  refine ⟨g, hadm, Set.Subset.antisymm (fun y hy => ?_) ?_⟩
  · rcases hB1 y hy with hyc | hyR
    · exact Or.inl hyc
    · obtain ⟨hy0, hy1, hy2, hys⟩ := hnn y hy
      have ha : y 0 ∈ Set.Icc 0 β := ⟨hy0, by linarith⟩
      obtain ⟨y', hy', hy'R, hy'0, hy'1⟩ := hg (y 0) ha
      have h1 := hfib y hy y' hy' hyR hy'R hy'0.symm
      refine Or.inr ⟨ha, by rw [h1, hy'1], ?_⟩
      rw [← hy'1, ← h1]
      linarith
  · rintro x (hx | ⟨ha, hx1, hx2⟩)
    · exact hcore hx
    · obtain ⟨y', hy', -, hy'0, hy'1⟩ := hg (x 0) ha
      have hy's := (hnn y' hy').2.2.2
      have hx' : x = y' := by
        funext p
        rcases stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
          p with rfl | rfl | rfl
        · exact hy'0.symm
        · rw [hx1, hy'1]
        · rw [hx2]
          linarith
      rw [hx']
      exact hy'

/-- **Exercise 280.3** (O&R, p. 280), the general form of a stable set: for `0 ≤ β < 1`, the
stable sets of the game are exactly the sets `Y_g` with `g` admissible. -/
theorem exercise_280_3 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Y : Set (Fin 3 → ℝ)) :
    IsStableSet (sellerBuyersGame β) Y ↔
      ∃ g, SellerBuyersAdmissible β g ∧ Y = sellerBuyersY β g := by
  constructor
  · exact exercise_280_3_b hβ0 hβ1
  · rintro ⟨g, hg, rfl⟩
    exact exercise_280_3_a hβ0 hβ1 hg

/-- **Exercise 280.3** (O&R, p. 280). For `0 < β < 1` the game has infinitely many stable sets
(the sets `Y_g` for `g(a) = c (β - a)`, `0 ≤ c ≤ 1`, are pairwise distinct). -/
theorem exercise_280_3_infinite {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    {Y | IsStableSet (sellerBuyersGame β) Y}.Infinite := by
  have hc : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => sellerBuyersY β (fun a => 1 / ((n : ℝ) + 1) * (β - a)))
    (fun n m hnm => ?_) fun n =>
      exercise_280_3_a hβ0.le hβ1 (sellerBuyersAdmissible_linear β (hc n).1 (hc n).2)
  have hmem : sbPt 0 (1 / ((n : ℝ) + 1) * (β - 0)) ∈
      sellerBuyersY β (fun a => 1 / ((n : ℝ) + 1) * (β - a)) :=
    Or.inr (sbPt_mem_curve (g := fun a => 1 / ((n : ℝ) + 1) * (β - a)) ⟨le_rfl, hβ0.le⟩)
  simp only at hnm
  rw [hnm] at hmem
  rcases hmem with hc' | ⟨-, h1, -⟩
  · rw [exercise_280_3_core hβ0.le, Set.mem_ofPred_eq, sbPt_zero] at hc'
    linarith [hc'.1]
  · rw [sbPt_one, sbPt_zero] at h1
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hm : (0 : ℝ) < m + 1 := by positivity
    have h2 : 1 / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
      have := mul_right_cancel₀ (by linarith : β - 0 ≠ 0) h1
      exact this
    rw [div_eq_div_iff hn.ne' hm.ne'] at h2
    exact_mod_cast (by linarith : (n : ℝ) = m)

/-- For `β ≤ 0` the coalition `{1, 2}` never objects: domination in `sellerBuyersGame β` is
domination in `sellerBuyersGame 0` (the imputations are the same). -/
theorem sellerBuyers_dominates_nonpos {β : ℝ} (hβ : β ≤ 0) {y z : Fin 3 → ℝ}
    (hy : y ∈ imputations (sellerBuyersGame β)) (hz : z ∈ imputations (sellerBuyersGame β)) :
    (∃ S, Dominates (sellerBuyersGame β) S y z) ↔ ∃ S, Dominates (sellerBuyersGame 0) S y z := by
  have hy0 : y ∈ imputations (sellerBuyersGame 0) :=
    sellerBuyers_mem_imputations.2 (sellerBuyers_mem_imputations.1 hy)
  have hz0 : z ∈ imputations (sellerBuyersGame 0) :=
    sellerBuyers_mem_imputations.2 (sellerBuyers_mem_imputations.1 hz)
  rw [sellerBuyers_dominates_iff hy hz, sellerBuyers_dominates_iff hy0 hz0]
  obtain ⟨-, hz1, -, -⟩ := sellerBuyers_mem_imputations.1 hz
  obtain ⟨hz0', -, -, -⟩ := sellerBuyers_mem_imputations.1 hz
  constructor
  · rintro (h | ⟨h0, h1, hle⟩)
    · exact Or.inl h
    · exfalso
      linarith
  · rintro (h | ⟨h0, h1, hle⟩)
    · exact Or.inl h
    · exfalso
      linarith

/-- **Exercise 280.3** (O&R, p. 280), the case `β ≤ 0` (excluded from the market reading): the
unique stable set is the core `{(t, 0, 1 - t) : 0 ≤ t ≤ 1}` of the game with `β = 0`. -/
theorem exercise_280_3_nonpos {β : ℝ} (hβ : β ≤ 0) (Y : Set (Fin 3 → ℝ)) :
    IsStableSet (sellerBuyersGame β) Y ↔ Y = (sellerBuyersGame 0).core := by
  have himp : imputations (sellerBuyersGame β) = imputations (sellerBuyersGame 0) := by
    ext x
    rw [sellerBuyers_mem_imputations, sellerBuyers_mem_imputations]
  have hstab : IsStableSet (sellerBuyersGame β) Y ↔ IsStableSet (sellerBuyersGame 0) Y := by
    rw [exercise_280_5_a, exercise_280_5_a, himp]
    have hD : ∀ x ∈ imputations (sellerBuyersGame 0), ∀ y ∈ imputations (sellerBuyersGame 0),
        ((∃ S, Dominates (sellerBuyersGame β) S x y) ↔
          ∃ S, Dominates (sellerBuyersGame 0) S x y) := fun x hx y hy =>
      sellerBuyers_dominates_nonpos hβ (himp ▸ hx) (himp ▸ hy)
    constructor
    · rintro ⟨hY, hint, hext⟩
      refine ⟨hY, fun y hy ⟨z, hz, hd⟩ => hint y hy ⟨z, hz, (hD z (hY hz) y (hY hy)).2 hd⟩,
        fun z hz => ?_⟩
      obtain ⟨y, hy, hd⟩ := hext z hz
      exact ⟨y, hy, (hD y (hY hy) z hz.1).1 hd⟩
    · rintro ⟨hY, hint, hext⟩
      refine ⟨hY, fun y hy ⟨z, hz, hd⟩ => hint y hy ⟨z, hz, (hD z (hY hz) y (hY hy)).1 hd⟩,
        fun z hz => ?_⟩
      obtain ⟨y, hy, hd⟩ := hext z hz
      exact ⟨y, hy, (hD y (hY hy) z hz.1).2 hd⟩
  rw [hstab, exercise_280_3 le_rfl zero_lt_one]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine Set.union_eq_left.2 fun x hx => ?_
    obtain ⟨ha, hx1, hx2⟩ := hx
    have ha0 : x 0 = 0 := le_antisymm ha.2 ha.1
    rw [exercise_280_3_core le_rfl]
    rw [ha0, hg.1] at hx1
    rw [ha0, hg.1] at hx2
    exact ⟨ha.1, by linarith, hx1, by rw [hx2, ha0]; ring⟩
  · rintro rfl
    refine ⟨fun _ => 0, sellerBuyersAdmissible_zero 0, ?_⟩
    refine (Set.union_eq_left.2 fun x hx => ?_).symm
    obtain ⟨ha, hx1, hx2⟩ := hx
    have ha0 : x 0 = 0 := le_antisymm ha.2 ha.1
    rw [exercise_280_3_core le_rfl]
    rw [ha0] at hx2
    exact ⟨ha.1, by linarith, hx1, by rw [hx2, ha0]; ring⟩

end OR.StableSetsNucleolus
