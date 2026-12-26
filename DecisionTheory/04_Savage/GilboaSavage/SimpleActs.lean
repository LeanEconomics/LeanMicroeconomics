/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.Calibration

/-!
# Expected utility for acts with finitely many values

Second part of the proof of Theorems 5 and 6 (Gilboa, pp. 155-161). For an arbitrary set of
outcomes, P1-P4 and P6 together with two outcomes `x ≻ y` give a non-atomic finitely additive
probability and a utility that represent the relation on all acts with finitely many values
(`simple_acts_utility`). Both are unique in the usual sense (`simpleRep_unique`). The utility need
not be bounded, and nothing is said about acts with infinitely many values: that takes P7.

The utility is first constructed for the outcomes between a worst and a best one. The local
utilities agree after normalisation at `x` and `y`, so they fit together.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ ν : Set S → ℝ} {u v : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- The probability `μ` and the utility `u` represent the relation on the acts with finitely many
values. -/
def SimpleRep (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) : Prop :=
  ∀ f g, (Set.range f).Finite → (Set.range g).Finite →
    (r f g ↔ faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s)))

/-- `z` lies between `lo` and `hi`. -/
def Between (r : (S → X) → (S → X) → Prop) (lo hi z : X) : Prop :=
  OutPref r hi z ∧ OutPref r z lo

/-- Representation on the acts with finitely many values, all between `lo` and `hi`. -/
def SimpleRepOn (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) (lo hi : X) : Prop :=
  ∀ f g, (Set.range f).Finite → (Set.range g).Finite → (∀ s, Between r lo hi (f s)) →
    (∀ s, Between r lo hi (g s)) →
    (r f g ↔ faIntegral μ (fun s => u (g s)) ≤ faIntegral μ (fun s => u (f s)))

theorem SimpleRep.on (hr : SimpleRep μ u r) (lo hi : X) : SimpleRepOn μ u r lo hi :=
  fun f g hf hg _ _ => hr f g hf hg

theorem SimpleRepOn.const {lo hi : X} (hr : SimpleRepOn μ u r lo hi)
    (h : IsFiniteProb Set.univ μ) {a b : X} (ha : Between r lo hi a) (hb : Between r lo hi b) :
    OutPref r a b ↔ u b ≤ u a := by
  have e : ∀ x, faIntegral μ (fun s => u (constAct S x s)) = u x := fun x =>
    faIntegral_const h (u x)
  unfold OutPref
  rw [hr _ _ (finite_range_const a) (finite_range_const b) (fun _ => ha) (fun _ => hb), e, e]

theorem SimpleRep.const (hr : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ) (a b : X) :
    OutPref r a b ↔ u b ≤ u a := by
  have e : ∀ x, faIntegral μ (fun s => u (constAct S x s)) = u x := fun x =>
    faIntegral_const h (u x)
  unfold OutPref
  rw [hr _ _ (finite_range_const a) (finite_range_const b), e, e]

theorem SimpleRep.const_strict (hr : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ) (a b : X) :
    StrictPart r (constAct S a) (constAct S b) ↔ u b < u a := by
  have h1 := hr.const h a b
  have h2 := hr.const h b a
  unfold OutPref at h1 h2
  unfold StrictPart
  rw [h1, h2, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem bounded_affine {k : S → ℝ} (hk : IsBoundedFn k) (a b : ℝ) :
    IsBoundedFn fun s => a * k s + b := (hk.mul a).add (bounded_const b)

theorem faIntegral_affine (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k)
    (a b : ℝ) : faIntegral μ (fun s => a * k s + b) = a * faIntegral μ k + b := by
  rw [faIntegral_add h (hk.mul a) (bounded_const b), faIntegral_mul h hk, faIntegral_const h]

/-- A positive affine transformation of the utility represents the same relation. -/
theorem SimpleRepOn.affine {lo hi : X} (hr : SimpleRepOn μ u r lo hi) (h : IsFiniteProb Set.univ μ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) : SimpleRepOn μ (fun x => a * u x + b) r lo hi := by
  intro f g hf hg hf' hg'
  rw [hr f g hf hg hf' hg', faIntegral_affine h (bounded_of_finite_range u hf),
    faIntegral_affine h (bounded_of_finite_range u hg), add_le_add_iff_right,
    mul_le_mul_iff_right₀ ha]

theorem between_bet {lo hi : X} (hh : Between r lo hi hi) (hl : Between r lo hi lo) (A : Set S)
    (s : S) : Between r lo hi (bet hi lo A s) := by
  by_cases hs : s ∈ A
  · rwa [bet_mem hs]
  · rwa [bet_notMem hs]

/-- **Uniqueness between two outcomes**: two utilities for the same probability that agree at two
outcomes `x ≻ y` between `lo` and `hi` agree at every outcome between `lo` and `hi`. -/
theorem SimpleRepOn.unique {lo hi : X} (hu : SimpleRepOn μ u r lo hi)
    (hv : SimpleRepOn μ v r lo hi) (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hh : Between r lo hi hi) (hl : Between r lo hi lo) {x y z : X} (hx : Between r lo hi x)
    (hy : Between r lo hi y) (hz : Between r lo hi z) (hxy : ¬ OutPref r y x) (h1 : u x = v x)
    (h2 : u y = v y) : u z = v z := by
  have hlt : u y < u x := not_le.1 fun hle => hxy ((hu.const h hy hx).2 hle)
  have hrange : ∀ z, Between r lo hi z → u lo ≤ u z ∧ u z ≤ u hi := fun z hz =>
    ⟨(hu.const h hz hl).1 hz.2, (hu.const h hh hz).1 hz.1⟩
  have hD : 0 < u hi - u lo := by linarith [(hrange x hx).2, (hrange y hy).1]
  -- every outcome is equivalent to a bet, whose event has the same probability for `u` and `v`
  have key : ∀ z, Between r lo hi z →
      ∃ t, u z = u lo + (u hi - u lo) * t ∧ v z = v lo + (v hi - v lo) * t := by
    intro z hz
    have hz' := hrange z hz
    obtain ⟨A, -, hA⟩ := prob_part hn h Set.univ (t := (u z - u lo) / (u hi - u lo))
      (div_nonneg (by linarith) hD.le) (by
        rw [h.univ_eq, div_le_one hD]
        linarith)
    refine ⟨μ A, by rw [hA, mul_div_cancel₀ _ hD.ne']; ring, ?_⟩
    have hbf := finite_range_bet hi lo A
    have hzf := finite_range_const (S := S) z
    have hbb := between_bet hh hl A
    have eu : faIntegral μ (fun s => u (constAct S z s)) = u z := faIntegral_const h (u z)
    have ev : faIntegral μ (fun s => v (constAct S z s)) = v z := faIntegral_const h (v z)
    have e1 : faIntegral μ (fun s => u (bet hi lo A s)) = u z := by
      rw [faIntegral_bet h, hA, mul_div_cancel₀ _ hD.ne']
      ring
    have r1 := (hu _ _ hbf hzf hbb fun _ => hz).2 (by rw [eu, e1])
    have r2 := (hu _ _ hzf hbf (fun _ => hz) hbb).2 (by rw [eu, e1])
    have s1 := (hv _ _ hbf hzf hbb fun _ => hz).1 r1
    have s2 := (hv _ _ hzf hbf (fun _ => hz) hbb).1 r2
    rw [ev, faIntegral_bet h] at s1 s2
    exact le_antisymm s1 s2
  obtain ⟨a, ha, ha'⟩ := key x hx
  obtain ⟨b, hb, hb'⟩ := key y hy
  obtain ⟨c, hc, hc'⟩ := key z hz
  have hab : a - b ≠ 0 := by
    intro h0
    have : a = b := by linarith
    rw [ha, hb, this] at hlt
    exact lt_irrefl _ hlt
  have e1 : (u hi - u lo) * (a - b) = (v hi - v lo) * (a - b) := by linarith
  have e2 := mul_right_cancel₀ hab e1
  rw [e2] at hb hc
  linarith

/-- A finite set of outcomes that is not empty has a worst and a best element. -/
theorem exists_worst_best (h1 : AxiomP1 r) (F : Finset X) (hF : F.Nonempty) :
    ∃ lo ∈ F, ∃ hi ∈ F, ∀ z ∈ F, Between r lo hi z := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, by simp, a, by simp, fun z hz => ?_⟩
    rw [Finset.mem_singleton.1 hz]
    exact ⟨pref_refl h1 _, pref_refl h1 _⟩
  | cons a F ha hF ih =>
    obtain ⟨lo, hlo, hi, hhi, hb⟩ := ih
    have h2 : ∃ hi' ∈ Finset.cons a F ha, OutPref r hi' a ∧ OutPref r hi' hi := by
      rcases h1.complete (constAct S a) (constAct S hi) with hc | hc
      · exact ⟨a, by simp, pref_refl h1 _, hc⟩
      · exact ⟨hi, by simp [hhi], hc, pref_refl h1 _⟩
    have h3 : ∃ lo' ∈ Finset.cons a F ha, OutPref r a lo' ∧ OutPref r lo lo' := by
      rcases h1.complete (constAct S lo) (constAct S a) with hc | hc
      · exact ⟨a, by simp, pref_refl h1 _, hc⟩
      · exact ⟨lo, by simp [hlo], hc, pref_refl h1 _⟩
    obtain ⟨hi', hm, h4, h5⟩ := h2
    obtain ⟨lo', hm', h6, h7⟩ := h3
    refine ⟨lo', hm', hi', hm, fun z hz => ?_⟩
    rcases Finset.mem_cons.1 hz with rfl | hz
    · exact ⟨h4, h6⟩
    · exact ⟨h1.trans _ _ _ h5 (hb z hz).1, h1.trans _ _ _ (hb z hz).2 h7⟩

/-- **Utility between two outcomes** `hi ≻ lo`. -/
theorem exists_local_utility (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) (h6 : AxiomP6 r)
    (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : ∀ x y, StrictPart r (constAct S x) (constAct S y) →
      ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A)
    {lo hi : X} (hlh : StrictPart r (constAct S hi) (constAct S lo)) :
    ∃ κ : X → ℝ, SimpleRepOn μ κ r lo hi := by
  have hex : ∀ z, ∃ κ : ℝ, Between r lo hi z → ∀ E : Set S,
      ∃ A ⊆ E, IndiffPart r (bet z lo E) (bet hi lo A) ∧ μ A = κ * μ E := by
    intro z
    by_cases hz : Between r lo hi z
    · obtain ⟨κ, hκ⟩ := exists_calibration h1 h2 h3 h6 h hn hb hlh hz.1 hz.2
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose κ hκ using hex
  have key : ∀ f : S → X, (Set.range f).Finite → (∀ s, Between r lo hi (f s)) →
      ∃ A, IndiffPart r f (bet hi lo A) ∧ μ A = faIntegral μ fun s => κ (f s) := by
    intro f hf hfb
    obtain ⟨A, -, hi1, hm⟩ := simple_act_bet h1 h2 h (x := hi) (y := lo) (κ := κ) f hf.toFinset
      fun v hv => by
        obtain ⟨s, rfl⟩ := (Set.Finite.mem_toFinset hf).1 hv
        exact hκ _ (hfb s)
    have e : splice (constAct S lo) f (f ⁻¹' hf.toFinset) = f :=
      funext fun s => splice_mem _ _ (by simp)
    rw [e] at hi1
    refine ⟨A, hi1, ?_⟩
    rw [hm, faIntegral_eq_simpleInt h ((hf.image κ).subset (by
      rintro _ ⟨s, rfl⟩
      exact ⟨f s, ⟨s, rfl⟩, rfl⟩)), simpleInt_comp h f κ hf.toFinset fun s => by simp]
  refine ⟨κ, fun f g hf hg hfb hgb => ?_⟩
  obtain ⟨A, hA, hmA⟩ := key f hf hfb
  obtain ⟨B, hB, hmB⟩ := key g hg hgb
  rw [indiff_iff h1 hA hB, hb hi lo hlh, hmA, hmB]

/-- **Expected utility for acts with finitely many values** (Gilboa, pp. 160-161), for every set of
outcomes: P1-P4 and P6 and two outcomes `x ≻ y` give a non-atomic probability and a utility that
represent the relation on the acts with finitely many values. -/
theorem simple_acts_utility (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) (h4 : AxiomP4 r)
    (h6 : AxiomP6 r) {x y : X} (hxy : StrictPart r (constAct S x) (constAct S y)) :
    ∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
      u x = 1 ∧ u y = 0 ∧ SimpleRep μ u r := by
  classical
  obtain ⟨μ, ⟨h, hrep⟩, hn, -⟩ := claim_11_7_probability_from_bets h1 h2 h3 h6 hxy
  have hb : ∀ x y, StrictPart r (constAct S x) (constAct S y) →
      ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A := fun z w hzw A B =>
    (h4 A B z w x y hzw hxy).trans (hrep A trivial B trivial)
  -- local utilities, normalised at `x` and `y`
  have hloc : ∀ lo hi, ∃ κ : X → ℝ, Between r lo hi x → Between r lo hi y →
      κ x = 1 ∧ κ y = 0 ∧ SimpleRepOn μ κ r lo hi := by
    intro lo hi
    by_cases hB : Between r lo hi x ∧ Between r lo hi y
    · have hs := pref_strict_trans h1 hB.1.1 (strict_pref_trans h1 hxy hB.2.2)
      obtain ⟨κ, hκ⟩ := exists_local_utility h1 h2 h3 h6 h hn hb hs
      have hlt : 0 < κ x - κ y :=
        sub_pos.2 (not_le.1 fun hle => hxy.2 ((hκ.const h hB.2 hB.1).2 hle))
      refine ⟨fun z => 1 / (κ x - κ y) * κ z + -(κ y / (κ x - κ y)), fun _ _ => ⟨?_, ?_,
        hκ.affine h (one_div_pos.2 hlt) _⟩⟩
      · field_simp
        ring
      · field_simp
        ring
    · exact ⟨0, fun h h' => (hB ⟨h, h'⟩).elim⟩
  choose K hK using hloc
  have hends : ∀ z, ∃ lo ∈ ({x, y, z} : Finset X), ∃ hi ∈ ({x, y, z} : Finset X),
      ∀ w ∈ ({x, y, z} : Finset X), Between r lo hi w := fun z =>
    exists_worst_best h1 _ ⟨x, by simp⟩
  choose lo hlo hi hhi hbd using hends
  have hagree : ∀ lo' hi' z, Between r lo' hi' x → Between r lo' hi' y → Between r lo' hi' z →
      K (lo z) (hi z) z = K lo' hi' z := by
    intro lo' hi' z hx hy hz
    have hall : ∀ w ∈ ({x, y, z} : Finset X), Between r lo' hi' w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [hx, hy, hz]
    have bx := hbd z x (by simp)
    have bY := hbd z y (by simp)
    obtain ⟨k1, k2, k3⟩ := hK (lo z) (hi z) bx bY
    obtain ⟨l1, l2, l3⟩ := hK lo' hi' hx hy
    have hsub : ∀ w, Between r (lo z) (hi z) w → Between r lo' hi' w := fun w hw =>
      ⟨h1.trans _ _ _ (hall _ (hhi z)).1 hw.1, h1.trans _ _ _ hw.2 (hall _ (hlo z)).2⟩
    have l4 : SimpleRepOn μ (K lo' hi') r (lo z) (hi z) := fun f g hf hg hf' hg' =>
      l3 f g hf hg (fun s => hsub _ (hf' s)) fun s => hsub _ (hg' s)
    exact k3.unique l4 h hn (hbd z _ (hhi z)) (hbd z _ (hlo z)) bx bY (hbd z z (by simp)) hxy.2
      (k1.trans l1.symm) (k2.trans l2.symm)
  refine ⟨μ, fun z => K (lo z) (hi z) z, h, hn, (hK _ _ (hbd x x (by simp)) (hbd x y (by simp))).1,
    (hK _ _ (hbd y x (by simp)) (hbd y y (by simp))).2.1, fun f g hf hg => ?_⟩
  obtain ⟨lo', -, hi', -, hB⟩ := exists_worst_best h1
    (({x, y} : Finset X) ∪ (hf.toFinset ∪ hg.toFinset)) ⟨x, by simp⟩
  have bx := hB x (by simp)
  have bY := hB y (by simp)
  have hf' : ∀ s, Between r lo' hi' (f s) := fun s => hB _ (by simp)
  have hg' : ∀ s, Between r lo' hi' (g s) := fun s => hB _ (by simp)
  have ef : (fun s => K (lo (f s)) (hi (f s)) (f s)) = fun s => K lo' hi' (f s) :=
    funext fun s => hagree lo' hi' _ bx bY (hf' s)
  have eg : (fun s => K (lo (g s)) (hi (g s)) (g s)) = fun s => K lo' hi' (g s) :=
    funext fun s => hagree lo' hi' _ bx bY (hg' s)
  rw [ef, eg]
  exact (hK lo' hi' bx bY).2.2 f g hf hg hf' hg'

theorem SimpleRep.p1_outcomes (hr : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ) (F : Finset X)
    (hF : F.Nonempty) : ∃ lo ∈ F, ∃ hi ∈ F, ∀ z ∈ F, Between r lo hi z := by
  obtain ⟨hi, h1, h2⟩ := F.exists_max_image u hF
  obtain ⟨lo, h3, h4⟩ := F.exists_min_image u hF
  exact ⟨lo, h3, hi, h1, fun z hz => ⟨(hr.const h _ _).2 (h2 z hz), (hr.const h _ _).2 (h4 z hz)⟩⟩

/-- **Uniqueness**: the acts with finitely many values already determine the probability, and the
utility up to a positive affine transformation. -/
theorem simpleRep_unique (hu : SimpleRep μ u r) (h : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) (hc : ∃ x y, u x ≠ u y) (hv : SimpleRep ν v r)
    (h' : IsFiniteProb Set.univ ν) : ν = μ ∧ ∃ a > 0, ∃ b, ∀ x, v x = a * u x + b := by
  classical
  obtain ⟨x, y, hlt⟩ : ∃ x y, u y < u x := by
    obtain ⟨x, y, hxy⟩ := hc
    rcases lt_or_gt_of_ne hxy with hl | hl
    exacts [⟨y, x, hl⟩, ⟨x, y, hl⟩]
  have hxy := (hu.const_strict h x y).2 hlt
  have hlt' := (hv.const_strict h' x y).1 hxy
  have hbet : ∀ {μ : Set S → ℝ} {u : X → ℝ}, SimpleRep μ u r → IsFiniteProb Set.univ μ →
      u y < u x → RepresentsEvents Set.univ (betRel r x y) μ := by
    intro μ u hu h hlt A _ B _
    unfold betRel
    rw [hu _ _ (finite_range_bet x y A) (finite_range_bet x y B), faIntegral_bet h,
      faIntegral_bet h, add_le_add_iff_left, mul_le_mul_iff_right₀ (sub_pos.2 hlt)]
  have hμν : ν = μ := funext fun A => representsEvents_unique isSetAlgebra_univ h hn
    (hbet hu h hlt) h' (fun A hA B hB hAB => (hbet hv h' hlt' A hA B hB).1 hAB) A trivial
  subst hμν
  refine ⟨rfl, (v x - v y) / (u x - u y), div_pos (sub_pos.2 hlt') (sub_pos.2 hlt),
    v y - (v x - v y) / (u x - u y) * u y, fun z => ?_⟩
  obtain ⟨lo, hlo, hi, hhi, hB⟩ := hu.p1_outcomes h ({x, y, z} : Finset X) ⟨x, by simp⟩
  have e := (hv.on lo hi).unique
    ((hu.on lo hi).affine h (div_pos (sub_pos.2 hlt') (sub_pos.2 hlt))
      (v y - (v x - v y) / (u x - u y) * u y)) h hn (hB _ hhi) (hB _ hlo) (hB x (by simp))
    (hB y (by simp)) (hB z (by simp)) hxy.2 (by
      have : u x - u y ≠ 0 := (sub_pos.2 hlt).ne'
      field_simp
      ring) (by ring)
  exact e

end Gilboa.Savage
