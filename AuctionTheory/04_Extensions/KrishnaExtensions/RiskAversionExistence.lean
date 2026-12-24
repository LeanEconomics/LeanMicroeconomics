/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.RiskAversionBids
import Mathlib.Topology.Compactness.Compact

/-!
# Existence of the equilibrium with risk-averse bidders

Krishna, *Auction Theory*, §4.1 (p. 38), supposes that the first-price auction with utility `u` has
an increasing symmetric equilibrium `γ`. This module proves it (`utilityEq_exists`), for every
utility function (`IsUtility`), every value distribution, `ω = ∞` included, and every number
`N ≥ 2` of bidders. So the results of §4.1 about equilibria are not empty.

The differential equation (4.2) is singular at `0`, where `G` vanishes, and is not used. For
finitely many values, bids that make each value indifferent to imitating the next lower one satisfy
all conditions (4.1) (`finite_reports`); this uses only that marginal utility is nonincreasing. The
conditions for all pairs of values are closed conditions on the bid function, so by compactness they
can be satisfied together. The solution is then continuous and strictly increasing, and is an
equilibrium against all bids by `isUtilityEq_of_condition`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {u : ℝ → ℝ}

/-! ### Single crossing -/

/-- An increase of the profit by `d` is worth less at a higher profit. -/
theorem utility_increment (hu : IsUtility u) {a b d : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hd : 0 ≤ d) :
    u (a + d) - u a ≤ u (b + d) - u b := by
  rcases (show b ≤ a + d by linarith).eq_or_lt with h | h
  · have h1 : a = b := by linarith
    rw [h1]
  · have hl : 0 < a + d - b := sub_pos.2 h
    set t := (a - b) / (a + d - b) with ht
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hab) hl.le
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, ht, div_le_one hl]; linarith
    have hmul : t * (a + d - b) = a - b := div_mul_cancel₀ _ hl.ne'
    have h1 := hu.concave.2 (Set.mem_Ici.2 hb) (Set.mem_Ici.2 (show 0 ≤ a + d by linarith))
      ht1 ht0 (by ring)
    have h2 := hu.concave.2 (Set.mem_Ici.2 hb) (Set.mem_Ici.2 (show 0 ≤ a + d by linarith))
      ht0 ht1 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [show (1 - t) * b + t * (a + d) = a by linarith] at h1
    rw [show t * b + (1 - t) * (a + d) = b + d by linarith] at h2
    linarith

/-- If value `s` prefers the higher winning probability `g₂` at the higher bid `c₂`, so does every
higher value. -/
theorem crossing_up (hu : IsUtility u) {g₁ g₂ c₁ c₂ s t : ℝ} (hg0 : 0 ≤ g₁) (hg : g₁ ≤ g₂)
    (hc : c₁ ≤ c₂) (hs : c₂ ≤ s) (hst : s ≤ t) (h : g₁ * u (s - c₁) ≤ g₂ * u (s - c₂)) :
    g₁ * u (t - c₁) ≤ g₂ * u (t - c₂) := by
  have h1 := utility_increment hu (sub_nonneg.2 hs) (show s - c₂ ≤ s - c₁ by linarith)
    (sub_nonneg.2 hst)
  rw [show s - c₁ + (t - s) = t - c₁ by ring, show s - c₂ + (t - s) = t - c₂ by ring] at h1
  have h2 : 0 ≤ u (t - c₂) - u (s - c₂) :=
    sub_nonneg.2 (hu.strictMono.monotone (by linarith))
  have h3 := mul_le_mul_of_nonneg_left h1 hg0
  have h4 := mul_le_mul_of_nonneg_right hg h2
  linarith

/-- If value `t` prefers the lower winning probability `g₁` at the lower bid `c₁`, so does every
lower value that is not below that bid. -/
theorem crossing_down (hu : IsUtility u) {g₁ g₂ c₁ c₂ s t : ℝ} (hg0 : 0 ≤ g₁) (hg : g₁ ≤ g₂)
    (hc : c₁ ≤ c₂) (hs : c₁ ≤ s) (hst : s ≤ t) (h : g₂ * u (t - c₂) ≤ g₁ * u (t - c₁)) :
    g₂ * u (s - c₂) ≤ g₁ * u (s - c₁) := by
  rcases le_or_gt s c₂ with h0 | h0
  · refine (mul_nonpos_of_nonneg_of_nonpos (hg0.trans hg) ?_).trans
      (mul_nonneg hg0 (hu.nonneg (sub_nonneg.2 hs)))
    rw [← hu.zero]
    exact hu.strictMono.monotone (by linarith)
  · have h1 := utility_increment hu (sub_nonneg.2 h0.le) (show s - c₂ ≤ s - c₁ by linarith)
      (sub_nonneg.2 hst)
    rw [show s - c₁ + (t - s) = t - c₁ by ring, show s - c₂ + (t - s) = t - c₂ by ring] at h1
    have h2 : 0 ≤ u (t - c₂) - u (s - c₂) :=
      sub_nonneg.2 (hu.strictMono.monotone (by linarith))
    have h3 := mul_le_mul_of_nonneg_left h1 hg0
    have h4 := mul_le_mul_of_nonneg_right hg h2
    linarith

/-! ### Finitely many values -/

/-- For finitely many values there are bids, between `0` and the value and nondecreasing, such that
each value is its own best report in (4.1). `P` is any nonnegative nondecreasing winning
probability. -/
theorem finite_reports (hu : IsUtility u) {P : ℝ → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP : Monotone P)
    (S : Finset ℝ) : (∀ x ∈ S, 0 ≤ x) → ∃ c : ℝ → ℝ, (∀ x ∈ S, 0 ≤ c x ∧ c x ≤ x) ∧
      (∀ x ∈ S, ∀ z ∈ S, z ≤ x → c z ≤ c x) ∧
      ∀ x ∈ S, ∀ z ∈ S, P z * u (x - c z) ≤ P x * u (x - c x) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact fun _ => ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert a S hmax ih =>
    intro hS
    obtain ⟨c, h1, h2, h3⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have ha0 : 0 ≤ a := hS a (Finset.mem_insert_self a S)
    have hne : ∀ x ∈ S, x ≠ a := fun x hx => (hmax x hx).ne
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · exact ⟨fun _ => 0, by simpa using ha0, by simp, by simp⟩
    -- the previous value, and the bid of `a` that makes `a` indifferent
    obtain ⟨p, hp, hpmax⟩ := S.exists_max_image id hne'
    have hpa := hmax p hp
    have hcp := h1 p hp
    have hcont : ContinuousOn (fun t => P a * u (a - t)) (Set.Icc (c p) a) :=
      continuousOn_const.mul (hu.cont.comp (by fun_prop) fun t ht => sub_nonneg.2 ht.2)
    have hiv := intermediate_value_Icc' (hcp.2.trans hpa.le) hcont
    obtain ⟨e, he, hea⟩ := hiv (show P p * u (a - c p) ∈ _ from by
      refine ⟨?_, mul_le_mul_of_nonneg_right (hP hpa.le) (hu.nonneg (by linarith [hcp.2]))⟩
      simp only [sub_self, hu.zero, mul_zero]
      exact mul_nonneg (hP0 p) (hu.nonneg (by linarith [hcp.2])))
    simp only at hea
    refine ⟨Function.update c a e, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [Function.update_self]
        exact ⟨hcp.1.trans he.1, he.2⟩
      · rw [Function.update_of_ne (hne x hx)]
        exact h1 x hx
    · intro x hx z hz hzx
      rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hz with hz | hz
      · rw [hx, hz]
      · rw [hx, Function.update_self, Function.update_of_ne (hne z hz)]
        exact (h2 p hp z hz (hpmax z hz)).trans he.1
      · rw [hz] at hzx
        exact absurd (hmax x hx) (not_lt.2 hzx)
      · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne z hz)]
        exact h2 x hx z hz hzx
    · intro x hx z hz
      rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hz with hz | hz
      · rw [hx, hz]
      · rw [hx, Function.update_self, Function.update_of_ne (hne z hz), hea]
        exact crossing_up hu (hP0 z) (hP (hpmax z hz)) (h2 p hp z hz (hpmax z hz)) hcp.2 hpa.le
          (h3 p hp z hz)
      · rw [hz, Function.update_self, Function.update_of_ne (hne x hx)]
        rcases le_total (c p) x with hcx | hcx
        · exact (crossing_down hu (hP0 p) (hP hpa.le) he.1 hcx (hmax x hx).le hea.le).trans
            (h3 x hx p hp)
        · refine (mul_nonpos_of_nonneg_of_nonpos (hP0 a) ?_).trans
            (mul_nonneg (hP0 x) (hu.nonneg (sub_nonneg.2 (h1 x hx).2)))
          rw [← hu.zero]
          exact hu.strictMono.monotone (by linarith [he.1])
      · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne z hz)]
        exact h3 x hx z hz

/-! ### All values -/

/-- There is a nondecreasing bid function with `0 ≤ γ(x) ≤ x` for which every value in a set `V` of
nonnegative numbers is its own best report in (4.1). -/
theorem exists_reports (hu : IsUtility u) {P : ℝ → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP : Monotone P)
    {V : Set ℝ} (hV : ∀ x ∈ V, 0 ≤ x) : ∃ c : ℝ → ℝ, (∀ x ∈ V, 0 ≤ c x ∧ c x ≤ x) ∧
      MonotoneOn c V ∧ ∀ x ∈ V, ∀ z ∈ V, P z * u (x - c z) ≤ P x * u (x - c x) := by
  classical
  -- utility with losses replaced by `0` is continuous
  have hucont : Continuous fun t => u (max t 0) :=
    hu.cont.comp_continuous (by fun_prop) fun t => le_max_right t 0
  set K : Set (ℝ → ℝ) := Set.pi Set.univ fun x => Set.Icc 0 (max x 0) with hK
  set T : V × V → Set (ℝ → ℝ) := fun p => {c | ((p.2 : ℝ) ≤ p.1 → c p.2 ≤ c p.1) ∧
    P p.2 * u (max (p.1 - c p.2) 0) ≤ P p.1 * u (max (p.1 - c p.1) 0)} with hT
  have hKc : IsCompact K := isCompact_univ_pi fun x => isCompact_Icc
  have hTc : ∀ p, IsClosed (T p) := fun p => by
    refine IsClosed.inter ?_ ?_
    · by_cases hp : (p.2 : ℝ) ≤ p.1
      · simp only [hp, forall_const]
        exact isClosed_le (continuous_apply _) (continuous_apply _)
      · simp only [hp, IsEmpty.forall_iff]
        exact isClosed_univ
    · exact isClosed_le
        (continuous_const.mul (hucont.comp (continuous_const.sub (continuous_apply _))))
        (continuous_const.mul (hucont.comp (continuous_const.sub (continuous_apply _))))
  obtain ⟨c, hcK, hcT⟩ := hKc.inter_iInter_nonempty T hTc fun s => by
    set S : Finset ℝ := s.image (fun p => (p.1 : ℝ)) ∪ s.image (fun p => (p.2 : ℝ)) with hS
    have hSV : ∀ x ∈ S, x ∈ V := fun x hx => by
      rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      · exact p.1.2
      · exact p.2.2
    obtain ⟨c, h1, h2, h3⟩ := finite_reports hu hP0 hP S fun x hx => hV x (hSV x hx)
    refine ⟨fun x => if x ∈ S then c x else 0, ?_, ?_⟩
    · intro x _
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        exact ⟨(h1 x hx).1, (h1 x hx).2.trans (le_max_left _ _)⟩
      · simp only [hx, ↓reduceIte]
        exact ⟨le_rfl, le_max_right _ _⟩
    · simp only [Set.mem_iInter]
      intro p hp
      have m1 : (p.1 : ℝ) ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      have m2 : (p.2 : ℝ) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p : V × V => (p.2 : ℝ)) hp)
      simp only [hT, Set.mem_ofPred_eq, m1, m2, ↓reduceIte]
      refine ⟨h2 _ m1 _ m2, ?_⟩
      have hx := sub_nonneg.2 (h1 _ m1).2
      rw [max_eq_left hx]
      rcases le_total 0 ((p.1 : ℝ) - c p.2) with h | h
      · rw [max_eq_left h]
        exact h3 _ m1 _ m2
      · rw [max_eq_right h, hu.zero, mul_zero]
        exact mul_nonneg (hP0 _) (hu.nonneg hx)
  rw [Set.mem_iInter] at hcT
  have hb : ∀ x ∈ V, 0 ≤ c x ∧ c x ≤ x := fun x hx => by
    have : c x ∈ Set.Icc 0 (max x 0) := hcK x (Set.mem_univ x)
    rwa [max_eq_left (hV x hx)] at this
  refine ⟨c, hb, fun z hz x hx hzx => (hcT (⟨x, hx⟩, ⟨z, hz⟩)).1 hzx, fun x hx z hz => ?_⟩
  have h := (hcT (⟨x, hx⟩, ⟨z, hz⟩)).2
  simp only at h
  rw [max_eq_left (sub_nonneg.2 (hb x hx).2)] at h
  exact (mul_le_mul_of_nonneg_left (hu.strictMono.monotone (le_max_left _ _)) (hP0 z)).trans h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Existence.** For every utility function `u` and every distribution of the values, the
first-price auction with `N ≥ 2` bidders has a strictly increasing symmetric equilibrium. The book
(p. 38) supposes this. -/
theorem utilityEq_exists [Nontrivial ι] (hu : IsUtility u) (D : ValueDist) :
    ∃ γ, IsUtilityEq ι u D γ := by
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  obtain ⟨γ, hb, hmono, hic⟩ := exists_reports hu
    (P := fun y => D.F y ^ (Fintype.card ι - 1)) (fun x => pow_nonneg (D.F_nonneg x) _)
    (F_pow_mono D _) (V := closedSupport D.ω) fun x hx => hx.1
  have h00 := hb 0 (utilityEq_mem_zero D)
  have hzero : γ 0 = 0 := le_antisymm h00.2 h00.1
  have hstep : ∀ z ∈ closedSupport D.ω, ∀ x ∈ closedSupport D.ω, 0 < z → z < x → γ z ≠ γ x := by
    intro z hz x hx hz0 hzx heq
    have h1 := hic z hz x hx
    have h2 := hu.pos (sub_pos.2 (condition_lt hu hic hz hz0))
    have h3 : D.F z ^ (Fintype.card ι - 1) < D.F x ^ (Fintype.card ι - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hz hx hzx) (D.F_nonneg z) hN
    rw [← heq] at h1
    exact absurd (mul_lt_mul_of_pos_right h3 h2) (not_lt.2 h1)
  have hstrict : StrictMonoOn γ (closedSupport D.ω) := by
    intro z hz x hx hzx
    refine lt_of_le_of_ne (hmono hz hx hzx.le) fun heq => ?_
    rcases hz.1.eq_or_lt with h0 | h0
    · -- `γ` would vanish on `[0, x]`
      rw [← h0, hzero] at heq
      have hx0 : 0 < x := by rw [h0]; exact hzx
      have hm : x / 2 ∈ closedSupport D.ω := utilityEq_mem_of_le hx (by linarith) (by linarith)
      refine hstep (x / 2) hm x hx (by linarith) (by linarith) ?_
      have := hmono hm hx (by linarith)
      exact le_antisymm this (heq ▸ (hb _ hm).1)
    · exact hstep z hz x hx h0 hzx heq
  exact ⟨γ, isUtilityEq_of_condition hu hstrict hzero
    (condition_continuousOn hu hic (fun x hx => (hb x hx).1) hzero) hic⟩

end Krishna.Extensions
