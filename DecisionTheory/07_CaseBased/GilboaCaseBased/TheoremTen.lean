/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.Diversity
import GilboaCaseBased.PairRepresentation

/-!
# Theorem 10: rankings by sums over cases

Gilboa, p. 243 (Gilboa and Schmeidler, 2001). A family of rankings, one for each database,
satisfies Order, Combination, the Archimedean axiom and Diversity if and only if it is represented
by a diversified matrix through (27), and the matrix is unique up to a positive scalar and a matrix
with identical rows. The set of alternatives and the set of observations are arbitrary.

The proof first represents every pair of alternatives by a function on observations. For three
alternatives, Diversity makes the function of the outer pair a positive combination of the
functions of the two inner pairs. The scales are then fixed relative to two alternatives; for any
two others, the linear independence that four-element Diversity gives makes the scales agree.
-/

namespace Gilboa.CaseBased

variable {A X : Type*} {r : RankingFamily A X}

/-- A sign condition on databases passes to all nonnegative real weights. -/
theorem triple_real_nonneg {p q s : X → ℝ} {E : Database X} (hp : 0 < total p E)
    (hq : 0 < total q E) (h : ∀ I : Database X, 0 < total p I → 0 < total q I → 0 ≤ total s I)
    {w : X →₀ ℝ} (hw : ∀ x, 0 ≤ w x) (hpw : 0 ≤ realTotal p w) (hqw : 0 ≤ realTotal q w) :
    0 ≤ realTotal s w := by
  have h1 : ∀ d : ℝ, 0 < d → 0 ≤ realTotal s w + d * total s E := by
    intro d hd
    have hnn : ∀ x, 0 ≤ (w + d • realVec E) x := fun x => by
      simpa using add_nonneg (hw x) (mul_nonneg hd.le (Nat.cast_nonneg (E x)))
    have hval : ∀ t : X → ℝ, realTotal t (w + d • realVec E) = realTotal t w + d * total t E := by
      intro t; simp
    have hp' : 0 < realTotal p (w + d • realVec E) := by
      rw [hval]; exact add_pos_of_nonneg_of_pos hpw (mul_pos hd hp)
    have hq' : 0 < realTotal q (w + d • realVec E) := by
      rw [hval]; exact add_pos_of_nonneg_of_pos hqw (mul_pos hd hq)
    rw [← hval]
    refine ge_of_tendsto (floorVec_tendsto s hnn) ?_
    filter_upwards [(floorVec_tendsto p hnn).eventually_const_lt hp',
      (floorVec_tendsto q hnn).eventually_const_lt hq', Filter.eventually_gt_atTop 0]
      with N hNp hNq hN
    have h2 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact div_nonneg (h _ ((div_pos_iff_of_pos_right h2).mp hNp)
      ((div_pos_iff_of_pos_right h2).mp hNq)) h2.le
  by_contra hc
  push Not at hc
  have h2 : 0 < -realTotal s w / (2 * (|total s E| + 1)) :=
    div_pos (by linarith) (by positivity)
  have h3 := h1 _ h2
  have h4 : -realTotal s w / (2 * (|total s E| + 1)) * total s E ≤ -realTotal s w / 2 := by
    have h5 : -realTotal s w / (2 * (|total s E| + 1)) * (|total s E| + 1) =
        -realTotal s w / 2 := by
      have : |total s E| + 1 ≠ 0 := by positivity
      field_simp
    rw [← h5]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (total s E)]) h2.le
  linarith

/-- If databases realise all four sign patterns of two functions, nonnegative real weights realise
all pairs of values. -/
theorem triple_real_surjective {p q : X → ℝ} {I₁ I₂ I₃ I₄ : Database X}
    (h1 : 0 < total p I₁ ∧ 0 < total q I₁) (h2 : 0 < total p I₂ ∧ total q I₂ < 0)
    (h3 : total p I₃ < 0 ∧ 0 < total q I₃) (h4 : total p I₄ < 0 ∧ total q I₄ < 0) (a b : ℝ) :
    ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = a ∧ realTotal q w = b := by
  have hcomb : ∀ (I J : Database X) (c d : ℝ), 0 ≤ c → 0 ≤ d →
      ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = c * total p I + d * total p J ∧
        realTotal q w = c * total q I + d * total q J := by
    intro I J c d hc hd
    refine ⟨c • realVec I + d • realVec J, fun x => ?_, by simp, by simp⟩
    simpa using add_nonneg (mul_nonneg hc (Nat.cast_nonneg (I x)))
      (mul_nonneg hd (Nat.cast_nonneg (J x)))
  have hscale : ∀ (w : X →₀ ℝ), (∀ x, 0 ≤ w x) → ∀ c : ℝ, 0 ≤ c → ∀ x, 0 ≤ (c • w) x := by
    intro w hw c hc x
    simpa using mul_nonneg hc (hw x)
  have hfirst : ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = a ∧ realTotal q w = 0 := by
    obtain ⟨w, hw, hw1, hw2⟩ := hcomb I₁ I₂ (-total q I₂) (total q I₁) (by linarith) h1.2.le
    obtain ⟨u, hu, hu1, hu2⟩ := hcomb I₃ I₄ (-total q I₄) (total q I₃) (by linarith) h3.2.le
    have hwp : 0 < realTotal p w := by
      rw [hw1]
      exact add_pos (mul_pos (by linarith) h1.1) (mul_pos h1.2 h2.1)
    have hup : realTotal p u < 0 := by
      rw [hu1]
      exact add_neg (mul_neg_of_pos_of_neg (by linarith) h3.1) (mul_neg_of_pos_of_neg h3.2 h4.1)
    rcases le_total 0 a with ha | ha
    · refine ⟨(a / realTotal p w) • w, hscale w hw _ (div_nonneg ha hwp.le), ?_, ?_⟩
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hwp.ne']
      · rw [map_smul, hw2, smul_eq_mul]; ring
    · refine ⟨(a / realTotal p u) • u, hscale u hu _ (div_nonneg_of_nonpos ha hup.le), ?_, ?_⟩
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hup.ne]
      · rw [map_smul, hu2, smul_eq_mul]; ring
  have hsecond : ∃ w : X →₀ ℝ, (∀ x, 0 ≤ w x) ∧ realTotal p w = 0 ∧ realTotal q w = b := by
    obtain ⟨w, hw, hw1, hw2⟩ := hcomb I₁ I₃ (-total p I₃) (total p I₁) (by linarith) h1.1.le
    obtain ⟨u, hu, hu1, hu2⟩ := hcomb I₂ I₄ (-total p I₄) (total p I₂) (by linarith) h2.1.le
    have hwp : 0 < realTotal q w := by
      rw [hw2]
      exact add_pos (mul_pos (by linarith) h1.2) (mul_pos h1.1 h3.2)
    have hup : realTotal q u < 0 := by
      rw [hu2]
      exact add_neg (mul_neg_of_pos_of_neg (by linarith) h2.2) (mul_neg_of_pos_of_neg h2.1 h4.2)
    rcases le_total 0 b with ha | ha
    · refine ⟨(b / realTotal q w) • w, hscale w hw _ (div_nonneg ha hwp.le), ?_, ?_⟩
      · rw [map_smul, hw1, smul_eq_mul]; ring
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hwp.ne']
    · refine ⟨(b / realTotal q u) • u, hscale u hu _ (div_nonneg_of_nonpos ha hup.le), ?_, ?_⟩
      · rw [map_smul, hu1, smul_eq_mul]; ring
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hup.ne]
  obtain ⟨w, hw, hw1, hw2⟩ := hfirst
  obtain ⟨u, hu, hu1, hu2⟩ := hsecond
  exact ⟨w + u, fun x => add_nonneg (hw x) (hu x), by simp [hw1, hu1], by simp [hw2, hu2]⟩

/-- Three functions on observations: if two of them realise all sign patterns, and the third has
the sign of the first two whenever these agree, it is a combination of them with positive
coefficients. -/
theorem triple_combination {p q s : X → ℝ}
    (hpos : ∀ I : Database X, 0 < total p I → 0 < total q I → 0 ≤ total s I)
    (hneg : ∀ I : Database X, total p I < 0 → total q I < 0 → total s I ≤ 0)
    {I₁ I₂ I₃ I₄ J₁ J₂ : Database X}
    (h1 : 0 < total p I₁ ∧ 0 < total q I₁) (h2 : 0 < total p I₂ ∧ total q I₂ < 0)
    (h3 : total p I₃ < 0 ∧ 0 < total q I₃) (h4 : total p I₄ < 0 ∧ total q I₄ < 0)
    (h5 : 0 < total s J₁ ∧ total q J₁ < 0) (h6 : 0 < total s J₂ ∧ total p J₂ < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, s x = a * p x + b * q x := by
  have hpos' : ∀ w : X →₀ ℝ, (∀ x, 0 ≤ w x) → 0 ≤ realTotal p w → 0 ≤ realTotal q w →
      0 ≤ realTotal s w := fun w hw => triple_real_nonneg h1.1 h1.2 hpos hw
  have hminus : ∀ (t : X → ℝ) (I : Database X), total (fun x => -t x) I = -total t I := by
    intro t I; simpa using total_const_mul (-1) t I
  have hrminus : ∀ (t : X → ℝ) (w : X →₀ ℝ),
      realTotal (fun x => -t x) w = -realTotal t w := by
    intro t w; simp [realTotal_apply]
  have hneg' : ∀ w : X →₀ ℝ, (∀ x, 0 ≤ w x) → realTotal p w ≤ 0 → realTotal q w ≤ 0 →
      realTotal s w ≤ 0 := by
    intro w hw hp hq
    have h7 := triple_real_nonneg (p := fun x => -p x) (q := fun x => -q x) (s := fun x => -s x)
      (E := I₄) (by rw [hminus]; linarith) (by rw [hminus]; linarith) (fun I hI hI' => by
        rw [hminus] at *
        linarith [hneg I (by linarith) (by linarith)]) hw (by rw [hrminus]; linarith)
        (by rw [hrminus]; linarith)
    rw [hrminus] at h7
    linarith
  have hsurj := triple_real_surjective h1 h2 h3 h4
  -- the third functional vanishes where the first two do
  have hzero : ∀ w : X →₀ ℝ, realTotal p w = 0 → realTotal q w = 0 → realTotal s w = 0 := by
    intro w hp hq
    let u : X →₀ ℝ := w.mapRange (fun c : ℝ => |c|) abs_zero
    have hu : ∀ x, u x = |w x| := fun x => rfl
    obtain ⟨z, hz, hz1, hz2⟩ := hsurj (-realTotal p u) (-realTotal q u)
    have h7 : ∀ x, 0 ≤ (u + z) x := fun x => add_nonneg (by rw [hu]; exact abs_nonneg _) (hz x)
    have h8 : ∀ x, 0 ≤ (w + (u + z)) x := fun x => by
      have := neg_abs_le (w x)
      have := hz x
      simp only [Finsupp.add_apply, hu]
      linarith
    have h9 : realTotal p (u + z) = 0 := by rw [map_add, hz1]; ring
    have h10 : realTotal q (u + z) = 0 := by rw [map_add, hz2]; ring
    have h11 : realTotal s (u + z) = 0 :=
      le_antisymm (hneg' _ h7 h9.le h10.le) (hpos' _ h7 h9.ge h10.ge)
    have h12 : realTotal p (w + (u + z)) = 0 := by rw [map_add, hp, h9, add_zero]
    have h13 : realTotal q (w + (u + z)) = 0 := by rw [map_add, hq, h10, add_zero]
    have h14 : realTotal s (w + (u + z)) = 0 :=
      le_antisymm (hneg' _ h8 h12.le h13.le) (hpos' _ h8 h12.ge h13.ge)
    rwa [map_add, h11, add_zero] at h14
  obtain ⟨w, hw, hw1, hw2⟩ := hsurj 1 0
  obtain ⟨u, hu, hu1, hu2⟩ := hsurj 0 1
  have hlin : ∀ x, s x = realTotal s w * p x + realTotal s u * q x := by
    intro x
    have h7 := hzero (Finsupp.single x 1 - p x • w - q x • u) (by simp [hw1, hu1])
      (by simp [hw2, hu2])
    simp only [map_sub, map_smul, realTotal_single, smul_eq_mul, one_mul] at h7
    linarith
  have htot : ∀ I, total s I = realTotal s w * total p I + realTotal s u * total q I := by
    intro I
    rw [show s = fun x => realTotal s w * p x + realTotal s u * q x from funext hlin,
      total_add_fun (fun x => _ * p x), total_const_mul, total_const_mul,
      ← show s = fun x => realTotal s w * p x + realTotal s u * q x from funext hlin]
  have ha : 0 ≤ realTotal s w := hpos' w hw (by rw [hw1]; norm_num) hw2.ge
  have hb : 0 ≤ realTotal s u := hpos' u hu hu1.ge (by rw [hu2]; norm_num)
  refine ⟨_, _, ha.lt_of_ne fun h => ?_, hb.lt_of_ne fun h => ?_, hlin⟩
  · have h7 := htot J₁
    rw [← h, zero_mul, zero_add] at h7
    linarith [mul_nonpos_of_nonneg_of_nonpos hb h5.2.le, h5.1]
  · have h7 := htot J₂
    rw [← h, zero_mul, add_zero] at h7
    linarith [mul_nonpos_of_nonneg_of_nonpos ha h6.2.le, h6.1]

/-- A strict ranking in the reverse direction under a function that represents the pair. -/
theorem pair_strict_rev {t : X → ℝ} {a b : A} (ht : RepresentsPair t r a b) (I : Database X) :
    StrictAt r I b a ↔ total t I < 0 := by
  change r I b a ∧ ¬ r I a b ↔ _
  rw [(ht I).1, (ht I).2, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- **Three alternatives.** The function of the outer pair is a positive combination of the
functions of the inner pairs. -/
theorem triple_pairs (h1 : OrderAxiom r) (h4 : ListDiversity r) {a b c : A} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) {p q s : X → ℝ} (hp : RepresentsPair p r a b)
    (hq : RepresentsPair q r b c) (hs : RepresentsPair s r a c) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ ∀ x, s x = l * p x + m * q x := by
  have hlist : ∀ x y z : A, x ≠ y → y ≠ z → x ≠ z →
      ∃ I, StrictAt r I x y ∧ StrictAt r I y z ∧ StrictAt r I x z := by
    intro x y z hxy hyz hxz
    obtain ⟨I, hI⟩ := h4 [x, y, z] (by simp [hxy, hyz, hxz]) (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hI
    exact ⟨I, hI.1.1, hI.2.1, hI.1.2⟩
  obtain ⟨I₁, h11, h12, _⟩ := hlist a b c hab hbc hac
  obtain ⟨I₂, h21, h22, h23⟩ := hlist a c b hac hbc.symm hab
  obtain ⟨I₃, h31, h32, h33⟩ := hlist b a c hab.symm hac hbc
  obtain ⟨I₄, h41, h42, _⟩ := hlist c b a hbc.symm hab.symm hac.symm
  refine triple_combination (fun I hI hI' => ?_) (fun I hI hI' => ?_)
    ⟨(pair_strict hp I₁).mp h11, (pair_strict hq I₁).mp h12⟩
    ⟨(pair_strict hp I₂).mp h23, (pair_strict_rev hq I₂).mp h22⟩
    ⟨(pair_strict_rev hp I₃).mp h31, (pair_strict hq I₃).mp h33⟩
    ⟨(pair_strict_rev hp I₄).mp h42, (pair_strict_rev hq I₄).mp h41⟩
    (J₁ := I₂) (J₂ := I₃)
    ⟨(pair_strict hs I₂).mp h21, (pair_strict_rev hq I₂).mp h22⟩
    ⟨(pair_strict hs I₃).mp h32, (pair_strict_rev hp I₃).mp h31⟩
  · exact (hs I).1.mp ((h1 I).2 _ _ _ ((hp I).1.mpr hI.le) ((hq I).1.mpr hI'.le))
  · exact (hs I).2.mp ((h1 I).2 _ _ _ ((hq I).2.mpr hI'.le) ((hp I).2.mpr hI.le))

/-- **Independence.** Functions that represent the comparisons of at most three alternatives with
a common further one are linearly independent. -/
theorem pairs_independent (h4 : ListDiversity r) (S : Finset A) (hS : S.card ≤ 3) {e : A}
    (he : e ∉ S) {t : A → X → ℝ} (ht : ∀ a ∈ S, RepresentsPair (t a) r a e) {c : A → ℝ}
    (h : ∀ x, ∑ a ∈ S, c a * t a x = 0) : ∀ a ∈ S, c a = 0 := by
  classical
  obtain ⟨I, hI1, hI2⟩ := diversity_sign_pattern h4 S hS he fun a => 0 ≤ c a
  have h1 : ∑ a ∈ S, c a * total (t a) I = 0 := by
    have h2 : ∑ a ∈ S, c a * total (t a) I = total (fun x => ∑ a ∈ S, c a * t a x) I := by
      simp only [total, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
    rw [h2]
    simp [h, total]
  have hnn : ∀ a ∈ S, 0 ≤ c a * total (t a) I := by
    intro a ha
    by_cases hc : 0 ≤ c a
    · exact mul_nonneg hc ((pair_strict (ht a ha) I).mp (hI1 a ha hc)).le
    · exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp hc).le
        ((pair_strict_rev (ht a ha) I).mp (hI2 a ha hc)).le
  intro a ha
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1 a ha
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · by_cases hc : 0 ≤ c a
    · exact absurd h4 ((pair_strict (ht a ha) I).mp (hI1 a ha hc)).ne'
    · exact absurd h4 ((pair_strict_rev (ht a ha) I).mp (hI2 a ha hc)).ne

/-- **Theorem 10, existence**: A1 to A3 and the list form of Diversity give a matrix that
represents the rankings. -/
theorem representation_exists (h1 : OrderAxiom r) (h2 : CombinationAxiom r)
    (h3 : ArchimedeanAxiom r) (h4 : ListDiversity r) : ∃ v, RepresentsRankings v r := by
  classical
  by_cases hsub : Subsingleton A
  · refine ⟨fun _ _ => 0, fun I a b => ?_⟩
    rw [Subsingleton.elim a b]
    simpa using Kreps.ChoicePreferenceUtility.complete_refl (h1 I).1 b
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨o, e, hoe⟩ := exists_pair_ne A
  have hstrict : ∀ a b : A, a ≠ b → ∃ I, StrictAt r I a b := by
    intro a b hab
    obtain ⟨I, hI⟩ := h4 [a, b] (by simp [hab]) (by simp)
    exact ⟨I, by simpa using hI⟩
  have hpair : ∀ a b : A, a ≠ b → ∃ t, RepresentsPair t r a b := by
    intro a b hab
    obtain ⟨E, hE⟩ := hstrict a b hab
    obtain ⟨F, hF⟩ := hstrict b a hab.symm
    exact pair_exists h1 h2 h3 hE hF
  obtain ⟨q, hq⟩ := hpair e o hoe.symm
  -- scales fixed relative to `o` and `e`
  have hscale : ∀ a, ∃ s : X → ℝ, (a ≠ o → RepresentsPair s r a o) ∧
      (a ≠ e → RepresentsPair (fun x => s x - q x) r a e) ∧ (a = o → s = fun _ => 0) ∧
        (a = e → s = q) := by
    intro a
    by_cases hao : a = o
    · subst hao
      refine ⟨fun _ => 0, fun h => absurd rfl h, fun _ => ?_, fun _ => rfl,
        fun h => absurd h hoe⟩
      simpa using pair_neg hq
    by_cases hae : a = e
    · subst hae
      exact ⟨q, fun _ => hq, fun h => absurd rfl h, fun h => absurd h hao, fun _ => rfl⟩
    obtain ⟨p, hp⟩ := hpair a e hae
    obtain ⟨s, hs⟩ := hpair a o hao
    obtain ⟨l, m, hl, hm, hlm⟩ := triple_pairs h1 h4 hae hoe.symm hao hp hq hs
    refine ⟨fun x => m⁻¹ * s x, fun _ => pair_smul hs (inv_pos.mpr hm), fun _ => ?_,
      fun h => absurd h hao, fun h => absurd h hae⟩
    have h5 : (fun x => m⁻¹ * s x - q x) = fun x => (m⁻¹ * l) * p x := by
      funext x
      rw [hlm x]
      field_simp
      ring
    rw [h5]
    exact pair_smul hp (mul_pos (inv_pos.mpr hm) hl)
  choose v hvo hve hv0 hvq using hscale
  have hall : ∀ a b, a ≠ b → RepresentsPair (fun x => v a x - v b x) r a b := by
    intro a b hab
    by_cases hbo : b = o
    · subst hbo
      simpa [hv0 b rfl] using hvo a hab
    by_cases hao : a = o
    · subst hao
      simpa [hv0 a rfl] using pair_neg (hvo b hbo)
    by_cases hbe : b = e
    · subst hbe
      simpa [hvq b rfl] using hve a hab
    by_cases hae : a = e
    · subst hae
      simpa [hvq a rfl] using pair_neg (hve b hbe)
    obtain ⟨t, ht⟩ := hpair a b hab
    obtain ⟨l, m, hl, hm, hlm⟩ :=
      triple_pairs h1 h4 hao (Ne.symm hbo) hab (hvo a hao) (pair_neg (hvo b hbo)) ht
    obtain ⟨l', m', hl', hm', hlm'⟩ :=
      triple_pairs h1 h4 hae (Ne.symm hbe) hab (hve a hae) (pair_neg (hve b hbe)) ht
    let S : Finset A := {a, b, o}
    let c : A → ℝ := fun y => if y = a then l' - l else if y = b then m - m' else l - m
    have hsum : ∀ g : A → ℝ, ∑ y ∈ S, c y * g y =
        (l' - l) * g a + ((m - m') * g b + (l - m) * g o) := by
      intro g
      rw [Finset.sum_insert (by simp [hab, hao]), Finset.sum_insert (by simp [hbo]),
        Finset.sum_singleton]
      simp [c, hab.symm, Ne.symm hao, Ne.symm hbo]
    have hind := pairs_independent h4 S Finset.card_le_three (e := e)
      (by simp [S, Ne.symm hae, Ne.symm hbe, hoe.symm]) (t := fun y x => v y x - q x)
      (fun y hy => hve y (by
        rintro rfl
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h | h
        · exact hae h.symm
        · exact hbe h.symm
        · exact hoe h.symm)) (c := c) (fun x => by
        rw [hsum fun y => v y x - q x, hv0 o rfl]
        have h5 := hlm x
        have h6 := hlm' x
        linarith)
    have h5 := hind b (by simp [S])
    have h6 := hind o (by simp [S])
    simp only [c, hab.symm, Ne.symm hao, Ne.symm hbo, ↓reduceIte] at h5 h6
    have h7 : (fun x => v a x - v b x) = fun x => l⁻¹ * t x := by
      funext x
      rw [hlm x, show m = l by linarith]
      field_simp
      ring
    rw [h7]
    exact pair_smul ht (inv_pos.mpr hl)
  refine ⟨v, fun I a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    simpa using Kreps.ChoicePreferenceUtility.complete_refl (h1 I).1 a
  · rw [(hall a b hab I).1, total_sub_fun, sub_nonneg]

/-- **Theorem 10** (Gilboa, p. 243; Gilboa and Schmeidler, 2001). The rankings satisfy A1 to A4 if
and only if a diversified matrix represents them by sums over the database, as in (27). Both the
set of alternatives and the set of observations may be infinite. -/
theorem theorem_10 (r : RankingFamily A X) :
    (OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r) ↔
      ∃ v : A → X → ℝ, Diversified v ∧ RepresentsRankings v r := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨v, hv⟩ := representation_exists h1 h2 h3 (listDiversity_of_diversity h1 h4)
    exact ⟨v, (claim_19_1_diversity_iff hv).mp h4, hv⟩
  · rintro ⟨v, hd, hv⟩
    exact ⟨claim_19_1_order hv, claim_19_1_combination hv, claim_19_1_archimedean hv,
      (claim_19_1_diversity_iff hv).mpr hd⟩

/-- **Theorem 10, uniqueness** (Gilboa, p. 243). When the matrix `v` represents rankings that
satisfy the axioms, a matrix `u` represents them too if and only if `u` is a positive multiple of
`v` plus a matrix with identical rows. -/
theorem theorem_10_unique {v : A → X → ℝ} (hv : RepresentsRankings v r) (h4 : DiversityAxiom r)
    (u : A → X → ℝ) :
    RepresentsRankings u r ↔
      ∃ (l : ℝ) (β : X → ℝ), 0 < l ∧ ∀ a x, u a x = l * v a x + β x := by
  classical
  constructor
  · intro hu
    have hl := listDiversity_of_diversity (claim_19_1_order hv) h4
    by_cases hsub : Subsingleton A
    · rcases isEmpty_or_nonempty A with he | ⟨⟨a⟩⟩
      · exact ⟨1, fun _ => 0, one_pos, fun a => isEmptyElim a⟩
      · refine ⟨1, fun x => u a x - v a x, one_pos, fun b x => ?_⟩
        rw [Subsingleton.elim b a]
        ring
    rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨o, e, hoe⟩ := exists_pair_ne A
    have hrep : ∀ w : A → X → ℝ, RepresentsRankings w r → ∀ a b,
        RepresentsPair (fun x => w a x - w b x) r a b := by
      intro w hw a b I
      rw [hw, hw, total_sub_fun, sub_nonneg, sub_nonpos]
      exact ⟨Iff.rfl, Iff.rfl⟩
    have hprop : ∀ a b, a ≠ b → ∃ l : ℝ, 0 < l ∧
        ∀ x, u a x - u b x = l * (v a x - v b x) := by
      intro a b hab
      obtain ⟨E, hE⟩ := hl [a, b] (by simp [hab]) (by simp)
      obtain ⟨F, hF⟩ := hl [b, a] (by simp [hab.symm]) (by simp)
      exact pair_unique (hrep v hv a b) (hrep u hu a b) (E := E) (F := F) (by simpa using hE)
        (by simpa using hF)
    obtain ⟨l, hl0, hle⟩ := hprop e o hoe.symm
    refine ⟨l, fun x => u o x - l * v o x, hl0, fun a x => ?_⟩
    by_cases hao : a = o
    · subst hao; ring
    by_cases hae : a = e
    · subst hae; linarith [hle x]
    obtain ⟨m, _, hm⟩ := hprop a o hao
    obtain ⟨n, _, hn⟩ := hprop a e hae
    let c : A → ℝ := fun y => if y = a then m - n else n - l
    have hsum : ∀ g : A → ℝ, ∑ y ∈ ({a, e} : Finset A), c y * g y =
        (m - n) * g a + (n - l) * g e := by
      intro g
      rw [Finset.sum_insert (by simp [hae]), Finset.sum_singleton]
      simp [c, Ne.symm hae]
    have hind := pairs_independent hl {a, e} (Finset.card_le_two.trans (by norm_num)) (e := o)
      (by simp [Ne.symm hao, hoe]) (t := fun y x => v y x - v o x) (fun y _ => hrep v hv y o)
      (c := c) (fun z => by
        rw [hsum fun y => v y z - v o z]
        linarith [hle z, hm z, hn z])
    have h5 := hind a (by simp)
    have h6 := hind e (by simp)
    simp only [c, Ne.symm hae, ↓reduceIte] at h5 h6
    have h7 := hm x
    rw [show m = l by linarith] at h7
    linarith
  · rintro ⟨l, β, hl, hu⟩ I a b
    have h5 : ∀ a, total (u a) I = l * total (v a) I + total β I := by
      intro a
      rw [show u a = fun x => l * v a x + β x from funext (hu a),
        total_add_fun (fun x => l * v a x), total_const_mul]
    rw [hv, h5, h5]
    constructor
    · intro h
      nlinarith [mul_le_mul_of_nonneg_left h hl.le]
    · intro h
      exact le_of_mul_le_mul_left (by linarith) hl

end Gilboa.CaseBased
