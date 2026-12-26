/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.Lotteries

/-!
# Preferences along segments

Gilboa, Section 9.3, p. 119, facts (15) and (16), on any mixture space. Both use only the weak
order V1 and independence V3; continuity is not needed. The module also has the forms of
independence used by the three proofs of Theorem 3.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {Z : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop}

/-- Independence contains strict independence. -/
theorem segment_strictIndependence (hr : Rational r) (hi : Independence r) :
    StrictIndependence r :=
  (backward_iff_strictIndependence hr).mp fun P Q R a h0 h1 => (hi P Q R a h0 h1).mpr

/-- Independence with the common part in the first position. -/
theorem segment_independence_left (hi : Independence r) (P Q R : Z) (a : Weight)
    (h0 : 0 < a.val) (h1 : a.val < 1) : r P Q ↔ r (Mix a R P) (Mix a R Q) := by
  rw [mix_swap a R P, mix_swap a R Q]
  exact hi P Q R (Complement a) (sub_pos.mpr h1) (sub_lt_self _ h0)

/-- Weak improvements in both parts improve a mixture, by two uses of independence
(Gilboa, p. 123). -/
theorem segment_mix_both (hr : Rational r) (hi : Independence r) {P Q R S : Z}
    (hPQ : r P Q) (hRS : r R S) (a : Weight) (h0 : 0 < a.val) (h1 : a.val < 1) :
    r (Mix a P R) (Mix a Q S) :=
  hr.2 _ _ _ ((hi P Q R a h0 h1).mp hPQ) ((segment_independence_left hi R S Q a h0 h1).mp hRS)

/-- An interior mixture of a better lottery with a worse one is strictly better than the
worse one. -/
theorem segment_above_base (hr : Rational r) (hi : Independence r) {P Q : Z}
    (h : Strict r P Q) (a : Weight) (h0 : 0 < a.val) : Strict r (Mix a P Q) Q := by
  by_cases h1 : a.val = 1
  · rwa [show a = 1 from Subtype.ext h1, mix_one]
  have h2 := segment_strictIndependence hr hi P Q h a h0 (lt_of_le_of_ne a.property.2 h1) Q
  rwa [mix_self] at h2

/-- The strict half of fact (15): more weight on the better lottery is strictly better. -/
theorem segment_strict_mono (hr : Rational r) (hi : Independence r) {P Q : Z}
    (h : Strict r P Q) {s t : Weight} (hst : s.val < t.val) :
    Strict r (Mix t P Q) (Mix s P Q) := by
  have ht : 0 < t.val := s.property.1.trans_lt hst
  have hD := segment_above_base hr hi h t ht
  by_cases hs : s.val = 0
  · rwa [show s = 0 from Subtype.ext hs, mix_zero]
  have hs0 := lt_of_le_of_ne s.property.1 (Ne.symm hs)
  let a : Weight := ⟨s.val / t.val, div_nonneg s.property.1 ht.le, (div_le_one ht).mpr hst.le⟩
  have ha0 : 0 < a.val := div_pos hs0 ht
  have ha1 : a.val < 1 := (div_lt_one ht).mpr hst
  rw [← mix_toward_baseline a t s (div_mul_cancel₀ _ ht.ne') P Q]
  have h2 := segment_strictIndependence hr hi _ _ hD (Complement a) (sub_pos.mpr ha1)
    (sub_lt_self _ ha0) (Mix t P Q)
  rwa [mix_self, mix_complement] at h2

/-- **Fact (15)** (Gilboa, p. 119). If `P` is strictly better than `Q`, mixtures of the two are
ranked by the weight on `P`. V1 and V3 are enough. -/
theorem fact_15 (hr : Rational r) (hi : Independence r) {P Q : Z} (h : Strict r P Q)
    (a b : Weight) : r (Mix a P Q) (Mix b P Q) ↔ a.val ≥ b.val := by
  constructor
  · intro hm
    by_contra hn
    exact (segment_strict_mono hr hi h (not_le.mp hn)).2 hm
  · intro hab
    rcases lt_or_eq_of_le hab with hlt | he
    · exact (segment_strict_mono hr hi h hlt).1
    · rw [show a = b from Subtype.ext he.symm]
      exact complete_refl hr.1 _

/-- **Fact (16)** (Gilboa, p. 119). Every mixture of two indifferent lotteries is indifferent to
both. V1 and V3 are enough. -/
theorem fact_16 (hr : Rational r) (hi : Independence r) {P Q : Z} (h : Indifferent r P Q)
    (a : Weight) : Indifferent r (Mix a P Q) P := by
  by_cases h0 : a.val = 0
  · rw [show a = 0 from Subtype.ext h0, mix_zero]
    exact proposition_1_9e h
  by_cases h1 : a.val = 1
  · rw [show a = 1 from Subtype.ext h1, mix_one]
    exact proposition_1_9d hr.1 P
  have h0' := lt_of_le_of_ne a.property.1 (Ne.symm h0)
  have h1' := lt_of_le_of_ne a.property.2 h1
  have h2 := (segment_independence_left hi P Q P a h0' h1').mp h.1
  have h3 := (segment_independence_left hi Q P P a h0' h1').mp h.2
  rw [mix_self] at h2 h3
  exact ⟨h3, h2⟩

/-- Indifferent parts can be exchanged in a mixture, at every weight. -/
theorem segment_substitution (hr : Rational r) (hi : Independence r) {P Q R S : Z}
    (hPQ : Indifferent r P Q) (hRS : Indifferent r R S) (a : Weight) :
    Indifferent r (Mix a P R) (Mix a Q S) := by
  by_cases h0 : a.val = 0
  · rwa [show a = 0 from Subtype.ext h0, mix_zero, mix_zero]
  by_cases h1 : a.val = 1
  · rwa [show a = 1 from Subtype.ext h1, mix_one, mix_one]
  have h0' := lt_of_le_of_ne a.property.1 (Ne.symm h0)
  have h1' := lt_of_le_of_ne a.property.2 h1
  exact ⟨segment_mix_both hr hi hPQ.1 hRS.1 a h0' h1',
    segment_mix_both hr hi hPQ.2 hRS.2 a h0' h1'⟩

/-- Under V1-V3, a strictly better lottery stays strictly better when enough of its weight is
kept and the rest goes to any third lottery (Gilboa, p. 116). -/
theorem claim_9_2_high_enough_weight (h : VNMAxioms r) {P Q : Z} (hPQ : Strict r P Q) (R : Z) :
    ∃ c < (1 : ℝ), 0 < c ∧ ∀ a : Weight, c < a.val →
      Strict r (Mix a P R) Q ∧ Strict r P (Mix a Q R) := by
  obtain ⟨c, hc, hh⟩ := (vnmAxioms_iff_mixtureAxioms.mp h).2.2 P Q hPQ R
  exact ⟨c, hc.2, hc.1, hh⟩

end Gilboa.LotteriesBets
