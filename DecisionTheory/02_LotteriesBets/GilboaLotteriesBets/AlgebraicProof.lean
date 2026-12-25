/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.Restriction
import Mathlib.Topology.Order.IntermediateValue

/-!
# The algebraic proof of Theorem 3

Gilboa, Section 9.3.1, pp. 119-121. With a best and a worst outcome, every outcome is
indifferent to a unique mixture of the two (`claim_9_3_1_calibration`), by connectedness of the
unit interval. Replacing the outcomes of a lottery one by one gives the utility. Without a best
and a worst outcome the construction is done on preference intervals, whose utilities agree up
to a positive affine transformation, and the results are patched together.

The book says that the two sets of weights used for the calibration are non-empty. This fails
when the outcome is indifferent to one of the two anchors
(`claim_9_3_1_sets_nonempty_printed_false`); the calibration is then immediate.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {Z X : Type*} [ConvexSpace ℝ Z] {r : Z → Z → Prop}

/-- The set of weights whose mixture of the anchors is strictly better than `x`
(Gilboa, p. 120). -/
def BetterWeights (r : Z → Z → Prop) (g b x : Z) : Set Weight :=
  {a | Strict r (Mix a g b) x}

/-- The set of weights whose mixture of the anchors is strictly worse than `x`
(Gilboa, p. 120). -/
def WorseWeights (r : Z → Z → Prop) (g b x : Z) : Set Weight :=
  {a | Strict r x (Mix a g b)}

/-- The set of better weights is open in the unit interval, by the continuity axiom
(Gilboa, p. 120). -/
theorem claim_9_3_1_better_open (h : VNMAxioms r) {g b : Z} (hgb : Strict r g b) (x : Z) :
    IsOpen (BetterWeights r g b x) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have ha' : Strict r (Mix a g b) x := ha
  have mono {s t : Weight} (hs : Strict r (Mix s g b) x) (hst : s ≤ t) :
      Strict r (Mix t g b) x :=
    weak_strict_trans h.1.2 ((fact_15 h.1 h.2.2 hgb t s).mpr hst) hs
  by_cases h0 : a = 0
  · refine Filter.mem_of_superset Filter.univ_mem fun t _ => mono ha' ?_
    rw [h0]
    exact t.property.1
  have hp : 0 < a.val := lt_of_le_of_ne a.property.1 fun e => h0 (Subtype.ext e.symm)
  obtain ⟨c, hc1, hc0, hc⟩ := claim_9_2_high_enough_weight h ha' b
  let d : Weight := ⟨(c + 1) / 2, by constructor <;> linarith⟩
  let e : Weight := ⟨d.val * a.val, mul_nonneg d.property.1 hp.le,
    (mul_le_of_le_one_left hp.le d.property.2).trans a.property.2⟩
  have he : Strict r (Mix e g b) x := by
    rw [← mix_toward_baseline d a e rfl g b]
    exact (hc d (by change c < (c + 1) / 2; linarith)).1
  have hea : e < a := by
    change (c + 1) / 2 * a.val < a.val
    nlinarith
  exact Filter.mem_of_superset (Ioi_mem_nhds hea) fun t ht => mono he (le_of_lt ht)

/-- The set of worse weights is open in the unit interval, by the continuity axiom
(Gilboa, p. 120). -/
theorem claim_9_3_1_worse_open (h : VNMAxioms r) {g b : Z} (hgb : Strict r g b) (x : Z) :
    IsOpen (WorseWeights r g b x) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have ha' : Strict r x (Mix a g b) := ha
  have mono {s t : Weight} (hs : Strict r x (Mix s g b)) (hst : t ≤ s) :
      Strict r x (Mix t g b) :=
    strict_weak_trans h.1.2 hs ((fact_15 h.1 h.2.2 hgb s t).mpr hst)
  by_cases h1 : a = 1
  · refine Filter.mem_of_superset Filter.univ_mem fun t _ => mono ha' ?_
    rw [h1]
    exact t.property.2
  have hp : a.val < 1 := lt_of_le_of_ne a.property.2 fun e => h1 (Subtype.ext e)
  obtain ⟨c, hc1, hc0, hc⟩ := claim_9_2_high_enough_weight h ha' g
  let d : Weight := ⟨(c + 1) / 2, by constructor <;> linarith⟩
  have he : Strict r x (Mix (WeightMean d a 1) g b) := by
    have h2 := (hc d (by change c < (c + 1) / 2; linarith)).2
    rwa [show Mix d (Mix a g b) g = Mix d (Mix a g b) (Mix 1 g b) by rw [mix_one],
      mix_mix] at h2
  have hea : a < WeightMean d a 1 := by
    change a.val < (c + 1) / 2 * a.val + (1 - (c + 1) / 2) * 1
    nlinarith
  exact Filter.mem_of_superset (Iio_mem_nhds hea) fun t ht => mono he (le_of_lt ht)

/-- The two sets of weights are disjoint (Gilboa, p. 120). -/
theorem claim_9_3_1_disjoint (r : Z → Z → Prop) (g b x : Z) :
    Disjoint (BetterWeights r g b x) (WorseWeights r g b x) :=
  Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1

/-- The two sets of weights are non-empty when `x` lies strictly between the two anchors. -/
theorem claim_9_3_1_sets_nonempty {g b x : Z} (h1 : Strict r g x) (h2 : Strict r x b) :
    (BetterWeights r g b x).Nonempty ∧ (WorseWeights r g b x).Nonempty :=
  ⟨⟨1, by change Strict r (Mix 1 g b) x; rwa [mix_one]⟩,
    ⟨0, by change Strict r x (Mix 0 g b); rwa [mix_zero]⟩⟩

/-- **The non-emptiness claim is false at the anchors** (Gilboa, p. 120). No mixture is strictly
better than the best outcome or strictly worse than the worst one. -/
theorem claim_9_3_1_sets_nonempty_printed_false (hr : Rational r) (hi : Independence r)
    {g b : Z} (hgb : Strict r g b) :
    BetterWeights r g b g = ∅ ∧ WorseWeights r g b b = ∅ := by
  constructor
  · refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ha.2 ?_
    exact (alt_segment_bounds hr (segment_strictIndependence hr hi) hgb.1 a).1
  · refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ha.2 ?_
    exact (alt_segment_bounds hr (segment_strictIndependence hr hi) hgb.1 a).2

/-- **Calibration** (Gilboa, pp. 119-120). If `g` is strictly better than `b` and `x` lies weakly
between them, then `x` is indifferent to exactly one mixture of `g` and `b`. -/
theorem claim_9_3_1_calibration (h : VNMAxioms r) {g b x : Z} (hgb : Strict r g b)
    (hgx : r g x) (hxb : r x b) : ∃! a : Weight, Indifferent r x (Mix a g b) := by
  have hex : ∃ a : Weight, Indifferent r x (Mix a g b) := by
    by_cases h1 : r x g
    · exact ⟨1, by rw [mix_one]; exact ⟨h1, hgx⟩⟩
    by_cases h2 : r b x
    · exact ⟨0, by rw [mix_zero]; exact ⟨hxb, h2⟩⟩
    by_contra hn
    obtain ⟨n1, n2⟩ := claim_9_3_1_sets_nonempty (r := r) ⟨hgx, h1⟩ ⟨hxb, h2⟩
    have hcov : (Set.univ : Set Weight) ⊆ BetterWeights r g b x ∪ WorseWeights r g b x := by
      intro a _
      by_cases h3 : r x (Mix a g b)
      · refine Or.inr ⟨h3, fun h4 => hn ⟨a, h3, h4⟩⟩
      · exact Or.inl ((proposition_1_9a h.1.1 _ _).mpr h3)
    obtain ⟨a, _, ha⟩ := isPreconnected_univ _ _ (claim_9_3_1_better_open h hgb x)
      (claim_9_3_1_worse_open h hgb x) hcov (by simpa using n1) (by simpa using n2)
    exact Set.disjoint_left.mp (claim_9_3_1_disjoint r g b x) ha.1 ha.2
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun c hc => ?_⟩
  have h1 := proposition_1_9f h.1.2 (proposition_1_9e ha) hc
  exact Subtype.ext (le_antisymm ((fact_15 h.1 h.2.2 hgb a c).mp h1.1)
    ((fact_15 h.1 h.2.2 hgb c a).mp h1.2))

variable {p : SimpleLottery X → SimpleLottery X → Prop}

/-- Averaging a family of lotteries commutes with mixing the averaging weights. -/
theorem algebraic_iConvexComb_mix {Y : Type*} (a : Weight) (P Q : SimpleLottery Y)
    (k : Y → SimpleLottery X) :
    (Mix a P Q).iConvexComb k = Mix a (P.iConvexComb k) (Q.iConvexComb k) := by
  change ((Mix a P Q).map k).sConvexComb = _
  rw [restrict_map_mix]
  exact sConvexComb_convexCombPair ..

/-- A property of lotteries that holds for sure outcomes and passes to mixtures holds for all
lotteries. This is the induction on the support in the book's proof (Gilboa, p. 120). -/
theorem algebraic_lottery_induction {S : SimpleLottery X → Prop} (h1 : ∀ x, S (PureLottery x))
    (h2 : ∀ (a : Weight) P Q, S P → S Q → S (Mix a P Q)) (P : SimpleLottery X) : S P := by
  have hs : IsConvexSet ℝ {Q | S Q} := by
    apply IsConvexSet.of_convexCombPair_mem
    intro a b ha hb hab x hx y hy
    have he : b = 1 - a := by linarith
    subst b
    exact h2 ⟨a, ha, by linarith⟩ x y hx hy
  have hP : P.iConvexComb (fun x => PureLottery x) ∈ {Q | S Q} :=
    hs.iConvexComb_mem fun x _ => h1 x
  change P ∈ {Q | S Q}
  simpa only [PureLottery, StdSimplex.iConvexComb_single] using hP

/-- If every outcome in a compound lottery is replaced by an indifferent lottery, the compound
lottery stays in its indifference class. -/
theorem claim_9_3_1_substitution {Y : Type*} (hr : Rational p) (hi : Independence p)
    {k l : Y → SimpleLottery X} (hk : ∀ y, Indifferent p (k y) (l y)) (P : SimpleLottery Y) :
    Indifferent p (P.iConvexComb k) (P.iConvexComb l) := by
  refine algebraic_lottery_induction
    (S := fun P => Indifferent p (P.iConvexComb k) (P.iConvexComb l)) (fun y => ?_)
    (fun a P Q h1 h2 => ?_) P
  · simpa [PureLottery] using hk y
  · rw [algebraic_iConvexComb_mix, algebraic_iConvexComb_mix]
    exact segment_substitution hr hi h1 h2 a

/-- **Splitting off one outcome** (Gilboa, p. 120). A lottery that gives `x` a probability below
one is the mixture of `x` and a lottery on the other outcomes of the support. -/
theorem claim_9_3_1_split [DecidableEq X] (P : SimpleLottery X) (x : X) (hx : P.weights x < 1) :
    ∃ Q : SimpleLottery X, Q.weights.support = P.weights.support.erase x ∧
      (∀ y, y ≠ x → Q.weights y = P.weights y / (1 - P.weights x)) ∧
      P = Mix ⟨P.weights x, P.nonneg x, P.weights_apply_le_one x⟩ (PureLottery x) Q := by
  have hd : 0 < 1 - P.weights x := sub_pos.mpr hx
  have htot : (P.weights.erase x).sum (fun _ a => a) = 1 - P.weights x := by
    have h1 := Finsupp.add_sum_erase' P.weights x (fun _ a => a) (fun _ => rfl)
    rw [P.total] at h1
    linarith
  let Q : SimpleLottery X :=
    { weights := (1 - P.weights x)⁻¹ • P.weights.erase x
      nonneg := by
        intro y
        rw [Finsupp.smul_apply, Finsupp.erase_apply]
        split_ifs
        · simp
        · exact mul_nonneg (inv_nonneg.mpr hd.le) (P.nonneg y)
      total := by
        rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, htot,
          inv_mul_cancel₀ hd.ne'] }
  have hQ (y : X) (hy : y ≠ x) : Q.weights y = P.weights y / (1 - P.weights x) := by
    change (1 - P.weights x)⁻¹ * P.weights.erase x y = _
    rw [Finsupp.erase_ne hy, div_eq_inv_mul]
  have hQx : Q.weights x = 0 := by
    change (1 - P.weights x)⁻¹ * P.weights.erase x x = _
    rw [Finsupp.erase_same, mul_zero]
  refine ⟨Q, ?_, hQ, ?_⟩
  · ext y
    rw [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.mem_support_iff]
    by_cases hy : y = x
    · simp [hy, hQx]
    · rw [hQ y hy]
      simp [hy, hd.ne']
  · apply StdSimplex.ext
    ext y
    rw [lottery_mix_weight]
    by_cases hy : y = x
    · rw [hy, hQx]
      simp [PureLottery]
    · rw [hQ y hy, mul_div_cancel₀ _ hd.ne']
      simp [PureLottery, Ne.symm hy]

/-- The lottery in which the outcomes in `s` have been replaced by their mixtures of the anchors
(Gilboa, p. 120). -/
noncomputable def Replaced (g b : X) (w : X → Weight) (P : SimpleLottery X) (s : Set X) :
    SimpleLottery X := by
  classical exact P.iConvexComb fun x =>
    if x ∈ s then Mix (w x) (PureLottery g) (PureLottery b) else PureLottery x

/-- **The sequence of replacements** (Gilboa, p. 120). Whatever set of outcomes has been
replaced so far, the lottery is indifferent to the original one, and its support consists of the
anchors and of outcomes not yet replaced. With no outcome replaced it is the original lottery. -/
theorem claim_9_3_1_replacement (hr : Rational p) (hi : Independence p) {g b : X} {w : X → Weight}
    (hw : ∀ x, Indifferent p (PureLottery x) (Mix (w x) (PureLottery g) (PureLottery b)))
    (P : SimpleLottery X) :
    Replaced g b w P ∅ = P ∧ (∀ s, Indifferent p (Replaced g b w P s) P) ∧
      ∀ s, ∀ y ∈ (Replaced g b w P s).weights.support,
        y = g ∨ y = b ∨ y ∈ P.weights.support ∧ y ∉ s := by
  classical
  have h0 : Replaced g b w P ∅ = P := by
    simp [Replaced, PureLottery]
  refine ⟨h0, fun s => ?_, fun s y hy => ?_⟩
  · conv_rhs => rw [← h0]
    refine claim_9_3_1_substitution hr hi (fun x => ?_) P
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Set.notMem_empty x))]
    split_ifs with h1
    · exact proposition_1_9e (hw x)
    · exact proposition_1_9d hr.1 _
  · by_contra hn
    simp only [not_or, not_and, not_not] at hn
    apply Finsupp.mem_support_iff.mp hy
    unfold Replaced
    rw [StdSimplex.weights_iConvexComb, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finsupp.smul_apply]
    split_ifs with h1
    · rw [lottery_mix_weight]
      simp [PureLottery, Ne.symm hn.1, Ne.symm hn.2.1]
    · have : x ≠ y := by
        rintro rfl
        exact h1 (hn.2.2 hx)
      simp [PureLottery, this]

/-- **Elimination of all the outcomes** (Gilboa, p. 120). A lottery is indifferent to the mixture
of the anchors whose weight on the better one is the average of the calibrating weights. -/
theorem claim_9_3_1_elimination (hr : Rational p) (hi : Independence p) {g b : X} {w : X → Weight}
    (hw : ∀ x, Indifferent p (PureLottery x) (Mix (w x) (PureLottery g) (PureLottery b)))
    (P : SimpleLottery X) :
    ∃ c : Weight, c.val = ∑ᶠ x, P.weights x * (w x).val ∧
      Indifferent p P (Mix c (PureLottery g) (PureLottery b)) := by
  rw [← expectedUtility_eq_finsum (fun x => (w x).val) P]
  refine algebraic_lottery_induction (S := fun P => ∃ c : Weight,
    c.val = ExpectedUtility (fun x => (w x).val) P ∧
      Indifferent p P (Mix c (PureLottery g) (PureLottery b))) (fun x => ?_) ?_ P
  · exact ⟨w x, (expectedUtility_pure (fun x => (w x).val) x).symm, hw x⟩
  · rintro a P Q ⟨c, hc, hP⟩ ⟨d, hd, hQ⟩
    refine ⟨WeightMean a c d, ?_, ?_⟩
    · rw [expectedUtility_affine, ← hc, ← hd]
      rfl
    · rw [← mix_mix]
      exact segment_substitution hr hi hP hQ a

/-- **Indifferent extremes** (Gilboa, p. 119). If the best and the worst outcome are indifferent,
all lotteries are indifferent. -/
theorem claim_9_3_1_indifferent_extremes (hr : Rational p) (hi : Independence p) {g b : X}
    (hg : ∀ x, p (PureLottery g) (PureLottery x)) (hb : ∀ x, p (PureLottery x) (PureLottery b))
    (hgb : p (PureLottery b) (PureLottery g)) (P Q : SimpleLottery X) : Indifferent p P Q := by
  have h (P : SimpleLottery X) : Indifferent p P (PureLottery b) := by
    have h1 := claim_9_3_1_substitution hr hi (k := fun x => PureLottery x)
      (l := fun _ => PureLottery b)
      (fun x => ⟨hb x, hr.2 _ _ _ hgb (hg x)⟩) P
    simpa [PureLottery] using h1
  exact proposition_1_9f hr.2 (h P) (proposition_1_9e (h Q))

/-- **Theorem 3 with a best and a worst outcome** (Gilboa, pp. 119-120). The calibrating weights
are an expected-utility representation. -/
theorem claim_9_3_1_best_worst (h : VNMAxioms p) {g b : X}
    (hg : ∀ x, p (PureLottery g) (PureLottery x)) (hb : ∀ x, p (PureLottery x) (PureLottery b)) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) p := by
  by_cases hgb : p (PureLottery b) (PureLottery g)
  · refine ⟨fun _ => 0, fun P Q => iff_of_true
      (claim_9_3_1_indifferent_extremes h.1 h.2.2 hg hb hgb P Q).1 ?_⟩
    simp [ExpectedUtility]
  · have hs := (proposition_1_9a h.1.1 _ _).mpr hgb
    choose w hw _ using fun x => claim_9_3_1_calibration h hs (hg x) (hb x)
    refine ⟨fun x => (w x).val, fun P Q => ?_⟩
    obtain ⟨c, hc, hP⟩ := claim_9_3_1_elimination h.1 h.2.2 hw P
    obtain ⟨d, hd, hQ⟩ := claim_9_3_1_elimination h.1 h.2.2 hw Q
    rw [← expectedUtility_eq_finsum] at hc hd
    rw [← hc, ← hd, ← ge_iff_le, ← fact_15 h.1 h.2.2 hs c d]
    exact ⟨fun h1 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.2 h1) hQ.1,
      fun h1 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.1 h1) hQ.2⟩

/-- The outcomes between two outcomes in the preference order. -/
def PrefInterval (p : SimpleLottery X → SimpleLottery X → Prop) (g b : X) : Set X :=
  {x | p (PureLottery g) (PureLottery x) ∧ p (PureLottery x) (PureLottery b)}

/-- **Representation on a preference interval** (Gilboa, p. 120). For `g` at least as good as
`b`, some utility represents the preference on the lotteries whose outcomes lie between them. -/
theorem claim_9_3_1_interval (h : VNMAxioms p) {g b : X}
    (hgb : p (PureLottery g) (PureLottery b)) : ∃ u : X → ℝ, RepOn (PrefInterval p g b) u p := by
  classical
  have hg : g ∈ PrefInterval p g b := ⟨complete_refl h.1.1 _, hgb⟩
  have hb : b ∈ PrefInterval p g b := ⟨hgb, complete_refl h.1.1 _⟩
  obtain ⟨u, hu⟩ := claim_9_3_1_best_worst (restrict_vnmAxioms
    (Subtype.val : PrefInterval p g b → X) h) (g := ⟨g, hg⟩) (b := ⟨b, hb⟩)
    (fun x => by simpa only [PullPref, restrict_map_pure] using x.2.1)
    (fun x => by simpa only [PullPref, restrict_map_pure] using x.2.2)
  refine ⟨fun x => if hx : x ∈ PrefInterval p g b then u ⟨x, hx⟩ else 0, (repOn_iff _ _ _).mpr ?_⟩
  have he : (fun x => if hx : x ∈ PrefInterval p g b then u ⟨x, hx⟩ else 0) ∘
      (Subtype.val : PrefInterval p g b → X) = u := by
    funext x
    simp [x.2]
  exact he.symm ▸ hu

/-- **Agreement on nested intervals** (Gilboa, pp. 120-121). A utility for a larger preference
interval agrees on a smaller one, up to a positive affine transformation, with every utility for
the smaller one. -/
theorem claim_9_3_1_nested_agree (h : VNMAxioms p) {g b g' b' : X} {u v : X → ℝ}
    (hg : p (PureLottery g') (PureLottery g)) (hb : p (PureLottery b) (PureLottery b'))
    (hu : RepOn (PrefInterval p g b) u p) (hv : RepOn (PrefInterval p g' b') v p) :
    PrefInterval p g b ⊆ PrefInterval p g' b' ∧
      ∃ A > 0, ∃ B : ℝ, ∀ x ∈ PrefInterval p g b, v x = A * u x + B := by
  have hs : PrefInterval p g b ⊆ PrefInterval p g' b' :=
    fun x hx => ⟨h.1.2 _ _ _ hg hx.1, h.1.2 _ _ _ hx.2 hb⟩
  exact ⟨hs, repOn_unique hu (repOn_mono hs hv)⟩

/-- Every finite set of outcomes lies in a preference interval. -/
theorem algebraic_finite_interval (hr : Rational p) (F : Finset X) (hF : F.Nonempty) :
    ∃ g b, p (PureLottery g) (PureLottery b) ∧ ↑F ⊆ PrefInterval p g b := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, a, complete_refl hr.1 _, ?_⟩
    simp [PrefInterval, complete_refl hr.1]
  | cons a s ha hs ih =>
    obtain ⟨g, b, hgb, h1⟩ := ih
    have key (g' b' : X) (h2 : p (PureLottery g') (PureLottery g))
        (h3 : p (PureLottery b) (PureLottery b')) (h4 : a ∈ PrefInterval p g' b') :
        ∃ g b, p (PureLottery g) (PureLottery b) ∧
          ↑(Finset.cons a s ha) ⊆ PrefInterval p g b := by
      refine ⟨g', b', hr.2 _ _ _ h2 (hr.2 _ _ _ hgb h3), ?_⟩
      intro x hx
      rcases Finset.mem_cons.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact h4
      · have h5 := h1 hx
        exact ⟨hr.2 _ _ _ h2 h5.1, hr.2 _ _ _ h5.2 h3⟩
    rcases hr.1 (PureLottery g) (PureLottery a) with h2 | h2
    · rcases hr.1 (PureLottery a) (PureLottery b) with h3 | h3
      · exact key g b (complete_refl hr.1 _) (complete_refl hr.1 _) ⟨h2, h3⟩
      · exact key g a (complete_refl hr.1 _) h3 ⟨h2, complete_refl hr.1 _⟩
    · exact key a b h2 (complete_refl hr.1 _) ⟨complete_refl hr.1 _, hr.2 _ _ _ h2 hgb⟩

/-- **Theorem 3, sufficiency by the algebraic approach** (Gilboa, pp. 119-121): calibration on
preference intervals, then patching. The proof does not use the mixture-space theorem of the
Kreps project. -/
theorem theorem_3_algebraic (h : VNMAxioms p) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) p := by
  refine claim_9_3_patching fun F => ?_
  rcases F.eq_empty_or_nonempty with rfl | hF
  · refine ⟨fun _ => 0, fun P Q hP _ => ?_⟩
    obtain ⟨x, hx⟩ := P.support_weights_nonempty
    simpa using hP hx
  · obtain ⟨g, b, hgb, hF'⟩ := algebraic_finite_interval h.1 F hF
    obtain ⟨u, hu⟩ := claim_9_3_1_interval h hgb
    exact ⟨u, repOn_mono hF' hu⟩

end Gilboa.LotteriesBets
