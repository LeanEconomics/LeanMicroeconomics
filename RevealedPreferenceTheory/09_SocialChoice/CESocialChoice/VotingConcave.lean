/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Supergradients
import CESocialChoice.VotingRecords
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Voting records and concave utility: Theorem 11.9

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 169-171: a voting record is
strongly pair rationalizable by a concave utility iff every nonempty subrecord `V'` has an extreme
point of `X(V')` that was never chosen in `V'`; strictly concave and quasiconcave utilities give the
same condition (`theorem_11_9`). Example 11.10 is a rationalizable record that violates it.

The book proves (I) and (II) equivalent and does not discuss (III) and (IV). Its proof of (I) ⟹ (II)
uses the theorem of the alternative; ours is an induction. An extreme point that is never chosen is
taken out, the remaining record is rationalized, and the utility is cut by an affine function that
is very low at the point taken out and large elsewhere on the finite set `X(V)`. For (III) a small
multiple of `‖x‖²` is subtracted. The results hold in every real inner product space.
-/

namespace CE.SocialChoice

open CE.Foundations Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `E(X)`, the extreme points of an arbitrary set `X`, p. 169: points of `X` that are not convex
combinations of other points of `X`. -/
def votingExtreme (X : Set E) : Set E := {x ∈ X | x ∉ convexHull ℝ (X \ {x})}

/-- Condition (I) of Theorem 11.9. -/
def ExtremeLoser (V : Set (E × E)) : Prop :=
  ∀ V' ⊆ V, V'.Nonempty → ∃ x, x ∈ votingExtreme (votedItems V') \ votedYes V'

/-- The extreme points of the convex hull of `X` are extreme points of `X` in the book's sense. -/
theorem extremePoints_subset_votingExtreme (X : Set E) :
    (convexHull ℝ X).extremePoints ℝ ⊆ votingExtreme X := by
  intro x hx
  refine ⟨extremePoints_convexHull_subset hx, fun hn => ?_⟩
  have := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (Set.sdiff_subset : X \ {x} ⊆ X)) ⟨hn, hx⟩)
  exact this.2 rfl

/-- A finite set lies in the convex hull of its extreme points. -/
theorem subset_convexHull_votingExtreme {X : Set E} (hX : X.Finite) :
    X ⊆ convexHull ℝ (votingExtreme X) := by
  have h1 := closure_convexHull_extremePoints (hX.isCompact_convexHull ℝ) (convex_convexHull ℝ X)
  have h2 : ((convexHull ℝ X).extremePoints ℝ).Finite := hX.subset extremePoints_convexHull_subset
  rw [(h2.isClosed_convexHull ℝ).closure_eq] at h1
  exact ((subset_convexHull ℝ X).trans h1.ge).trans
    (convexHull_mono (extremePoints_subset_votingExtreme X))

/-- The fact used on p. 170: on a nonempty finite set, a concave function, and even a quasiconcave
one, attains its minimum at an extreme point. -/
theorem claim_11_2_minimizer_extreme {X : Set E} (hX : X.Finite) (hne : X.Nonempty) {u : E → ℝ}
    (hu : QuasiconcaveOn ℝ Set.univ u) : ∃ x ∈ votingExtreme X, ∀ z ∈ X, u x ≤ u z := by
  have hE : (votingExtreme X).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact hne.mono (subset_convexHull_votingExtreme hX)
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image (votingExtreme X) u (hX.subset fun _ h => h.1) hE
  refine ⟨x, hx, fun z hz => ?_⟩
  by_contra hlt
  have hsub : convexHull ℝ (votingExtreme X) ⊆ {w ∈ Set.univ | u z < u w} := convexHull_min
    (fun w hw => ⟨Set.mem_univ w, (not_le.1 hlt).trans_le (hmin w hw)⟩) (hu.convex_gt (u z))
  exact lt_irrefl _ (hsub (subset_convexHull_votingExtreme hX hz)).2

/-- (IV) implies (I) in Theorem 11.9. -/
theorem extremeLoser_of_quasiconcave {V : Set (E × E)} (hV : V.Finite) {u : E → ℝ}
    (hu : QuasiconcaveOn ℝ Set.univ u) (hr : StronglyPairRationalizes u V) : ExtremeLoser V := by
  intro V' hsub ⟨v, hv⟩
  obtain ⟨x, hx, hmin⟩ := claim_11_2_minimizer_extreme (votedItems_finite (hV.subset hsub))
    ⟨v.1, Or.inl ⟨v, hv, rfl⟩⟩ hu
  refine ⟨x, hx, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact absurd (hr w (hsub hw)) (not_lt.2 (hmin _ (Or.inr ⟨w, hw, rfl⟩)))

/-- The cutting step: a concave `u` can be lowered at a point `x` outside the convex hull of a
finite set `S`, below all values on `S`, without changing it on `S`. -/
theorem exists_concave_cut {S : Set E} (hS : S.Finite) {x : E} (hx : x ∉ convexHull ℝ S)
    {u : E → ℝ} (hu : ConcaveOn ℝ Set.univ u) :
    ∃ w : E → ℝ, ConcaveOn ℝ Set.univ w ∧ (∀ z ∈ S, w z = u z) ∧ ∀ z ∈ S, w x < w z := by
  obtain ⟨f, s, hfx, hfS⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
    (hS.isClosed_convexHull ℝ) hx
  have hev : ∀ᶠ M : ℝ in atTop, ∀ z ∈ S, u z ≤ M * (f z - s) ∧ M * (f x - s) < u z := by
    refine (eventually_all_finite hS).2 fun z hz => ?_
    have h1 : 0 < f z - s := sub_pos.2 (hfS z (subset_convexHull ℝ S hz))
    have h2 : f x - s < 0 := sub_neg.2 hfx
    filter_upwards [eventually_ge_atTop (u z / (f z - s)), eventually_gt_atTop (u z / (f x - s))]
      with M hM1 hM2
    exact ⟨(div_le_iff₀ h1).1 hM1, (div_lt_iff_of_neg h2).1 hM2⟩
  obtain ⟨M, hM⟩ := hev.exists
  have hg : ConcaveOn ℝ Set.univ fun z => M * (f z - s) := by
    refine ⟨convex_univ, fun a _ b _ α β _ _ hαβ => le_of_eq ?_⟩
    simp only [smul_eq_mul, map_add, map_smul]
    linear_combination (-(M * s)) * hαβ
  refine ⟨u ⊓ fun z => M * (f z - s), hu.inf hg, fun z hz => ?_, fun z hz => ?_⟩
  · exact min_eq_left (hM z hz).1
  · have : (u ⊓ fun z => M * (f z - s)) z = u z := min_eq_left (hM z hz).1
    rw [this]
    exact (min_le_right _ _).trans_lt (hM z hz).2

/-- (I) implies (II) in Theorem 11.9. -/
theorem exists_concave_of_extremeLoser {V : Set (E × E)} (hV : V.Finite) (h : ExtremeLoser V) :
    ∃ u : E → ℝ, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V := by
  induction hn : V.ncard using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, concaveOn_const 0 convex_univ, fun v hv => hv.elim⟩
    obtain ⟨x, ⟨hxV, hxE⟩, hxY⟩ := h V subset_rfl hne
    have hy : ∀ v ∈ V, v.1 ≠ x := fun v hv he => hxY ⟨v, hv, he⟩
    obtain ⟨v₀, hv₀, hv₀x⟩ : x ∈ votedNo V := hxV.resolve_left hxY
    let W : Set (E × E) := {v ∈ V | v.2 ≠ x}
    have hWV : W ⊂ V := ⟨fun _ hv => hv.1, fun hs => (hs hv₀).2 hv₀x⟩
    obtain ⟨u, hu, hr⟩ := ih W.ncard (hn ▸ Set.ncard_lt_ncard hWV hV) (hV.subset hWV.1)
      (fun V' hV' => h V' (hV'.trans hWV.1)) rfl
    obtain ⟨w, hw, h1, h2⟩ := exists_concave_cut
      ((votedItems_finite hV).subset (Set.sdiff_subset : votedItems V \ {x} ⊆ _)) hxE hu
    refine ⟨w, hw, fun v hv => ?_⟩
    have hv1 : v.1 ∈ votedItems V \ {x} := ⟨Or.inl ⟨v, hv, rfl⟩, hy v hv⟩
    by_cases hvx : v.2 = x
    · rw [hvx]
      exact h2 _ hv1
    · rw [h1 _ hv1, h1 _ ⟨Or.inr ⟨v, hv, rfl⟩, hvx⟩]
      exact hr v ⟨hv, hvx⟩

/-- The squared length is strictly convex: the exact defect. -/
theorem norm_sq_mixture (x y : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, conj_trivial]
  obtain rfl : b = 1 - a := by linarith
  ring

/-- (II) implies (III) in Theorem 11.9: a concave utility that rationalizes a finite record can be
made strictly concave. -/
theorem exists_strictConcave_of_concave {V : Set (E × E)} (hV : V.Finite) {u : E → ℝ}
    (hu : ConcaveOn ℝ Set.univ u) (hr : StronglyPairRationalizes u V) :
    ∃ w : E → ℝ, StrictConcaveOn ℝ Set.univ w ∧ StronglyPairRationalizes w V := by
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ v ∈ V, u v.2 - ε * ‖v.2‖ ^ 2 < u v.1 - ε * ‖v.1‖ ^ 2 := by
    refine (eventually_all_finite hV).2 fun v hv => ?_
    have h1 : Continuous fun ε : ℝ => u v.2 - ε * ‖v.2‖ ^ 2 := by fun_prop
    have h2 : Continuous fun ε : ℝ => u v.1 - ε * ‖v.1‖ ^ 2 := by fun_prop
    exact h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hr v hv)
  obtain ⟨ε, hε, hpos⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨fun z => u z - ε * ‖z‖ ^ 2, ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩, hε⟩
  have h1 := hu.2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  have h2 : 0 < ε * (a * b * ‖x - y‖ ^ 2) := by
    have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have : (0 : ℝ) < ε := hpos
    positivity
  simp only [smul_eq_mul] at h1 ⊢
  rw [norm_sq_mixture x y hab]
  linarith

/-- **Theorem 11.9** (Chambers-Echenique, p. 169; Kalandrakis). For a voting record the following
are equivalent: (I) every nonempty subrecord has an extreme point of its set of items that was never
chosen in it; strong pair rationalizability by (II) a concave, (III) a strictly concave, (IV) a
quasiconcave utility function. -/
theorem theorem_11_9 {V : Set (E × E)} (hV : IsVotingRecord V) :
    List.TFAE [ExtremeLoser V,
      ∃ u : E → ℝ, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V,
      ∃ u : E → ℝ, StrictConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V,
      ∃ u : E → ℝ, QuasiconcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V] := by
  tfae_have 1 → 2 := exists_concave_of_extremeLoser hV.finite
  tfae_have 2 → 3 := fun ⟨_, hu, hr⟩ => exists_strictConcave_of_concave hV.finite hu hr
  tfae_have 3 → 4 := fun ⟨u, hu, hr⟩ => ⟨u, hu.concaveOn.quasiconcaveOn, hr⟩
  tfae_have 4 → 1 := fun ⟨_, hu, hr⟩ => extremeLoser_of_quasiconcave hV.finite hu hr
  tfae_finish

/-- The system of inequalities in the proof on p. 170: a finite record on `ℝᵈ` has a concave strong
rationalization iff there are numbers `U x` and vectors `p x` with `U y > U n` for all votes
`(y, n)` and `U y ≤ U x + p x · (y - x)` for all items `x`, `y`. The utility is the book's
`u z = min_x (U x + p x · (z - x))`. -/
theorem claim_11_2_afriat_numbers {κ : Type*} [Fintype κ] {V : Set ((κ → ℝ) × (κ → ℝ))}
    (hV : V.Finite) : (∃ u, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u V) ↔
      ∃ (U : (κ → ℝ) → ℝ) (p : (κ → ℝ) → κ → ℝ), StronglyPairRationalizes U V ∧
        ∀ x ∈ votedItems V, ∀ y ∈ votedItems V, U y ≤ U x + p x ⬝ᵥ (y - x) := by
  constructor
  · rintro ⟨u, hu, hr⟩
    choose p hp using fun x => proposition_1_11 hu (x := x) (by simp)
    exact ⟨u, p, hr, fun x _ y _ => hp x y (Set.mem_univ y)⟩
  · rintro ⟨U, p, hr, hp⟩
    rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨fun _ => 0, concaveOn_const 0 convex_univ, fun v hv => hv.elim⟩
    let S := (votedItems_finite hV).toFinset
    have hS : ∀ {x}, x ∈ S ↔ x ∈ votedItems V := (votedItems_finite hV).mem_toFinset
    have hne : S.Nonempty := ⟨v₀.1, hS.2 (Or.inl ⟨v₀, hv₀, rfl⟩)⟩
    let u : (κ → ℝ) → ℝ := fun z => S.inf' hne fun x => U x + p x ⬝ᵥ (z - x)
    have hu : ∀ x ∈ votedItems V, u x = U x := fun x hx => by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy => hp y (hS.1 hy) x hx)
      refine (Finset.inf'_le _ (hS.2 hx)).trans ?_
      simp
    refine ⟨u, ⟨convex_univ, fun y _ z _ a b ha hb hab => Finset.le_inf' _ _ fun x hx => ?_⟩,
      fun v hv => ?_⟩
    · have h1 : u y ≤ U x + p x ⬝ᵥ (y - x) := Finset.inf'_le _ hx
      have h2 : u z ≤ U x + p x ⬝ᵥ (z - x) := Finset.inf'_le _ hx
      have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at h3 ⊢
      refine h3.trans (le_of_eq ?_)
      linear_combination (U x - p x ⬝ᵥ x) * hab
    · rw [hu _ (Or.inl ⟨v, hv, rfl⟩), hu _ (Or.inr ⟨v, hv, rfl⟩)]
      exact hr v hv

/-- Condition (I) implies that winners and losers never coincide, p. 169. -/
theorem claim_11_2_extremeLoser_ne {V : Set (E × E)} (h : ExtremeLoser V) :
    ∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V' := by
  intro V' hsub hne he
  obtain ⟨x, hx, hxY⟩ := h V' hsub hne
  exact hxY (hx.1.elim id fun hN => he ▸ hN)

/-- The record of Example 11.10. -/
def lineRecord : Set (ℝ × ℝ) := {(0, 1), (2, 1)}

/-- The data of Example 11.10 form a voting record. -/
theorem lineRecord_isVotingRecord : IsVotingRecord lineRecord := by
  refine ⟨(Set.finite_singleton _).insert _, ?_⟩
  rintro v (rfl | rfl) <;> norm_num

/-- **Example 11.10** (Chambers-Echenique, p. 169): the extreme points of the items `{0, 1, 2}` of
the record are `0` and `2`, and both were chosen. -/
theorem example_11_10_extreme :
    votingExtreme (votedItems lineRecord) = {0, 2} ∧ votedYes lineRecord = {0, 2} := by
  have hY : votedYes lineRecord = {0, 2} := by simp [votedYes, lineRecord]
  have hN : votedNo lineRecord = {1} := by simp [votedNo, lineRecord]
  refine ⟨?_, hY⟩
  rw [votedItems, hY, hN]
  ext x
  constructor
  · rintro ⟨(h | h), hx⟩
    · exact h
    · obtain rfl : x = 1 := h
      refine (hx ?_).elim
      have h1 : segment ℝ (0 : ℝ) 2 ⊆ convexHull ℝ (({0, 2} ∪ {1} : Set ℝ) \ {1}) :=
        segment_subset_convexHull (by norm_num) (by norm_num)
      refine h1 ?_
      rw [segment_eq_Icc (by norm_num)]
      norm_num
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, fun h => ?_⟩
      have h1 : convexHull ℝ (({0, 2} ∪ {1} : Set ℝ) \ {0}) ⊆ Set.Ici 1 := by
        refine convexHull_min ?_ (convex_Ici 1)
        rintro y ⟨((rfl | rfl) | rfl), hy⟩
        · exact (hy rfl).elim
        · norm_num
        · norm_num
      have := h1 h
      norm_num at this
    · refine ⟨by norm_num, fun h => ?_⟩
      have h1 : convexHull ℝ (({0, 2} ∪ {1} : Set ℝ) \ {2}) ⊆ Set.Iic 1 := by
        refine convexHull_min ?_ (convex_Iic 1)
        rintro y ⟨((rfl | rfl) | rfl), hy⟩
        · norm_num
        · exact (hy rfl).elim
        · norm_num
      have := h1 h
      norm_num at this

/-- **Example 11.10** (Chambers-Echenique, p. 169). The record `{(0, 1), (2, 1)}` on the line is
strongly pair rationalizable, but by no concave and by no quasiconcave utility function. -/
theorem example_11_10 : StronglyPairRationalizable lineRecord ∧ ¬ ExtremeLoser lineRecord ∧
    (¬ ∃ u : ℝ → ℝ, ConcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u lineRecord) ∧
    ¬ ∃ u : ℝ → ℝ, QuasiconcaveOn ℝ Set.univ u ∧ StronglyPairRationalizes u lineRecord := by
  have hI : ¬ ExtremeLoser lineRecord := fun h => by
    obtain ⟨x, hx, hxY⟩ := h lineRecord subset_rfl ⟨(0, 1), by simp [lineRecord]⟩
    rw [example_11_10_extreme.1] at hx
    rw [example_11_10_extreme.2] at hxY
    exact hxY hx
  have hT := theorem_11_9 lineRecord_isVotingRecord
  refine ⟨⟨fun x => |x - 1|, ?_⟩, hI, fun h => hI ((hT.out 1 2).2 h), fun h =>
    hI ((hT.out 1 4).2 h)⟩
  rintro v (rfl | rfl) <;> norm_num

/-- Condition (I) is strictly stronger than the condition of Proposition 11.8, p. 169. -/
theorem claim_11_2_extremeLoser_strictly_stronger : ∃ V : Set (ℝ × ℝ), IsVotingRecord V ∧
    (∀ V' ⊆ V, V'.Nonempty → votedYes V' ≠ votedNo V') ∧ ¬ ExtremeLoser V :=
  ⟨lineRecord, lineRecord_isVotingRecord,
    (proposition_11_8 lineRecord_isVotingRecord).1 example_11_10.1, example_11_10.2.1⟩

/-- A record that satisfies the four conditions of Theorem 11.9: on the line, `1` beats `0` and
`2`. -/
theorem theorem_11_9_instance : IsVotingRecord ({(1, 0), (1, 2)} : Set (ℝ × ℝ)) ∧
    ExtremeLoser ({(1, 0), (1, 2)} : Set (ℝ × ℝ)) := by
  have hV : IsVotingRecord ({(1, 0), (1, 2)} : Set (ℝ × ℝ)) := by
    refine ⟨Set.toFinite _, ?_⟩
    rintro v (rfl | rfl) <;> norm_num
  refine ⟨hV, extremeLoser_of_quasiconcave (u := fun x => -‖x - 1‖) hV.finite
    (ConcaveOn.quasiconcaveOn ?_) ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 : a • x + b • y - 1 = a • (x - 1) + b • (y - 1) := by
      simp only [smul_eq_mul]
      linear_combination hab
    have h2 := norm_add_le (a • (x - 1)) (b • (y - 1))
    rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb] at h2
    simp only [h1]
    simp only [smul_eq_mul] at h2 ⊢
    linarith
  · rintro v (rfl | rfl) <;> norm_num

end CE.SocialChoice
