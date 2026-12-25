/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.GeometricProof
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# The topology in the separation argument

Gilboa, Section 9.3.3, p. 123. A set of lotteries is open in the topology of the book when, from
each of its points `P`, it contains an initial segment towards every lottery `R`. This is the
topology in which V2 is continuity of the preference (`claim_9_3_3_continuity_iff`).

Two statements of the page are not right.

* The displayed neighbourhood has the weight `α` on `P` where it should be on `R`: as printed, the
  set contains every lottery (`claim_9_3_3_neighbourhood_printed_false`).
* The topology does not make the vector operations continuous. Addition is not jointly continuous
  in the plane (`claim_9_3_3_addition_printed_false`), nor is mixing in the triangle
  (`claim_9_3_3_mixing_printed_false`). Each operation is continuous in one variable at a time.

The topologies are passed as explicit arguments, since the spaces have standard ones.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

/-- A set of a real vector space that contains, from each of its points, an initial segment in
every direction (Gilboa, p. 123). -/
def RayOpen {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Set E) : Prop :=
  ∀ p ∈ U, ∀ v : E, ∃ e > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < e → p + t • v ∈ U

/-- The ray-open sets form a topology. -/
abbrev rayTopology (E : Type*) [AddCommGroup E] [Module ℝ E] : TopologicalSpace E where
  IsOpen := RayOpen
  isOpen_univ := fun _ _ _ => ⟨1, one_pos, fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV p hp v
    obtain ⟨e, he, h1⟩ := hU p hp.1 v
    obtain ⟨d, hd, h2⟩ := hV p hp.2 v
    exact ⟨min e d, lt_min he hd, fun t h0 ht =>
      ⟨h1 t h0 (ht.trans_le (min_le_left _ _)), h2 t h0 (ht.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS p hp v
    obtain ⟨U, hU, hpU⟩ := hp
    obtain ⟨e, he, h1⟩ := hS U hU p hpU v
    exact ⟨e, he, fun t h0 ht => ⟨U, hU, h1 t h0 ht⟩⟩

/-- Being ray-open can be stated with the segments towards the points of the space, as in the
book. -/
theorem claim_9_3_3_segments {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Set E) :
    RayOpen U ↔ ∀ p ∈ U, ∀ q : E, ∃ e > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < e →
      (1 - t) • p + t • q ∈ U := by
  have he (p q : E) (t : ℝ) : (1 - t) • p + t • q = p + t • (q - p) := by module
  constructor
  · intro h p hp q
    simpa only [he] using h p hp (q - p)
  · intro h p hp v
    have h1 := h p hp (p + v)
    simpa only [he, add_sub_cancel_left] using h1

/-- Every affine map is continuous for the ray topologies. In particular translations and
multiplication by a fixed number are, so addition is continuous in each variable separately. -/
theorem claim_9_3_3_affine_continuous {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (T : E →ₗ[ℝ] F) (c : F) :
    @Continuous E F (rayTopology E) (rayTopology F) fun p => T p + c := by
  refine @Continuous.mk E F (rayTopology E) (rayTopology F) _ fun U hU p hp v => ?_
  obtain ⟨e, he, h1⟩ := hU (T p + c) hp (T v)
  refine ⟨e, he, fun t h0 ht => ?_⟩
  change T (p + t • v) + c ∈ U
  rw [map_add, map_smul, add_right_comm]
  exact h1 t h0 ht

/-- Addition is continuous in each variable separately. -/
theorem claim_9_3_3_translation_continuous {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) :
    @Continuous E E (rayTopology E) (rayTopology E) fun p => p + c :=
  claim_9_3_3_affine_continuous LinearMap.id c

/-- Every open set of a normed space is ray-open. -/
theorem claim_9_3_3_finer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) : RayOpen U := by
  intro p hp v
  have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => p + t • v) ⁻¹' U := by simpa using hp
  obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 h0
  refine ⟨e, he, fun t h2 h3 => h1 ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h2]
  exact h3

/-- The plane without the parabola `y = x²`, but with the origin. -/
def ParabolaGap : Set (ℝ × ℝ) := {q | q.2 = q.1 ^ 2 → q.1 = 0}

/-- A line meets a parabola in at most two points, so the set is ray-open. -/
theorem radial_parabolaGap_rayOpen : RayOpen ParabolaGap := by
  rintro ⟨x, y⟩ hp ⟨v, w⟩
  have key : ∃ e > (0 : ℝ), ∀ t : ℝ, 0 < t → t < e →
      y + t * w = (x + t * v) ^ 2 → x + t * v = 0 := by
    by_cases h1 : y = x ^ 2
    · have hx : x = 0 := hp h1
      subst hx
      by_cases hv : v = 0
      · exact ⟨1, one_pos, fun t _ _ _ => by simp [hv]⟩
      · by_cases hw : 0 < w / v ^ 2
        · refine ⟨w / v ^ 2, hw, fun t h0 ht h2 => ?_⟩
          exfalso
          have hv2 : 0 < v ^ 2 := by positivity
          rw [lt_div_iff₀ hv2] at ht
          have h3 : t * w = t * (t * v ^ 2) := by rw [h1] at h2; linarith
          have := mul_left_cancel₀ h0.ne' h3
          linarith
        · refine ⟨1, one_pos, fun t h0 _ h2 => ?_⟩
          exfalso
          have hv2 : 0 < v ^ 2 := by positivity
          have h3 : t * w = t * (t * v ^ 2) := by rw [h1] at h2; linarith
          have h4 := mul_left_cancel₀ h0.ne' h3
          exact hw (by rw [h4, mul_div_cancel_right₀ _ hv2.ne']; exact h0)
    · have hc : Continuous fun t : ℝ => y + t * w - (x + t * v) ^ 2 := by fun_prop
      have hne : (0 : ℝ) ∈ (fun t : ℝ => y + t * w - (x + t * v) ^ 2) ⁻¹' {0}ᶜ := by
        simpa [sub_eq_zero] using h1
      obtain ⟨e, he, h2⟩ :=
        Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage hc) 0 hne
      refine ⟨e, he, fun t h0 ht h3 => ?_⟩
      have h4 : t ∈ Metric.ball (0 : ℝ) e := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
        exact ht
      exact absurd (sub_eq_zero.mpr h3) (h2 h4)
  obtain ⟨e, he, h1⟩ := key
  refine ⟨e, he, fun t h0 ht => ?_⟩
  rcases eq_or_lt_of_le h0 with rfl | h0
  · simpa using hp
  · exact h1 t h0 ht

/-- **The topology is not the standard one** (Gilboa, p. 123), already in the plane: some ray-open
set is not open. -/
theorem claim_9_3_3_not_standard : ∃ U : Set (ℝ × ℝ), RayOpen U ∧ ¬ IsOpen U := by
  refine ⟨ParabolaGap, radial_parabolaGap_rayOpen, fun h => ?_⟩
  obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.mp h (0, 0) (by simp [ParabolaGap])
  let d := min (e / 2) (1 / 2)
  have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d < e := (min_le_left _ _).trans_lt (by linarith)
  have hd2 : d ≤ 1 / 2 := min_le_right _ _
  have h2 : (d, d ^ 2) ∈ Metric.ball ((0, 0) : ℝ × ℝ) e := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos hd0, abs_of_pos (by positivity)]
    exact max_lt hd1 (lt_of_le_of_lt (by nlinarith) hd1)
  exact hd0.ne' (h1 h2 rfl)

/-- **The vector operations are not continuous** (Gilboa, p. 123). In the plane with the topology
of the book, addition is not a continuous function of the two summands. -/
theorem claim_9_3_3_addition_printed_false :
    ¬ @Continuous ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ)
      (@instTopologicalSpaceProd _ _ (rayTopology (ℝ × ℝ)) (rayTopology (ℝ × ℝ)))
      (rayTopology (ℝ × ℝ)) fun p => p.1 + p.2 := by
  intro h
  have h1 := @Continuous.isOpen_preimage _ _
    (@instTopologicalSpaceProd _ _ (rayTopology (ℝ × ℝ)) (rayTopology (ℝ × ℝ)))
    (rayTopology (ℝ × ℝ)) _ h ParabolaGap radial_parabolaGap_rayOpen
  obtain ⟨V, W, hV, hW, h0V, h0W, hVW⟩ := (@isOpen_prod_iff _ _ (rayTopology (ℝ × ℝ))
    (rayTopology (ℝ × ℝ)) _).mp h1 (0, 0) (0, 0) (by simp [ParabolaGap])
  obtain ⟨e, he, h2⟩ := hV _ h0V (1, 0)
  obtain ⟨d, hd, h3⟩ := hW _ h0W (0, 1)
  let a := min (e / 2) (min (d / 2) (1 / 2))
  have ha0 : 0 < a := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have ha1 : a < e := (min_le_left _ _).trans_lt (by linarith)
  have ha2 : a < d := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have ha3 : a ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h4 := hVW (Set.mk_mem_prod (h2 a ha0.le ha1)
    (h3 (a ^ 2) (by positivity) (lt_of_le_of_lt (by nlinarith) ha2)))
  have h5 : a = 0 := by simpa [ParabolaGap] using h4
  exact ha0.ne' h5

/-- **Stars need not be open** (Gilboa, p. 123). A set that contains a segment from one point `P`
in every direction need not be ray-open. The sets displayed in the book describe the
neighbourhoods of `P`; an open set has to contain such a star around each of its points. -/
theorem claim_9_3_3_star_not_open : ∃ U : Set (ℝ × ℝ),
    (∀ v : ℝ × ℝ, ∃ e > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < e → t • v ∈ U) ∧
      (∀ q ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • q ∈ U) ∧ ¬ RayOpen U := by
  refine ⟨{q | q.1 < 1 ∨ q.2 = 0}, fun v => ?_, ?_, fun h => ?_⟩
  · refine ⟨1 / (1 + |v.1|), by positivity, fun t h0 ht => Or.inl ?_⟩
    rw [lt_div_iff₀ (by positivity)] at ht
    change t * v.1 < 1
    nlinarith [le_abs_self v.1]
  · rintro q (hq | hq) t h0 h1
    · refine Or.inl ?_
      change t * q.1 < 1
      by_cases h2 : 0 ≤ q.1
      · nlinarith
      · nlinarith
    · refine Or.inr ?_
      change t * q.2 = 0
      rw [hq, mul_zero]
  · obtain ⟨e, he, h1⟩ := h (1, 0) (Or.inr rfl) (0, 1)
    have h2 := h1 (e / 2) (by linarith) (by linarith)
    simp at h2
    linarith

/-- The neighbourhood of `P` as it is displayed in the book, with the weight on `P`
(Gilboa, p. 123). -/
def PrintedNeighbourhood {X : Type*} (P : SimpleLottery X) (e : SimpleLottery X → ℝ) :
    Set (SimpleLottery X) :=
  ⋃ R, {S | ∃ a : Weight, a.val < e R ∧ S = Mix a P R}

/-- **The displayed neighbourhood contains every lottery** (Gilboa, p. 123): at `α = 0` the
displayed mixture is `R`, not `P`. -/
theorem claim_9_3_3_neighbourhood_printed_false {X : Type*} (P : SimpleLottery X)
    (e : SimpleLottery X → ℝ) (he : ∀ R, 0 < e R) : PrintedNeighbourhood P e = Set.univ :=
  Set.eq_univ_of_forall fun R => Set.mem_iUnion.mpr ⟨R, 0, he R, (mix_zero P R).symm⟩

/-- A set of lotteries is open when, from each of its points `P`, it contains an initial segment
towards every lottery `R`. This is the topology meant on p. 123, with the weight `α` on `R`. -/
def LotteryOpen {X : Type*} (U : Set (SimpleLottery X)) : Prop :=
  ∀ P ∈ U, ∀ R, ∃ e > (0 : ℝ), ∀ a : Weight, a.val < e → Mix a R P ∈ U

/-- The topology on lotteries of p. 123. -/
abbrev lotteryTopology (X : Type*) : TopologicalSpace (SimpleLottery X) where
  IsOpen := LotteryOpen
  isOpen_univ := fun _ _ _ => ⟨1, one_pos, fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV P hP R
    obtain ⟨e, he, h1⟩ := hU P hP.1 R
    obtain ⟨d, hd, h2⟩ := hV P hP.2 R
    exact ⟨min e d, lt_min he hd, fun a ha =>
      ⟨h1 a (ha.trans_le (min_le_left _ _)), h2 a (ha.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS P hP R
    obtain ⟨U, hU, hPU⟩ := hP
    obtain ⟨e, he, h1⟩ := hS U hU P hPU R
    exact ⟨e, he, fun a ha => ⟨U, hU, h1 a ha⟩⟩

/-- **V2 is continuity of the preference in this topology** (Gilboa, p. 123). Given V1 and V3, the
continuity axiom holds if and only if the lotteries strictly better, and those strictly worse,
than any given one form open sets. -/
theorem claim_9_3_3_continuity_iff {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}
    (hr : Rational r) (hi : Independence r) :
    ArchimedeanMix r ↔ ∀ Q, LotteryOpen {P | Strict r P Q} ∧ LotteryOpen {P | Strict r Q P} := by
  constructor
  · intro hc Q
    constructor
    · intro P hP R
      obtain ⟨c, hc1, _, h1⟩ := claim_9_2_high_enough_weight ⟨hr, hc, hi⟩ hP R
      refine ⟨1 - c, sub_pos.mpr hc1, fun a ha => ?_⟩
      rw [mix_swap]
      exact (h1 (Complement a) (by change c < 1 - a.val; linarith)).1
    · intro P hP R
      obtain ⟨c, hc1, _, h1⟩ := claim_9_2_high_enough_weight ⟨hr, hc, hi⟩ hP R
      refine ⟨1 - c, sub_pos.mpr hc1, fun a ha => ?_⟩
      rw [mix_swap]
      exact (h1 (Complement a) (by change c < 1 - a.val; linarith)).2
  · intro h P Q R hPQ hQR
    obtain ⟨e, he, h1⟩ := (h Q).1 P hPQ R
    obtain ⟨d, hd, h2⟩ := (h Q).2 R hQR P
    let a : Weight := ⟨min (e / 2) (1 / 2), le_min (by linarith) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    let b : Weight := ⟨min (d / 2) (1 / 2), le_min (by linarith) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    have ha0 : 0 < a.val := lt_min (by linarith) (by norm_num)
    have ha1 : a.val < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hb0 : 0 < b.val := lt_min (by linarith) (by norm_num)
    have hb1 : b.val < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨Complement a, b, ⟨sub_pos.mpr ha1, sub_lt_self _ ha0⟩, ⟨hb0, hb1⟩, ?_, ?_⟩
    · rw [mix_complement]
      exact h1 a ((min_le_left _ _).trans_lt (by linarith))
    · exact h2 b ((min_le_left _ _).trans_lt (by linarith))

/-- Mixtures can be taken in either order. -/
theorem radial_mix_interchange {X : Type*} (a b : Weight) (P Q R S : SimpleLottery X) :
    Mix a (Mix b P Q) (Mix b R S) = Mix b (Mix a P R) (Mix a Q S) := by
  apply StdSimplex.ext
  ext x
  simp only [lottery_mix_weight]
  ring

/-- Mixing with a fixed lottery at a fixed weight is continuous in this topology. -/
theorem claim_9_3_3_mixing_separately_continuous {X : Type*} (a : Weight) (Q : SimpleLottery X) :
    @Continuous _ _ (lotteryTopology X) (lotteryTopology X) fun P => Mix a P Q := by
  refine @Continuous.mk _ _ (lotteryTopology X) (lotteryTopology X) _ fun U hU P hP R => ?_
  obtain ⟨e, he, h1⟩ := hU _ hP (Mix a R Q)
  refine ⟨e, he, fun b hb => ?_⟩
  change Mix a (Mix b R P) Q ∈ U
  have h2 := h1 b hb
  rwa [← radial_mix_interchange, mix_self] at h2

/-- **Mixing is not jointly continuous** (Gilboa, p. 123). On the lotteries over three outcomes
with the topology of the book, the even mixture of two lotteries is not a continuous function of
the two. -/
theorem claim_9_3_3_mixing_printed_false :
    ¬ @Continuous (SimpleLottery (Fin 3) × SimpleLottery (Fin 3)) (SimpleLottery (Fin 3))
      (@instTopologicalSpaceProd _ _ (lotteryTopology (Fin 3)) (lotteryTopology (Fin 3)))
      (lotteryTopology (Fin 3))
      fun p => Mix ⟨1 / 2, by norm_num, by norm_num⟩ p.1 p.2 := by
  intro h
  let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
  let U : Set (SimpleLottery (Fin 3)) := {P | triPoint P ∈ ParabolaGap}
  have hU : LotteryOpen U := by
    intro P hP R
    obtain ⟨e, he, h1⟩ := (claim_9_3_3_segments _).mp radial_parabolaGap_rayOpen _ hP (triPoint R)
    refine ⟨e, he, fun a ha => ?_⟩
    have h2 := h1 a.val a.property.1 ha
    have h3 : triPoint (Mix a R P) = (1 - a.val) • triPoint P + a.val • triPoint R := by
      rw [geometric_point_mix]
      apply Prod.ext
      · change _ = (1 - a.val) * P.weights 0 + a.val * R.weights 0
        ring
      · change _ = (1 - a.val) * P.weights 2 + a.val * R.weights 2
        ring
    change triPoint (Mix a R P) ∈ ParabolaGap
    rwa [h3]
  have h1 := @Continuous.isOpen_preimage _ _
    (@instTopologicalSpaceProd _ _ (lotteryTopology (Fin 3)) (lotteryTopology (Fin 3)))
    (lotteryTopology (Fin 3)) _ h U hU
  have hO : triPoint (PureLottery 1) = (0, 0) := claim_9_3_2_corners.2.1
  obtain ⟨V, W, hV, hW, h0V, h0W, hVW⟩ := (@isOpen_prod_iff _ _ (lotteryTopology (Fin 3))
    (lotteryTopology (Fin 3)) _).mp h1 (PureLottery 1) (PureLottery 1) (by
      change triPoint (Mix _ _ _) ∈ ParabolaGap
      rw [mix_self, hO]
      simp [ParabolaGap])
  obtain ⟨e, he, h2⟩ := hV _ h0V (PureLottery 0)
  obtain ⟨d, hd, h3⟩ := hW _ h0W (PureLottery 2)
  let c := min (e / 2) (min (d / 2) (1 / 2))
  have ha0 : 0 < c := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have ha1 : c < e := (min_le_left _ _).trans_lt (by linarith)
  have ha2 : c < d := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have ha3 : c ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : Weight := ⟨c, ha0.le, by linarith⟩
  let b : Weight := ⟨c ^ 2 / 2, by positivity, by nlinarith⟩
  have h4 := hVW (Set.mk_mem_prod (h2 a ha1) (h3 b (by change c ^ 2 / 2 < d; nlinarith)))
  change triPoint (Mix half (Mix a (PureLottery 0) (PureLottery 1))
    (Mix b (PureLottery 2) (PureLottery 1))) ∈ ParabolaGap at h4
  have h5 : triPoint (Mix half (Mix a (PureLottery (0 : Fin 3)) (PureLottery 1))
      (Mix b (PureLottery 2) (PureLottery 1))) = (c / 2, (c / 2) ^ 2) := by
    rw [geometric_point_mix]
    simp only [lottery_mix_weight]
    apply Prod.ext
    · simp [PureLottery, half, a]
      ring
    · simp [PureLottery, half, b]
      ring
  rw [h5] at h4
  have h6 : c / 2 = 0 := h4 rfl
  linarith

end Gilboa.LotteriesBets
