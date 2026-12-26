/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.RaySeparation

/-!
# The separation proof of Theorem 3

Gilboa, Section 9.3.3, pp. 122-124. Lotteries are embedded in the finitely supported real
functions on the outcomes. The sets `A` and `B` of differences `P - Q` with `P ≽ Q` and with
`Q ≻ P` are convex and disjoint, and `B` is open along rays. The proof is given for an arbitrary
set of outcomes, by the separation theorem of `RaySeparation`, which needs no vector topology.

`A` and `B` lie in the hyperplane of functions with sum zero, so they are first extended to the
whole space: a function belongs to the extension of `B` if, after subtracting its sum at one
fixed outcome, it is a positive multiple of an element of `B`. The separating functional has
threshold zero because the extensions are cones.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}

/-- The set `A` of differences `P - Q` with `P` at least as good as `Q` (Gilboa, p. 122). -/
def DiffA (r : SimpleLottery X → SimpleLottery X → Prop) : Set (X →₀ ℝ) :=
  {d | ∃ P Q, r P Q ∧ d = P.weights - Q.weights}

/-- The set `B` of differences `P - Q` with `Q` strictly better than `P` (Gilboa, p. 123). -/
def DiffB (r : SimpleLottery X → SimpleLottery X → Prop) : Set (X →₀ ℝ) :=
  {d | ∃ P Q, Strict r Q P ∧ d = P.weights - Q.weights}

/-- The set of all differences of two lotteries. -/
def DiffAll (X : Type*) : Set (X →₀ ℝ) :=
  {d | ∃ P Q : SimpleLottery X, d = P.weights - Q.weights}

/-- Equal differences give equal rankings. -/
theorem separation_rank (hi : Independence r) {P Q R S : SimpleLottery X}
    (h : R.weights - S.weights = P.weights - Q.weights) : r R S ↔ r P Q := by
  refine differences_rank hi one_pos one_pos fun x => ?_
  have h1 := DFunLike.congr_fun h x
  simpa using h1

/-- **Membership in `A`** (Gilboa, p. 123): `R` is at least as good as `S` if and only if `R - S`
is in `A`. -/
theorem claim_9_3_3_mem_A (hi : Independence r) (R S : SimpleLottery X) :
    r R S ↔ R.weights - S.weights ∈ DiffA r := by
  constructor
  · exact fun h => ⟨R, S, h, rfl⟩
  · rintro ⟨P, Q, h, he⟩
    exact (separation_rank hi he).mpr h

/-- **Membership in `B`** (Gilboa, p. 123): `S` is strictly better than `R` if and only if `R - S`
is in `B`. -/
theorem claim_9_3_3_mem_B (hi : Independence r) (R S : SimpleLottery X) :
    Strict r S R ↔ R.weights - S.weights ∈ DiffB r := by
  constructor
  · exact fun h => ⟨R, S, h, rfl⟩
  · rintro ⟨P, Q, h, he⟩
    have he' : S.weights - R.weights = Q.weights - P.weights := by
      rw [← neg_sub, he, neg_sub]
    exact ⟨(separation_rank hi he').mpr h.1, fun h1 => h.2 ((separation_rank hi he).mp h1)⟩

/-- The sets `A` and `B` are disjoint. -/
theorem claim_9_3_3_disjoint (hi : Independence r) : Disjoint (DiffA r) (DiffB r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨P, Q, h, rfl⟩ hB
  exact ((claim_9_3_3_mem_B hi P Q).mpr hB).2 h

/-- The sets `A` and `B` cover all differences of lotteries. -/
theorem claim_9_3_3_cover (hr : Rational r) : DiffA r ∪ DiffB r = DiffAll X := by
  ext d
  constructor
  · rintro (⟨P, Q, _, h⟩ | ⟨P, Q, _, h⟩) <;> exact ⟨P, Q, h⟩
  · rintro ⟨P, Q, h⟩
    by_cases h1 : r P Q
    · exact Or.inl ⟨P, Q, h1, h⟩
    · exact Or.inr ⟨P, Q, (proposition_1_9a hr.1 _ _).mpr h1, h⟩

/-- The displayed identity for the mixture of two differences (Gilboa, p. 123). -/
theorem claim_9_3_3_mixed_difference (a : Weight) (P Q R S : SimpleLottery X) :
    a.val • (P.weights - Q.weights) + (1 - a.val) • (R.weights - S.weights) =
      (Mix a P R).weights - (Mix a Q S).weights := by
  ext x
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    lottery_mix_weight]
  ring

/-- **`A` is convex** (Gilboa, p. 123), by two applications of independence. -/
theorem claim_9_3_3_convex_A (hr : Rational r) (hi : Independence r) : Convex ℝ (DiffA r) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨P, Q, h1, rfl⟩ _ ⟨R, S, h2, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  let t : Weight := ⟨a, ha.le, by linarith⟩
  exact ⟨Mix t P R, Mix t Q S, segment_mix_both hr hi h1 h2 t ha (by change a < 1; linarith),
    claim_9_3_3_mixed_difference t P Q R S⟩

/-- **`B` is convex** (Gilboa, p. 123), by the same reasoning. -/
theorem claim_9_3_3_convex_B (hr : Rational r) (hi : Independence r) : Convex ℝ (DiffB r) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨P, Q, h1, rfl⟩ _ ⟨R, S, h2, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  let t : Weight := ⟨a, ha.le, by linarith⟩
  exact ⟨Mix t P R, Mix t Q S, mix_strict_both hr (segment_strictIndependence hr hi) h1 h2 t ha
    (by change a < 1; linarith), claim_9_3_3_mixed_difference t P Q R S⟩

/-- **`B` is open** (Gilboa, p. 123): from each of its points it contains an initial segment
towards every difference of two lotteries. -/
theorem claim_9_3_3_B_open (h : VNMAxioms r) {d e : X →₀ ℝ} (hd : d ∈ DiffB r)
    (he : e ∈ DiffAll X) :
    ∃ c > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < c → (1 - t) • d + t • e ∈ DiffB r := by
  obtain ⟨P, Q, hQP, rfl⟩ := hd
  obtain ⟨R, S, rfl⟩ := he
  let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : Strict r (Mix half Q P) P :=
    segment_above_base h.1 h.2.2 hQP half (by norm_num [half])
  have h2 : Strict r Q (Mix half Q P) := by
    have h3 := segment_strict_mono h.1 h.2.2 hQP (s := half) (t := 1)
      (by change (1 / 2 : ℝ) < 1; norm_num)
    rwa [mix_one] at h3
  obtain ⟨c, hc1, hc0, h4⟩ := claim_9_2_high_enough_weight h h2 S
  obtain ⟨d, hd1, hd0, h5⟩ := claim_9_2_high_enough_weight h h1 R
  refine ⟨min (1 - c) (1 - d), lt_min (by linarith) (by linarith), fun t h6 h7 => ?_⟩
  have h8 := h7.trans_le (min_le_left _ _)
  have h9 := h7.trans_le (min_le_right _ _)
  let a : Weight := ⟨1 - t, by linarith, by linarith⟩
  refine ⟨Mix a P R, Mix a Q S, ?_, ?_⟩
  · exact proposition_1_9h h.1.2 _ _ _ (h4 a (by change c < 1 - t; linarith)).1
      (h5 a (by change d < 1 - t; linarith)).2
  · have h10 := claim_9_3_3_mixed_difference a P Q R S
    change (1 - t) • _ + (1 - (1 - t)) • _ = _ at h10
    rwa [sub_sub_cancel] at h10

/-- **`A` is closed** (Gilboa, p. 123): a difference of lotteries outside `A` stays outside `A`
along an initial segment towards every difference of lotteries. -/
theorem claim_9_3_3_A_closed (h : VNMAxioms r) {d e : X →₀ ℝ} (hd : d ∈ DiffAll X)
    (hdA : d ∉ DiffA r) (he : e ∈ DiffAll X) :
    ∃ c > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < c → (1 - t) • d + t • e ∉ DiffA r := by
  have hdB : d ∈ DiffB r := by
    rw [← claim_9_3_3_cover h.1] at hd
    exact hd.resolve_left hdA
  obtain ⟨c, hc, h1⟩ := claim_9_3_3_B_open h hdB he
  exact ⟨c, hc, fun t h2 h3 hA =>
    Set.disjoint_left.mp (claim_9_3_3_disjoint h.2.2) hA (h1 t h2 h3)⟩

/-- **`B` is not open in the space of all functions** (Gilboa, p. 123). The claims on the page hold
relative to the differences of lotteries: every function in `B` has sum zero, so `B` contains no
segment in the direction of a sure outcome. -/
theorem claim_9_3_3_B_not_open_in_space (hB : (DiffB r).Nonempty) : ¬ RayOpen (DiffB r) := by
  intro h
  obtain ⟨d, P, Q, hd, rfl⟩ := hB
  obtain ⟨o, _⟩ := P.support_weights_nonempty
  obtain ⟨e, he, h1⟩ := h _ ⟨P, Q, hd, rfl⟩ (Finsupp.single o 1)
  obtain ⟨R, S, _, h2⟩ := h1 (e / 2) (by linarith) (by linarith)
  have hs (U V : SimpleLottery X) : ((U.weights - V.weights).sum fun _ a => a) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), U.total, V.total, sub_self]
  have h3 := congrArg (fun v : X →₀ ℝ => v.sum fun _ a => a) h2
  classical
  simp only [hs, Finsupp.smul_single, smul_eq_mul, mul_one] at h3
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hs,
    Finsupp.sum_single_index rfl] at h3
  linarith

/-- The function with its sum subtracted at the outcome `o`; it has sum zero. -/
noncomputable def Centre (o : X) : (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) :=
  LinearMap.id - (Finsupp.lsingle o).comp (Finsupp.lsum ℝ fun _ => LinearMap.id)

/-- The centred function, written out. -/
theorem separation_centre_apply (o : X) (v : X →₀ ℝ) :
    Centre o v = v - Finsupp.single o (v.sum fun _ a => a) := rfl

/-- Differences of lotteries have sum zero and are not changed by centring. -/
theorem separation_centre_diff (o : X) (P Q : SimpleLottery X) :
    Centre o (P.weights - Q.weights) = P.weights - Q.weights := by
  rw [map_sub, separation_centre_apply, separation_centre_apply, P.total, Q.total]
  abel

/-- Every function with sum zero is a positive multiple of a difference of two lotteries. -/
theorem separation_exists_multiple (o : X) (v : X →₀ ℝ) :
    ∃ l > (0 : ℝ), ∃ d ∈ DiffAll X, Centre o v = l • d := by
  classical
  let w := Centre o v
  have hw : (w.sum fun _ a => a) = 0 := by
    change ((v - Finsupp.single o (v.sum fun _ a => a)).sum fun _ a => a) = 0
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, sub_self]
  let p : X →₀ ℝ := w.mapRange (fun a => max a 0) (max_self 0)
  let n : X →₀ ℝ := w.mapRange (fun a => max (-a) 0) (by simp)
  have hpn : p - n = w := by
    ext x
    change max (w x) 0 - max (-w x) 0 = w x
    rcases le_total 0 (w x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hp0 : 0 ≤ p := fun x => le_max_right (w x) 0
  have hn0 : 0 ≤ n := fun x => le_max_right (-w x) 0
  have hsum : (p.sum fun _ a => a) = n.sum fun _ a => a := by
    rw [← hpn, Finsupp.sum_sub_index (fun _ _ _ => rfl)] at hw
    exact sub_eq_zero.mp hw
  let m := p.sum fun _ a => a
  have hm : 0 ≤ m := Finsupp.sum_nonneg fun x _ => hp0 x
  rcases eq_or_lt_of_le hm with h | h
  · have hz (q : X →₀ ℝ) (hq : 0 ≤ q) (hs : (q.sum fun _ a => a) = 0) : q = 0 := by
      ext x
      by_cases hx : x ∈ q.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hq x).mp hs x hx
      · exact Finsupp.notMem_support_iff.mp hx
    have hw0 : w = 0 := by
      rw [← hpn, hz p hp0 h.symm, hz n hn0 (hsum.symm.trans h.symm), sub_zero]
    refine ⟨1, one_pos, 0, ⟨PureLottery o, PureLottery o, (sub_self _).symm⟩, ?_⟩
    rw [smul_zero]
    exact hw0
  · let mk (q : X →₀ ℝ) (hq : 0 ≤ q) (hs : (q.sum fun _ a => a) = m) : SimpleLottery X :=
      { weights := m⁻¹ • q
        nonneg := fun x => mul_nonneg (inv_nonneg.mpr hm) (hq x)
        total := by
          rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, hs,
            inv_mul_cancel₀ h.ne'] }
    refine ⟨m, h, m⁻¹ • p - m⁻¹ • n, ⟨mk p hp0 rfl, mk n hn0 hsum.symm, rfl⟩, ?_⟩
    rw [← smul_sub, hpn, smul_inv_smul₀ h.ne']

/-- The cone in the whole space that extends a set of differences. -/
def ConeExt (o : X) (D : Set (X →₀ ℝ)) : Set (X →₀ ℝ) :=
  {v | ∃ l > (0 : ℝ), ∃ d ∈ D, Centre o v = l • d}

/-- The extension of a convex set is convex. -/
theorem separation_coneExt_convex (o : X) {D : Set (X →₀ ℝ)} (hD : Convex ℝ D) :
    Convex ℝ (ConeExt o D) := by
  rw [convex_iff_forall_pos]
  rintro v ⟨l, hl, d, hd, hv⟩ w ⟨m, hm, e, he, hw⟩ a b ha hb _
  have h1 : 0 < a * l + b * m := by positivity
  refine ⟨a * l + b * m, h1, _, hD hd he (a := a * l / (a * l + b * m))
    (b := b * m / (a * l + b * m)) (by positivity) (by positivity) ?_, ?_⟩
  · rw [← add_div, div_self h1.ne']
  · rw [map_add, map_smul, map_smul, hv, hw, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h1.ne']

/-- The extension of `B` is open along the rays of the whole space. -/
theorem separation_coneExt_rayOpen (h : VNMAxioms r) (o : X) :
    RayOpen (ConeExt o (DiffB r)) := by
  rintro v ⟨l, hl, d, hd, hv⟩ w
  obtain ⟨m, hm, e, he, hw⟩ := separation_exists_multiple o w
  obtain ⟨c, hc, h1⟩ := claim_9_3_3_B_open h hd he
  refine ⟨c * l / m, by positivity, fun t h2 h3 => ?_⟩
  have h4 : 0 < l + t * m := by positivity
  have h5 : t * m / (l + t * m) < c := by
    rw [lt_div_iff₀ hm] at h3
    rw [div_lt_iff₀ h4]
    nlinarith [mul_nonneg hc.le (mul_nonneg h2 hm.le)]
  refine ⟨l + t * m, h4, _, h1 _ (by positivity) h5, ?_⟩
  rw [map_add, map_smul, hv, hw, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ h4.ne', mul_sub, mul_one, mul_div_cancel₀ _ h4.ne', add_sub_cancel_right]

/-- The extensions of `A` and `B` are disjoint. -/
theorem separation_coneExt_disjoint (hi : Independence r) (o : X) :
    Disjoint (ConeExt o (DiffA r)) (ConeExt o (DiffB r)) := by
  rw [Set.disjoint_left]
  rintro v ⟨l, hl, _, ⟨P, Q, h1, rfl⟩, hv⟩ ⟨m, hm, _, ⟨R, S, h2, rfl⟩, hw⟩
  refine h2.2 ((differences_rank hi hl hm fun x => ?_).mp h1)
  have h3 := DFunLike.congr_fun (hv.symm.trans hw) x
  simpa using h3

/-- **Theorem 3, sufficiency by separation** (Gilboa, pp. 122-124), for an arbitrary set of
outcomes: the utility is a linear functional that separates `A` from `B`. The proof uses neither
the other two proofs nor the mixture-space theorem of the Kreps project. -/
theorem theorem_3_separation (h : VNMAxioms r) :
    ∃ u : X → ℝ, Represents (ExpectedUtility u) r := by
  by_cases hB : (DiffB r).Nonempty
  · obtain ⟨_, P₀, Q₀, h0, rfl⟩ := hB
    obtain ⟨o, _⟩ := P₀.support_weights_nonempty
    have hself (d : X →₀ ℝ) (D : Set (X →₀ ℝ)) (hd : d ∈ D) (hall : d ∈ DiffAll X) :
        d ∈ ConeExt o D := by
      obtain ⟨P, Q, rfl⟩ := hall
      exact ⟨1, one_pos, _, hd, by rw [separation_centre_diff, one_smul]⟩
    have hBmem : P₀.weights - Q₀.weights ∈ ConeExt o (DiffB r) :=
      hself _ _ ⟨P₀, Q₀, h0, rfl⟩ ⟨P₀, Q₀, rfl⟩
    have hAmem : (0 : X →₀ ℝ) ∈ ConeExt o (DiffA r) :=
      hself _ _ ⟨P₀, P₀, complete_refl h.1.1 _, (sub_self _).symm⟩ ⟨P₀, P₀, (sub_self _).symm⟩
    obtain ⟨f, c, hfB, hfA⟩ := claim_9_3_3_separation
      (separation_coneExt_convex o (claim_9_3_3_convex_A h.1 h.2.2))
      (separation_coneExt_convex o (claim_9_3_3_convex_B h.1 h.2.2))
      (separation_coneExt_rayOpen h o) (separation_coneExt_disjoint h.2.2 o)
      ⟨0, hAmem⟩ ⟨_, hBmem⟩
    have hc0 : c ≤ 0 := by simpa using hfA 0 hAmem
    have hc : c = 0 := by
      refine le_antisymm hc0 (not_lt.mp fun hneg => ?_)
      let y := f (P₀.weights - Q₀.weights)
      have hy : y < c := hfB _ hBmem
      have hs : 0 < c / (2 * y) := div_pos_of_neg_of_neg hneg (by linarith)
      obtain ⟨l, hl, d, hd, he⟩ := hBmem
      have h1 := hfB ((c / (2 * y)) • (P₀.weights - Q₀.weights))
        ⟨c / (2 * y) * l, mul_pos hs hl, d, hd, by rw [map_smul, he, smul_smul]⟩
      rw [map_smul, smul_eq_mul] at h1
      change c / (2 * y) * y < c at h1
      have hy0 : y ≠ 0 := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff_of_neg (by linarith)] at h1
      nlinarith [mul_pos_of_neg_of_neg hneg (hy.trans hneg)]
    have hEU (P : SimpleLottery X) :
        ExpectedUtility (fun x => f (Finsupp.single x 1)) P = f P.weights := by
      conv_rhs => rw [← Finsupp.sum_single P.weights]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change P.weights x * f (Finsupp.single x 1) = _
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine ⟨fun x => f (Finsupp.single x 1), fun P Q => ?_⟩
    rw [hEU, hEU, ← sub_nonneg, ← map_sub]
    constructor
    · intro h1
      have h2 := hfA _ (hself _ _ ⟨P, Q, h1, rfl⟩ ⟨P, Q, rfl⟩)
      rwa [hc] at h2
    · intro h1
      by_contra hn
      have h2 := hfB _ (hself _ _ ⟨P, Q, (proposition_1_9a h.1.1 _ _).mpr hn, rfl⟩ ⟨P, Q, rfl⟩)
      linarith
  · refine ⟨fun _ => 0, fun P Q => iff_of_true ?_ (by simp [ExpectedUtility])⟩
    by_contra hn
    exact hB ⟨_, P, Q, (proposition_1_9a h.1.1 _ _).mpr hn, rfl⟩

/-- **Affinity of the utility gives the expected-utility formula** (Gilboa, pp. 123-124): a
function of lotteries that is affine in mixtures is the expectation of its values at the sure
outcomes. -/
theorem claim_9_3_3_affine_expected_utility {U : SimpleLottery X → ℝ}
    (hU : ∀ (a : Weight) P R, U (Mix a P R) = a.val * U P + (1 - a.val) * U R)
    (P : SimpleLottery X) : U P = ∑ᶠ x, P.weights x * U (PureLottery x) := by
  rw [← expectedUtility_eq_finsum]
  exact affineInMix_eq_expectedUtility hU P

end Gilboa.LotteriesBets
