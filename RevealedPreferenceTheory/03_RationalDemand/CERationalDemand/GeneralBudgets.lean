/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatTheorem
import Mathlib.Analysis.Convex.Segment

/-!
# Afriat's theorem for general budget sets

Chambers and Echenique, *Revealed Preference Theory*, §3.1.3, pp. 46-47: budget sets
`B k = {y ∈ X : g k y ≤ 0}` for monotonic continuous functions `g k` with `g k (x k) = 0`, and the
theorem of Forges and Minelli (Theorem 3.8).

As everywhere in Chapter 3, a function is monotonic when `x ≫ y` implies a larger value at `x`.
The strict comparison `g k y < 0` depends only on the budget set
(`GeneralDataset.claim_3_1_3_strict_iff`).

Departures. The equivalence of (I)-(IV) in Theorem 3.8 holds on every consumption space; convexity
of `X` is used only for the concave case. In the two-good example on p. 46 the budget sets are the
ones in the text, but the observed bundles cannot be the three points themselves
(`claim_3_1_3_three_points`): two of them are moved along the boundaries of their budget sets.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-- A **dataset with general budget sets** (Chambers-Echenique, p. 46): bundles `x k` and
functions `g k` that describe affordability by `g k y ≤ 0`. -/
structure GeneralDataset (κ : Type*) {ι : Type*} (X : Set (ι → ℝ)) where
  /-- the observed bundles -/
  x : κ → ι → ℝ
  /-- the functions describing the budget sets -/
  g : κ → (ι → ℝ) → ℝ
  mem : ∀ k, x k ∈ X
  mono : ∀ k, ∀ y ∈ X, ∀ z ∈ X, StrongLT y z → g k y < g k z
  cont : ∀ k, ContinuousOn (g k) X
  zero : ∀ k, g k (x k) = 0

namespace GeneralDataset

variable {κ ι : Type*} {X : Set (ι → ℝ)} (D : GeneralDataset κ X)

/-- The chosen bundle as an element of the consumption space. -/
def bundle (k : κ) : X := ⟨D.x k, D.mem k⟩

/-- The budget set `B k`, p. 46. -/
def budget (k : κ) : Set X := {y | D.g k y ≤ 0}

/-- `x ≽ᴿ y`, p. 46. -/
def Revealed (x y : X) : Prop := ∃ k, x = D.bundle k ∧ D.g k y ≤ 0

/-- `x ≻ᴿ y`, p. 46. -/
def StrictlyRevealed (x y : X) : Prop := ∃ k, x = D.bundle k ∧ D.g k y < 0

/-- GARP for general budget sets, p. 46. -/
def GARP : Prop := AcyclicPair D.Revealed D.StrictlyRevealed

/-- WARP for general budget sets, p. 46. -/
def WARP : Prop := ∀ x y, D.Revealed x y → ¬ D.StrictlyRevealed y x

/-- The preference `R` weakly rationalizes the data: chosen bundles are best in their budgets. -/
def WeaklyRationalizes (R : X → X → Prop) (D : GeneralDataset κ X) : Prop :=
  ∀ k, ∀ y ∈ D.budget k, R (D.bundle k) y

/-- The utility `u` weakly rationalizes the data. -/
def UtilityRationalizes (u : (ι → ℝ) → ℝ) (D : GeneralDataset κ X) : Prop :=
  ∀ k, ∀ y ∈ D.budget k, u y ≤ u (D.x k)

variable {D}

theorem revealed_isOrderPair : IsOrderPair D.Revealed D.StrictlyRevealed :=
  fun _ _ ⟨k, h, h'⟩ => ⟨k, h, h'.le⟩

/-- GARP depends only on the matrix `g k (x l)`. -/
theorem garp_iff_matrixGARP : D.GARP ↔ MatrixGARP fun k l => D.g k (D.x l) := by
  constructor
  · intro h k l hkl hlk
    exact h (D.bundle k) (D.bundle l) (ReflTransGen.lift D.bundle (fun a b hab => ⟨a, rfl, hab⟩)
      _ _ hkl) ⟨l, rfl, hlk⟩
  · rintro h x y hxy ⟨l, hl, hs⟩
    have key : ∃ k, x = D.bundle k ∧ ReflTransGen (fun k l => D.g k (D.x l) ≤ 0) k l := by
      clear hs
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨l, hl, ReflTransGen.refl⟩
      | head hac _ ih =>
        obtain ⟨k, rfl, hk⟩ := ih
        obtain ⟨m, rfl, hm⟩ := hac
        exact ⟨m, rfl, ReflTransGen.head hm hk⟩
    obtain ⟨k, rfl, hk⟩ := key
    exact h k l hk hs

theorem warp_iff_matrixWARP : D.WARP ↔ MatrixWARP fun k l => D.g k (D.x l) := by
  constructor
  · exact fun h k l hkl hlk => h (D.bundle k) (D.bundle l) ⟨k, rfl, hkl⟩ ⟨l, rfl, hlk⟩
  · rintro h _ _ ⟨k, rfl, hk⟩ ⟨l, rfl, hl⟩
    exact h k l hk hl

theorem GARP.warp (h : D.GARP) : D.WARP :=
  warp_iff_matrixWARP.2 (garp_iff_matrixGARP.1 h).matrixWARP

variable [Fintype ι]

/-- By continuity a bundle with `g k y < 0` has a neighbourhood in `X` with this property. -/
theorem exists_ball (D : GeneralDataset κ X) {k : κ} {y : ι → ℝ} (hy : y ∈ X) (h : D.g k y < 0) :
    ∃ ε > 0, ∀ z ∈ X, dist z y < ε → D.g k z < 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.continuousOn_iff.1 (D.cont k) y hy (-D.g k y) (neg_pos.2 h)
  refine ⟨ε, hε, fun z hz hd => ?_⟩
  have := hb z hz hd
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.2]

omit [Fintype ι] in
/-- The strict comparison depends only on the budget set: `g k y < 0` iff the budget contains a
bundle that has more of every good than `y`. -/
theorem claim_3_1_3_strict_iff [Finite ι] (hX : IsConsumptionSpace X) (k : κ) (y : X) :
    D.g k y < 0 ↔ ∃ z ∈ D.budget k, StrongLT (y : ι → ℝ) z := by
  have := Fintype.ofFinite ι
  constructor
  · intro h
    obtain ⟨ε, hε, hb⟩ := D.exists_ball y.2 h
    obtain ⟨δ, h0, h1, hmem⟩ := hX.add_mem y y.2 ε hε
    refine ⟨⟨_, hmem⟩, (hb _ hmem ?_).le, fun i => lt_add_of_pos_right _ h0⟩
    refine (dist_pi_lt_iff hε).2 fun i => ?_
    simpa [abs_of_pos h0] using h1
  · rintro ⟨z, hz, hyz⟩
    exact (D.mono k y y.2 z z.2 hyz).trans_le hz

/-- (I) ⇒ (II) of Theorem 3.8, on any set of bundles. -/
theorem garp_of_locallyNonsatiated {R : X → X → Prop} (hR : IsPreference R)
    (hl : LocallyNonsatiated R) (h : D.WeaklyRationalizes R) : D.GARP := by
  rw [garp_iff_matrixGARP]
  have ht : TransitiveRel fun k l => R (D.bundle k) (D.bundle l) := fun _ _ _ => hR.trans _ _ _
  refine ht.acyclicPair.of_extends ⟨fun k l hkl => h k (D.bundle l) hkl, fun k l hkl => ?_⟩
  obtain ⟨ε, hε, hb⟩ := D.exists_ball (D.mem l) hkl
  obtain ⟨z, hz, hs⟩ := hl (D.bundle l) ε hε
  exact hR.trans.weak_strict (h k z (hb z z.2 (by rw [dist_comm]; exact hz)).le) hs

omit [Fintype ι] in
/-- The utility `min_k (U k + lam k * g k x)` of p. 47, for any solution of the inequalities (III):
it is continuous and monotonic on `X`, has the value `U k` at `x k`, weakly rationalizes the data,
and is concave when `X` is convex and all `g k` are concave. -/
theorem claim_3_1_3_utility [Fintype κ] [Nonempty κ] (D : GeneralDataset κ X) {U lam : κ → ℝ}
    (hlam : ∀ k, 0 < lam k) (h : ∀ k l, U l ≤ U k + lam k * D.g k (D.x l)) :
    ContinuousOn (minUtility U lam D.g) X ∧
      (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → minUtility U lam D.g y < minUtility U lam D.g z) ∧
      (∀ k, minUtility U lam D.g (D.x k) = U k) ∧ D.UtilityRationalizes (minUtility U lam D.g) ∧
      (Convex ℝ X → (∀ k, ConcaveOn ℝ X (D.g k)) → ConcaveOn ℝ X (minUtility U lam D.g)) := by
  have hval : ∀ k, minUtility U lam D.g (D.x k) = U k := fun k =>
    minUtility_eq (D.zero k) fun l => h l k
  refine ⟨continuousOn_minUtility D.cont, fun y hy z hz hyz =>
    minUtility_lt hlam fun k => D.mono k y hy z hz hyz, hval, fun k y hy => ?_,
    fun hconv hg => concaveOn_minUtility hconv hlam hg⟩
  rw [hval]
  exact minUtility_le_of_affordable (hlam k) hy

end GeneralDataset

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- **Theorem 3.8** (Forges-Minelli; Chambers-Echenique, p. 46). For data `(x k, B k)` with finitely
many, and at least one, observations the following are equivalent:
(I) the data have a locally nonsatiated weak rationalization;
(II) the revealed preference pair is acyclic;
(III) there are strictly positive `U k`, `lam k` with `U l ≤ U k + lam k * g k (x l)`;
(IV) the data have a monotonic and continuous rationalization.
The book assumes in addition that `X` is convex. -/
theorem theorem_3_8 [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X)
    (D : GeneralDataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      AcyclicPair D.Revealed D.StrictlyRevealed,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ k l, U l ≤ U k + lam k * D.g k (D.x l),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧
        (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → u y < u z) ∧ D.UtilityRationalizes u].TFAE := by
  have := Fintype.ofFinite κ
  tfae_have 1 → 2 := fun ⟨_, hR, hl, h⟩ => GeneralDataset.garp_of_locallyNonsatiated hR hl h
  tfae_have 2 → 3 := fun h => by
    obtain ⟨U, lam, h⟩ := (matrixGARP_iff_afriatNumbers _).1
      (GeneralDataset.garp_iff_matrixGARP.1 h)
    exact ⟨U, lam, h.value_pos, h.mult_pos, h.ineq⟩
  tfae_have 3 → 4 := by
    rintro ⟨U, lam, -, hlam, h⟩
    obtain ⟨h1, h2, -, h4, -⟩ := D.claim_3_1_3_utility hlam h
    exact ⟨_, h1, h2, h4⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, hm, h⟩
    have hu := represents_self fun x : X => u x
    have hmp : MonotonicPref fun x y : X => u y ≤ u x :=
      (claim_1_2_utility_monotonic hu).2 fun x y hxy => hm y y.2 x x.2 hxy
    exact ⟨_, hu.isPreference, locallyNonsatiated_of_monotonicPref hX hmp, h⟩
  tfae_finish

/-- **Theorem 3.8, last part** (Chambers-Echenique, p. 46). Let `X` be convex and let all `g k` be
concave. Then the statements of Theorem 3.8 are also equivalent to the existence of a monotonic,
continuous and concave rationalization. -/
theorem theorem_3_8_concave [Finite κ] [Nonempty κ] (hX : IsConsumptionSpace X)
    (hconv : Convex ℝ X) (D : GeneralDataset κ X) (hg : ∀ k, ConcaveOn ℝ X (D.g k)) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      AcyclicPair D.Revealed D.StrictlyRevealed,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ k l, U l ≤ U k + lam k * D.g k (D.x l),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧
        (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → u y < u z) ∧ D.UtilityRationalizes u,
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ (∀ y ∈ X, ∀ z ∈ X, StrongLT y z → u y < u z) ∧
        ConcaveOn ℝ X u ∧ D.UtilityRationalizes u].TFAE := by
  have := Fintype.ofFinite κ
  have h := theorem_3_8 hX D
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := h.out 3 4
  tfae_have 3 → 5 := by
    rintro ⟨U, lam, -, hlam, h⟩
    obtain ⟨h1, h2, -, h4, h5⟩ := D.claim_3_1_3_utility hlam h
    exact ⟨_, h1, h2, h5 hconv hg, h4⟩
  tfae_have 5 → 4 := fun ⟨u, h1, h2, _, h4⟩ => ⟨u, h1, h2, h4⟩
  tfae_finish

/-! ### Linear budgets as a special case -/

/-- A consumption dataset as one with general budget sets, `g k x = p k · (x - x k)`, p. 46. -/
def Dataset.toGeneral [Nonempty ι] (D : Dataset κ X) : GeneralDataset κ X where
  x := D.x
  g k y := D.p k ⬝ᵥ (y - D.x k)
  mem := D.mem
  mono k y _ z _ h := by
    rw [dotProduct_sub, dotProduct_sub]
    exact sub_lt_sub_right (D.p_strictMono k (lt_of_strongLT h)) _
  cont k := by
    refine Continuous.continuousOn ?_
    simp only [dotProduct, Pi.sub_apply]
    fun_prop
  zero k := by simp

/-- For linear budgets the notions of this section are the earlier ones, and the functions `g k` are
concave, p. 46. -/
theorem claim_3_1_3_linear [Nonempty ι] (D : Dataset κ X) (hconv : Convex ℝ X) :
    (∀ x y : X, D.toGeneral.Revealed x y ↔ D.Revealed x y) ∧
      (∀ x y : X, D.toGeneral.StrictlyRevealed x y ↔ D.StrictlyRevealed x y) ∧
      (D.toGeneral.GARP ↔ D.GARP) ∧ (D.toGeneral.WARP ↔ D.WARP) ∧
      ∀ k, ConcaveOn ℝ X (D.toGeneral.g k) := by
  refine ⟨fun x y => exists_congr fun k => and_congr Subtype.ext_iff ?_,
    fun x y => exists_congr fun k => and_congr Subtype.ext_iff ?_,
    GeneralDataset.garp_iff_matrixGARP.trans Dataset.garp_iff_matrixGARP.symm,
    GeneralDataset.warp_iff_matrixWARP.trans Dataset.warp_iff_matrixWARP.symm,
    fun k => ⟨hconv, ?_⟩⟩
  · simp only [Dataset.toGeneral, dotProduct_sub, sub_nonpos]
  · simp only [Dataset.toGeneral, dotProduct_sub, sub_neg]
  · intro x _ y _ a b _ _ hab
    simp only [Dataset.toGeneral, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have : a * (D.p k ⬝ᵥ D.x k) + b * (D.p k ⬝ᵥ D.x k) = D.p k ⬝ᵥ D.x k := by
      rw [← add_mul, hab, one_mul]
    linarith

/-! ### WARP and GARP differ with two goods -/

/-- The convex and comprehensive hull in `ℝⁿ₊` of two bundles, p. 46: everything below their convex
hull. -/
def pairHull (a b : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z ∧ ∃ w ∈ convexHull ℝ {a, b}, z ≤ w}

theorem mem_pairHull {a b z : Fin 2 → ℝ} : z ∈ pairHull a b ↔ 0 ≤ z ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    z 0 ≤ a 0 + t * (b 0 - a 0) ∧ z 1 ≤ a 1 + t * (b 1 - a 1) := by
  refine and_congr_right fun _ => ?_
  rw [convexHull_pair, segment_eq_image']
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht.1, ht.2, h 0, h 1⟩
  · rintro ⟨t, h0, h1, h2, h3⟩
    refine ⟨_, ⟨t, ⟨h0, h1⟩, rfl⟩, fun i => ?_⟩
    fin_cases i
    · exact h2
    · exact h3

/-- The three hulls of the points `(0,3)`, `(2,2)`, `(3,0)` on p. 46, by inequalities. -/
theorem pairHull_iff (z : Fin 2 → ℝ) :
    (z ∈ pairHull ![0, 3] ![2, 2] ↔ 0 ≤ z ∧ z 0 + 2 * z 1 ≤ 6 ∧ z 0 ≤ 2) ∧
      (z ∈ pairHull ![2, 2] ![3, 0] ↔ 0 ≤ z ∧ z 1 ≤ 2 ∧ 2 * z 0 + z 1 ≤ 6) ∧
      (z ∈ pairHull ![3, 0] ![0, 3] ↔ 0 ≤ z ∧ z 0 + z 1 ≤ 3) := by
  simp only [mem_pairHull, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨and_congr_right fun h => ?_, and_congr_right fun h => ?_, and_congr_right fun h => ?_⟩
  all_goals
    have h0 : 0 ≤ z 0 := h 0
    have h1 : 0 ≤ z 1 := h 1
    constructor
  · rintro ⟨t, h2, h3, h4, h5⟩
    constructor <;> linarith
  · rintro ⟨h2, h3⟩
    exact ⟨z 0 / 2, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨t, h2, h3, h4, h5⟩
    constructor <;> linarith
  · rintro ⟨h2, h3⟩
    exact ⟨1 - z 1 / 2, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨t, h2, h3, h4, h5⟩
    linarith
  · intro h2
    exact ⟨1 - z 0 / 3, by linarith, by linarith, by linarith, by linarith⟩

/-- "For any pair of these, the hull of that pair does not include the third", p. 46. -/
theorem claim_3_1_3_third_point :
    ![3, 0] ∉ pairHull ![0, 3] ![2, 2] ∧ ![0, 3] ∉ pairHull ![2, 2] ![3, 0] ∧
      ![2, 2] ∉ pairHull ![3, 0] ![0, 3] := by
  rw [(pairHull_iff _).1, (pairHull_iff _).2.1, (pairHull_iff _).2.2]
  norm_num

/-- Data with two goods whose budget sets are the three hulls: the bundles are `(0, 3)`,
`(3/2, 2)` and `(5/2, 1/2)`. -/
noncomputable def hullData : GeneralDataset (Fin 3) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![0, 3], ![3 / 2, 2], ![5 / 2, 1 / 2]]
  g := ![fun z => max (z 0 + 2 * z 1 - 6) (z 0 - 2), fun z => max (z 1 - 2) (2 * z 0 + z 1 - 6),
    fun z => z 0 + z 1 - 3]
  mem := by
    simp only [Fin.forall_fin_succ, Set.mem_ofPred_eq, Pi.le_def]
    norm_num
  mono k y _ z _ h := by
    have h0 := h 0
    have h1 := h 1
    fin_cases k
    · exact max_lt_max (by linarith) (by linarith)
    · exact max_lt_max (by linarith) (by linarith)
    · exact sub_lt_sub_right (add_lt_add h0 h1) 3
  cont k := by
    refine Continuous.continuousOn ?_
    fin_cases k
    · exact ((((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).sub
        continuous_const).max ((continuous_apply 0).sub continuous_const))
    · exact (((continuous_apply 1).sub continuous_const).max
        (((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)).sub
          continuous_const))
    · exact ((continuous_apply 0).add (continuous_apply 1)).sub continuous_const
  zero := by
    simp only [Fin.forall_fin_succ]
    norm_num

/-- **WARP and GARP differ for `n = 2` with general budget sets** (Chambers-Echenique, p. 46). The
budget sets of `hullData` are the convex and comprehensive hulls of the pairs from `(0,3)`,
`(2,2)`, `(3,0)`; the data satisfy WARP and violate GARP. -/
theorem claim_3_1_3_warp_not_garp :
    (Subtype.val '' hullData.budget 0 = pairHull ![0, 3] ![2, 2] ∧
      Subtype.val '' hullData.budget 1 = pairHull ![2, 2] ![3, 0] ∧
      Subtype.val '' hullData.budget 2 = pairHull ![3, 0] ![0, 3]) ∧
    hullData.WARP ∧ ¬ hullData.GARP := by
  have himg : ∀ k, Subtype.val '' hullData.budget k = {z | 0 ≤ z ∧ hullData.g k z ≤ 0} := by
    intro k
    ext z
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩⟩
  have h01 : hullData.g 0 (hullData.x 1) < 0 := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h12 : hullData.g 1 (hullData.x 2) < 0 := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h20 : hullData.g 2 (hullData.x 0) ≤ 0 := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h10 : 0 < hullData.g 1 (hullData.x 0) := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h21 : 0 < hullData.g 2 (hullData.x 1) := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h02 : 0 < hullData.g 0 (hullData.x 2) := by
    simp only [hullData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [himg]
    ext z
    rw [(pairHull_iff z).1]
    refine and_congr_right fun _ => ?_
    simp only [hullData, Matrix.cons_val_zero, max_le_iff, sub_nonpos]
  · rw [himg]
    ext z
    rw [(pairHull_iff z).2.1]
    refine and_congr_right fun _ => ?_
    simp only [hullData, Matrix.cons_val_one, Matrix.cons_val_zero, max_le_iff, sub_nonpos]
  · rw [himg]
    ext z
    rw [(pairHull_iff z).2.2]
    refine and_congr_right fun _ => ?_
    simp only [hullData, Matrix.cons_val, sub_nonpos]
  · rw [GeneralDataset.warp_iff_matrixWARP]
    intro k l hkl hlk
    have hd : ∀ i, hullData.g i (hullData.x i) = 0 := hullData.zero
    fin_cases k <;> fin_cases l
    · exact hlk.ne (hd 0)
    · exact hlk.not_gt h10
    · exact hkl.not_gt h02
    · exact hkl.not_gt h10
    · exact hlk.ne (hd 1)
    · exact hlk.not_gt h21
    · exact hlk.not_gt h02
    · exact hkl.not_gt h21
    · exact hlk.ne (hd 2)
  · rw [GeneralDataset.garp_iff_matrixGARP]
    refine fun h => h 1 0 ?_ h01
    exact ReflTransGen.head (b := 2) h12.le (ReflTransGen.single h20)

/-- With the three points of p. 46 themselves as observed bundles, and the hulls of the pairs as
budget sets, GARP always holds: no budget contains a bundle with more of both goods than one of the
three points, so there is no strict comparison. -/
theorem claim_3_1_3_three_points {κ : Type*} (D : GeneralDataset κ {x : Fin 2 → ℝ | 0 ≤ x})
    (hx : ∀ k, D.x k = ![0, 3] ∨ D.x k = ![2, 2] ∨ D.x k = ![3, 0])
    (hB : ∀ k, Subtype.val '' D.budget k = pairHull ![0, 3] ![2, 2] ∨
      Subtype.val '' D.budget k = pairHull ![2, 2] ![3, 0] ∨
      Subtype.val '' D.budget k = pairHull ![3, 0] ![0, 3]) : D.GARP := by
  rw [GeneralDataset.garp_iff_matrixGARP]
  intro k l _ hlk
  obtain ⟨z, hz, hlt⟩ := (GeneralDataset.claim_3_1_3_strict_iff (isConsumptionSpace_nonneg _) l
    (D.bundle k)).1 hlk
  have hz' : (z : Fin 2 → ℝ) ∈ Subtype.val '' D.budget l := ⟨z, hz, rfl⟩
  have h0 : D.x k 0 < (z : Fin 2 → ℝ) 0 := hlt 0
  have h1 : D.x k 1 < (z : Fin 2 → ℝ) 1 := hlt 1
  have hz0 : 0 ≤ (z : Fin 2 → ℝ) 0 := z.2 0
  have hz1 : 0 ≤ (z : Fin 2 → ℝ) 1 := z.2 1
  obtain ⟨p1, p2, p3⟩ := pairHull_iff (z : Fin 2 → ℝ)
  rcases hB l with h | h | h <;> rw [h] at hz' <;>
    [rw [p1] at hz'; rw [p2] at hz'; rw [p3] at hz'] <;>
    obtain ⟨-, hz'⟩ := hz' <;>
    rcases hx k with h | h | h <;> rw [h] at h0 h1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  · linarith [hz'.1]
  · linarith [hz'.2]
  · linarith [hz'.2]
  · linarith [hz'.1]
  · linarith [hz'.1]
  · linarith [hz'.2]
  · linarith
  · linarith
  · linarith

end CE.RationalDemand
