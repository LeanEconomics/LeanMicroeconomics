/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.OrderPairs
import ChoicePreferenceUtility.CountableUtility
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Preferences on Euclidean space and utility representation

Chambers and Echenique, *Revealed Preference Theory*, §1.2, pp. 3-5: the properties of preferences
on a set `X ⊆ ℝⁿ` (locally nonsatiated, monotonic, strictly monotonic, continuous, convex, strictly
convex), the matching properties of a representing utility, and Theorem 1.1: a preference relation
has a utility iff there is a countable order-dense set.

Euclidean space is `ι → ℝ` with `ι` finite, `y ≤ x`, `y < x` and `StrongLT y x` are the book's
`x ≥ y`, `x > y` and `x ≫ y`, and a preference on `X` is a relation on the subtype `X`. Distances
are Mathlib's supremum distances; `claim_1_2_locallyNonsatiated_euclidean` shows that the Euclidean
norm of the book gives the same notion of local nonsatiation.

Theorem 1.1 reuses the weighted sums of Kreps, Proposition 1.12, from this repository.
-/

namespace CE.Foundations

variable {X : Type*} {R : X → X → Prop}

/-! ### Utility -/

/-- `u` represents `R`: `x R y` iff `u x ≥ u y`, p. 4. -/
def Represents (u : X → ℝ) (R : X → X → Prop) : Prop := ∀ x y, R x y ↔ u y ≤ u x

/-- The upper contour set of `R` at `x`, p. 4. -/
def UpperContour (R : X → X → Prop) (x : X) : Set X := {z | R z x}

/-- The strict upper contour set of `R` at `x`, p. 4. -/
def StrictUpperContour (R : X → X → Prop) (x : X) : Set X := {z | StrictPart R z x}

/-- The lower contour set of `R` at `x`, p. 4. -/
def LowerContour (R : X → X → Prop) (x : X) : Set X := {z | R x z}

/-- Every function is a utility for the relation that compares its values. -/
theorem represents_self (u : X → ℝ) : Represents u (fun x y => u y ≤ u x) :=
  fun _ _ => Iff.rfl

/-- A relation with a utility is a preference relation. -/
theorem Represents.isPreference {u : X → ℝ} (h : Represents u R) : IsPreference R :=
  ⟨fun x y => (le_total (u y) (u x)).imp (h x y).2 (h y x).2,
    fun x y z hxy hyz => (h x z).2 (((h y z).1 hyz).trans ((h x y).1 hxy))⟩

/-- A utility ranks strictly preferred alternatives strictly higher. -/
theorem Represents.strict_iff {u : X → ℝ} (h : Represents u R) {x y : X} :
    StrictPart R x y ↔ u y < u x := by
  rw [h.isPreference.complete.strictPart_iff, h y x, not_le]

/-- A utility gives indifferent alternatives equal value. -/
theorem Represents.indiff_iff {u : X → ℝ} (h : Represents u R) {x y : X} :
    IndiffPart R x y ↔ u x = u y :=
  ⟨fun hi => le_antisymm ((h y x).1 hi.2) ((h x y).1 hi.1),
    fun he => ⟨(h x y).2 he.ge, (h y x).2 he.le⟩⟩

/-- The converse description: `u` represents a complete `R` iff it is weakly increasing along `R`
and strictly increasing along its strict part. -/
theorem represents_iff_of_complete {u : X → ℝ} (hc : CompleteRel R) :
    Represents u R ↔ (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, StrictPart R x y → u y < u x := by
  refine ⟨fun h => ⟨fun x y => (h x y).1, fun x y => h.strict_iff.1⟩, fun h x y => ⟨h.1 x y, ?_⟩⟩
  intro hu
  by_contra hn
  exact absurd (h.2 y x (hc.strictPart_iff.2 hn)) (not_lt.2 hu)

/-- `Z` meets every strict comparison: if `x ≻ y` then `x ≽ z ≽ y` for some `z ∈ Z`; the property
in Theorem 1.1, p. 4. -/
def OrderDense (R : X → X → Prop) (Z : Set X) : Prop :=
  ∀ x y, StrictPart R x y → ∃ z ∈ Z, R x z ∧ R z y

/-- **Theorem 1.1** (Chambers-Echenique, p. 4): a preference relation has a utility function iff
there is an at most countable `Z ⊆ X` such that `x ≻ y` implies `x ≽ z ≽ y` for some `z ∈ Z`. The
set `X` is arbitrary. -/
theorem theorem_1_1 (h : IsPreference R) :
    (∃ u : X → ℝ, Represents u R) ↔ ∃ Z : Set X, Z.Countable ∧ OrderDense R Z := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨D, hD, hsep⟩ :=
      Kreps.ChoicePreferenceUtility.countable_separating_of_represents (r := R) (u := u) hu
    refine ⟨D, hD, fun x y hxy => ?_⟩
    obtain ⟨z, hz, hxz, hzy⟩ := hsep x y hxy
    exact ⟨z, hz, hxz, hzy.1⟩
  · rintro ⟨Z, hZ, hd⟩
    have := hZ.to_subtype
    obtain ⟨w, hw, hs⟩ := Kreps.ChoicePreferenceUtility.exists_positive_summable Z
    let up : X → ℝ := Kreps.ChoicePreferenceUtility.WeightedUtility R Z w
    let dn : X → ℝ := Kreps.ChoicePreferenceUtility.WeightedUtility (fun x y => R y x) Z w
    have hup : ∀ x y, R x y → up y ≤ up x := fun x y hxy =>
      Kreps.ChoicePreferenceUtility.weightedUtility_mono hw hs h.trans hxy
    have hdn : ∀ x y, R x y → dn x ≤ dn y := fun x y hxy =>
      Kreps.ChoicePreferenceUtility.weightedUtility_mono (r := fun x y => R y x) hw hs
        (fun a b c hab hbc => h.trans c b a hbc hab) hxy
    refine ⟨fun x => up x - dn x, (represents_iff_of_complete h.complete).2
      ⟨fun x y hxy => sub_le_sub (hup x y hxy) (hdn x y hxy), fun x y hxy => ?_⟩⟩
    obtain ⟨z, hz, hxz, hzy⟩ := hd x y hxy
    by_cases hyz : R y z
    · have hlt : dn x < dn y := by
        refine Summable.tsum_lt_tsum (i := (⟨z, hz⟩ : Z))
          (Kreps.ChoicePreferenceUtility.weightedTerm_le (r := fun x y => R y x) hw
            (fun a b c hab hbc => h.trans c b a hbc hab) hxy.1) ?_ (hs.indicator _)
            (hs.indicator _)
        have hzx : ¬ R z x := fun hzx => hxy.2 (h.trans _ _ _ hyz hzx)
        simpa [Set.indicator, hzx, hzy] using hw ⟨z, hz⟩
      have := hup x y hxy.1
      change up y - dn y < up x - dn x
      linarith
    · have hlt : up y < up x := by
        refine Summable.tsum_lt_tsum (i := (⟨z, hz⟩ : Z))
          (Kreps.ChoicePreferenceUtility.weightedTerm_le hw h.trans hxy.1) ?_ (hs.indicator _)
            (hs.indicator _)
        simpa [Set.indicator, hyz, hxz] using hw ⟨z, hz⟩
      have := hdn x y hxy.1
      change up y - dn y < up x - dn x
      linarith

/-- On an at most countable set every preference relation has a utility. -/
theorem theorem_1_1_countable [Countable X] (h : IsPreference R) :
    ∃ u : X → ℝ, Represents u R :=
  (theorem_1_1 h).2 ⟨Set.univ, Set.to_countable _, fun x _ hxy =>
    ⟨x, Set.mem_univ x, h.refl x, hxy.1⟩⟩

/-- Theorems 1.1 and 1.5 together: on an at most countable set an order pair `⟨R, P⟩` is acyclic iff
some real function increases weakly along `R` and strictly along `P`. -/
theorem acyclicPair_iff_exists_utility [Countable X] {P : X → X → Prop} (hRP : IsOrderPair R P) :
    AcyclicPair R P ↔
      ∃ u : X → ℝ, (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, P x y → u y < u x := by
  constructor
  · intro h
    obtain ⟨B, hB, he⟩ := (theorem_1_5 hRP).2 h
    obtain ⟨u, hu⟩ := theorem_1_1_countable hB
    exact ⟨u, fun x y hxy => (hu x y).1 (he.1 x y hxy),
      fun x y hxy => hu.strict_iff.1 (he.2 x y hxy)⟩
  · rintro ⟨u, hR, hP⟩
    have hu := represents_self u
    exact (theorem_1_5 hRP).1 ⟨_, hu.isPreference, hR, fun x y hxy => hu.strict_iff.2 (hP x y hxy)⟩

/-! ### Properties of preferences on subsets of Euclidean space -/

/-- `R` is continuous: upper and lower contour sets are closed (relative to `X`), p. 3. -/
def ContinuousPref [TopologicalSpace X] (R : X → X → Prop) : Prop :=
  ∀ x, IsClosed (UpperContour R x) ∧ IsClosed (LowerContour R x)

variable {ι : Type*} {S : Set (ι → ℝ)}

/-- `R` is locally nonsatiated on `S`, p. 3. -/
def LocallyNonsatiated [Fintype ι] (R : S → S → Prop) : Prop :=
  ∀ x : S, ∀ ε > 0, ∃ y : S, dist (x : ι → ℝ) y < ε ∧ StrictPart R y x

/-- `R` is monotonic on `S`: `x ≫ y` implies `x ≻ y`, p. 3. -/
def MonotonicPref (R : S → S → Prop) : Prop :=
  ∀ x y : S, StrongLT (y : ι → ℝ) x → StrictPart R x y

/-- `R` is strictly monotonic on `S`: `x > y` implies `x ≻ y`, p. 3. -/
def StrictlyMonotonicPref (R : S → S → Prop) : Prop :=
  ∀ x y : S, (y : ι → ℝ) < x → StrictPart R x y

/-- `R` is convex on `S`, p. 4. The mixture is quantified as an element of `S`, so that no convexity
of `S` is needed to state the property. -/
def ConvexPref (R : S → S → Prop) : Prop :=
  ∀ x y z w : S, ∀ t : ℝ, 0 < t → t < 1 → R y x → R z x →
    (w : ι → ℝ) = t • (y : ι → ℝ) + (1 - t) • (z : ι → ℝ) → R w x

/-- `R` is strictly convex on `S`, p. 4. -/
def StrictlyConvexPref (R : S → S → Prop) : Prop :=
  ∀ x y z w : S, ∀ t : ℝ, 0 < t → t < 1 → R y x → R z x → y ≠ z →
    (w : ι → ℝ) = t • (y : ι → ℝ) + (1 - t) • (z : ι → ℝ) → StrictPart R w x

/-- Local nonsatiation with the Euclidean norm `√(∑ (xᵢ - yᵢ)²)`, as on p. 3. -/
theorem claim_1_2_locallyNonsatiated_euclidean [Fintype ι] (R : S → S → Prop) :
    LocallyNonsatiated R ↔ ∀ x : S, ∀ ε > 0, ∃ y : S,
      √(∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2) < ε ∧ StrictPart R y x := by
  constructor
  · intro h x ε hε
    have hc : 0 < √((Fintype.card ι : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    obtain ⟨y, hy, hs⟩ := h x (ε / √((Fintype.card ι : ℝ) + 1)) (div_pos hε hc)
    refine ⟨y, ?_, hs⟩
    set d := dist (x : ι → ℝ) y with hd
    have hsum : ∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * d ^ 2 := by
      calc ∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2 ≤ ∑ _i : ι, d ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              have h1 := dist_le_pi_dist (x : ι → ℝ) y i
              rw [Real.dist_eq] at h1
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (Fintype.card ι : ℝ) * d ^ 2 := by simp
        _ ≤ _ := by nlinarith [sq_nonneg d]
    calc √(∑ i, ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2)
        ≤ √(((Fintype.card ι : ℝ) + 1) * d ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √((Fintype.card ι : ℝ) + 1) * d := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
      _ < ε := by rwa [lt_div_iff₀' hc] at hy
  · intro h x ε hε
    obtain ⟨y, hy, hs⟩ := h x ε hε
    refine ⟨y, (dist_pi_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ hy, hs⟩
    rw [Real.dist_eq]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun i => ((x : ι → ℝ) i - (y : ι → ℝ) i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- A preference relation is convex iff all its upper contour sets are convex sets, p. 4. -/
theorem claim_1_2_convex_iff_upperContour (hS : Convex ℝ S) (R : S → S → Prop) :
    ConvexPref R ↔ ∀ x, Convex ℝ (Subtype.val '' UpperContour R x) := by
  constructor
  · rintro h x _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hw := hS y.2 z.2 ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · exact ⟨z, hz, by simp⟩
    rcases hb.eq_or_lt with hb | hb
    · obtain rfl : a = 1 := by linarith
      exact ⟨y, hy, by simp⟩
    exact ⟨⟨_, hw⟩, h x y z ⟨_, hw⟩ a ha (by linarith) hy hz rfl, rfl⟩
  · intro h x y z w t h0 h1 hy hz hw
    obtain ⟨w', hw', he⟩ := h x ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ h0.le (sub_pos.2 h1).le (by ring)
    obtain rfl : w' = w := Subtype.ext (he.trans hw.symm)
    exact hw'

/-- A strictly convex relation is convex: the case `y = z` of convexity is trivial. -/
theorem StrictlyConvexPref.convexPref {R : S → S → Prop} (h : StrictlyConvexPref R) :
    ConvexPref R := by
  intro x y z w t h0 h1 hy hz hw
  by_cases hyz : y = z
  · subst hyz
    have : w = y := Subtype.ext (hw.trans (by rw [← add_smul]; simp))
    exact this ▸ hy
  · exact (h x y z w t h0 h1 hy hz hyz hw).1

/-- Strictly monotonic preferences are monotonic when there is at least one good. -/
theorem StrictlyMonotonicPref.monotonicPref [Nonempty ι] {R : S → S → Prop}
    (h : StrictlyMonotonicPref R) : MonotonicPref R :=
  fun x y hxy => h x y (lt_of_strongLT hxy)

/-- Monotonic preferences are locally nonsatiated on a set that contains, with each point, all
larger ones: for example on all of `ℝⁿ`, on `ℝⁿ₊` and on `ℝⁿ₊₊`. -/
theorem MonotonicPref.locallyNonsatiated [Fintype ι] {R : S → S → Prop}
    (h : MonotonicPref R) (hS : IsUpperSet S) : LocallyNonsatiated R := by
  intro x ε hε
  have hle : (x : ι → ℝ) ≤ fun i => (x : ι → ℝ) i + ε / 2 := fun i => by
    simp only
    linarith
  refine ⟨⟨_, hS hle x.2⟩, (dist_pi_lt_iff hε).2 fun i => ?_, h _ _ fun i => ?_⟩
  · rw [Real.dist_eq, abs_lt]
    constructor <;> simp only <;> linarith
  · simp only
    linarith

/-! ### Properties of utilities -/

/-- A real function is strictly quasiconcave on a convex set: proper mixtures of distinct points are
better than the worse of the two. -/
def StrictQuasiconcaveOn (S : Set (ι → ℝ)) (u : (ι → ℝ) → ℝ) : Prop :=
  Convex ℝ S ∧ ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ∀ t : ℝ, 0 < t → t < 1 →
    min (u y) (u z) < u (t • y + (1 - t) • z)

/-- A utility is locally nonsatiated, as a property of the preference it represents (p. 4), iff
every neighbourhood of every point has a point of higher utility. -/
theorem claim_1_2_utility_locallyNonsatiated [Fintype ι] {R : S → S → Prop} {u : S → ℝ}
    (hu : Represents u R) : LocallyNonsatiated R ↔
      ∀ x : S, ∀ ε > 0, ∃ y : S, dist (x : ι → ℝ) y < ε ∧ u x < u y := by
  simp only [LocallyNonsatiated, hu.strict_iff]

/-- A utility is monotonic iff `x ≫ y` implies `u x > u y`. -/
theorem claim_1_2_utility_monotonic {R : S → S → Prop} {u : S → ℝ} (hu : Represents u R) :
    MonotonicPref R ↔ ∀ x y : S, StrongLT (y : ι → ℝ) x → u y < u x := by
  simp only [MonotonicPref, hu.strict_iff]

/-- A utility is strictly monotonic iff it is strictly increasing for `>`. -/
theorem claim_1_2_utility_strictlyMonotonic {R : S → S → Prop} {u : S → ℝ}
    (hu : Represents u R) : StrictlyMonotonicPref R ↔ StrictMono u := by
  simp only [StrictlyMonotonicPref, hu.strict_iff]
  exact ⟨fun h x y hxy => h y x hxy, fun h x y hxy => h hxy⟩

/-- The preference represented by `u` is convex iff `u` is quasiconcave in the usual sense, p. 4. -/
theorem claim_1_2_utility_quasiconcave (hS : Convex ℝ S) {R : S → S → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : S => u x) R) : ConvexPref R ↔ QuasiconcaveOn ℝ S u := by
  rw [quasiconcaveOn_iff_min_le, and_iff_right hS]
  constructor
  · intro h y hy z hz a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    have hw := hS hy hz ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · simp
    rcases hb.eq_or_lt with hb | hb
    · obtain rfl : a = 1 := by linarith
      simp
    rcases le_total (u y) (u z) with hyz | hzy
    · rw [min_eq_left hyz]
      exact (hu ⟨_, hw⟩ ⟨y, hy⟩).1 (h ⟨y, hy⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ a ha (by linarith)
        ((hu _ _).2 le_rfl) ((hu _ _).2 hyz) rfl)
    · rw [min_eq_right hzy]
      exact (hu ⟨_, hw⟩ ⟨z, hz⟩).1 (h ⟨z, hz⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ a ha (by linarith)
        ((hu _ _).2 hzy) ((hu _ _).2 le_rfl) rfl)
  · intro h x y z w t h0 h1 hy hz hw
    refine (hu w x).2 (le_trans (le_min ((hu y x).1 hy) ((hu z x).1 hz)) ?_)
    simp only [hw]
    exact h y.2 z.2 h0.le (sub_pos.2 h1).le (by ring)

/-- The preference represented by `u` is strictly convex iff `u` is strictly quasiconcave, p. 4. -/
theorem claim_1_2_utility_strictQuasiconcave (hS : Convex ℝ S) {R : S → S → Prop}
    {u : (ι → ℝ) → ℝ} (hu : Represents (fun x : S => u x) R) :
    StrictlyConvexPref R ↔ StrictQuasiconcaveOn S u := by
  constructor
  · refine fun h => ⟨hS, fun y hy z hz hyz t h0 h1 => ?_⟩
    have hw := hS hy hz h0.le (sub_pos.2 h1).le (by ring)
    have hne : (⟨y, hy⟩ : S) ≠ ⟨z, hz⟩ := fun he => hyz (congrArg Subtype.val he)
    rcases le_total (u y) (u z) with hle | hle
    · rw [min_eq_left hle]
      exact hu.strict_iff.1 (h ⟨y, hy⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ t h0 h1
        ((hu _ _).2 le_rfl) ((hu _ _).2 hle) hne rfl)
    · rw [min_eq_right hle]
      exact hu.strict_iff.1 (h ⟨z, hz⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨_, hw⟩ t h0 h1
        ((hu _ _).2 hle) ((hu _ _).2 le_rfl) hne rfl)
  · intro h x y z w t h0 h1 hy hz hyz hw
    refine hu.strict_iff.2 (lt_of_le_of_lt (le_min ((hu y x).1 hy) ((hu z x).1 hz)) ?_)
    simp only [hw]
    exact h.2 y y.2 z z.2 (fun he => hyz (Subtype.ext he)) t h0 h1

/-- A concave utility represents a convex preference. -/
theorem convexPref_of_concaveOn {R : S → S → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : S => u x) R) (hc : ConcaveOn ℝ S u) : ConvexPref R :=
  (claim_1_2_utility_quasiconcave hc.1 hu).2 hc.quasiconcaveOn

/-- A strictly concave utility represents a strictly convex preference. -/
theorem strictlyConvexPref_of_strictConcaveOn {R : S → S → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : S => u x) R) (hc : StrictConcaveOn ℝ S u) :
    StrictlyConvexPref R := by
  refine (claim_1_2_utility_strictQuasiconcave hc.1 hu).2 ⟨hc.1, fun y hy z hz hyz t h0 h1 => ?_⟩
  refine lt_of_le_of_lt ?_ (hc.2 hy hz hyz h0 (sub_pos.2 h1) (by ring))
  simp only [smul_eq_mul]
  nlinarith [min_le_left (u y) (u z), min_le_right (u y) (u z)]

/-- A continuous utility represents a continuous preference. -/
theorem claim_1_2_utility_continuous [TopologicalSpace X] {u : X → ℝ} (hu : Represents u R)
    (hc : Continuous u) : ContinuousPref R := by
  intro x
  have h1 : UpperContour R x = {z | u x ≤ u z} := Set.ext fun z => hu z x
  have h2 : LowerContour R x = {z | u z ≤ u x} := Set.ext fun z => hu x z
  rw [h1, h2]
  exact ⟨isClosed_le continuous_const hc, isClosed_le hc continuous_const⟩

/-- A preference on `ℝ²₊` with every property of §1.2.1: the one with utility `√x₁ + √x₂`. -/
theorem claim_1_2_properties_instance :
    ∃ R : {x : Fin 2 → ℝ | 0 ≤ x} → {x : Fin 2 → ℝ | 0 ≤ x} → Prop,
      IsPreference R ∧ ContinuousPref R ∧ LocallyNonsatiated R ∧ MonotonicPref R ∧
        StrictlyMonotonicPref R ∧ ConvexPref R ∧ StrictlyConvexPref R := by
  let u : (Fin 2 → ℝ) → ℝ := fun x => √(x 0) + √(x 1)
  let R : {x : Fin 2 → ℝ | 0 ≤ x} → {x : Fin 2 → ℝ | 0 ≤ x} → Prop := fun x y => u y ≤ u x
  have hu : Represents (fun x : {x : Fin 2 → ℝ | 0 ≤ x} => u x) R := fun _ _ => Iff.rfl
  have hS : Convex ℝ {x : Fin 2 → ℝ | 0 ≤ x} := convex_Ici 0
  have hsm : StrictlyMonotonicPref R := by
    refine (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => ?_
    have hle : ∀ i, (x : Fin 2 → ℝ) i ≤ (y : Fin 2 → ℝ) i := hxy.le
    obtain ⟨i, hi⟩ := (Pi.lt_def.1 (show (x : Fin 2 → ℝ) < y from hxy)).2
    have h0 := Real.sqrt_le_sqrt (hle 0)
    have h1 := Real.sqrt_le_sqrt (hle 1)
    have hlt := Real.sqrt_lt_sqrt (x.2 i) hi
    change √((x : Fin 2 → ℝ) 0) + √((x : Fin 2 → ℝ) 1)
      < √((y : Fin 2 → ℝ) 0) + √((y : Fin 2 → ℝ) 1)
    fin_cases i
    · exact add_lt_add_of_lt_of_le hlt h1
    · exact add_lt_add_of_le_of_lt h0 hlt
  have hconc : StrictConcaveOn ℝ {x : Fin 2 → ℝ | 0 ≤ x} u := by
    refine ⟨hS, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hw : ∀ i, a * √(x i) + b * √(y i) ≤ √(a * x i + b * y i) := fun i =>
      Real.strictConcaveOn_sqrt.concaveOn.2 (hx i) (hy i) ha.le hb.le hab
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    have hs : a * √(x i) + b * √(y i) < √(a * x i + b * y i) :=
      Real.strictConcaveOn_sqrt.2 (hx i) (hy i) hi ha hb hab
    have h0 := hw 0
    have h1 := hw 1
    change a * (√(x 0) + √(x 1)) + b * (√(y 0) + √(y 1))
      < √(a * x 0 + b * y 0) + √(a * x 1 + b * y 1)
    fin_cases i
    · simp only [Fin.zero_eta] at hs
      linarith
    · simp only [Fin.mk_one] at hs
      linarith
  have hsc := strictlyConvexPref_of_strictConcaveOn hu hconc
  refine ⟨R, hu.isPreference, claim_1_2_utility_continuous hu ?_, ?_, hsm.monotonicPref, hsm,
    hsc.convexPref, hsc⟩
  · fun_prop
  · exact hsm.monotonicPref.locallyNonsatiated fun x y hxy hx => le_trans hx hxy

end CE.Foundations
