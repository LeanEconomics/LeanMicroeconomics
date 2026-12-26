/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaUtilitySemiorders.Semiorders
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness of a utility with a just noticeable difference

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1,
pp. 99-101. Two utilities whose ranges are the whole real line and which represent the same
semi-order with a constant just noticeable difference agree on every whole number of steps, and
after a common normalization they differ everywhere by less than one step.

The book assumes in addition that both functions represent the indirect preference `Q`. With full
range this follows from the representation of `P` (`claim_7_4_Q_of_full_range`), so it is not
assumed. The results are proved for arbitrary positive just noticeable differences `d` and `d'`;
the book's statements are the case `d = d' = 1`.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop} {u v : X → ℝ} {d d' : ℝ}

/-- With full range, a larger utility is revealed by a third alternative. -/
theorem jnd_lt_iff (hu : JndRepresents u d P) (hs : Function.Surjective u) (x y : X) :
    0 < u x - u y ↔ ∃ z, P x z ∧ ¬ P y z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hs (u y - d)
    refine ⟨z, (hu _ _).mpr (by linarith), fun hp => ?_⟩
    linarith [(hu _ _).mp hp]
  · rintro ⟨z, h1, h2⟩
    have h1 := (hu _ _).mp h1
    have h2 := not_lt.mp fun h' => h2 ((hu _ _).mpr h')
    linarith

/-- With full range every L-representation also represents the indirect preference `Q`, so the
second hypothesis on p. 99 follows from the first. -/
theorem claim_7_4_Q_of_full_range (hu : LRepresents u P) (hs : Function.Surjective u) (x y : X) :
    IndirectPref P x y ↔ 0 < u x - u y := by
  have h := semiorder_of_jnd zero_le_one hu
  rw [indirectPref_iff_trace h.l1 (claim_7_4_trans_of_L2 h.l1 h.l2)]
  constructor
  · rintro (h' | ⟨z, h1, h2⟩)
    · exact (jnd_lt_iff hu hs x y).mpr h'
    · have h1 := (hu _ _).mp h1
      have h2 := not_lt.mp fun h' => h2 ((hu _ _).mpr h')
      linarith
  · exact fun h' => Or.inl ((jnd_lt_iff hu hs x y).mp h')

/-- With full range, a difference of exactly one step is revealed by the relation. -/
theorem jnd_eq_iff (hu : JndRepresents u d P) (hs : Function.Surjective u) (x y : X) :
    u x - u y = d ↔ ¬ P x y ∧ ∀ z, 0 < u z - u x → P z y := by
  constructor
  · intro h
    refine ⟨fun hp => ?_, fun z hz => (hu _ _).mpr (by linarith)⟩
    linarith [(hu _ _).mp hp]
  · rintro ⟨h1, h2⟩
    have h1 := not_lt.mp fun h' => h1 ((hu _ _).mpr h')
    refine h1.antisymm (not_lt.mp fun hlt => ?_)
    obtain ⟨z, hz⟩ := hs ((u x + u y + d) / 2)
    have := (hu _ _).mp (h2 z (by linarith))
    linarith

/-- Two representations of one relation, both with full range, rank all alternatives alike. -/
theorem jnd_same_order (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    0 < u x - u y ↔ 0 < v x - v y := by
  rw [jnd_lt_iff hu hsu, jnd_lt_iff hv hsv]

/-- **One step** (Gilboa, p. 99) for arbitrary just noticeable differences. -/
theorem jnd_same_step (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    u x - u y = d ↔ v x - v y = d' := by
  rw [jnd_eq_iff hu hsu, jnd_eq_iff hv hsv]
  simp only [jnd_same_order hu hv hsu hsv]

/-- The transformation between two representations: strictly increasing, onto, and carrying steps
of the first to steps of the second. The hypothesis `hφ` names the transformation, so that one
function can serve for several relations. -/
theorem jnd_transform_props (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {φ : ℝ → ℝ}
    (hφ : ∀ x, v x = φ (u x)) :
    StrictMono φ ∧ Function.Surjective φ ∧ ∀ t, φ (t + d) = φ t + d' := by
  refine ⟨fun s t hst => ?_, fun s => ?_, fun t => ?_⟩
  · obtain ⟨x, rfl⟩ := hsu s
    obtain ⟨y, rfl⟩ := hsu t
    rw [← hφ, ← hφ]
    exact sub_pos.mp ((jnd_same_order hu hv hsu hsv y x).mp (sub_pos.mpr hst))
  · obtain ⟨x, rfl⟩ := hsv s
    exact ⟨u x, (hφ x).symm⟩
  · obtain ⟨y, rfl⟩ := hsu t
    obtain ⟨x, hx⟩ := hsu (u y + d)
    rw [← hx, ← hφ, ← hφ]
    linarith [(jnd_same_step hu hv hsu hsv x y).mp (by linarith)]

/-- Two representations with full range are related by a function. -/
theorem jnd_exists_transform (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) :
    ∃ φ : ℝ → ℝ, ∀ x, v x = φ (u x) := by
  have hsu' := hsu
  choose g hg using hsu'
  refine ⟨fun t => v (g t), fun x => ?_⟩
  have h := hg (u x)
  have h1 := jnd_same_order hu hv hsu hsv x (g (u x))
  have h2 := jnd_same_order hu hv hsu hsv (g (u x)) x
  rw [h, sub_self] at h1 h2
  exact le_antisymm (sub_nonpos.mp (not_lt.mp fun h' => lt_irrefl _ (h1.mpr h')))
    (sub_nonpos.mp (not_lt.mp fun h' => lt_irrefl _ (h2.mpr h')))

/-- **The exact degree of uniqueness.** Let `u` represent `P` with step `d` and have full range.
Then `v` represents `P` with step `d'` and has full range if and only if `v = φ ∘ u` for a
strictly increasing function `φ` from the line onto itself with `φ (t + d) = φ t + d'`. -/
theorem claim_7_4_uniqueness_exact (hu : JndRepresents u d P) (hsu : Function.Surjective u)
    (v : X → ℝ) (d' : ℝ) :
    (JndRepresents v d' P ∧ Function.Surjective v) ↔
      ∃ φ : ℝ → ℝ, StrictMono φ ∧ Function.Surjective φ ∧ (∀ t, φ (t + d) = φ t + d') ∧
        ∀ x, v x = φ (u x) := by
  constructor
  · rintro ⟨hv, hsv⟩
    obtain ⟨φ, hφ⟩ := jnd_exists_transform hu hv hsu hsv
    obtain ⟨h1, h2, h3⟩ := jnd_transform_props hu hv hsu hsv hφ
    exact ⟨φ, h1, h2, h3, hφ⟩
  · rintro ⟨φ, h1, h2, h3, hφ⟩
    refine ⟨fun x y => ?_, fun s => ?_⟩
    · rw [hu x y, hφ, hφ, lt_sub_iff_add_lt', lt_sub_iff_add_lt', ← h3, h1.lt_iff_lt]
    · obtain ⟨t, rfl⟩ := h2 s
      obtain ⟨x, rfl⟩ := hsu t
      exact ⟨x, hφ x⟩

/-- The transformation carries every whole number of steps to the same number of steps. -/
theorem jnd_transform_int {φ : ℝ → ℝ} (h : ∀ t, φ (t + d) = φ t + d') (k : ℤ) (t : ℝ) :
    φ (t + k * d) = φ t + k * d' := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    have h1 := h (t + n * d)
    have h2 := ih t
    push_cast at h2 ⊢
    rw [show t + (n + 1) * d = t + n * d + d by ring, h1, h2]
    ring
  | pred n ih =>
    have h1 := h (t + (-n - 1) * d)
    have h2 := ih t
    push_cast at h2 ⊢
    rw [show t + (-n - 1) * d + d = t + -n * d by ring, h2] at h1
    linarith

/-- Whole numbers of steps are the same for two representations with full range: equality,
exceeding and falling short of `k` steps are all preserved. -/
theorem jnd_same_int (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (k : ℤ) (x y : X) :
    (u x - u y = k * d ↔ v x - v y = k * d') ∧ (k * d < u x - u y ↔ k * d' < v x - v y) ∧
      (u x - u y < k * d ↔ v x - v y < k * d') := by
  obtain ⟨φ, hφ⟩ := jnd_exists_transform hu hv hsu hsv
  obtain ⟨h1, _, h3⟩ := jnd_transform_props hu hv hsu hsv hφ
  have hk := jnd_transform_int h3 k (u y)
  rw [hφ x, hφ y]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', ← hk, h1.injective.eq_iff]
  · rw [lt_sub_iff_add_lt', lt_sub_iff_add_lt', ← hk, h1.lt_iff_lt]
  · rw [sub_lt_iff_lt_add', sub_lt_iff_lt_add', ← hk, h1.lt_iff_lt]

/-- **Differences of one** (Gilboa, p. 99): two L-representations with full range agree on which
differences are exactly one. -/
theorem claim_7_4_unique_one (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    u x - u y = 1 ↔ v x - v y = 1 :=
  jnd_same_step hu hv hsu hsv x y

/-- **Integer differences** (Gilboa, p. 100): the same for every integer. -/
theorem claim_7_4_unique_int (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (k : ℤ) (x y : X) :
    u x - u y = k ↔ v x - v y = k := by
  simpa using (jnd_same_int hu hv hsu hsv k x y).1

/-- **Differences between consecutive integers** (Gilboa, p. 100). -/
theorem claim_7_4_unique_between (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (k : ℤ) (x y : X) :
    (k < u x - u y ∧ u x - u y < k + 1) ↔ (k < v x - v y ∧ v x - v y < k + 1) := by
  have h1 := (jnd_same_int hu hv hsu hsv k x y).2.1
  have h2 := (jnd_same_int hu hv hsu hsv (k + 1) x y).2.2
  push_cast at h1 h2
  rw [mul_one] at h1 h2
  rw [h1, h2]

/-- The book's instance: a difference between three and four (Gilboa, p. 100). -/
theorem claim_7_4_three_four (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    (3 < u x - u y ∧ u x - u y < 4) ↔ (3 < v x - v y ∧ v x - v y < 4) := by
  have h := claim_7_4_unique_between hu hv hsu hsv 3 x y
  norm_num at h
  exact h

/-- Full range matters in the last claim: on two alternatives the same relation has an
L-representation with a difference between three and four and one with a difference of two. -/
theorem claim_7_4_three_four_needs_range :
    ∃ (P : Bool → Bool → Prop) (u v : Bool → ℝ), LRepresents u P ∧ LRepresents v P ∧
      (3 < u true - u false ∧ u true - u false < 4) ∧ v true - v false = 2 := by
  refine ⟨fun x y => x = true ∧ y = false, fun b => if b then 7 / 2 else 0,
    fun b => if b then 2 else 0, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> norm_num
  · intro x y
    cases x <;> cases y <;> norm_num
  · norm_num
  · norm_num

/-- Two representations with the same step `d` and full range measure every difference of utility
alike up to less than one step. -/
theorem jnd_unique_diff (hd : 0 < d) (hu : JndRepresents u d P) (hv : JndRepresents v d P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    |(u x - u y) - (v x - v y)| < d := by
  have hk := fun k => jnd_same_int hu hv hsu hsv k x y
  have h1 : ⌊(u x - u y) / d⌋ * d ≤ u x - u y := (le_div_iff₀ hd).mp (Int.floor_le _)
  have h2 : u x - u y < (⌊(u x - u y) / d⌋ + 1) * d :=
    (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  have h3 : ⌊(u x - u y) / d⌋ * d ≤ v x - v y :=
    not_lt.mp fun h => absurd ((hk _).2.2.mpr h) (not_lt.mpr h1)
  have h4 := (hk (⌊(u x - u y) / d⌋ + 1)).2.2.mp (by push_cast; exact h2)
  push_cast at h4
  rw [abs_lt]
  constructor <;> linarith

/-- **The normalization on p. 99** loses no generality: subtracting the utility of one alternative
from both functions gives them the common value zero there and keeps all hypotheses. -/
theorem claim_7_4_normalization (hu : JndRepresents u d P) (hsu : Function.Surjective u)
    (x₀ : X) : JndRepresents (fun x => u x - u x₀) d P ∧
      Function.Surjective (fun x => u x - u x₀) ∧ u x₀ - u x₀ = 0 := by
  refine ⟨fun x y => by rw [hu x y, sub_sub_sub_cancel_right], fun s => ?_, sub_self _⟩
  obtain ⟨x, hx⟩ := hsu (s + u x₀)
  exact ⟨x, by linarith⟩

/-- **The bound on p. 100**: two L-representations with full range that agree at one alternative
differ everywhere by less than one. -/
theorem claim_7_4_unique_bound (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {x₀ : X} (h0 : u x₀ = v x₀)
    (x : X) : |u x - v x| < 1 := by
  have h := jnd_unique_diff one_pos hu hv hsu hsv x x₀
  rwa [h0, sub_sub_sub_cancel_right] at h

/-- **The bound on p. 101** for a just noticeable difference `d > 0`: the supremum of the
differences of two normalized representations is at most `d`. -/
theorem claim_7_4_sup_bound (hd : 0 < d) (hu : JndRepresents u d P) (hv : JndRepresents v d P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {x₀ : X} (h0 : u x₀ = v x₀) :
    (∀ x, |u x - v x| < d) ∧ ⨆ x, |u x - v x| ≤ d := by
  have h : ∀ x, |u x - v x| < d := fun x => by
    have h := jnd_unique_diff hd hu hv hsu hsv x x₀
    rwa [h0, sub_sub_sub_cancel_right] at h
  have : Nonempty X := ⟨x₀⟩
  exact ⟨h, ciSup_le fun x => (h x).le⟩

/-- **The case of a zero just noticeable difference** (Gilboa, p. 101): the utility is only
ordinal. Every strictly increasing transformation of a representation is one again, and two
normalized representations with full range can be arbitrarily far apart. -/
theorem claim_7_4_zero_jnd :
    (∀ (X : Type) (P : X → X → Prop) (u : X → ℝ) (φ : ℝ → ℝ), JndRepresents u 0 P →
      StrictMono φ → JndRepresents (fun x => φ (u x)) 0 P) ∧
    ∃ (P : ℝ → ℝ → Prop) (u v : ℝ → ℝ), JndRepresents u 0 P ∧ JndRepresents v 0 P ∧
      Function.Surjective u ∧ Function.Surjective v ∧ u 0 = 0 ∧ v 0 = 0 ∧
        ∀ B : ℝ, ∃ x, B < |u x - v x| := by
  refine ⟨fun X P u φ hu hφ x y => ?_, fun x y => y < x, fun x => x, fun x => 2 * x, ?_, ?_,
    fun s => ⟨s, rfl⟩, fun s => ⟨s / 2, by ring⟩, rfl, by simp, fun B => ⟨|B| + 1, ?_⟩⟩
  · rw [hu x y, sub_pos, sub_pos, hφ.lt_iff_lt]
  · intro x y
    exact sub_pos.symm
  · intro x y
    constructor <;> intro h <;> linarith
  · rw [show |B| + 1 - 2 * (|B| + 1) = -(|B| + 1) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith [le_abs_self B]

/-- Repeating a function on the unit interval with a shift by one at each integer. -/
noncomputable def periodicExtension (ψ : ℝ → ℝ) (t : ℝ) : ℝ := ⌊t⌋ + ψ (Int.fract t)

/-- The periodic extension of an increasing continuous function of the unit interval onto itself
is strictly increasing, onto, commutes with the shift, and extends the given function. -/
theorem periodicExtension_props {ψ : ℝ → ℝ} (hm : StrictMonoOn ψ (Set.Icc 0 1))
    (hc : ContinuousOn ψ (Set.Icc 0 1)) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) :
    StrictMono (periodicExtension ψ) ∧ Function.Surjective (periodicExtension ψ) ∧
      (∀ t, periodicExtension ψ (t + 1) = periodicExtension ψ t + 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, periodicExtension ψ t = ψ t := by
  have hmem : ∀ t : ℝ, Int.fract t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hlo : ∀ t : ℝ, 0 ≤ ψ (Int.fract t) := fun t => by
    rw [← h0]
    exact hm.monotoneOn ⟨le_rfl, zero_le_one⟩ (hmem t) (Int.fract_nonneg t)
  have hhi : ∀ t : ℝ, ψ (Int.fract t) < 1 := fun t => by
    rw [← h1]
    exact hm (hmem t) ⟨zero_le_one, le_rfl⟩ (Int.fract_lt_one t)
  refine ⟨fun s t hst => ?_, fun s => ?_, fun t => ?_, fun t ht => ?_⟩
  · unfold periodicExtension
    rcases (Int.floor_mono hst.le).lt_or_eq with h | h
    · have h' : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
      linarith [hhi s, hlo t]
    · rw [h]
      have hf : Int.fract s < Int.fract t := by
        unfold Int.fract
        rw [h]
        linarith
      linarith [hm (hmem s) (hmem t) hf]
  · obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc zero_le_one hc
      (show Int.fract s ∈ Set.Icc (ψ 0) (ψ 1) by rw [h0, h1]; exact hmem s)
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => by
      rw [h, h1] at hrs
      exact absurd hrs (Int.fract_lt_one s).ne'
    refine ⟨⌊s⌋ + r, ?_⟩
    unfold periodicExtension
    rw [Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hr.1, hr1⟩,
      Int.fract_eq_self.mpr ⟨hr.1, hr1⟩, hrs, add_zero]
    exact Int.floor_add_fract s
  · unfold periodicExtension
    rw [Int.floor_add_one, Int.fract_add_one]
    push_cast
    ring
  · unfold periodicExtension
    rcases ht.2.lt_or_eq with h | rfl
    · rw [Int.floor_eq_zero_iff.mpr ⟨ht.1, h⟩, Int.fract_eq_self.mpr ⟨ht.1, h⟩]
      simp
    · simp [h0, h1]

/-- **Freedom within one step** (Gilboa, p. 99). An L-representation with full range can be changed
on the alternatives with utility between zero and one by any increasing continuous function of
the unit interval onto itself: some other L-representation with full range has these values, and
it is normalized where the first one is. -/
theorem claim_7_4_free_on_unit (hu : LRepresents u P) (hsu : Function.Surjective u) {ψ : ℝ → ℝ}
    (hm : StrictMonoOn ψ (Set.Icc 0 1)) (hc : ContinuousOn ψ (Set.Icc 0 1)) (h0 : ψ 0 = 0)
    (h1 : ψ 1 = 1) : ∃ v : X → ℝ, LRepresents v P ∧ Function.Surjective v ∧
      ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 → v x = ψ (u x) := by
  obtain ⟨h2, h3, h4, h5⟩ := periodicExtension_props hm hc h0 h1
  have h := (claim_7_4_uniqueness_exact hu hsu (fun x => periodicExtension ψ (u x)) 1).mpr
    ⟨_, h2, h3, h4, fun _ => rfl⟩
  exact ⟨_, h.1, h.2, fun x hx => h5 _ hx⟩

/-- A single just noticeable difference therefore does not determine the utility: two normalized
L-representations with full range of one semi-order can differ. -/
theorem claim_7_4_one_jnd_not_unique :
    ∃ (P : ℝ → ℝ → Prop) (u v : ℝ → ℝ), LRepresents u P ∧ LRepresents v P ∧
      Function.Surjective u ∧ Function.Surjective v ∧ u 0 = 0 ∧ v 0 = 0 ∧ u ≠ v := by
  have hu : LRepresents (fun x : ℝ => x) (fun x y => 1 < x - y) := fun _ _ => Iff.rfl
  have hs : Function.Surjective fun x : ℝ => x := fun s => ⟨s, rfl⟩
  obtain ⟨v, h1, h2, h3⟩ := claim_7_4_free_on_unit hu hs (ψ := fun t => t ^ 2)
    (fun s hs t _ hst => pow_lt_pow_left₀ hst hs.1 two_ne_zero) (by fun_prop) (by norm_num)
    (by norm_num)
  refine ⟨_, _, v, hu, h1, hs, h2, rfl, ?_, fun he => ?_⟩
  · rw [h3 0 ⟨le_rfl, zero_le_one⟩]
    norm_num
  · have := h3 (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← congrFun he (1 / 2)] at this
    norm_num at this

/-- `n` successive strict preferences lead from `x` down to `y`. -/
def PrefSteps (P : X → X → Prop) : ℕ → X → X → Prop
  | 0 => fun x y => x = y
  | n + 1 => Relation.Comp P (PrefSteps P n)

/-- Under any L-representation, `n + 1` successive strict preferences add up to a difference of
utility above `n + 1`. -/
theorem prefSteps_lt (hu : LRepresents u P) (n : ℕ) :
    ∀ x y, PrefSteps P (n + 1) x y → (n : ℝ) + 1 < u x - u y := by
  induction n with
  | zero =>
    rintro x y ⟨z, h, rfl⟩
    simpa using (hu _ _).mp h
  | succ n ih =>
    rintro x y ⟨z, h, h'⟩
    have h1 := (hu _ _).mp h
    have h2 := ih z y h'
    push_cast
    linarith

/-- **Counting steps** (Gilboa, pp. 100-101). If the utility takes every value between those of
`y` and `x`, then `n + 1` successive strict preferences lead from `x` to `y` exactly when the
difference of utility exceeds `n + 1`. The left side uses only the relation. -/
theorem claim_7_4_count_steps (hu : LRepresents u P) (n : ℕ) :
    ∀ x y, (∀ t, u y ≤ t → t ≤ u x → ∃ z, u z = t) →
      (PrefSteps P (n + 1) x y ↔ (n : ℝ) + 1 < u x - u y) := by
  induction n with
  | zero =>
    intro x y _
    refine ⟨prefSteps_lt hu 0 x y, fun h => ⟨y, (hu _ _).mpr (by simpa using h), rfl⟩⟩
  | succ n ih =>
    intro x y hr
    refine ⟨prefSteps_lt hu (n + 1) x y, fun h => ?_⟩
    push_cast at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨z, hz⟩ := hr ((u x - 1 + (u y + n + 1)) / 2) (by linarith) (by linarith)
    refine ⟨z, (hu _ _).mpr (by linarith), (ih z y fun t h1 h2 => ?_).mpr (by linarith)⟩
    exact hr t h1 (by linarith)

end Gilboa.UtilitySemiorders
