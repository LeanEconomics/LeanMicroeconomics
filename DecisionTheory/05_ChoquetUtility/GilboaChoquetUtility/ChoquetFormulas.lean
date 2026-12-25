/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.ChoquetIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Formulas for the Choquet integral

Gilboa, *Theory of Decision under Uncertainty*, Section 16.2 (pp. 211-213).

`IsRepresentation x E f` says that `f = (x₁, E₁; ...; xₘ, Eₘ)`: the events `E j` form a partition
(empty events are allowed) and `f = x j` on `E j`. The book's formula (23), its second form on
p. 213 and the formula with the integral of `v(f ≥ t)` are proved for every such representation
with `x₁ ≥ ... ≥ xₘ`. Formula (23) needs no sign condition on `f`; the definition by a shift for
functions with negative values therefore gives the same integral.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames MeasureTheory

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- `f = (x₁, E₁; ...; xₘ, Eₘ)` (Gilboa, p. 209): the events `E j` are disjoint and cover `S`, and
`f` takes the value `x j` on `E j`. -/
structure IsRepresentation {J : Type*} (x : J → ℝ) (E : J → Finset S) (f : S → ℝ) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (E i) (E j)
  cover : ∀ s, ∃ j, s ∈ E j
  value : ∀ j, ∀ s ∈ E j, f s = x j

/-- The union of the first `k` events of a list. -/
def firstEvents [DecidableEq S] {m : ℕ} (E : Fin m → Finset S) (k : ℕ) : Finset S :=
  (Finset.univ.filter fun i : Fin m => (i : ℕ) < k).biUnion E

omit [Fintype S] in
theorem mem_firstEvents [DecidableEq S] {m : ℕ} {E : Fin m → Finset S} {k : ℕ} {s : S} :
    s ∈ firstEvents E k ↔ ∃ i : Fin m, (i : ℕ) < k ∧ s ∈ E i := by
  simp [firstEvents]

omit [Fintype S] in
theorem firstEvents_zero [DecidableEq S] {m : ℕ} (E : Fin m → Finset S) :
    firstEvents E 0 = ∅ := by
  ext s
  simp [mem_firstEvents]

omit [Fintype S] in
theorem firstEvents_succ [DecidableEq S] {m : ℕ} (E : Fin m → Finset S) (j : Fin m) :
    firstEvents E (j + 1) = firstEvents E j ∪ E j := by
  ext s
  rw [Finset.mem_union, mem_firstEvents, mem_firstEvents]
  constructor
  · rintro ⟨i, hi, hs⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Or.inl ⟨i, h, hs⟩
    · exact Or.inr (Fin.ext h ▸ hs)
  · rintro (⟨i, hi, hs⟩ | hs)
    · exact ⟨i, hi.trans (Nat.lt_succ_self _), hs⟩
    · exact ⟨j, Nat.lt_succ_self _, hs⟩

omit [Fintype S] in
/-- For a non-increasing list the values `≥ t` are the first ones. -/
theorem exists_initial_segment {m : ℕ} {x : Fin m → ℝ} (hx : Antitone x) (t : ℝ) :
    ∃ k ≤ m, ∀ j : Fin m, t ≤ x j ↔ (j : ℕ) < k := by
  classical
  by_cases h : ∃ n, ∃ hn : n < m, ¬ t ≤ x ⟨n, hn⟩
  · obtain ⟨hk, hk'⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hk.le, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · by_contra hlt
      exact hk' (hj.trans (hx (Fin.le_def.2 (not_lt.1 hlt))))
    · by_contra hn
      exact Nat.find_min h hj ⟨j.2, hn⟩
  · refine ⟨m, le_rfl, fun j => ⟨fun _ => j.2, fun _ => ?_⟩⟩
    by_contra hn
    exact h ⟨j, j.2, hn⟩

/-- The increments of `v` along the events of a representation agree with `v` on `{f ≥ t}`. -/
theorem increments_upperLevel [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {m : ℕ} {x : Fin m → ℝ} {E : Fin m → Finset S} (h : IsRepresentation x E f)
    (hx : Antitone x) (t : ℝ) :
    ∑ j ∈ upperLevel x t, (v (firstEvents E (j + 1)) - v (firstEvents E j)) =
      v (upperLevel f t) := by
  obtain ⟨k, hk, hj⟩ := exists_initial_segment hx t
  have e1 : firstEvents E k = upperLevel f t := by
    ext s
    rw [mem_firstEvents, mem_upperLevel]
    constructor
    · rintro ⟨i, hi, hs⟩
      rw [h.value i s hs]
      exact (hj i).2 hi
    · intro hs
      obtain ⟨i, hi⟩ := h.cover s
      exact ⟨i, (hj i).1 (h.value i s hi ▸ hs), hi⟩
  have e2 : ∑ j ∈ upperLevel x t, (v (firstEvents E (j + 1)) - v (firstEvents E j)) =
      ∑ j : Fin m, (fun i : ℕ => if i < k then
        v (firstEvents E (i + 1)) - v (firstEvents E i) else 0) j := by
    rw [upperLevel, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => if_congr (hj j) rfl rfl
  have e3 : (Finset.range m).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e2, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then
      v (firstEvents E (i + 1)) - v (firstEvents E i) else 0) m, ← Finset.sum_filter, e3,
    Finset.sum_range_sub (fun i => v (firstEvents E i)), firstEvents_zero, h0, e1, sub_zero]

/-- **The second form of (23)** (Gilboa, p. 213): `∫ f dv` is the sum of
`xⱼ [v(E₁ ∪ ... ∪ Eⱼ) - v(E₁ ∪ ... ∪ Eⱼ₋₁)]` for every representation with `x₁ ≥ ... ≥ xₘ`. -/
theorem claim_16_3_increments [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {m : ℕ} {x : Fin m → ℝ} {E : Fin m → Finset S} (h : IsRepresentation x E f)
    (hx : Antitone x) :
    choquet v f = ∑ j : Fin m, x j * (v (firstEvents E (j + 1)) - v (firstEvents E j)) := by
  rw [choquet_eq_sum h0 (increments_upperLevel h0 h hx)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The next value `xⱼ₊₁` of a list, with the convention `xₘ₊₁ = 0` (Gilboa, p. 212). -/
def nextValue {m : ℕ} (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if h : (j : ℕ) + 1 < m then x ⟨j + 1, h⟩ else 0

omit [Fintype S] in
/-- Summation by parts for the two forms of (23). -/
theorem sum_by_parts {m : ℕ} (x : Fin m → ℝ) {W : ℕ → ℝ} (h0 : W 0 = 0) :
    ∑ j : Fin m, (x j - nextValue x j) * W (j + 1) = ∑ j : Fin m, x j * (W (j + 1) - W j) := by
  let a : ℕ → ℝ := fun n => if h : n < m then x ⟨n, h⟩ else 0
  have ha : ∀ j : Fin m, x j = a j := fun j => by simp [a]
  have hb : ∀ j : Fin m, nextValue x j = a (j + 1) := fun j => rfl
  have key : ∀ n, ∑ j ∈ Finset.range n, (a j - a (j + 1)) * W (j + 1) =
      ∑ j ∈ Finset.range n, a j * (W (j + 1) - W j) - a n * W n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hm : a m = 0 := by simp [a]
  have h1 := key m
  rw [hm, zero_mul, sub_zero, ← Fin.sum_univ_eq_sum_range (fun j => (a j - a (j + 1)) * W (j + 1)),
    ← Fin.sum_univ_eq_sum_range (fun j => a j * (W (j + 1) - W j))] at h1
  simp only [ha, hb]
  exact h1

/-- **Formula (23)** (Gilboa, p. 212): `∫ f dv = ∑ⱼ (xⱼ - xⱼ₊₁) v(E₁ ∪ ... ∪ Eⱼ)` with the
convention `xₘ₊₁ = 0`, for every representation of `f` with `x₁ ≥ ... ≥ xₘ`. The book states it
for `f ≥ 0`; no sign condition is needed. -/
theorem equation_23 [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {m : ℕ} {x : Fin m → ℝ} {E : Fin m → Finset S} (h : IsRepresentation x E f)
    (hx : Antitone x) :
    choquet v f = ∑ j : Fin m, (x j - nextValue x j) * v (firstEvents E (j + 1)) := by
  rw [claim_16_3_increments h0 h hx]
  exact (sum_by_parts x (W := fun k => v (firstEvents E k)) (by
    rw [firstEvents_zero, h0])).symm

/-- Every function has a representation with values in decreasing order and single states as
events (Gilboa, p. 213). -/
theorem exists_representation (f : S → ℝ) :
    ∃ (x : Fin (Fintype.card S) → ℝ) (E : Fin (Fintype.card S) → Finset S),
      IsRepresentation x E f ∧ Antitone x ∧ ∀ j, (E j).card = 1 := by
  classical
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  refine ⟨fun j => f (π j), fun j => {π j}, ⟨fun i j hij => ?_, fun s => ⟨π.symm s, by simp⟩,
    fun j s hs => by rw [Finset.mem_singleton.1 hs]⟩, hπ, fun j => Finset.card_singleton _⟩
  exact Finset.disjoint_singleton.2 fun h => hij (π.injective h)

/-- **The integral of the decumulative capacity** (Gilboa, p. 212): for `f ≥ 0`,
`∫ f dv = ∫₀^∞ v(f ≥ t) dt`. -/
theorem claim_16_2_layer {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) :
    choquet v f = ∫ t in Set.Ioi (0 : ℝ), v (upperLevel f t) := by
  obtain ⟨m, M, -, hb, -⟩ := exists_bounds f f
  have hM : ∀ s, f s ≤ max M 0 := fun s => (hb s).2.trans (le_max_left _ _)
  have e : ∫ t in Set.Ioi (0 : ℝ), v (upperLevel f t) =
      ∫ t in Set.Ioc (0 : ℝ) (max M 0), v (upperLevel f t) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun t ht => ?_
    have h1 : max M 0 < t := by
      by_contra hn
      exact ht.2 ⟨ht.1, not_lt.1 hn⟩
    have h2 : upperLevel f t = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun s hs =>
      not_lt.2 (mem_upperLevel.1 hs) ((hM s).trans_lt h1)
    rw [h2, h0]
  rw [e, choquet_eq_integral h0 hf hM, zero_mul, zero_add,
    intervalIntegral.integral_of_le (le_max_right _ _)]

/-- The function `v(f ≥ t)` is integrable on `(0, ∞)`, so the integral on the right of
`claim_16_2_layer` is not the default value (Gilboa, p. 212). -/
theorem claim_16_2_layer_integrable {v : Finset S → ℝ} (h0 : v ∅ = 0)
    (hv : ∀ A B : Finset S, A ⊆ B → v A ≤ v B) (f : S → ℝ) :
    IntegrableOn (fun t => v (upperLevel f t)) (Set.Ioi 0) := by
  obtain ⟨m, M, -, hb, -⟩ := exists_bounds f f
  have h1 := (claim_16_2_level_antitone hv f).intervalIntegrable (μ := volume) (a := 0)
    (b := max M 0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right _ _)] at h1
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have h2 : max M 0 < t := by
    by_contra hn
    exact ht.2 ⟨ht.1, not_lt.1 hn⟩
  have h3 : upperLevel f t = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun s hs =>
    not_lt.2 (mem_upperLevel.1 hs) (((hb s).2.trans (le_max_left _ _)).trans_lt h2)
  simp only [h3, h0]

/-- **Functions with negative values** (Gilboa, p. 212): the book fixes the integral of `f ≥ 0`
and puts `∫ f dv = ∫ (f + c) dv - c` for some `c > 0` with `f + c ≥ 0`. For any choice of the
constants this is `choquet v`. -/
theorem claim_16_2_negative {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1)
    (I : (S → ℝ) → ℝ) (hI : ∀ f : S → ℝ, (∀ s, 0 ≤ f s) → I f = choquet v f)
    (hs : ∀ f : S → ℝ, ∃ c > 0, (∀ s, 0 ≤ f s + c) ∧ I f = I (fun s => f s + c) - c) :
    I = choquet v := by
  funext f
  obtain ⟨c, -, hc, he⟩ := hs f
  rw [he, hI _ hc, claim_16_2_shift h0 h1]
  ring

/-! ### Additive set functions -/

/-- For an additive set function the Choquet integral is the expectation. -/
theorem choquet_probSet (p f : S → ℝ) : choquet (probSet p) f = ∑ s, p s * f s :=
  choquet_eq_sum rfl fun _ => rfl

omit [Fintype S] in
/-- The Riemann-style sum `R(f, v) = ∑ⱼ xⱼ v(Eⱼ)` of a representation (Gilboa, p. 209). -/
def riemannSum {J : Type*} [Fintype J] (v : Finset S → ℝ) (x : J → ℝ) (E : J → Finset S) : ℝ :=
  ∑ j, x j * v (E j)

/-- **Additive `v`** (Gilboa, p. 212): if `v` is additive, the Choquet integral is the
Riemann-style sum `∑ⱼ xⱼ v(Eⱼ)` of every representation of `f`, in any order. -/
theorem claim_16_2_additive [DecidableEq S] {v : Finset S → ℝ} (hv : IsAdditiveSet v)
    {f : S → ℝ} {J : Type*} [Fintype J] {x : J → ℝ} {E : J → Finset S}
    (h : IsRepresentation x E f) : choquet v f = riemannSum v x E := by
  classical
  rw [hv.eq_probSet, choquet_probSet, riemannSum]
  have hc : Finset.univ = Finset.univ.biUnion E := by
    ext s
    simpa using h.cover s
  rw [hc, Finset.sum_biUnion fun i _ j _ hij => h.disjoint i j hij]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [probSet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [h.value j s hs, mul_comm]

end Gilboa.ChoquetUtility
