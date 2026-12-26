/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Instances.CantorSet

/-!
# The canonical state space and the unit interval

Gilboa, pp. 24-26. A state of the world is a sequence of truth values, a point of `ℕ → Bool`. Read
as a binary expansion it is a point of `[0, 1]`. This module proves

* that there are at most a continuum of states (p. 24);
* that the only failure of injectivity is the pair of expansions of a binary rational, so it affects
  countably many points, and that the map into the Cantor set is a bijection (p. 24);
* that the sets `A_p` of numbers with a limit frequency `p` of ones are disjoint for different `p`,
  except that `A_0` and `A_1` meet (p. 26, corrected).
-/

namespace Gilboa.StatesEvidence

open Filter Topology

/-- The real number `1` or `0` recorded by a truth value. -/
def bitReal (b : Bool) : ℝ := if b then 1 else 0

/-- The point of `[0, 1]` whose binary expansion is the sequence `ω`. -/
noncomputable def binaryValue (ω : ℕ → Bool) : ℝ :=
  Real.ofDigits (fun i ↦ if ω i then (1 : Fin 2) else 0)

/-- The value of the first `n` binary digits of `ω`. -/
noncomputable def prefixValue (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹

/-- The sequence `ω` with its first `n` terms removed. -/
def dropFirst (ω : ℕ → Bool) (n : ℕ) : ℕ → Bool := fun i ↦ ω (i + n)

theorem bitReal_nonneg (b : Bool) : 0 ≤ bitReal b := by cases b <;> simp [bitReal]

theorem bitReal_le_one (b : Bool) : bitReal b ≤ 1 := by cases b <;> simp [bitReal]

theorem binaryValue_term (ω : ℕ → Bool) (i : ℕ) :
    Real.ofDigitsTerm (fun i ↦ if ω i then (1 : Fin 2) else 0) i =
      bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹ := by
  cases h : ω i <;> simp [Real.ofDigitsTerm, bitReal, h]

/-- `binaryValue` is the sum `∑ xᵢ / 2ⁱ` of the book (with positions counted from zero). -/
theorem binaryValue_eq_tsum (ω : ℕ → Bool) :
    binaryValue ω = ∑' i, bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹ := by
  rw [binaryValue, Real.ofDigits]
  exact tsum_congr (binaryValue_term ω)

theorem binaryValue_summable (ω : ℕ → Bool) :
    Summable fun i ↦ bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹ :=
  (Real.summable_ofDigitsTerm (digits := fun i ↦ if ω i then (1 : Fin 2) else 0)).congr
    (binaryValue_term ω)

theorem binaryValue_nonneg (ω : ℕ → Bool) : 0 ≤ binaryValue ω := Real.ofDigits_nonneg _

theorem binaryValue_le_one (ω : ℕ → Bool) : binaryValue ω ≤ 1 := Real.ofDigits_le_one _

theorem binaryValue_mem (ω : ℕ → Bool) : binaryValue ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binaryValue_nonneg ω, binaryValue_le_one ω⟩

theorem continuous_binaryValue : Continuous binaryValue := by
  refine Real.continuous_ofDigits.comp (continuous_pi fun i ↦ ?_)
  exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : Fin 2) else 0)).comp
    (continuous_apply i)

theorem binaryValue_split (ω : ℕ → Bool) (n : ℕ) :
    binaryValue ω = prefixValue ω n + ((2 : ℝ) ^ n)⁻¹ * binaryValue (dropFirst ω n) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ if ω i then (1 : Fin 2) else 0) n
  rw [Finset.sum_congr rfl fun i _ ↦ binaryValue_term ω i] at h
  simp only [Nat.cast_ofNat] at h
  exact h

theorem binaryValue_true : binaryValue (fun _ ↦ true) = 1 := by
  have h := Real.ofDigits_const_last_eq_one' (b := 2) (by norm_num)
  simpa [binaryValue] using h

theorem binaryValue_eq_zero_iff (ω : ℕ → Bool) : binaryValue ω = 0 ↔ ∀ i, ω i = false := by
  rw [binaryValue_eq_tsum, ← (binaryValue_summable ω).hasSum_iff,
    hasSum_zero_iff_of_nonneg fun i ↦ mul_nonneg (bitReal_nonneg _) (by positivity), funext_iff]
  refine forall_congr' fun i ↦ ?_
  cases ω i <;> simp [bitReal]

theorem binaryValue_not (ω : ℕ → Bool) :
    binaryValue ω + binaryValue (fun i ↦ !ω i) = 1 := by
  rw [← binaryValue_true, binaryValue_eq_tsum, binaryValue_eq_tsum, binaryValue_eq_tsum,
    ← (binaryValue_summable ω).tsum_add (binaryValue_summable _)]
  refine tsum_congr fun i ↦ ?_
  cases ω i <;> simp [bitReal]

theorem binaryValue_eq_one_iff (ω : ℕ → Bool) : binaryValue ω = 1 ↔ ∀ i, ω i = true := by
  have h := binaryValue_not ω
  have h0 := binaryValue_eq_zero_iff (fun i ↦ !ω i)
  simp only [Bool.not_eq_false'] at h0
  rw [← h0]
  constructor <;> intro _ <;> linarith

/-- If two sequences agree before position `n`, differ there, and have the same value, then the one
with a `1` at `n` continues with zeros only and the other with ones only. -/
theorem binaryValue_eq_at_first_difference {ω η : ℕ → Bool} {n : ℕ} (hlt : ∀ i < n, ω i = η i)
    (hω : ω n = true) (hη : η n = false) (h : binaryValue ω = binaryValue η) :
    (∀ i, n < i → ω i = false) ∧ ∀ i, n < i → η i = true := by
  have hp : prefixValue ω n = prefixValue η n :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hlt i (Finset.mem_range.1 hi)]
  rw [binaryValue_split ω (n + 1), binaryValue_split η (n + 1), prefixValue, prefixValue,
    Finset.sum_range_succ, Finset.sum_range_succ, ← prefixValue, ← prefixValue, hp, hω, hη] at h
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have h1 : 1 + binaryValue (dropFirst ω (n + 1)) = binaryValue (dropFirst η (n + 1)) := by
    refine mul_left_cancel₀ hpos.ne' ?_
    simp only [bitReal, ite_true, Bool.false_eq_true, ite_false] at h
    linarith
  have hω0 := binaryValue_nonneg (dropFirst ω (n + 1))
  have hη1 := binaryValue_le_one (dropFirst η (n + 1))
  have h2 := (binaryValue_eq_zero_iff _).1 (show binaryValue (dropFirst ω (n + 1)) = 0 by linarith)
  have h3 := (binaryValue_eq_one_iff _).1 (show binaryValue (dropFirst η (n + 1)) = 1 by linarith)
  constructor
  · intro i hi
    have := h2 (i - (n + 1))
    rwa [dropFirst, Nat.sub_add_cancel hi] at this
  · intro i hi
    have := h3 (i - (n + 1))
    rwa [dropFirst, Nat.sub_add_cancel hi] at this

/-- **Two expansions** (Gilboa, p. 24). Two different sequences with the same value agree up to some
position `n`, where one has `1` followed by zeros and the other `0` followed by ones. -/
theorem claim_4_1_1_two_expansions {ω η : ℕ → Bool} (hne : ω ≠ η)
    (h : binaryValue ω = binaryValue η) :
    ∃ n, (∀ i < n, ω i = η i) ∧
      ((ω n = true ∧ η n = false ∧ (∀ i, n < i → ω i = false) ∧ ∀ i, n < i → η i = true) ∨
        (η n = true ∧ ω n = false ∧ (∀ i, n < i → η i = false) ∧ ∀ i, n < i → ω i = true)) := by
  classical
  have hex : ∃ n, ω n ≠ η n := Function.ne_iff.1 hne
  refine ⟨Nat.find hex, fun i hi ↦ not_not.1 (Nat.find_min hex hi), ?_⟩
  have hlt : ∀ i < Nat.find hex, ω i = η i := fun i hi ↦ not_not.1 (Nat.find_min hex hi)
  have hn := Nat.find_spec hex
  cases h1 : ω (Nat.find hex) <;> cases h2 : η (Nat.find hex)
  · exact absurd (h1.trans h2.symm) hn
  · right
    obtain ⟨h3, h4⟩ := binaryValue_eq_at_first_difference (fun i hi ↦ (hlt i hi).symm) h2 h1 h.symm
    exact ⟨rfl, rfl, h3, h4⟩
  · left
    obtain ⟨h3, h4⟩ := binaryValue_eq_at_first_difference hlt h1 h2 h
    exact ⟨rfl, rfl, h3, h4⟩
  · exact absurd (h1.trans h2.symm) hn

/-- **One half has two expansions** (Gilboa, p. 24): `0.0111... = 0.1000... = 1 / 2`. -/
theorem claim_4_1_1_one_half :
    binaryValue (fun i ↦ decide (i = 0)) = 1 / 2 ∧
      binaryValue (fun i ↦ decide (i ≠ 0)) = 1 / 2 := by
  have h1 : binaryValue (fun i ↦ decide (i = 0)) = 1 / 2 := by
    rw [binaryValue_split _ 1, (binaryValue_eq_zero_iff _).2 (by simp [dropFirst])]
    simp [prefixValue, bitReal]
  refine ⟨h1, ?_⟩
  have h := binaryValue_not (fun i ↦ decide (i = 0))
  rw [h1] at h
  simp only [← decide_not] at h
  linarith

/-- The sequences that are constant from some position on. -/
def eventuallyConstant : Set (ℕ → Bool) := {ω | ∃ n b, ∀ i, n ≤ i → ω i = b}

theorem eventuallyConstant_countable : eventuallyConstant.Countable := by
  let f : (List Bool × Bool) → ℕ → Bool := fun p i ↦ p.1.getD i p.2
  refine (Set.countable_range f).mono ?_
  rintro ω ⟨n, b, h⟩
  refine ⟨((List.range n).map ω, b), funext fun i ↦ ?_⟩
  by_cases hi : i < n
  · simp [f, List.getD, hi]
  · simp [f, List.getD, hi, h i (not_lt.1 hi)]

/-- **Countably many glitches** (Gilboa, p. 24). The binary value is injective off the countable set
of eventually constant sequences: a sequence that shares its value is eventually constant. -/
theorem claim_4_1_1_injective_off_countable :
    eventuallyConstant.Countable ∧
      ∀ ω η, ω ∉ eventuallyConstant → binaryValue ω = binaryValue η → ω = η := by
  refine ⟨eventuallyConstant_countable, fun ω η hω h ↦ ?_⟩
  by_contra hne
  obtain ⟨n, -, h | h⟩ := claim_4_1_1_two_expansions hne h
  · exact hω ⟨n + 1, false, fun i hi ↦ h.2.2.1 i hi⟩
  · exact hω ⟨n + 1, true, fun i hi ↦ h.2.2.2 i hi⟩

/-- **Every point of the interval is reached** (Gilboa, p. 24): each number in `[0, 1]` has a binary
expansion. -/
theorem claim_4_1_1_range : Set.range binaryValue = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 binaryValue_mem) fun x hx ↦ ?_
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hx
  refine ⟨fun i ↦ decide (d i = 1), ?_⟩
  rw [← hd, binaryValue]
  congr 1
  funext i
  have h : ∀ a : Fin 2, (if decide (a = 1) = true then (1 : Fin 2) else 0) = a := by decide
  exact h (d i)

/-- **The Cantor set** (Gilboa, p. 24). Replacing ones by twos and reading the result in base three
is a bijection from the sequences onto the Cantor set, so no two states are confused. -/
theorem claim_4_1_1_cantor :
    Function.Injective (fun ω : ℕ → Bool ↦ Real.ofDigits (fun i ↦ cond (ω i) (2 : Fin 3) 0)) ∧
      Set.range (fun ω : ℕ → Bool ↦ Real.ofDigits (fun i ↦ cond (ω i) (2 : Fin 3) 0)) =
        cantorSet := by
  constructor
  · intro ω η h
    exact cantorSetEquivNatToBool.symm.injective (Subtype.ext h)
  · ext x
    constructor
    · rintro ⟨ω, rfl⟩
      exact ofDigits_bool_to_fin_three_mem_cantorSet ω
    · intro hx
      refine ⟨cantorSetEquivNatToBool ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩)

/-- **At most a continuum of states** (Gilboa, p. 24). The logically consistent assignments of truth
values to countably many propositions, whatever consistency means, are at most a continuum; if every
assignment is consistent there are exactly a continuum. -/
theorem claim_4_1_1_continuum :
    (∀ consistent : Set (ℕ → Bool), Cardinal.mk consistent ≤ Cardinal.continuum) ∧
      Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
  have h : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  exact ⟨fun consistent ↦ (Cardinal.mk_set_le consistent).trans_eq h, h⟩

/-- The sequence `ω` has limit frequency `p` of ones. -/
def HasFrequency (ω : ℕ → Bool) (p : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, bitReal (ω i)) / n) atTop (𝓝 p)

/-- The set `A_p` of the numbers in `[0, 1]` that have a binary expansion with limit frequency `p`
of ones (Gilboa, p. 26). -/
def frequencySet (p : ℝ) : Set ℝ := {x | ∃ ω, HasFrequency ω p ∧ binaryValue ω = x}

theorem HasFrequency.unique {ω : ℕ → Bool} {p q : ℝ} (hp : HasFrequency ω p)
    (hq : HasFrequency ω q) : p = q := tendsto_nhds_unique hp hq

/-- Changing finitely many terms does not change the limit frequency. -/
theorem HasFrequency.congr_of_eventually {ω η : ℕ → Bool} {p : ℝ} (hω : HasFrequency ω p) {n : ℕ}
    (h : ∀ i, n ≤ i → ω i = η i) : HasFrequency η p := by
  have hdiff : ∀ m, n ≤ m → ∑ i ∈ Finset.range m, bitReal (η i) =
      ∑ i ∈ Finset.range m, bitReal (ω i) +
        (∑ i ∈ Finset.range n, bitReal (η i) - ∑ i ∈ Finset.range n, bitReal (ω i)) := by
    intro m hm
    have h1 : ∑ i ∈ Finset.Ico n m, bitReal (η i) = ∑ i ∈ Finset.Ico n m, bitReal (ω i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_Ico.1 hi).1]
    rw [← Finset.sum_range_add_sum_Ico _ hm, ← Finset.sum_range_add_sum_Ico _ hm, h1]
    ring
  have h0 := hω.add ((tendsto_const_nhds (x := ∑ i ∈ Finset.range n, bitReal (η i) -
    ∑ i ∈ Finset.range n, bitReal (ω i))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [hdiff m hm, add_div]

theorem hasFrequency_const (b : Bool) : HasFrequency (fun _ ↦ b) (bitReal b) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp [this]

theorem hasFrequency_of_eventually_const {ω : ℕ → Bool} {n : ℕ} {b : Bool}
    (h : ∀ i, n < i → ω i = b) : HasFrequency ω (bitReal b) :=
  (hasFrequency_const b).congr_of_eventually (n := n + 1) fun i hi ↦ (h i hi).symm

/-- On sequences the sets are disjoint for all `p ≠ q` (Gilboa, p. 26). -/
theorem claim_4_1_2_disjoint_sequences {p q : ℝ} (hpq : p ≠ q) :
    Disjoint {ω | HasFrequency ω p} {ω | HasFrequency ω q} :=
  Set.disjoint_left.2 fun _ hp hq ↦ hpq (hp.unique hq)

/-- **Disjoint frequency sets** (Gilboa, p. 26), corrected. As subsets of `[0, 1]` the sets `A_p`
and `A_q` with `p ≠ q` are disjoint unless `p` and `q` are `0` and `1`. -/
theorem claim_4_1_2_disjoint {p q : ℝ} (hpq : p ≠ q) (h : ¬ (p = 0 ∧ q = 1))
    (h' : ¬ (p = 1 ∧ q = 0)) : Disjoint (frequencySet p) (frequencySet q) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨ω, hω, rfl⟩ ⟨η, hη, hηω⟩
  have hne : ω ≠ η := by
    rintro rfl
    exact hpq (hω.unique hη)
  obtain ⟨n, -, hc | hc⟩ := claim_4_1_1_two_expansions hne hηω.symm
  · refine h ⟨?_, ?_⟩
    · simpa [bitReal] using hω.unique (hasFrequency_of_eventually_const hc.2.2.1)
    · simpa [bitReal] using hη.unique (hasFrequency_of_eventually_const hc.2.2.2)
  · refine h' ⟨?_, ?_⟩
    · simpa [bitReal] using hω.unique (hasFrequency_of_eventually_const hc.2.2.2)
    · simpa [bitReal] using hη.unique (hasFrequency_of_eventually_const hc.2.2.1)

/-- **What `A_0` and `A_1` share** (Gilboa, p. 26). Their intersection consists of the numbers with
two binary expansions. -/
theorem claim_4_1_2_zero_inter_one :
    frequencySet 0 ∩ frequencySet 1 =
      {x | ∃ ω η, ω ≠ η ∧ binaryValue ω = x ∧ binaryValue η = x} := by
  ext x
  constructor
  · rintro ⟨⟨ω, hω, h1⟩, η, hη, h2⟩
    refine ⟨ω, η, ?_, h1, h2⟩
    rintro rfl
    exact zero_ne_one (hω.unique hη)
  · rintro ⟨ω, η, hne, rfl, h⟩
    obtain ⟨n, -, hc | hc⟩ := claim_4_1_1_two_expansions hne h.symm
    · exact ⟨⟨ω, hasFrequency_of_eventually_const hc.2.2.1, rfl⟩,
        η, hasFrequency_of_eventually_const hc.2.2.2, h⟩
    · exact ⟨⟨η, hasFrequency_of_eventually_const hc.2.2.1, h⟩,
        ω, hasFrequency_of_eventually_const hc.2.2.2, rfl⟩

/-- **The printed claim is false at the end points** (Gilboa, p. 26). `A_p ∩ A_q = ∅` fails for
`p = 0` and `q = 1`: the number one half is in both sets. -/
theorem claim_4_1_2_disjoint_printed_false :
    ¬ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1, p ≠ q →
      frequencySet p ∩ frequencySet q = ∅ := by
  intro h
  have h0 := h 0 (by simp) 1 (by simp) zero_ne_one
  rw [claim_4_1_2_zero_inter_one] at h0
  have : (1 / 2 : ℝ) ∈ {x | ∃ ω η, ω ≠ η ∧ binaryValue ω = x ∧ binaryValue η = x} := by
    refine ⟨_, _, ?_, claim_4_1_1_one_half.1, claim_4_1_1_one_half.2⟩
    intro h1
    simpa using congrFun h1 0
  rw [h0] at this
  exact this

end Gilboa.StatesEvidence
