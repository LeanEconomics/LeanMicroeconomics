/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.SavageRepresentation

/-!
# The steps of the book's outline of Savage's proof

Gilboa, Section 11.7, pp. 159-160. For a qualitative probability on all subsets of `S` that
satisfies P6:

* every event splits into two equivalent parts;
* for every `n`, `S` has a partition into `2 ^ n` equivalent events;
* unions of equally many cells of such a partition are equivalent (this uses Cancellation only);
* a representing probability gives a union of `k` cells the probability `k / 2 ^ n`;
* for `S ≻ B` there is exactly one `k` with `A₁ ∪ ... ∪ A_{k+1} ≻ B ≿ A₁ ∪ ... ∪ A_k`, and then
  `(k + 1) / 2 ^ n > μ B ≥ k / 2 ^ n`;
* exactly one number satisfies these inequalities for all `n`.

The first two are deduced from the representation theorem, which `SavageRepresentation` proves
without them.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory Filter Topology

variable {S : Type*} {r : Set S → Set S → Prop}

/-- **Equivalent halves** (Gilboa, p. 159): under P6 every event `A` has a part `B` with
`B ∼ A \ B`. -/
theorem claim_11_7_equivalent_halves (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    (A : Set S) : ∃ B ⊆ A, IndiffPart r B (A \ B) := by
  obtain ⟨μ, ⟨hμ, hr⟩, hn, -⟩ := claim_11_7_representation h hs
  have h0 := hμ.nonneg A (Set.mem_univ _)
  obtain ⟨B, -, hB, he⟩ := hn.exists_part hμ isSetAlgebra_univ (Set.mem_univ A)
    (t := μ A / 2) (by linarith) (by linarith)
  have h1 := hμ.sdiff isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ B) hB
  refine ⟨B, hB, ?_, ?_⟩ <;> rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _)] <;> linarith

/-- **Partitions into equivalent events**: under P6, for every `m ≥ 1`, `S` has a partition into `m`
equivalent events. -/
theorem claim_11_7_equivalent_partition (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    {m : ℕ} (hm : 0 < m) :
    ∃ P : Fin m → Set S, IsEventPartition P ∧ ∀ i j, IndiffPart r (P i) (P j) := by
  obtain ⟨μ, ⟨hμ, hr⟩, hn, -⟩ := claim_11_7_representation h hs
  obtain ⟨P, -, hP, hw⟩ := hn.exists_uniform_partition hμ isSetAlgebra_univ hm
  refine ⟨P, hP, fun i j => ⟨?_, ?_⟩⟩ <;>
    rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _), hw, hw]

/-- The partitions `Π_n` into `2 ^ n` equivalent events (Gilboa, p. 159). -/
theorem claim_11_7_dyadic_partition (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    (n : ℕ) : ∃ P : Fin (2 ^ n) → Set S, IsEventPartition P ∧ ∀ i j, IndiffPart r (P i) (P j) :=
  claim_11_7_equivalent_partition h hs (by positivity)

/-- The union of the cells with indices in `I`. -/
def cellUnion {m : ℕ} (P : Fin m → Set S) (I : Finset (Fin m)) : Set S := ⋃ i ∈ I, P i

/-- The union of the first `k` cells. -/
def initialUnion {m : ℕ} (P : Fin m → Set S) (k : ℕ) : Set S :=
  cellUnion P (Finset.univ.filter (·.val < k))

theorem cellUnion_insert {m : ℕ} (P : Fin m → Set S) (I : Finset (Fin m)) (a : Fin m) :
    cellUnion P (insert a I) = P a ∪ cellUnion P I := Finset.set_biUnion_insert a I P

theorem disjoint_cellUnion {m : ℕ} {P : Fin m → Set S} (hP : IsEventPartition P)
    {I : Finset (Fin m)} {a : Fin m} (ha : a ∉ I) : Disjoint (P a) (cellUnion P I) := by
  unfold cellUnion
  rw [Set.disjoint_iUnion₂_right]
  exact fun i hi => hP.disjoint fun h0 => ha (h0 ▸ hi)

/-- More cells are at least as likely, for every qualitative probability. -/
theorem cellUnion_ge_of_card_le (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) (I : Finset (Fin m)) :
    ∀ J : Finset (Fin m), I.card ≤ J.card → r (cellUnion P J) (cellUnion P I) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro J _
    have : cellUnion P ∅ = ∅ := by simp [cellUnion]
    rw [this]
    exact h.nonneg _ (Set.mem_univ _)
  | insert a I ha ih =>
    intro J hJ
    rw [Finset.card_insert_of_notMem ha] at hJ
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
    have h1 := ih (J.erase b) (by rw [Finset.card_erase_of_mem hb]; omega)
    rw [← Finset.insert_erase hb, cellUnion_insert, cellUnion_insert]
    exact h.add (he b a).1 h1 (disjoint_cellUnion hP (Finset.notMem_erase b J))

/-- **Unions of equally many cells are equivalent** (Gilboa, p. 159). This holds for every
qualitative probability and every partition into equivalent events; it needs Cancellation (P2) but
not P6. -/
theorem claim_11_7_equal_unions (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) {I J : Finset (Fin m)}
    (hIJ : I.card = J.card) : IndiffPart r (cellUnion P I) (cellUnion P J) :=
  ⟨cellUnion_ge_of_card_le h hP he J I hIJ.ge, cellUnion_ge_of_card_le h hP he I J hIJ.le⟩

/-- More cells are strictly more likely. -/
theorem cellUnion_strict_of_card_lt (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) {I J : Finset (Fin m)}
    (hIJ : I.card < J.card) : StrictPart r (cellUnion P J) (cellUnion P I) := by
  classical
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
  have h1 := cellUnion_ge_of_card_le h hP he I (J.erase b)
    (by rw [Finset.card_erase_of_mem hb]; omega)
  have h2 : ¬ r ∅ (P b) := by
    intro h0
    have := h.null_iUnion P fun i => h.tr h0 (he b i).1
    rw [hP.iUnion_eq] at this
    exact h.not_null_univ this
  have h3 := h.strict_add h2 h1 (disjoint_cellUnion hP (Finset.notMem_erase b J))
  rw [Set.empty_union, ← cellUnion_insert, Finset.insert_erase hb] at h3
  exact h.strict_iff.2 h3

/-- **Forced probabilities** (Gilboa, p. 159): a finitely additive probability that represents the
relation gives a union of `k` of `m` equivalent cells the probability `k / m`. -/
theorem claim_11_7_cell_probability {m : ℕ} {P : Fin m → Set S} (hP : IsEventPartition P)
    (he : ∀ i j, IndiffPart r (P i) (P j)) {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (ha : AlmostAgrees Set.univ r μ) (I : Finset (Fin m)) :
    μ (cellUnion P I) = I.card / m := by
  have heq : ∀ i j, μ (P i) = μ (P j) := fun i j => le_antisymm
    (ha _ (Set.mem_univ _) _ (Set.mem_univ _) (he j i).1)
    (ha _ (Set.mem_univ _) _ (Set.mem_univ _) (he i j).1)
  have h1 := hμ.iUnion isSetAlgebra_univ P (fun _ => Set.mem_univ _) hP.disjoint
  rw [hP.iUnion_eq, hμ.univ_eq] at h1
  have h2 := hμ.biUnion isSetAlgebra_univ I P (fun _ _ => Set.mem_univ _)
    fun i _ j _ hij => hP.disjoint hij
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at h1
  · have hi : ∀ i, μ (P i) = 1 / m := by
      intro i
      rw [Finset.sum_congr rfl fun j _ => heq j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      rw [eq_div_iff (by positivity), h1, mul_comm]
    unfold cellUnion
    rw [h2, Finset.sum_congr rfl fun j _ => hi j, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem initialUnion_zero {m : ℕ} (P : Fin m → Set S) : initialUnion P 0 = ∅ := by
  simp [initialUnion, cellUnion]

theorem initialUnion_all {m : ℕ} {P : Fin m → Set S} (hP : IsEventPartition P) {k : ℕ}
    (hk : m ≤ k) : initialUnion P k = Set.univ := by
  have : (Finset.univ.filter fun i : Fin m => i.val < k) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.2.trans_le hk
  unfold initialUnion cellUnion
  rw [this, ← hP.iUnion_eq]
  simp

theorem initialUnion_mono {m : ℕ} (P : Fin m → Set S) {j k : ℕ} (hjk : j ≤ k) :
    initialUnion P j ⊆ initialUnion P k := by
  refine Set.biUnion_subset_biUnion_left fun i hi => ?_
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
  omega

theorem card_initial {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m => i.val < k).card = k := by
  rw [Fin.card_filter_val_lt, min_eq_right hk]

/-- **The bracket of an event** (Gilboa, p. 159): if `S ≻ B`, then for every partition of `S` there
is exactly one `k` with `A₁ ∪ ... ∪ A_{k+1} ≻ B ≿ A₁ ∪ ... ∪ A_k`, and `k` is less than the number
of cells. -/
theorem claim_11_7_bracket (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) {B : Set S} (hB : StrictPart r Set.univ B) :
    ∃! k, StrictPart r (initialUnion P (k + 1)) B ∧ r B (initialUnion P k) := by
  classical
  have hex : ∃ k, ¬ r B (initialUnion P (k + 1)) :=
    ⟨m, by rw [initialUnion_all hP (by omega)]; exact hB.2⟩
  refine ⟨Nat.find hex, ⟨h.strict_iff.2 (Nat.find_spec hex), ?_⟩, ?_⟩
  · rcases hk : Nat.find hex with _ | k
    · rw [initialUnion_zero]
      exact h.nonneg B (Set.mem_univ _)
    · exact not_not.1 (Nat.find_min hex (by omega : k < Nat.find hex))
  · rintro j ⟨h1, h2⟩
    refine ((Nat.find_eq_iff hex).2 ⟨h1.2, fun i hi => not_not.2 ?_⟩).symm
    exact h.tr h2 (h.mono (initialUnion_mono P (by omega)))

theorem bracket_lt (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) {B : Set S} {k : ℕ}
    (hk : StrictPart r (initialUnion P (k + 1)) B ∧ r B (initialUnion P k)) : k < m := by
  by_contra hlt
  refine hk.1.2 (h.tr hk.2 ?_)
  rw [initialUnion_all hP (not_lt.1 hlt)]
  exact h.mono (Set.subset_univ _)

/-- **The bounds on the probability** (Gilboa, p. 160): with `m` equivalent cells, a representing
probability satisfies `(k + 1) / m > μ B ≥ k / m`. The book has `m = 2 ^ n`. -/
theorem claim_11_7_bounds (h : IsQualitativeProb Set.univ r) {m : ℕ} {P : Fin m → Set S}
    (hP : IsEventPartition P) (he : ∀ i j, IndiffPart r (P i) (P j)) {μ : Set S → ℝ}
    (hμ : IsFiniteProb Set.univ μ) (hr : RepresentsEvents Set.univ r μ) {B : Set S} {k : ℕ}
    (hk : StrictPart r (initialUnion P (k + 1)) B ∧ r B (initialUnion P k)) :
    (k : ℝ) / m ≤ μ B ∧ μ B < ((k : ℝ) + 1) / m := by
  have hlt := bracket_lt h hP hk
  have ha : AlmostAgrees Set.univ r μ := fun A hA B hB => (hr A hA B hB).1
  have e : ∀ j ≤ m, μ (initialUnion P j) = j / m := fun j hj => by
    unfold initialUnion
    rw [claim_11_7_cell_probability hP he hμ ha, card_initial hj]
  constructor
  · rw [← e k hlt.le]
    exact ha _ (Set.mem_univ _) _ (Set.mem_univ _) hk.2
  · have := e (k + 1) hlt
    push_cast at this
    rw [← this]
    exact ((representsEvents_iff h.complete).1 hr).2 _ (Set.mem_univ _) _ (Set.mem_univ _) hk.1

/-- **The number `μ(B)`** (Gilboa, p. 160): let `Π n` be partitions of `S` into `2 ^ n` equivalent
events and `k n` the bracket of `B` in `Π n`. Exactly one number `x` satisfies
`(k n + 1) / 2 ^ n > x ≥ k n / 2 ^ n` for all `n`. -/
theorem claim_11_7_unique_value (h : IsQualitativeProb Set.univ r) (hs : SmallAdditions r)
    (Q : ∀ n : ℕ, Fin (2 ^ n) → Set S) (hQ : ∀ n, IsEventPartition (Q n))
    (he : ∀ n i j, IndiffPart r (Q n i) (Q n j)) {B : Set S} (k : ℕ → ℕ)
    (hk : ∀ n, StrictPart r (initialUnion (Q n) (k n + 1)) B ∧ r B (initialUnion (Q n) (k n))) :
    ∃! x : ℝ, ∀ n, (k n : ℝ) / 2 ^ n ≤ x ∧ x < ((k n : ℝ) + 1) / 2 ^ n := by
  obtain ⟨μ, ⟨hμ, hr⟩, -, -⟩ := claim_11_7_representation h hs
  have hb : ∀ n, (k n : ℝ) / 2 ^ n ≤ μ B ∧ μ B < ((k n : ℝ) + 1) / 2 ^ n := fun n => by
    have := claim_11_7_bounds h (hQ n) (he n) hμ hr (hk n)
    push_cast at this
    exact this
  refine ⟨μ B, hb, fun y hy => ?_⟩
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd : ∀ n, |y - μ B| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have h1 := hy n
    have h2 := hb n
    have e : ((k n : ℝ) + 1) / 2 ^ n = k n / 2 ^ n + (1 / 2) ^ n := by
      rw [add_div, one_div_pow]
    rw [e] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith [abs_nonpos_iff.1 (ge_of_tendsto' hlim hd)]

/-- **There is exactly one almost agreeing probability** under P6 (Gilboa, p. 160, (21)), and it
represents the relation. -/
theorem claim_11_7_unique_almostAgrees (h : IsQualitativeProb Set.univ r)
    (hs : SmallAdditions r) :
    (∃! μ, IsFiniteProb Set.univ μ ∧ AlmostAgrees Set.univ r μ) ∧
      ∃! μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ := by
  obtain ⟨μ, ⟨hμ, hr⟩, -, hu⟩ := claim_11_7_representation h hs
  have ha : ∀ ν, RepresentsEvents Set.univ r ν → AlmostAgrees Set.univ r ν :=
    fun ν hν A hA B hB => (hν A hA B hB).1
  exact ⟨⟨μ, ⟨hμ, ha μ hr⟩, fun ν hν => hu ν hν.1 hν.2⟩,
    ⟨μ, ⟨hμ, hr⟩, fun ν hν => hu ν hν.1 (ha ν hν.2)⟩⟩

end Gilboa.QualitativeProbability
