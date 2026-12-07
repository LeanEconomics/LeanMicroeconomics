/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Floor.Ring
import ORMixedCorrelatedEvolutionary.CorrelatedExamples

/-!
# Information functions and knowledge functions (O&R §5.1.1-5.1.2, pp. 67-71)

The model of knowledge of a single decision-maker in Osborne and Rubinstein, *A Course in Game
Theory*, Chapter 5, §5.1.1 "The Information Function" and §5.1.2 "The Knowledge Function".

* **Primitives.** A state space is an arbitrary type `Ω`; an information function is any
  `P : Ω → Set Ω` (Definition 68.1 adds nonemptiness, `IsInfoFn`). The conditions P1 and P2 are
  the predicates `InfoP1` and `InfoP2`; Definition 68.2 (`IsPartitional`) uses OR1's
  `IsPartitionOf`, and Lemma 68.3 shows it is P1 ∧ P2. For `n` individuals later modules use
  `P : ι → Ω → Set Ω` with these predicates applied to each `P i`.
* **Partitions.** `setoidOfInfo`/`infoOfSetoid` and the equivalence `partitionalEquivSetoid`
  identify partitional information functions with equivalence relations on `Ω`
  (`claim_5_1_f`); the cells form Mathlib's `Setoid.classes`. `infoOfSignal f` (the kernel of a
  function) is partitional (used in Example 68.4 and for signals of Bayesian games).
* **Knowledge.** `knowledgeFn P E = {ω | P ω ⊆ E}` (69.3); properties K1-K6 of an abstract
  `K : Set Ω → Set Ω` are the predicates `KnowledgeK1` ... `KnowledgeK6`. K1-K3 hold for every
  `P` (with arbitrary intersections, `knowledgeFn_sInter`), K4 iff P1, K5 and K6 under P2 alone.
* **Knowledge as primitive.** `infoOfKnowledge K ω = ⋂₀ {E | ω ∈ K E}` (70.1).
  Exercise 71.1 (a) holds for every `P`; Exercise 71.1 (b) holds for finite `Ω`
  (`exercise_71_1_b`) or for `K` commuting with arbitrary intersections, and is false for
  `Ω = ℕ` (`exercise_71_1_b_printed_false`).
* **Bridges.** OR1 `IsPartitionOf` and `Setoid.IsPartition` (`isPartitionOf_range`), OR2's
  `Finset`-valued `IsPartitionalInfo` and `knowsEvent`, and OR1's `BayesianGame.Knows`.

Departures: Example 68.4 uses `⌊10⁴ ω⌋` for "the first four digits"; Exercise 69.1 needs an
order of the questions and at least three of them (`Fin n`, `3 ≤ n`); Exercise 71.1 (b) is false
for infinite `Ω`.
-/

namespace OR.KnowledgeEquilibrium

variable {Ω : Type*}

/-! ### Information functions (§5.1.1, pp. 67-68) -/

/-- **Definition 68.1** (O&R, p. 68). An *information function* for the set `Ω` of states
associates with every state `ω` a nonempty set `P ω` of states. Here `P : Ω → Set Ω` is any
function and `IsInfoFn P` is the nonemptiness requirement. -/
def IsInfoFn (P : Ω → Set Ω) : Prop :=
  ∀ ω, (P ω).Nonempty

/-- **Definition 68.1** (O&R, p. 68), as printed. -/
theorem definition_68_1 (P : Ω → Set Ω) : IsInfoFn P ↔ ∀ ω, (P ω).Nonempty :=
  Iff.rfl

/-- Condition **P1** (O&R, §5.1.1, p. 68): `ω ∈ P(ω)` for every `ω`. -/
def InfoP1 (P : Ω → Set Ω) : Prop :=
  ∀ ω, ω ∈ P ω

/-- Condition **P2** (O&R, §5.1.1, p. 68): if `ω' ∈ P(ω)` then `P(ω') = P(ω)`. -/
def InfoP2 (P : Ω → Set Ω) : Prop :=
  ∀ ω ω', ω' ∈ P ω → P ω' = P ω

/-- **Claim** (O&R, §5.1.1, p. 68). The conditions P1 and P2 on `⟨Ω, P⟩`. -/
theorem claim_5_1_c (P : Ω → Set Ω) :
    (InfoP1 P ↔ ∀ ω, ω ∈ P ω) ∧ (InfoP2 P ↔ ∀ ω ω', ω' ∈ P ω → P ω' = P ω) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- P1 makes `P` an information function (nonempty values). -/
theorem InfoP1.isInfoFn {P : Ω → Set Ω} (h : InfoP1 P) : IsInfoFn P :=
  fun ω => ⟨ω, h ω⟩

/-- **Definition 68.2** (O&R, p. 68). `P` is *partitional* if there is a partition of `Ω`
(OR1's `IsPartitionOf`) such that for every `ω` the set `P ω` is the member of the partition
that contains `ω`. -/
def IsPartitional (P : Ω → Set Ω) : Prop :=
  ∃ cells : Set (Set Ω), StrategicGames.IsPartitionOf cells ∧ ∀ ω, P ω ∈ cells ∧ ω ∈ P ω

/-- **Definition 68.2** (O&R, p. 68), with "the member of the partition that contains `ω`"
spelled out: a member `C` of the partition contains `ω` exactly when `C = P ω`. -/
theorem definition_68_2 (P : Ω → Set Ω) :
    IsPartitional P ↔ ∃ cells : Set (Set Ω), StrategicGames.IsPartitionOf cells ∧
      ∀ ω, ∀ C ∈ cells, (ω ∈ C ↔ P ω = C) := by
  constructor
  · rintro ⟨cells, hc, hP⟩
    refine ⟨cells, hc, fun ω C hC => ⟨fun hω => ?_, fun h => h ▸ (hP ω).2⟩⟩
    by_contra hne
    exact Set.disjoint_left.mp (hc.1 _ (hP ω).1 C hC hne) (hP ω).2 hω
  · rintro ⟨cells, hc, hP⟩
    refine ⟨cells, hc, fun ω => ?_⟩
    have hω : ω ∈ ⋃₀ cells := hc.2 ▸ Set.mem_univ ω
    obtain ⟨C, hC, hωC⟩ := Set.mem_sUnion.mp hω
    have hPC : P ω = C := ((hP ω C hC).mp hωC)
    exact ⟨hPC ▸ hC, hPC ▸ hωC⟩

/-- **Lemma 68.3** (O&R, p. 68), for any `P : Ω → Set Ω`: `P` is partitional if and only if it
satisfies P1 and P2. -/
theorem isPartitional_iff (P : Ω → Set Ω) : IsPartitional P ↔ InfoP1 P ∧ InfoP2 P := by
  constructor
  · rintro ⟨cells, hc, hP⟩
    refine ⟨fun ω => (hP ω).2, fun ω ω' h => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hc.1 _ (hP ω').1 _ (hP ω).1 hne) (hP ω').2 h
  · rintro ⟨h1, h2⟩
    refine ⟨Set.range P, ⟨?_, ?_⟩, fun ω => ⟨⟨ω, rfl⟩, h1 ω⟩⟩
    · rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩ hne
      refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
      rw [← h2 ω x hx, h2 ω' x hx']
    · exact Set.eq_univ_of_forall fun ω => Set.mem_sUnion.mpr ⟨P ω, ⟨ω, rfl⟩, h1 ω⟩

/-- **Lemma 68.3** (O&R, p. 68), as printed: an information function is partitional if and only
if it satisfies P1 and P2 (nonemptiness is not used). -/
theorem lemma_68_3 (P : Ω → Set Ω) : IsInfoFn P → (IsPartitional P ↔ InfoP1 P ∧ InfoP2 P) :=
  fun _ => isPartitional_iff P

/-- A partitional `P` satisfies P1. -/
theorem IsPartitional.p1 {P : Ω → Set Ω} (h : IsPartitional P) : InfoP1 P :=
  ((isPartitional_iff P).mp h).1

/-- A partitional `P` satisfies P2. -/
theorem IsPartitional.p2 {P : Ω → Set Ω} (h : IsPartitional P) : InfoP2 P :=
  ((isPartitional_iff P).mp h).2

/-- A partitional `P` is an information function (Definition 68.2 presupposes Definition 68.1). -/
theorem IsPartitional.isInfoFn {P : Ω → Set Ω} (h : IsPartitional P) : IsInfoFn P :=
  h.p1.isInfoFn

/-- Build partitionality from P1 and P2. -/
theorem IsPartitional.of_p1_p2 {P : Ω → Set Ω} (h1 : InfoP1 P) (h2 : InfoP2 P) :
    IsPartitional P :=
  (isPartitional_iff P).mpr ⟨h1, h2⟩

/-- For partitional `P`, `ω ∈ P ω`. -/
theorem IsPartitional.mem_self {P : Ω → Set Ω} (h : IsPartitional P) (ω : Ω) : ω ∈ P ω :=
  h.p1 ω

/-- For partitional `P`, `ω' ∈ P ω` implies `P ω' = P ω`. -/
theorem IsPartitional.eq_of_mem {P : Ω → Set Ω} (h : IsPartitional P) {ω ω' : Ω}
    (hω : ω' ∈ P ω) : P ω' = P ω :=
  h.p2 ω ω' hω

/-- For partitional `P`, `P ω' = P ω` if and only if `ω' ∈ P ω`. -/
theorem IsPartitional.eq_iff_mem {P : Ω → Set Ω} (h : IsPartitional P) {ω ω' : Ω} :
    P ω' = P ω ↔ ω' ∈ P ω :=
  ⟨fun he => he ▸ h.mem_self ω', h.eq_of_mem⟩

/-- For partitional `P`, membership in cells is symmetric. -/
theorem IsPartitional.mem_comm {P : Ω → Set Ω} (h : IsPartitional P) {ω ω' : Ω} :
    ω' ∈ P ω ↔ ω ∈ P ω' :=
  ⟨fun hω => h.eq_of_mem hω ▸ h.mem_self ω, fun hω => h.eq_of_mem hω ▸ h.mem_self ω'⟩

/-- For partitional `P`, two cells are equal or disjoint. -/
theorem IsPartitional.eq_or_disjoint {P : Ω → Set Ω} (h : IsPartitional P) (ω ω' : Ω) :
    P ω = P ω' ∨ Disjoint (P ω) (P ω') := by
  by_cases hd : Disjoint (P ω) (P ω')
  · exact Or.inr hd
  · obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hd
    exact Or.inl ((h.eq_of_mem hx).symm.trans (h.eq_of_mem hx'))

/-! ### Partitional information functions are equivalence relations (claim 5.1 (f)) -/

/-- The information function of an equivalence relation: `P ω` is the class of `ω`. -/
def infoOfSetoid (s : Setoid Ω) : Ω → Set Ω :=
  fun ω => {ω' | s ω ω'}

@[simp]
theorem mem_infoOfSetoid (s : Setoid Ω) (ω ω' : Ω) : ω' ∈ infoOfSetoid s ω ↔ s ω ω' :=
  Iff.rfl

/-- The information function of an equivalence relation is partitional. -/
theorem isPartitional_infoOfSetoid (s : Setoid Ω) : IsPartitional (infoOfSetoid s) := by
  refine IsPartitional.of_p1_p2 (fun ω => s.refl' ω) fun ω ω' h => ?_
  ext x
  exact ⟨fun hx => s.trans' h hx, fun hx => s.trans' (s.symm' h) hx⟩

/-- The equivalence relation "`ω'` is in the cell of `ω`" of a partitional information function. -/
def setoidOfInfo (P : Ω → Set Ω) (hP : IsPartitional P) : Setoid Ω where
  r ω ω' := ω' ∈ P ω
  iseqv :=
    { refl := hP.mem_self
      symm := fun h => hP.mem_comm.mp h
      trans := fun h h' => hP.eq_of_mem h ▸ h' }

@[simp]
theorem setoidOfInfo_apply (P : Ω → Set Ω) (hP : IsPartitional P) (ω ω' : Ω) :
    setoidOfInfo P hP ω ω' ↔ ω' ∈ P ω :=
  Iff.rfl

/-- **Claim** (O&R, §5.1.1, p. 68), tool: partitional information functions correspond
one-to-one to equivalence relations (partitions) on `Ω`. -/
def partitionalEquivSetoid : {P : Ω → Set Ω // IsPartitional P} ≃ Setoid Ω where
  toFun P := setoidOfInfo P.1 P.2
  invFun s := ⟨infoOfSetoid s, isPartitional_infoOfSetoid s⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Claim** (O&R, §5.1.1, p. 68): "an information function that satisfies P1 and P2 may be
specified by the information partition that it induces": the map from partitional information
functions to equivalence relations on `Ω` is a bijection, and the members of the partition are
the cells `P ω` (Mathlib's `Setoid.classes`). -/
theorem claim_5_1_f :
    Function.Bijective (partitionalEquivSetoid (Ω := Ω)) ∧
      ∀ P : {P : Ω → Set Ω // IsPartitional P},
        (partitionalEquivSetoid P).classes = Set.range P.1 := by
  refine ⟨partitionalEquivSetoid.bijective, fun P => ?_⟩
  ext C
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    ext x
    exact P.2.mem_comm
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    ext x
    exact P.2.mem_comm

/-- Definition 68.2 via equivalence relations: `P` is partitional iff it maps each state to its
class under some equivalence relation. -/
theorem isPartitional_iff_exists_setoid (P : Ω → Set Ω) :
    IsPartitional P ↔ ∃ s : Setoid Ω, P = infoOfSetoid s := by
  constructor
  · intro hP
    exact ⟨setoidOfInfo P hP, rfl⟩
  · rintro ⟨s, rfl⟩
    exact isPartitional_infoOfSetoid s

/-- Bridge to OR1 (`IsPartitionOf`, `claim_1_7_i`): the cells of a partitional `P` form a
partition of `Ω` in O&R's sense, without the empty set, hence also in Mathlib's sense. -/
theorem isPartitionOf_range {P : Ω → Set Ω} (hP : IsPartitional P) :
    StrategicGames.IsPartitionOf (Set.range P) ∧ ∅ ∉ Set.range P ∧
      Setoid.IsPartition (Set.range P) := by
  have hpart : StrategicGames.IsPartitionOf (Set.range P) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩ hne
      exact (hP.eq_or_disjoint ω ω').resolve_left hne
    · exact Set.eq_univ_of_forall fun ω => Set.mem_sUnion.mpr ⟨P ω, ⟨ω, rfl⟩, hP.mem_self ω⟩
  have hne : ∅ ∉ Set.range P := by
    rintro ⟨ω, hω⟩
    have h := hP.mem_self ω
    rw [hω] at h
    exact h
  exact ⟨hpart, hne, (StrategicGames.claim_1_7_i (Set.range P)).1.mp ⟨hpart, hne⟩⟩

/-! ### Information from a signal (kernel of a function) and Example 68.4 -/

/-- The information function of a signal `f : Ω → X`: at `ω` the decision-maker knows only that
the state gives the same signal, `P ω = f ⁻¹' {f ω}`. -/
def infoOfSignal {X : Type*} (f : Ω → X) : Ω → Set Ω :=
  fun ω => f ⁻¹' {f ω}

@[simp]
theorem mem_infoOfSignal {X : Type*} (f : Ω → X) (ω ω' : Ω) :
    ω' ∈ infoOfSignal f ω ↔ f ω' = f ω :=
  Iff.rfl

/-- The information function of a signal is partitional; it is the information function of the
kernel `Setoid.ker f`. -/
theorem isPartitional_infoOfSignal {X : Type*} (f : Ω → X) :
    IsPartitional (infoOfSignal f) ∧ infoOfSignal f = infoOfSetoid (Setoid.ker f) := by
  have heq : infoOfSignal f = infoOfSetoid (Setoid.ker f) := by
    funext ω
    ext ω'
    exact eq_comm
  exact ⟨heq ▸ isPartitional_infoOfSetoid _, heq⟩

/-- The information function of Example 68.4: on `Ω = [0, 1)` the decision-maker observes the
first four decimal digits, read as `⌊10⁴ ω⌋`. -/
def fourDigitInfo : Set.Ico (0 : ℝ) 1 → Set (Set.Ico (0 : ℝ) 1) :=
  infoOfSignal fun ω => ⌊(10 : ℝ) ^ 4 * ω⌋

/-- **Example 68.4** (O&R, pp. 68-69). On `Ω = [0, 1)`, the information function "the first four
digits of the decimal expansion" (as `⌊10⁴ ω⌋`) is partitional. -/
theorem example_68_4 : IsPartitional fourDigitInfo ∧ IsInfoFn fourDigitInfo :=
  ⟨(isPartitional_infoOfSignal _).1, (isPartitional_infoOfSignal _).1.isInfoFn⟩

/-- **Example 68.4** (O&R, pp. 68-69), the cells: `P ω` is the set of states in
`[k/10⁴, (k+1)/10⁴)` where `k = ⌊10⁴ ω⌋`, i.e. those whose first four digits are those of `ω`. -/
theorem example_68_4_cell (ω ω' : Set.Ico (0 : ℝ) 1) :
    ω' ∈ fourDigitInfo ω ↔
      (⌊(10 : ℝ) ^ 4 * ω⌋ : ℝ) / 10 ^ 4 ≤ ω' ∧ (ω' : ℝ) < (⌊(10 : ℝ) ^ 4 * ω⌋ + 1) / 10 ^ 4 := by
  have h4 : (0 : ℝ) < 10 ^ 4 := by norm_num
  change ⌊(10 : ℝ) ^ 4 * ω'⌋ = ⌊(10 : ℝ) ^ 4 * ω⌋ ↔ _
  rw [Int.floor_eq_iff, div_le_iff₀ h4, lt_div_iff₀ h4, mul_comm (ω' : ℝ)]

/-! ### Exercise 69.1 (questions answered "Yes" or "No") -/

/-- The states (lists of answers to the questions `Fin n`) that agree with `ω` on the first `k`
questions. -/
def agreeFirst {n : ℕ} (k : ℕ) (ω : Fin n → Bool) : Set (Fin n → Bool) :=
  {ω' | ∀ q : Fin n, q.val < k → ω' q = ω q}

/-- **Exercise 69.1** (O&R, p. 69), part (i): if `P ω₁` is "agree with `ω₁` on the first two
questions", `P ω₂` is "agree with `ω₂` on the first three", and `ω₂ ∈ P ω₁`, then P2 fails, so
`P` is not partitional. -/
theorem exercise_69_1_i {n : ℕ} (hn : 3 ≤ n) (P : (Fin n → Bool) → Set (Fin n → Bool))
    (ω₁ ω₂ : Fin n → Bool) (h1 : P ω₁ = agreeFirst 2 ω₁) (h2 : P ω₂ = agreeFirst 3 ω₂)
    (h12 : ω₂ ∈ P ω₁) : ¬InfoP2 P ∧ ¬IsPartitional P := by
  have hnot : ¬InfoP2 P := by
    intro hP2
    have heq := hP2 ω₁ ω₂ h12
    let q2 : Fin n := ⟨2, by omega⟩
    let ω' := Function.update ω₂ q2 (!ω₂ q2)
    have hin : ω' ∈ P ω₁ := by
      rw [h1]
      intro q hq
      have hne : q ≠ q2 := fun h => by
        have := congrArg Fin.val h; simp only [q2] at this; omega
      rw [h1] at h12
      simp only [ω', Function.update_of_ne hne]
      exact h12 q hq
    rw [← heq, h2] at hin
    have := hin q2 (by simp [q2])
    simp only [ω', Function.update_self] at this
    cases h : ω₂ q2 <;> simp [h] at this
  exact ⟨hnot, fun hP => hnot hP.p2⟩

/-- **Exercise 69.1** (O&R, p. 69), part (ii), the answer "No": there is an information function
(satisfying P1) with the property of the exercise that is not partitional. -/
theorem exercise_69_1_ii {n : ℕ} (hn : 3 ≤ n) :
    ∃ (P : (Fin n → Bool) → Set (Fin n → Bool)) (ω₁ ω₂ : Fin n → Bool), ω₁ ≠ ω₂ ∧
      P ω₁ = agreeFirst 2 ω₁ ∧ P ω₂ = agreeFirst 3 ω₂ ∧ InfoP1 P ∧ ¬IsPartitional P := by
  classical
  let q2 : Fin n := ⟨2, by omega⟩
  let ω₁ : Fin n → Bool := fun _ => false
  let ω₂ : Fin n → Bool := Function.update ω₁ q2 true
  let P : (Fin n → Bool) → Set (Fin n → Bool) :=
    fun ω => if ω = ω₂ then agreeFirst 3 ω else agreeFirst 2 ω
  have hne : ω₁ ≠ ω₂ := by
    intro h
    have := congrFun h q2
    simp [ω₂, ω₁] at this
  have hP1 : P ω₁ = agreeFirst 2 ω₁ := by simp only [P, hne, ↓reduceIte]
  have hP2 : P ω₂ = agreeFirst 3 ω₂ := by simp only [P, ↓reduceIte]
  have h12 : ω₂ ∈ P ω₁ := by
    rw [hP1]
    intro q hq
    have hq2 : q ≠ q2 := fun h => by
      have := congrArg Fin.val h; simp only [q2] at this; omega
    simp only [ω₂, Function.update_of_ne hq2]
  refine ⟨P, ω₁, ω₂, hne, hP1, hP2, fun ω => ?_,
    (exercise_69_1_i hn P ω₁ ω₂ hP1 hP2 h12).2⟩
  by_cases h : ω = ω₂
  · simp only [P, h, ↓reduceIte]
    exact fun _ _ => rfl
  · simp only [P, h, ↓reduceIte]
    exact fun _ _ => rfl

/-- **Exercise 69.1** (O&R, p. 69), part (iii): the answer depends on the states; when `ω₁` and
`ω₂` disagree on one of the first two questions, `P` can be partitional (observe the first two
answers, and the third unless the first two are both "No"). -/
theorem exercise_69_1_iii {n : ℕ} (hn : 3 ≤ n) :
    ∃ (P : (Fin n → Bool) → Set (Fin n → Bool)) (ω₁ ω₂ : Fin n → Bool), ω₁ ≠ ω₂ ∧
      P ω₁ = agreeFirst 2 ω₁ ∧ P ω₂ = agreeFirst 3 ω₂ ∧ IsPartitional P := by
  let q0 : Fin n := ⟨0, by omega⟩
  let q1 : Fin n := ⟨1, by omega⟩
  let q2 : Fin n := ⟨2, by omega⟩
  let f : (Fin n → Bool) → Bool × Bool × Bool :=
    fun ω => (ω q0, ω q1, (ω q0 || ω q1) && ω q2)
  refine ⟨infoOfSignal f, fun _ => false, fun _ => true, fun h => ?_, ?_, ?_,
    (isPartitional_infoOfSignal f).1⟩
  · have := congrFun h q0
    simp at this
  · ext ω
    simp only [mem_infoOfSignal, f, agreeFirst, Set.mem_ofPred_eq, Bool.or_false,
      Bool.and_false, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, h1, -⟩ ⟨q, hq⟩ hlt
      simp only at hlt
      interval_cases q
      · exact h0
      · exact h1
    · intro h
      have h0 : ω q0 = false := h q0 (by simp [q0])
      have h1 : ω q1 = false := h q1 (by simp [q1])
      simp [h0, h1]
  · ext ω
    simp only [mem_infoOfSignal, f, agreeFirst, Set.mem_ofPred_eq, Bool.or_true,
      Bool.and_true, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, h1, h2⟩ ⟨q, hq⟩ hlt
      simp only at hlt
      rw [h0, Bool.true_or, Bool.true_and] at h2
      interval_cases q
      · exact h0
      · exact h1
      · exact h2
    · intro h
      have h0 : ω q0 = true := h q0 (by simp [q0])
      have h1 : ω q1 = true := h q1 (by simp [q1])
      have h2 : ω q2 = true := h q2 (by simp [q2])
      simp [h0, h1, h2]

/-! ### Exercise 69.2 (an integer remembered up to one) -/

/-- The information function of Exercise 69.2: told `n`, the decision-maker remembers only that
the number is `n - 1`, `n` or `n + 1`. -/
def nearbyInfo : ℤ → Set ℤ :=
  fun n => {n - 1, n, n + 1}

/-- **Exercise 69.2** (O&R, p. 69). `P(n) = {n - 1, n, n + 1}` on `ℤ` is an information function
satisfying P1 but not P2 (`1 ∈ P(0)` and `P(1) ≠ P(0)`), so it is not partitional. -/
theorem exercise_69_2 :
    IsInfoFn nearbyInfo ∧ InfoP1 nearbyInfo ∧ ¬InfoP2 nearbyInfo ∧ ¬IsPartitional nearbyInfo := by
  have h1 : InfoP1 nearbyInfo := fun n => by simp [nearbyInfo]
  have h2 : ¬InfoP2 nearbyInfo := by
    intro h
    have heq := h 0 1 (by simp [nearbyInfo])
    have h2mem : (2 : ℤ) ∈ nearbyInfo 1 := by simp [nearbyInfo]
    rw [heq] at h2mem
    simp [nearbyInfo] at h2mem
  exact ⟨h1.isInfoFn, h1, h2, fun hP => h2 hP.p2⟩

/-! ### The knowledge function (§5.1.2, pp. 69-70) -/

/-- The *knowledge function* (69.3) (O&R, p. 69) of `P`: `K(E) = {ω : P(ω) ⊆ E}`, the set of
states in which the decision-maker knows the event `E`. -/
def knowledgeFn (P : Ω → Set Ω) (E : Set Ω) : Set Ω :=
  {ω | P ω ⊆ E}

@[simp]
theorem mem_knowledgeFn (P : Ω → Set Ω) (E : Set Ω) (ω : Ω) :
    ω ∈ knowledgeFn P E ↔ P ω ⊆ E :=
  Iff.rfl

/-- **Claim** (O&R, §5.1.2, p. 69). An event is a subset of `Ω`; in state `ω` the decision-maker
knows `E` iff `P(ω) ⊆ E`; and the knowledge function is `K(E) = {ω : P(ω) ⊆ E}` (69.3). -/
theorem claim_5_1_g (P : Ω → Set Ω) (E : Set Ω) :
    knowledgeFn P E = {ω | P ω ⊆ E} ∧ ∀ ω, ω ∈ knowledgeFn P E ↔ P ω ⊆ E :=
  ⟨rfl, fun _ => Iff.rfl⟩

/-- Property **K1** (O&R, p. 69) of a function `K : Set Ω → Set Ω`: `K(Ω) = Ω`. -/
def KnowledgeK1 (K : Set Ω → Set Ω) : Prop :=
  K Set.univ = Set.univ

/-- Property **K2** (O&R, p. 69): if `E ⊆ F` then `K(E) ⊆ K(F)`. -/
def KnowledgeK2 (K : Set Ω → Set Ω) : Prop :=
  ∀ E F, E ⊆ F → K E ⊆ K F

/-- Property **K3** (O&R, p. 69): `K(E) ∩ K(F) = K(E ∩ F)`. -/
def KnowledgeK3 (K : Set Ω → Set Ω) : Prop :=
  ∀ E F, K E ∩ K F = K (E ∩ F)

/-- Property **K4** (Axiom of Knowledge, O&R, p. 70): `K(E) ⊆ E`. -/
def KnowledgeK4 (K : Set Ω → Set Ω) : Prop :=
  ∀ E, K E ⊆ E

/-- Property **K5** (Axiom of Transparency, O&R, p. 70): `K(E) ⊆ K(K(E))`. -/
def KnowledgeK5 (K : Set Ω → Set Ω) : Prop :=
  ∀ E, K E ⊆ K (K E)

/-- Property **K6** (Axiom of Wisdom, O&R, p. 70): `Ω \ K(E) ⊆ K(Ω \ K(E))`, with `Ω \ X`
written `Xᶜ`. -/
def KnowledgeK6 (K : Set Ω → Set Ω) : Prop :=
  ∀ E, (K E)ᶜ ⊆ K (K E)ᶜ

@[simp]
theorem knowledgeFn_univ (P : Ω → Set Ω) : knowledgeFn P Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ => Set.subset_univ _

theorem knowledgeFn_mono (P : Ω → Set Ω) : Monotone (knowledgeFn P) :=
  fun _ _ h _ hω => Set.Subset.trans hω h

theorem knowledgeFn_inter (P : Ω → Set Ω) (E F : Set Ω) :
    knowledgeFn P (E ∩ F) = knowledgeFn P E ∩ knowledgeFn P F := by
  ext ω
  exact Set.subset_inter_iff

/-- The knowledge function commutes with arbitrary intersections. -/
theorem knowledgeFn_iInter {ι : Sort*} (P : Ω → Set Ω) (E : ι → Set Ω) :
    knowledgeFn P (⋂ i, E i) = ⋂ i, knowledgeFn P (E i) := by
  ext ω
  simp only [mem_knowledgeFn, Set.mem_iInter, Set.subset_iInter_iff]

/-- The knowledge function commutes with arbitrary intersections (`⋂₀` form; `⋂₀ ∅ = Ω`). -/
theorem knowledgeFn_sInter (P : Ω → Set Ω) (S : Set (Set Ω)) :
    knowledgeFn P (⋂₀ S) = ⋂ E ∈ S, knowledgeFn P E := by
  ext ω
  simp only [mem_knowledgeFn, Set.subset_sInter_iff, Set.mem_iInter]

/-- `K(∅)` is the set of states with empty information; it is empty for an information
function. -/
theorem knowledgeFn_empty (P : Ω → Set Ω) : knowledgeFn P ∅ = {ω | P ω = ∅} := by
  ext ω
  exact Set.subset_empty_iff

theorem knowledgeFn_empty_of_isInfoFn {P : Ω → Set Ω} (hP : IsInfoFn P) :
    knowledgeFn P ∅ = ∅ := by
  rw [knowledgeFn_empty]
  exact Set.eq_empty_of_forall_notMem fun ω hω => (hP ω).ne_empty hω

/-- **Claim** (O&R, §5.1.2, p. 69). The knowledge function of any `P` satisfies K1, K2 and K3
(no P1, P2 or nonemptiness needed). -/
theorem claim_5_1_h (P : Ω → Set Ω) :
    KnowledgeK1 (knowledgeFn P) ∧ KnowledgeK2 (knowledgeFn P) ∧ KnowledgeK3 (knowledgeFn P) :=
  ⟨knowledgeFn_univ P, fun _ _ h => knowledgeFn_mono P h,
    fun E F => (knowledgeFn_inter P E F).symm⟩

/-- **Claim** (O&R, §5.1.2, p. 69), strengthened: K3 holds for arbitrary families,
`K(⋂ᵢ Eᵢ) = ⋂ᵢ K(Eᵢ)`, including the empty family (which is K1). -/
theorem claim_5_1_h_iInter (P : Ω → Set Ω) :
    ∀ S : Set (Set Ω), knowledgeFn P (⋂₀ S) = ⋂ E ∈ S, knowledgeFn P E :=
  knowledgeFn_sInter P

/-- **Claim** (O&R, §5.1.2, p. 70). If `P` satisfies P1 then its knowledge function satisfies
K4; conversely K4 implies P1 (take `E = P ω`). -/
theorem claim_5_1_j (P : Ω → Set Ω) : KnowledgeK4 (knowledgeFn P) ↔ InfoP1 P :=
  ⟨fun h ω => h (P ω) (subset_refl (P ω)), fun h _ _ hω => hω (h _)⟩

/-- K4 for the knowledge function of a P1 information function. -/
theorem knowledgeFn_subset {P : Ω → Set Ω} (hP : InfoP1 P) (E : Set Ω) : knowledgeFn P E ⊆ E :=
  (claim_5_1_j P).mpr hP E

/-- **Claim** (O&R, §5.1.2, p. 70). If `P` is partitional then `K(E)` is the union of the members
of the partition that are subsets of `E` (empty if there are none). -/
theorem claim_5_1_k {P : Ω → Set Ω} (hP : IsPartitional P) (E : Set Ω) :
    knowledgeFn P E = ⋃₀ {C | C ∈ Set.range P ∧ C ⊆ E} ∧
      ((∀ ω, ¬P ω ⊆ E) → knowledgeFn P E = ∅) := by
  refine ⟨?_, fun h => Set.eq_empty_of_forall_notMem fun ω hω => h ω hω⟩
  ext ω
  constructor
  · intro hω
    exact Set.mem_sUnion.mpr ⟨P ω, ⟨⟨ω, rfl⟩, hω⟩, hP.mem_self ω⟩
  · intro hω
    obtain ⟨C, ⟨⟨ω', rfl⟩, hC⟩, hωC⟩ := Set.mem_sUnion.mp hω
    rw [mem_knowledgeFn, hP.eq_of_mem hωC]
    exact hC

/-- **Claim** (O&R, §5.1.2, p. 70), the observation behind K5: if `P` is partitional and `F` is a
union of members of the partition then `K(F) = F`. -/
theorem claim_5_1_l_union {P : Ω → Set Ω} (hP : IsPartitional P) {S : Set (Set Ω)}
    (hS : S ⊆ Set.range P) : knowledgeFn P (⋃₀ S) = ⋃₀ S := by
  refine Set.Subset.antisymm (knowledgeFn_subset hP.p1 _) fun ω hω => ?_
  obtain ⟨C, hCS, hωC⟩ := Set.mem_sUnion.mp hω
  obtain ⟨ω', rfl⟩ := hS hCS
  rw [mem_knowledgeFn, hP.eq_of_mem hωC]
  exact Set.subset_sUnion_of_mem hCS

/-- K5 holds for the knowledge function of any `P` satisfying P2. -/
theorem knowledgeK5_of_p2 {P : Ω → Set Ω} (hP : InfoP2 P) : KnowledgeK5 (knowledgeFn P) :=
  fun _ ω hω ω' hω' => by
    rw [mem_knowledgeFn, hP ω ω' hω']
    exact hω

/-- **Claim** (O&R, §5.1.2, p. 70). If `P` is partitional then its knowledge function satisfies
K5 (Axiom of Transparency). (P2 alone suffices: `knowledgeK5_of_p2`.) -/
theorem claim_5_1_l {P : Ω → Set Ω} (hP : IsPartitional P) : KnowledgeK5 (knowledgeFn P) :=
  knowledgeK5_of_p2 hP.p2

/-- K6 holds for the knowledge function of any `P` satisfying P2. -/
theorem knowledgeK6_of_p2 {P : Ω → Set Ω} (hP : InfoP2 P) : KnowledgeK6 (knowledgeFn P) := by
  intro E ω hω ω' hω' hK
  rw [mem_knowledgeFn, hP ω ω' hω'] at hK
  exact hω hK

/-- **Claim** (O&R, §5.1.2, p. 70). If `P` is partitional then its knowledge function satisfies
K6 (Axiom of Wisdom). (P2 alone suffices: `knowledgeK6_of_p2`.) -/
theorem claim_5_1_m {P : Ω → Set Ω} (hP : IsPartitional P) : KnowledgeK6 (knowledgeFn P) :=
  knowledgeK6_of_p2 hP.p2

/-- **Claim** (O&R, §5.1.2, p. 70). Given K4, the properties K5 and K6 hold with equality:
`K(K(E)) = K(E)` and `K(Ω \ K(E)) = Ω \ K(E)` (for any `K : Set Ω → Set Ω`). -/
theorem claim_5_1_n (K : Set Ω → Set Ω) (h4 : KnowledgeK4 K) :
    (KnowledgeK5 K → ∀ E, K (K E) = K E) ∧ (KnowledgeK6 K → ∀ E, K (K E)ᶜ = (K E)ᶜ) :=
  ⟨fun h5 E => Set.Subset.antisymm (h4 _) (h5 E),
    fun h6 E => Set.Subset.antisymm (h4 _) (h6 E)⟩

/-- For partitional `P`: `K(K(E)) = K(E)`. -/
@[simp]
theorem knowledgeFn_knowledgeFn {P : Ω → Set Ω} (hP : IsPartitional P) (E : Set Ω) :
    knowledgeFn P (knowledgeFn P E) = knowledgeFn P E :=
  (claim_5_1_n _ ((claim_5_1_j P).mpr hP.p1)).1 (claim_5_1_l hP) E

/-- For partitional `P`: `K(Ω \ K(E)) = Ω \ K(E)`. -/
@[simp]
theorem knowledgeFn_compl_knowledgeFn {P : Ω → Set Ω} (hP : IsPartitional P) (E : Set Ω) :
    knowledgeFn P (knowledgeFn P E)ᶜ = (knowledgeFn P E)ᶜ :=
  (claim_5_1_n _ ((claim_5_1_j P).mpr hP.p1)).2 (claim_5_1_m hP) E

/-! ### Knowledge as the primitive (70.1) and Exercise 71.1 -/

/-- The information function (70.1) (O&R, p. 70) derived from a knowledge function `K`:
`P(ω) = ⋂ {E : ω ∈ K(E)}`. -/
def infoOfKnowledge (K : Set Ω → Set Ω) : Ω → Set Ω :=
  fun ω => ⋂₀ {E | ω ∈ K E}

@[simp]
theorem mem_infoOfKnowledge (K : Set Ω → Set Ω) (ω ω' : Ω) :
    ω' ∈ infoOfKnowledge K ω ↔ ∀ E, ω ∈ K E → ω' ∈ E :=
  Set.mem_sInter

/-- **Claim** (O&R, §5.1.2, p. 70). Any `K : Set Ω → Set Ω` is a knowledge function, and (70.1)
derives an information function from it; if there is no event `E` with `ω ∈ K(E)` the
intersection is `Ω` (`⋂₀ ∅ = Ω`), and under K1 the family is never empty. -/
theorem claim_5_1_p (K : Set Ω → Set Ω) (ω : Ω) :
    ((∀ E, ω ∉ K E) → infoOfKnowledge K ω = Set.univ) ∧
      (KnowledgeK1 K → Set.univ ∈ {E | ω ∈ K E}) := by
  refine ⟨fun h => ?_, fun h1 => ?_⟩
  · have : {E | ω ∈ K E} = ∅ := Set.eq_empty_of_forall_notMem h
    simp only [infoOfKnowledge, this, Set.sInter_empty]
  · change ω ∈ K Set.univ
    rw [h1]
    exact Set.mem_univ ω

/-- **Claim** (O&R, §5.1.2, p. 70), remark: if `ω ∈ K(∅)` then the set (70.1) is empty at `ω`, so
it is not an information function in the sense of Definition 68.1; hence (70.1) gives an
information function only if `K(∅) = ∅`. -/
theorem claim_5_1_p_empty (K : Set Ω → Set Ω) :
    (∀ ω, ω ∈ K ∅ → infoOfKnowledge K ω = ∅) ∧ (IsInfoFn (infoOfKnowledge K) → K ∅ = ∅) := by
  have h : ∀ ω, ω ∈ K ∅ → infoOfKnowledge K ω = ∅ := fun ω hω =>
    Set.eq_empty_of_subset_empty (Set.sInter_subset_of_mem hω)
  refine ⟨h, fun hP => Set.eq_empty_of_forall_notMem fun ω hω => ?_⟩
  exact (hP ω).ne_empty (h ω hω)

/-- **Exercise 71.1 (a)** (O&R, p. 71). For any `P : Ω → Set Ω` (no P1, P2 or nonemptiness), the
information function derived by (70.1) from the knowledge function (69.3) of `P` is `P`. -/
theorem exercise_71_1_a (P : Ω → Set Ω) : infoOfKnowledge (knowledgeFn P) = P := by
  funext ω
  ext x
  simp only [mem_infoOfKnowledge, mem_knowledgeFn]
  exact ⟨fun h => h (P ω) subset_rfl, fun hx _ hE => hE hx⟩

/-- The core of Exercise 71.1 (b): if `K` is monotone (K2) and `ω ∈ K(P(ω))` for the set `P(ω)`
of (70.1), then the knowledge function (69.3) of `P` is `K`. -/
theorem knowledgeFn_infoOfKnowledge {K : Set Ω → Set Ω} (h2 : KnowledgeK2 K)
    (hP : ∀ ω, ω ∈ K (infoOfKnowledge K ω)) : knowledgeFn (infoOfKnowledge K) = K := by
  funext E
  ext ω
  rw [mem_knowledgeFn]
  exact ⟨fun h => h2 _ _ h (hP ω), fun hω => Set.sInter_subset_of_mem hω⟩

/-- Under K1 and K3, `K` commutes with finite intersections: if `ω ∈ K(E)` for every member `E`
of a finite family `s`, then `ω ∈ K(⋂ s)`. -/
theorem knowledge_mem_sInter_finset {K : Set Ω → Set Ω}
    (h1 : KnowledgeK1 K) (h3 : KnowledgeK3 K) (ω : Ω) (s : Finset (Set Ω)) :
    (∀ E ∈ s, ω ∈ K E) → ω ∈ K (⋂₀ (s : Set (Set Ω))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.coe_empty, Set.sInter_empty, h1]
    exact Set.mem_univ ω
  | insert E s _ ih =>
    intro hs
    rw [Finset.coe_insert, Set.sInter_insert, ← h3]
    exact ⟨hs E (Finset.mem_insert_self E s),
      ih fun F hF => hs F (Finset.mem_insert_of_mem hF)⟩

/-- Under K1 and K3, on a finite `Ω`, `ω ∈ K(P(ω))` for the set `P(ω)` of (70.1). -/
theorem knowledge_mem_infoOfKnowledge [Finite Ω] {K : Set Ω → Set Ω}
    (h1 : KnowledgeK1 K) (h3 : KnowledgeK3 K) (ω : Ω) : ω ∈ K (infoOfKnowledge K ω) := by
  classical
  have hfin : ({E | ω ∈ K E} : Set (Set Ω)).Finite := Set.toFinite _
  have h := knowledge_mem_sInter_finset h1 h3 ω hfin.toFinset fun E hE =>
    (hfin.mem_toFinset).mp hE
  rwa [hfin.coe_toFinset] at h

/-- **Exercise 71.1 (b)** (O&R, p. 71), for finite `Ω`: if `K` satisfies K1, K2 and K3, `P` is
derived from `K` by (70.1) and `K'` from `P` by (69.3), then `K' = K`. (False for infinite `Ω`:
`exercise_71_1_b_printed_false`.) -/
theorem exercise_71_1_b [Finite Ω] (K : Set Ω → Set Ω) (h1 : KnowledgeK1 K) (h2 : KnowledgeK2 K)
    (h3 : KnowledgeK3 K) : knowledgeFn (infoOfKnowledge K) = K :=
  knowledgeFn_infoOfKnowledge h2 (knowledge_mem_infoOfKnowledge h1 h3)

/-- **Exercise 71.1 (b)** (O&R, p. 71), the general true version for any `Ω`: if `K` commutes with
arbitrary intersections (`K(⋂ S) = ⋂_{E ∈ S} K(E)`, which contains K1, K2 and K3) then
`K' = K`. -/
theorem exercise_71_1_b_of_sInter (K : Set Ω → Set Ω)
    (hK : ∀ S : Set (Set Ω), K (⋂₀ S) = ⋂ E ∈ S, K E) : knowledgeFn (infoOfKnowledge K) = K := by
  have h2 : KnowledgeK2 K := by
    intro E F hEF ω hω
    have h := hK {E, F}
    rw [Set.sInter_pair, Set.inter_eq_left.mpr hEF] at h
    rw [h] at hω
    exact Set.mem_iInter₂.mp hω F (Set.mem_insert_of_mem E rfl)
  refine knowledgeFn_infoOfKnowledge h2 fun ω => ?_
  rw [infoOfKnowledge, hK]
  exact Set.mem_iInter₂.mpr fun _ hE => hE

/-- The knowledge function of the counterexample to Exercise 71.1 (b): on `Ω = ℕ`, `K(E) = Ω` if
`E` is cofinite and `K(E) = ∅` otherwise. -/
def cofiniteKnowledge (E : Set ℕ) : Set ℕ :=
  {_ω | Eᶜ.Finite}

/-- **Exercise 71.1 (b)** (O&R, p. 71), printed claim false for infinite `Ω`: on `Ω = ℕ` the
knowledge function "`K(E) = Ω` iff `E` is cofinite, else `∅`" satisfies K1, K2, K3 and even
`K(∅) = ∅`, but the derived `P` of (70.1) is empty everywhere and `K' ≠ K`. -/
theorem exercise_71_1_b_printed_false :
    KnowledgeK1 cofiniteKnowledge ∧ KnowledgeK2 cofiniteKnowledge ∧
      KnowledgeK3 cofiniteKnowledge ∧ cofiniteKnowledge ∅ = ∅ ∧
      infoOfKnowledge cofiniteKnowledge = (fun _ => ∅) ∧
      knowledgeFn (infoOfKnowledge cofiniteKnowledge) ≠ cofiniteKnowledge := by
  have hK1 : KnowledgeK1 cofiniteKnowledge := by
    apply Set.eq_univ_of_forall
    intro ω
    change (Set.univ : Set ℕ)ᶜ.Finite
    rw [Set.compl_univ]
    exact Set.finite_empty
  have hK2 : KnowledgeK2 cofiniteKnowledge := fun E F hEF _ hE =>
    Set.Finite.subset hE (Set.compl_subset_compl.mpr hEF)
  have hK3 : KnowledgeK3 cofiniteKnowledge := by
    intro E F
    ext ω
    change Eᶜ.Finite ∧ Fᶜ.Finite ↔ (E ∩ F)ᶜ.Finite
    rw [Set.compl_inter, Set.finite_union]
  have hempty : cofiniteKnowledge ∅ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hω
    change (∅ : Set ℕ)ᶜ.Finite at hω
    rw [Set.compl_empty] at hω
    exact Set.infinite_univ hω
  have hP : infoOfKnowledge cofiniteKnowledge = fun _ => ∅ := by
    funext ω
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h := (mem_infoOfKnowledge _ ω x).mp hx {x}ᶜ (by
      change ({x}ᶜ : Set ℕ)ᶜ.Finite
      rw [compl_compl]
      exact Set.finite_singleton x)
    exact h rfl
  refine ⟨hK1, hK2, hK3, hempty, hP, fun h => ?_⟩
  have h0 := congrFun h ∅
  rw [hP, hempty] at h0
  have : (0 : ℕ) ∈ knowledgeFn (fun _ : ℕ => (∅ : Set ℕ)) ∅ := Set.empty_subset _
  rw [h0] at this
  exact this

/-- **Exercise 71.1 (b)** (O&R, p. 71), remark: for finite `Ω` and `K` satisfying K1 and K3, the
`P` of (70.1) is an information function (nonempty values, Definition 68.1) if and only if
`K(∅) = ∅`. (The "if" direction fails for `Ω = ℕ`: `exercise_71_1_b_printed_false`.) -/
theorem exercise_71_1_b_isInfoFn_iff [Finite Ω] (K : Set Ω → Set Ω) (h1 : KnowledgeK1 K)
    (h3 : KnowledgeK3 K) : IsInfoFn (infoOfKnowledge K) ↔ K ∅ = ∅ := by
  refine ⟨(claim_5_1_p_empty K).2, fun h ω => Set.nonempty_iff_ne_empty.mpr fun he => ?_⟩
  have hω := knowledge_mem_infoOfKnowledge h1 h3 ω
  rw [he, h] at hω
  exact hω

/-! ### Bridges to projects 01 and 02 -/

/-- Bridge to OR2 (`knowsEvent`, p. 48): the knowledge function of a `Finset`-valued information
function is `knowledgeFn` of its coercion to sets. -/
theorem knowsEvent_eq_knowledgeFn (P : Ω → Finset Ω) (E : Set Ω) :
    MixedCorrelatedEvolutionary.knowsEvent P E = knowledgeFn (fun ω => (P ω : Set Ω)) E :=
  rfl

/-- Bridge to OR2 (`IsPartitionalInfo`, p. 48): a `Finset`-valued information function is
partitional in OR2's sense iff its coercion satisfies P1 and P2, i.e. is partitional
(Definition 68.2). -/
theorem isPartitionalInfo_iff (P : Ω → Finset Ω) :
    MixedCorrelatedEvolutionary.IsPartitionalInfo P ↔ IsPartitional (fun ω => (P ω : Set Ω)) := by
  rw [isPartitional_iff]
  refine and_congr Iff.rfl (forall₂_congr fun ω ω' => imp_congr Iff.rfl ?_)
  exact Finset.coe_inj.symm

/-- Bridge to OR1 (`BayesianGame.Knows`, §2.6.3): player `i` knows `E` at `ω` in a Bayesian game
iff `ω ∈ K_i(E)` for the (partitional) information function `infoOfSignal (G.signal i)`. -/
theorem bayesianGame_knows_iff {ι : Type*} {A T : ι → Type*}
    (G : StrategicGames.BayesianGame ι Ω A T) (i : ι) (E : Set Ω) (ω : Ω) :
    G.Knows i E ω ↔ ω ∈ knowledgeFn (infoOfSignal (G.signal i)) E :=
  Iff.rfl

end OR.KnowledgeEquilibrium
