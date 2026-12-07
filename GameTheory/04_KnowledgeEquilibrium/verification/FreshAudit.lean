import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Floor.Ring
import ORMixedCorrelatedEvolutionary.CorrelatedExamples
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import ORStrategicGames.BayesianExamples
import ORRationalizability.Dominance
import ORStrategicGames.BayesianGame
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Decision problems with information, and the puzzle of the hats (O&R §5.1.2-5.1.3, pp. 71-72)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5: the end of §5.1.2 (Exercise 71.2)
and §5.1.3 "An Illustrative Example: The Puzzle of the Hats".

* **Exercise 71.2.** An *act* for an information function `P` is `a : Ω → A` with
  `a ω' = a ω` whenever `ω' ∈ P ω` (`IsAct`); its value is the expected utility
  `∑ ω, prob ω * u (a ω, ω)` on a finite `Ω` (`actValue`). If `P'` is coarser than `P`
  (`IsCoarserInfo`: `P ω ⊆ P' ω`), every `P'`-act is a `P`-act, so a best `P'`-act is no better
  than a best `P`-act (`exercise_71_2`); best acts exist for finite `A` (`exists_isBestAct`); the
  gain can be strict (`exercise_71_2_strict`). Partitionality is not needed for the exercise; it
  is needed for the equivalent description of "coarser" by unions of cells (`claim_5_1_q`).
  The contrast with Exercise 28.2 (`claim_5_1_r`) is OR1's `exercise_28_2`.
* **The hats.** States are `c : Fin n → Bool` (`true` = white); `numWhite c` counts white hats.
  After `t - 1` silent counts the states still possible are those with at least `t` white hats,
  and individual `i`'s information is `hatInfo t i c` (agree with `c` off `i`, at least `t`
  whites). The event "i knows the colour of his hat" is `hatKnows P i` (`claim_5_1_v`).
  The core result `hatKnows_hatInfo_iff`: in a state with `k ≥ t` white hats, `i` knows his
  colour at stage `t` iff `t = k` and his hat is white. The book's recursion
  `Pᵢᵗ⁺¹(c) = Pᵢᵗ(c) \ Fᵗ` (with `Fᵗ` the states in which somebody raises a hand) is the process
  `hatProcess`, and `hatProcess_eq` shows it equals `hatInfo`. `claim_5_1_y` is the k-stage
  theorem: with `k ≥ 1` white hats nobody raises a hand at the counts `1, …, k - 1`, and at the
  count `k` exactly the white-hatted individuals do.

Departures: Exercise 71.2 is proved without partitionality and "best act" is made precise as a
maximiser (which exists for finite `A`); the book defines `Pᵢᵗ` only on states not yet excluded,
here it is defined on all states and coincides with the book's on them.
-/

namespace OR.KnowledgeEquilibrium

/-! ### Exercise 71.2: a decision problem with information (p. 71) -/

variable {Ω A : Type*}

/-- **Exercise 71.2** (O&R, p. 71). An *act* for the information function `P` is a function
`a : Ω → A` with `a ω = a ω'` whenever `ω' ∈ P ω` (the book's "whenever `ω ∈ P(ω)` and
`ω' ∈ P(ω)`"; the first conjunct is automatic under P1). -/
def IsAct (P : Ω → Set Ω) (a : Ω → A) : Prop :=
  ∀ ω ω', ω' ∈ P ω → a ω' = a ω

/-- **Exercise 71.2** (O&R, p. 71). The expected utility `E u(a(ω), ω)` of an act `a` for a
probability `prob` on a finite `Ω`. -/
def actValue [Fintype Ω] (prob : Ω → ℝ) (u : A × Ω → ℝ) (a : Ω → A) : ℝ :=
  ∑ ω, prob ω * u (a ω, ω)

/-- **Exercise 71.2** (O&R, p. 71). `P'` is *coarser* than `P` if `P ω ⊆ P' ω` for all `ω`. -/
def IsCoarserInfo (P' P : Ω → Set Ω) : Prop :=
  ∀ ω, P ω ⊆ P' ω

/-- **Exercise 71.2** (O&R, p. 71). A best act for `P`: an act maximising expected utility among
all acts for `P`. -/
def IsBestAct [Fintype Ω] (P : Ω → Set Ω) (prob : Ω → ℝ) (u : A × Ω → ℝ) (a : Ω → A) : Prop :=
  IsAct P a ∧ ∀ b, IsAct P b → actValue prob u b ≤ actValue prob u a

/-- **Exercise 71.2** (O&R, p. 71). Every act for a coarser information function is an act for
the finer one. -/
theorem isAct_of_coarser {P P' : Ω → Set Ω} (h : IsCoarserInfo P' P) {a : Ω → A}
    (ha : IsAct P' a) : IsAct P a :=
  fun ω ω' hm => ha ω ω' (h ω hm)

/-- **Exercise 71.2** (O&R, p. 71). If `P'` is coarser than `P`, the best act under `P'` is no
better than the best act under `P`. (Partitionality of `P` and `P'` is not needed.) -/
theorem exercise_71_2 [Fintype Ω] {P P' : Ω → Set Ω} (h : IsCoarserInfo P' P) (prob : Ω → ℝ)
    (u : A × Ω → ℝ) {a a' : Ω → A} (ha : IsBestAct P prob u a) (ha' : IsBestAct P' prob u a') :
    actValue prob u a' ≤ actValue prob u a :=
  ha.2 a' (isAct_of_coarser h ha'.1)

/-- **Exercise 71.2** (O&R, p. 71). With finitely many states and actions, a best act exists for
every information function (the constant acts are acts). -/
theorem exists_isBestAct [Fintype Ω] [Finite A] [Nonempty A] (P : Ω → Set Ω) (prob : Ω → ℝ)
    (u : A × Ω → ℝ) : ∃ a, IsBestAct P prob u a := by
  obtain ⟨x⟩ := ‹Nonempty A›
  have hne : ({a | IsAct P a} : Set (Ω → A)).Nonempty := ⟨fun _ => x, fun _ _ _ => rfl⟩
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ (actValue prob u) (Set.toFinite _) hne
  exact ⟨a, ha, fun b hb => hmax b hb⟩

/-- **Exercise 71.2** (O&R, p. 71), the coarsest case is an instance of the hypothesis: the
constant information function `fun _ => Set.univ` is coarser than every `P`. -/
theorem isCoarserInfo_univ (P : Ω → Set Ω) : IsCoarserInfo (fun _ => Set.univ) P :=
  fun _ _ _ => Set.mem_univ _

/-- **Exercise 71.2** (O&R, p. 71). The comparison can be strict: guessing a fair coin `ω` with
payoff `1` for a correct guess, full information (`P ω = {ω}`) gives value `1` with the best act
`id`, while every act under no information (`P ω = Ω`) gives value `1/2`. -/
theorem exercise_71_2_strict :
    IsCoarserInfo (fun _ => Set.univ) (fun ω : Bool => {ω}) ∧
      IsBestAct (fun ω : Bool => {ω}) (fun _ => 1 / 2)
        (fun p : Bool × Bool => if p.1 = p.2 then 1 else 0) id ∧
      actValue (fun _ => 1 / 2) (fun p : Bool × Bool => if p.1 = p.2 then 1 else 0) id = 1 ∧
      ∀ b : Bool → Bool, IsAct (fun _ => Set.univ) b →
        actValue (fun _ => 1 / 2) (fun p : Bool × Bool => if p.1 = p.2 then 1 else 0) b
          = 1 / 2 := by
  refine ⟨isCoarserInfo_univ _, ⟨fun ω ω' h => ?_, fun b _ => ?_⟩, ?_, fun b hb => ?_⟩
  · simp only [Set.mem_singleton_iff] at h
    simp [h]
  · simp only [actValue, Fintype.sum_bool, id, ite_true]
    split_ifs <;> norm_num
  · simp [actValue]
  · have hb' : b false = b true := hb true false (Set.mem_univ _)
    simp only [actValue, Fintype.sum_bool, hb']
    cases b true <;> norm_num

/-- **Claim** (O&R, §5.1.2, p. 71, in Exercise 71.2). For partitional `P` and `P'`,
`P ω ⊆ P' ω` for all `ω` iff each member of the partition induced by `P'` is a union of members
of the partition induced by `P`. -/
theorem claim_5_1_q {P P' : Ω → Set Ω} (hP : IsPartitional P) (hP' : IsPartitional P') :
    IsCoarserInfo P' P ↔ ∀ ω, ∃ S ⊆ Set.range P, P' ω = ⋃₀ S := by
  constructor
  · intro h ω
    refine ⟨P '' P' ω, Set.image_subset_range _ _, ?_⟩
    ext x
    constructor
    · intro hx
      exact ⟨P x, ⟨x, hx, rfl⟩, hP.mem_self x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [← hP'.eq_of_mem hy]
      exact h y hxy
  · intro h ω
    obtain ⟨S, hS, hSeq⟩ := h ω
    have hω : ω ∈ ⋃₀ S := hSeq ▸ hP'.mem_self ω
    obtain ⟨B, hB, hωB⟩ := hω
    obtain ⟨y, rfl⟩ := hS hB
    rw [hP.eq_of_mem hωB, hSeq]
    exact Set.subset_sUnion_of_mem hB

/-- **Claim** (O&R, §5.1.2, p. 71). Contrast of Exercise 71.2 with Exercise 28.2: in a
single-person decision problem more information never hurts, but in a game it can. OR1's
`exercise_28_2`: in `moreInfoGame` player 2 is uninformed, and his equilibrium payoff is strictly
higher than in the equilibrium of each game in which he is informed of the state. -/
theorem claim_5_1_r :
    ∀ a, StrategicGames.moreInfoGame.IsNashEquilibrium a →
      ∀ (t : StrategicGames.moreInfoType 1) ω b,
        (StrategicGames.moreInfoComplete ω).IsNashEquilibrium b →
          StrategicGames.moreInfoU 1 (b, ω) <
            StrategicGames.pmfExpectation (StrategicGames.moreInfoGame.lottery 1 a t)
              (StrategicGames.moreInfoU 1) :=
  StrategicGames.exercise_28_2.2.2.2.2

/-! ### The puzzle of the hats (§5.1.3, pp. 71-72) -/

variable {n : ℕ}

/-- The number `|{i : cᵢ = W}|` of white hats in the configuration `c` (`true` = white). -/
def numWhite (c : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => c i = true).card

/-- Changing one hat from black to white adds one white hat. -/
theorem numWhite_update (c : Fin n → Bool) (i : Fin n) :
    numWhite (Function.update c i true) = numWhite (Function.update c i false) + 1 := by
  have hset : (Finset.univ.filter fun j => Function.update c i true j = true) =
      insert i (Finset.univ.filter fun j => Function.update c i false j = true) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hnot : i ∉ (Finset.univ.filter fun j => Function.update c i false j = true) := by
    simp
  rw [numWhite, numWhite, hset, Finset.card_insert_of_notMem hnot]

theorem numWhite_update_true {c : Fin n → Bool} {i : Fin n} (h : c i = false) :
    numWhite (Function.update c i true) = numWhite c + 1 := by
  have hc : Function.update c i false = c := by
    rw [← h]
    exact Function.update_eq_self i c
  rw [numWhite_update, hc]

theorem numWhite_update_false {c : Fin n → Bool} {i : Fin n} (h : c i = true) :
    numWhite c = numWhite (Function.update c i false) + 1 := by
  have hc : Function.update c i true = c := by
    rw [← h]
    exact Function.update_eq_self i c
  rw [← numWhite_update, hc]

/-- A configuration with at least one white hat has a white-hatted individual. -/
theorem exists_white_of_pos {c : Fin n → Bool} (hc : 1 ≤ numWhite c) : ∃ j, c j = true := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hc
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- Every number `k ≤ n` of white hats occurs (the hypotheses of the hats theorems have
witnesses). -/
theorem exists_numWhite_eq {k : ℕ} (hk : k ≤ n) :
    ∃ c : Fin n → Bool, numWhite c = k := by
  refine ⟨fun i => decide (i.val < k), ?_⟩
  simp only [numWhite, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

/-- **Claim** (O&R, §5.1.3, p. 72). The set of states
`Ω = {c ∈ {B, W}ⁿ : |{i : cᵢ = W}| ≥ 1}` has `2ⁿ - 1` members. -/
theorem claim_5_1_t :
    (Finset.univ.filter fun c : Fin n → Bool => 1 ≤ numWhite c).card = 2 ^ n - 1 := by
  have hneg : (Finset.univ.filter fun c : Fin n → Bool => ¬ 1 ≤ numWhite c) =
      {fun _ => false} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_le,
      Nat.lt_one_iff, numWhite, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Bool.not_eq_true]
    exact ⟨fun h => funext fun i => h (x := i) trivial, fun h i _ => by simp [h]⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun c => 1 ≤ numWhite c)
  rw [hneg, Finset.card_singleton, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hsum
  omega

/-- The information of individual `i` at stage `t` (after `t - 1` counts without a raised hand)
in state `c`: the configurations that agree with `c` except possibly at `i` and have at least
`t` white hats. Stage `1` is the book's `Pᵢ¹` on `Ω`. -/
def hatInfo (t : ℕ) (i : Fin n) (c : Fin n → Bool) : Set (Fin n → Bool) :=
  {c' | (∀ j, j ≠ i → c' j = c j) ∧ t ≤ numWhite c'}

/-- **Claim** (O&R, §5.1.3, p. 72). The event "`i` knows the colour of his hat" under the
information function `P`: `Eᵢ = {c : P(c) ⊆ {c : cᵢ = B} or P(c) ⊆ {c : cᵢ = W}}`, i.e. `i` knows
the event "black" or knows the event "white" (with `knowledgeFn` of (69.3)). -/
def hatKnows (P : (Fin n → Bool) → Set (Fin n → Bool)) (i : Fin n) : Set (Fin n → Bool) :=
  knowledgeFn P {c | c i = false} ∪ knowledgeFn P {c | c i = true}

/-- **Claim** (O&R, §5.1.3, p. 72). `c ∈ Eᵢ` iff `P(c) ⊆ {cᵢ = B}` or `P(c) ⊆ {cᵢ = W}`. -/
theorem claim_5_1_v (P : (Fin n → Bool) → Set (Fin n → Bool)) (i : Fin n) (c : Fin n → Bool) :
    c ∈ hatKnows P i ↔ P c ⊆ {c | c i = false} ∨ P c ⊆ {c | c i = true} :=
  Iff.rfl

theorem eq_update_of_agree {c c' : Fin n → Bool} {i : Fin n} (h : ∀ j, j ≠ i → c' j = c j) :
    c' = Function.update c i (c' i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, h j hj]

/-- `hatInfo t i c` is `{(c₋ᵢ, W), (c₋ᵢ, B)}` intersected with the states having at least `t`
white hats. -/
theorem hatInfo_eq (t : ℕ) (i : Fin n) (c : Fin n → Bool) :
    hatInfo t i c = {Function.update c i true, Function.update c i false} ∩
      {c' | t ≤ numWhite c'} := by
  ext c'
  simp only [hatInfo, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hag, ht⟩
    refine ⟨?_, ht⟩
    rw [eq_update_of_agree hag]
    cases c' i <;> simp
  · rintro ⟨hc' | hc', ht⟩ <;>
    · subst hc'
      exact ⟨fun j hj => Function.update_of_ne hj _ _, ht⟩

/-- The information function `hatInfo t i` satisfies P2 on all configurations. -/
theorem hatInfo_p2 (t : ℕ) (i : Fin n) : InfoP2 (hatInfo t i) := by
  intro c c' hc'
  ext d
  simp only [hatInfo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, ht⟩
    refine ⟨fun j hj => ?_, ht⟩
    rw [hd j hj, hc'.1 j hj]
  · rintro ⟨hd, ht⟩
    refine ⟨fun j hj => ?_, ht⟩
    rw [hd j hj, hc'.1 j hj]

theorem self_mem_hatInfo {t : ℕ} (i : Fin n) {c : Fin n → Bool} (ht : t ≤ numWhite c) :
    c ∈ hatInfo t i c :=
  ⟨fun _ _ => rfl, ht⟩

/-- The information function of stage `t`, restricted to the states not yet excluded
(`t ≤ numWhite c`), is partitional. -/
theorem hatInfo_isPartitional (t : ℕ) (i : Fin n) :
    IsPartitional (fun c : {c : Fin n → Bool // t ≤ numWhite c} =>
      Subtype.val ⁻¹' hatInfo t i c.1) := by
  refine IsPartitional.of_p1_p2 (fun c => self_mem_hatInfo i c.2) ?_
  intro c c' hc'
  change Subtype.val ⁻¹' hatInfo t i c'.1 = Subtype.val ⁻¹' hatInfo t i c.1
  rw [hatInfo_p2 t i c.1 c'.1 hc']

/-- **Claim** (O&R, §5.1.3, p. 72). The initial information function `Pᵢ¹`: if some `j ≠ i` has
a white hat then `Pᵢ¹(c) = {(c₋ᵢ, W), (c₋ᵢ, B)}`; if all others are black and `c ∈ Ω` then
`Pᵢ¹(c) = {c}`; so `Pᵢ¹(c)` has at most two members; and `Pᵢ¹` is partitional on `Ω`. -/
theorem claim_5_1_u (i : Fin n) :
    (∀ c : Fin n → Bool, (∃ j, j ≠ i ∧ c j = true) →
      hatInfo 1 i c = {Function.update c i true, Function.update c i false}) ∧
    (∀ c : Fin n → Bool, 1 ≤ numWhite c → (∀ j, j ≠ i → c j = false) → hatInfo 1 i c = {c}) ∧
    (∀ c : Fin n → Bool, (hatInfo 1 i c).ncard ≤ 2) ∧
    IsPartitional (fun c : {c : Fin n → Bool // 1 ≤ numWhite c} =>
      Subtype.val ⁻¹' hatInfo 1 i c.1) := by
  refine ⟨fun c ⟨j, hji, hj⟩ => ?_, fun c hc hall => ?_, fun c => ?_, hatInfo_isPartitional 1 i⟩
  · rw [hatInfo_eq, Set.inter_eq_left]
    have hpos : ∀ b, 1 ≤ numWhite (Function.update c i b) := by
      intro b
      refine Finset.card_pos.mpr ⟨j, ?_⟩
      simp [Function.update_of_ne hji, hj]
    intro d hd
    rcases hd with rfl | rfl
    · exact hpos true
    · exact hpos false
  · rw [hatInfo_eq]
    have hci : c i = true := by
      by_contra hne
      have hzero : numWhite c = 0 := by
        rw [numWhite, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        by_cases hj : j = i
        · subst hj
          simpa using hne
        · simp [hall j hj]
      omega
    have hup : Function.update c i true = c := by
      rw [← hci]
      exact Function.update_eq_self i c
    have hfalse : numWhite (Function.update c i false) = 0 := by
      rw [numWhite, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hall j hj]
    ext d
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      hup]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hc⟩
  · rw [hatInfo_eq]
    calc (({Function.update c i true, Function.update c i false} : Set (Fin n → Bool)) ∩
          {c' | 1 ≤ numWhite c'}).ncard
        ≤ ({Function.update c i true, Function.update c i false} : Set (Fin n → Bool)).ncard :=
          Set.ncard_inter_le_ncard_left _ _ (Set.toFinite _)
      _ ≤ ({Function.update c i false} : Set (Fin n → Bool)).ncard + 1 :=
          Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]

/-- **The hats, core result** (O&R, §5.1.3, p. 72). In a state `c` with `k = numWhite c ≥ t`
white hats, individual `i` knows the colour of his hat at stage `t` iff `t = k` and his hat is
white. -/
theorem hatKnows_hatInfo_iff {t : ℕ} (i : Fin n) {c : Fin n → Bool} (ht : t ≤ numWhite c) :
    c ∈ hatKnows (hatInfo t i) i ↔ t = numWhite c ∧ c i = true := by
  have hself := self_mem_hatInfo i ht
  rw [claim_5_1_v]
  cases hci : c i
  · -- a black hat: the white alternative `(c₋ᵢ, W)` is still possible
    have hplus : Function.update c i true ∈ hatInfo t i c := by
      rw [hatInfo_eq]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [Set.mem_ofPred_eq, numWhite_update_true hci]
      omega
    simp only [Bool.false_eq_true, and_false, iff_false, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h hplus
      simp at this
    · have := h hself
      simp [hci] at this
  · have hsub : ¬ hatInfo t i c ⊆ {c | c i = false} := by
      intro h
      have := h hself
      simp [hci] at this
    simp only [hsub, false_or, and_true]
    constructor
    · intro h
      by_contra hne
      have hminus : Function.update c i false ∈ hatInfo t i c := by
        rw [hatInfo_eq]
        refine ⟨Or.inr rfl, ?_⟩
        have := numWhite_update_false hci
        simp only [Set.mem_ofPred_eq]
        omega
      have := h hminus
      simp at this
    · intro hk d hd
      rw [hatInfo_eq] at hd
      rcases hd with ⟨rfl | rfl, hd⟩
      · simp
      · have := numWhite_update_false hci
        simp only [Set.mem_ofPred_eq] at hd
        omega

/-- The event "individual `j` knows the colour of his hat" is self-evident for `j` at the
states not yet excluded: `Pⱼᵗ(c) ⊆ Eⱼ` iff `c ∈ Eⱼ` (the book writes `Pⱼ¹(c) ⊆ Eⱼ`). -/
theorem hatInfo_subset_hatKnows_iff {t : ℕ} (j : Fin n) {c : Fin n → Bool}
    (ht : t ≤ numWhite c) :
    hatInfo t j c ⊆ hatKnows (hatInfo t j) j ↔ c ∈ hatKnows (hatInfo t j) j := by
  constructor
  · intro h
    exact h (self_mem_hatInfo j ht)
  · intro h d hd
    change hatInfo t j d ⊆ _ ∨ hatInfo t j d ⊆ _
    rw [hatInfo_p2 t j c d hd]
    exact h

/-- **Claim** (O&R, §5.1.3, p. 72), stage 1. In a state `c ∈ Ω`, some individual `j` has
`Pⱼ¹(c) ⊆ Eⱼ` iff `c` has exactly one white hat; and then individual `i` knows the colour of his
hat iff his hat is the white one, so exactly he raises his hand. -/
theorem claim_5_1_w {c : Fin n → Bool} (hc : 1 ≤ numWhite c) :
    ((∃ j, hatInfo 1 j c ⊆ hatKnows (hatInfo 1 j) j) ↔ numWhite c = 1) ∧
      (numWhite c = 1 → ∀ i, hatInfo 1 i c ⊆ hatKnows (hatInfo 1 i) i ↔ c i = true) := by
  refine ⟨⟨fun ⟨j, hj⟩ => ?_, fun h1 => ?_⟩, fun h1 i => ?_⟩
  · rw [hatInfo_subset_hatKnows_iff j hc, hatKnows_hatInfo_iff j hc] at hj
    exact hj.1.symm
  · obtain ⟨j, hj⟩ := exists_white_of_pos (by omega : 1 ≤ numWhite c)
    refine ⟨j, ?_⟩
    rw [hatInfo_subset_hatKnows_iff j hc, hatKnows_hatInfo_iff j hc]
    exact ⟨h1.symm, hj⟩
  · rw [hatInfo_subset_hatKnows_iff i hc, hatKnows_hatInfo_iff i hc]
    exact ⟨fun h => h.2, fun h => ⟨h1.symm, h⟩⟩

/-- The set of states in which somebody raises a hand under the information functions `P`:
`{c : c ∈ Eⱼ for some j}`. -/
def hatRaised (P : Fin n → (Fin n → Bool) → Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {c | ∃ j, c ∈ hatKnows (P j) j}

/-- Among the states not yet excluded at stage `t ≥ 1`, somebody raises a hand exactly in the
states with `t` white hats: `Fᵗ = {c : |{i : cᵢ = W}| = t}`. -/
theorem hatRaised_hatInfo {t : ℕ} (ht : 1 ≤ t) {c : Fin n → Bool} (hc : t ≤ numWhite c) :
    c ∈ hatRaised (hatInfo t) ↔ numWhite c = t := by
  constructor
  · rintro ⟨j, hj⟩
    exact ((hatKnows_hatInfo_iff j hc).mp hj).1.symm
  · intro hk
    obtain ⟨j, hj⟩ := exists_white_of_pos (by omega : 1 ≤ numWhite c)
    exact ⟨j, (hatKnows_hatInfo_iff j hc).mpr ⟨hk.symm, hj⟩⟩

/-- The book's update rule: after a count `t ≥ 1` without a raised hand every individual learns
that the state is not in `Fᵗ`, `Pᵢᵗ⁺¹(c) = Pᵢᵗ(c) \ Fᵗ`. -/
theorem hatInfo_succ {t : ℕ} (ht : 1 ≤ t) (i : Fin n) (c : Fin n → Bool) :
    hatInfo (t + 1) i c = hatInfo t i c \ hatRaised (hatInfo t) := by
  ext d
  constructor
  · rintro ⟨hag, hd⟩
    refine ⟨⟨hag, by omega⟩, fun hr => ?_⟩
    have := (hatRaised_hatInfo ht (by omega : t ≤ numWhite d)).mp hr
    omega
  · rintro ⟨⟨hag, hd⟩, hr⟩
    refine ⟨hag, ?_⟩
    by_contra hlt
    exact hr ((hatRaised_hatInfo ht hd).mpr (by omega))

/-- The information process of the puzzle, as the book defines it: at the first count
(`m = 0`) individual `i` has `Pᵢ¹`; after the count `m + 1` without a raised hand,
`Pᵢᵐ⁺²(c) = Pᵢᵐ⁺¹(c) \ Fᵐ⁺¹`, where `Fᵐ⁺¹` is the set of states in which somebody raises a hand
at that count. So `hatProcess m` is the information at the count `m + 1`. -/
def hatProcess (n : ℕ) : ℕ → Fin n → (Fin n → Bool) → Set (Fin n → Bool)
  | 0 => fun i c => hatInfo 1 i c
  | m + 1 => fun i c => hatProcess n m i c \ hatRaised (hatProcess n m)

/-- The process of the book is `hatInfo`: at the count `m + 1` the information is
`hatInfo (m + 1)`. -/
theorem hatProcess_eq (m : ℕ) : hatProcess n m = hatInfo (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i c
    simp only [hatProcess, ih]
    exact (hatInfo_succ (by omega) i c).symm

/-- **Claim** (O&R, §5.1.3, p. 72), stage 2. For `c ∉ F¹` (at least two white hats):
`Pᵢ²(c) = Pᵢ¹(c) \ F¹`; `Pᵢ²(c) = {c}` if `cᵢ = W` and exactly one other hat is white, and
`Pᵢ²(c) = Pᵢ¹(c)` otherwise; in states with exactly two white hats exactly the two white-hatted
individuals know their colour at stage 2; `F² = {c : exactly two white hats}` among the states
not excluded; and `Pᵢ³(c) = Pᵢ²(c) \ F²`. -/
theorem claim_5_1_x (i : Fin n) {c : Fin n → Bool} (hc : 2 ≤ numWhite c) :
    hatProcess n 1 i c = hatInfo 1 i c \ hatRaised (hatInfo 1) ∧
    (numWhite c = 2 ∧ c i = true → hatProcess n 1 i c = {c}) ∧
    (¬ (numWhite c = 2 ∧ c i = true) → hatProcess n 1 i c = hatProcess n 0 i c) ∧
    (numWhite c = 2 → (c ∈ hatKnows (hatProcess n 1 i) i ↔ c i = true)) ∧
    (c ∈ hatRaised (hatProcess n 1) ↔ numWhite c = 2) ∧
    hatProcess n 2 i c = hatProcess n 1 i c \ hatRaised (hatProcess n 1) := by
  have h1 : hatProcess n 1 = hatInfo 2 := hatProcess_eq 1
  have h0 : hatProcess n 0 = hatInfo 1 := hatProcess_eq 0
  refine ⟨by rw [h1]; exact hatInfo_succ le_rfl i c, fun ⟨hk, hci⟩ => ?_, fun hnot => ?_,
    fun hk => ?_, ?_, rfl⟩
  · rw [h1, hatInfo_eq]
    have := numWhite_update_false hci
    have hup : Function.update c i true = c := by
      rw [← hci]
      exact Function.update_eq_self i c
    ext d
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      hup]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hc⟩
  · rw [h1, h0, hatInfo_eq, hatInfo_eq]
    ext d
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hw⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hw⟩
      refine ⟨hd, ?_⟩
      rcases hd with rfl | rfl
      · cases hci : c i
        · rw [numWhite_update_true hci]
          omega
        · have hup : Function.update c i true = c := by
            rw [← hci]
            exact Function.update_eq_self i c
          rw [hup]
          exact hc
      · cases hci : c i
        · have hup : Function.update c i false = c := by
            rw [← hci]
            exact Function.update_eq_self i c
          rw [hup]
          exact hc
        · have := numWhite_update_false hci
          have : numWhite c ≠ 2 := fun h2 => hnot ⟨h2, hci⟩
          omega
  · rw [h1, hatKnows_hatInfo_iff i hc]
    exact ⟨fun h => h.2, fun h => ⟨hk.symm, h⟩⟩
  · rw [h1]
    exact hatRaised_hatInfo (by norm_num) hc

/-- **Claim** (O&R, §5.1.3, p. 72): "if `k` hats are white then no one raises a hand until the
observer counts `k`, at which point the `k` individuals with white hats do so". For any number
`n` of individuals and any state `c` with `k ≥ 1` white hats: at every count `m + 1 < k` nobody
knows the colour of his hat under the book's information process, and at the count `k` exactly
the individuals with white hats know it. -/
theorem claim_5_1_y {c : Fin n → Bool} {k : ℕ} (hk : numWhite c = k) (hk1 : 1 ≤ k) :
    (∀ m, m + 1 < k → ∀ i, c ∉ hatKnows (hatProcess n m i) i) ∧
      ∀ i, c ∈ hatKnows (hatProcess n (k - 1) i) i ↔ c i = true := by
  refine ⟨fun m hm i hi => ?_, fun i => ?_⟩
  · rw [hatProcess_eq] at hi
    have := (hatKnows_hatInfo_iff i (by omega : m + 1 ≤ numWhite c)).mp hi
    omega
  · rw [hatProcess_eq, Nat.sub_add_cancel hk1, hatKnows_hatInfo_iff i (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨hk.symm, h⟩⟩

/-- **Claim** (O&R, §5.1.3, p. 72), the answer to the puzzle: with `k ≥ 1` white hats the first
count at which somebody raises a hand is `k`. -/
theorem claim_5_1_y_first {c : Fin n → Bool} {k : ℕ} (hk : numWhite c = k) (hk1 : 1 ≤ k) :
    c ∈ hatRaised (hatProcess n (k - 1)) ∧ ∀ m, m + 1 < k → c ∉ hatRaised (hatProcess n m) := by
  obtain ⟨hbefore, hat⟩ := claim_5_1_y hk hk1
  refine ⟨?_, fun m hm ⟨j, hj⟩ => hbefore m hm j hj⟩
  obtain ⟨j, hj⟩ := exists_white_of_pos (by omega : 1 ≤ numWhite c)
  exact ⟨j, (hat j).mpr hj⟩

end OR.KnowledgeEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Common knowledge (O&R §5.2, pp. 73-75)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.2 "Common Knowledge".
Individuals are indexed by an arbitrary type `ι`, with information functions
`P : ι → Ω → Set Ω` on an arbitrary state space `Ω`; individual `i`'s knowledge function is
`knowledgeFn (P i)` (Information.lean).

* **Mutual knowledge** (`IsMutualKnowledge`, `claim_5_2_a`): every individual knows `E`.
* **Definition 73.1** (two individuals, knowledge functions `K₁`, `K₂`): `altKnows K₁ K₂ n E`
  is the alternating word of length `n + 1` whose outermost operator is `K₁`
  (`K₁(E)`, `K₁(K₂(E))`, `K₁(K₂(K₁(E)))`, ...), and `IsCommonKnowledgeAlt K₁ K₂ E ω` says
  that `ω` belongs to every set of the sequence `K₁(E), K₂(E), K₁(K₂(E)), K₂(K₁(E)), ...`.
* **n individuals, all words** (`knowsIter`, `IsCommonKnowledgeWords`; `claim_5_2_b`): `ω` is in
  `K_{i₁}(K_{i₂}(⋯K_{i_k}(E)⋯))` for every nonempty list of individuals (repetitions allowed).
  This is OR2's `IsCommonKnowledgeAt` for `Set`-valued cells (`isCommonKnowledgeAt_iff_words`).
* **Definition 73.2** for any `ι` (`IsSelfEvident`, `IsCommonKnowledge`): `E` is common
  knowledge at `ω` if some self-evident `F` has `ω ∈ F ⊆ E`. This is the notion later modules
  use; `commonKnowledgeSet P E` (the states at which `E` is common knowledge) is the largest
  self-evident subset of `E`.
* **Relations.** Definition 73.2 implies the all-words notion for every `P`, and the all-words
  notion implies Definition 73.1 for every `P₁`, `P₂`. Under P1 (and `ι` nonempty) the
  all-words notion is equivalent to Definition 73.2 (`isCommonKnowledgeWords_iff`).
  **Proposition 74.2** holds for any `Ω` (`proposition_74_2_general`); the printed finite form
  is `proposition_74_2`. Without P1, Definition 73.1 does not imply Definition 73.2
  (`proposition_74_2_not_p1`); without partitionality, Definition 73.1 is strictly weaker than
  OR2's all-words notion (`isCommonKnowledgeAlt_gap`).
* **Lemma 74.1** for any set of individuals; **Example 73.3** on `Fin 6`; **claim 5.4 (u)**
  (facts true in every state are common knowledge in every state).

Departures: Example 73.3's "does not contain any event that is self-evident" must read
"nonempty" (`∅` is self-evident); Proposition 74.2 does not need `Ω` finite.
-/

namespace OR.KnowledgeEquilibrium

variable {Ω ι : Type*}

/-! ### Mutual knowledge and Definition 73.1 -/

/-- **Claim** (O&R, §5.2, p. 73): the event `E` is *mutual knowledge* in the state `ω` if every
individual knows `E` in `ω`. -/
def IsMutualKnowledge (P : ι → Ω → Set Ω) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ i, ω ∈ knowledgeFn (P i) E

/-- **Claim** (O&R, §5.2, p. 73). `E` is mutual knowledge at `ω` iff `ω ∈ ⋂ᵢ Kᵢ(E)`. -/
theorem claim_5_2_a (P : ι → Ω → Set Ω) (E : Set Ω) (ω : Ω) :
    IsMutualKnowledge P E ω ↔ ω ∈ ⋂ i, knowledgeFn (P i) E := by
  simp only [IsMutualKnowledge, Set.mem_iInter]

/-- The alternating iterates of two knowledge functions (Definition 73.1, O&R, p. 73):
`altKnows K₁ K₂ n E` is the composition of `n + 1` alternating operators applied to `E` whose
outermost operator is `K₁`: `K₁(E)`, `K₁(K₂(E))`, `K₁(K₂(K₁(E)))`, ... -/
def altKnows (K₁ K₂ : Set Ω → Set Ω) : ℕ → Set Ω → Set Ω
  | 0, E => K₁ E
  | n + 1, E => K₁ (altKnows K₂ K₁ n E)

@[simp]
theorem altKnows_zero (K₁ K₂ : Set Ω → Set Ω) (E : Set Ω) : altKnows K₁ K₂ 0 E = K₁ E :=
  rfl

@[simp]
theorem altKnows_succ (K₁ K₂ : Set Ω → Set Ω) (n : ℕ) (E : Set Ω) :
    altKnows K₁ K₂ (n + 1) E = K₁ (altKnows K₂ K₁ n E) :=
  rfl

/-- **Definition 73.1** (O&R, p. 73). For knowledge functions `K₁` and `K₂` of individuals 1
and 2, the event `E` is *common knowledge between 1 and 2 in the state `ω`* if `ω` is a member
of every set in the sequence `K₁(E), K₂(E), K₁(K₂(E)), K₂(K₁(E)), ...` (all alternating
compositions, starting with either individual). -/
def IsCommonKnowledgeAlt (K₁ K₂ : Set Ω → Set Ω) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ n, ω ∈ altKnows K₁ K₂ n E ∧ ω ∈ altKnows K₂ K₁ n E

/-- **Definition 73.1** (O&R, p. 73), the printed sequence: its first four members are
`K₁(E), K₂(E), K₁(K₂(E)), K₂(K₁(E))`, and `E` is common knowledge at `ω` iff `ω` belongs to
every member `altKnows K₁ K₂ n E`, `altKnows K₂ K₁ n E` of the sequence. -/
theorem definition_73_1 (K₁ K₂ : Set Ω → Set Ω) (E : Set Ω) (ω : Ω) :
    (altKnows K₁ K₂ 0 E = K₁ E ∧ altKnows K₂ K₁ 0 E = K₂ E ∧
      altKnows K₁ K₂ 1 E = K₁ (K₂ E) ∧ altKnows K₂ K₁ 1 E = K₂ (K₁ E)) ∧
    (IsCommonKnowledgeAlt K₁ K₂ E ω ↔
      ∀ S ∈ Set.range (fun n => altKnows K₁ K₂ n E) ∪ Set.range (fun n => altKnows K₂ K₁ n E),
        ω ∈ S) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨?_, fun h n => ⟨h _ (Or.inl ⟨n, rfl⟩), h _ (Or.inr ⟨n, rfl⟩)⟩⟩⟩
  rintro h S (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact (h n).1
  · exact (h n).2

/-- Definition 73.1 is symmetric in the two individuals. -/
theorem IsCommonKnowledgeAlt.symm {K₁ K₂ : Set Ω → Set Ω} {E : Set Ω} {ω : Ω}
    (h : IsCommonKnowledgeAlt K₁ K₂ E ω) : IsCommonKnowledgeAlt K₂ K₁ E ω :=
  fun n => (h n).symm

/-- Every alternating iterate is `K₁` applied to some event. -/
theorem altKnows_eq_apply (K₁ K₂ : Set Ω → Set Ω) (n : ℕ) (E : Set Ω) :
    ∃ X, altKnows K₁ K₂ n E = K₁ X := by
  cases n with
  | zero => exact ⟨E, rfl⟩
  | succ n => exact ⟨_, rfl⟩

/-- Under monotone knowledge functions the alternating iterates are monotone in the event. -/
theorem altKnows_mono {K₁ K₂ : Set Ω → Set Ω} (h₁ : Monotone K₁) (h₂ : Monotone K₂) (n : ℕ) :
    Monotone (altKnows K₁ K₂ n) ∧ Monotone (altKnows K₂ K₁ n) := by
  induction n with
  | zero => exact ⟨h₁, h₂⟩
  | succ n ih => exact ⟨fun _ _ h => h₁ (ih.2 h), fun _ _ h => h₂ (ih.1 h)⟩

/-- **Claim** (O&R, §5.2, p. 74, proof of Proposition 74.2). If `P₁` and `P₂` satisfy P1 (so
that `K₁` and `K₂` satisfy K4), the alternating chain `E ⊇ Kᵢ(E) ⊇ Kⱼ(Kᵢ(E)) ⊇ ⋯` is decreasing:
each iterate is contained in the one obtained by deleting its outermost operator. -/
theorem claim_5_2_d {P₁ P₂ : Ω → Set Ω} (h₁ : InfoP1 P₁) (h₂ : InfoP1 P₂) (E : Set Ω) :
    (altKnows (knowledgeFn P₁) (knowledgeFn P₂) 0 E ⊆ E ∧
      altKnows (knowledgeFn P₂) (knowledgeFn P₁) 0 E ⊆ E) ∧
    ∀ n, altKnows (knowledgeFn P₁) (knowledgeFn P₂) (n + 1) E ⊆
        altKnows (knowledgeFn P₂) (knowledgeFn P₁) n E ∧
      altKnows (knowledgeFn P₂) (knowledgeFn P₁) (n + 1) E ⊆
        altKnows (knowledgeFn P₁) (knowledgeFn P₂) n E :=
  ⟨⟨knowledgeFn_subset h₁ E, knowledgeFn_subset h₂ E⟩,
    fun _ => ⟨knowledgeFn_subset h₁ _, knowledgeFn_subset h₂ _⟩⟩

/-! ### Common knowledge among `n` individuals: all words -/

/-- The iterated knowledge `K_{i₁}(K_{i₂}(⋯K_{i_k}(E)⋯))` for the list `[i₁, …, i_k]` of
individuals (the head of the list is the outermost operator). -/
def knowsIter (P : ι → Ω → Set Ω) (l : List ι) (E : Set Ω) : Set Ω :=
  l.foldr (fun i S => knowledgeFn (P i) S) E

@[simp]
theorem knowsIter_nil (P : ι → Ω → Set Ω) (E : Set Ω) : knowsIter P [] E = E :=
  rfl

@[simp]
theorem knowsIter_cons (P : ι → Ω → Set Ω) (i : ι) (l : List ι) (E : Set Ω) :
    knowsIter P (i :: l) E = knowledgeFn (P i) (knowsIter P l E) :=
  rfl

theorem knowsIter_append (P : ι → Ω → Set Ω) (l₁ l₂ : List ι) (E : Set Ω) :
    knowsIter P (l₁ ++ l₂) E = knowsIter P l₁ (knowsIter P l₂ E) :=
  List.foldr_append

theorem knowsIter_mono (P : ι → Ω → Set Ω) (l : List ι) : Monotone (knowsIter P l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih => exact fun _ _ h => knowledgeFn_mono (P i) (ih h)

/-- Under P1 every iterate of knowledge is contained in the event (K4). -/
theorem knowsIter_subset {P : ι → Ω → Set Ω} (hP : ∀ i, InfoP1 (P i)) (l : List ι)
    (E : Set Ω) : knowsIter P l E ⊆ E := by
  induction l with
  | nil => exact subset_refl E
  | cons i l ih => exact (knowledgeFn_subset (hP i) _).trans ih

@[simp]
theorem knowsIter_univ (P : ι → Ω → Set Ω) (l : List ι) : knowsIter P l Set.univ = Set.univ := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [knowsIter_cons, ih, knowledgeFn_univ]

/-- Common knowledge among the individuals `ι` in the "each knows that each knows ..." sense
(O&R, §5.2, p. 73, first paragraph): `ω ∈ K_{i₁}(K_{i₂}(⋯K_{i_k}(E)⋯))` for every nonempty
list of individuals, repetitions allowed. -/
def IsCommonKnowledgeWords (P : ι → Ω → Set Ω) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ l : List ι, l ≠ [] → ω ∈ knowsIter P l E

/-- **Claim** (O&R, §5.2, p. 73). The informal notion of common knowledge for any number of
individuals ("each knows that all others know it, each knows that all others know that all know
it, and so on") is `IsCommonKnowledgeWords`: it requires that every individual knows `E`
(mutual knowledge) and that for every `i`, `i` knows every event already required. -/
theorem claim_5_2_b (P : ι → Ω → Set Ω) (E : Set Ω) (ω : Ω) :
    IsCommonKnowledgeWords P E ω ↔
      IsMutualKnowledge P E ω ∧
        ∀ i (l : List ι), l ≠ [] → ω ∈ knowledgeFn (P i) (knowsIter P l E) := by
  constructor
  · intro h
    exact ⟨fun i => h [i] (List.cons_ne_nil i []), fun i l _ => h (i :: l) (List.cons_ne_nil i l)⟩
  · rintro ⟨h₁, h₂⟩ l hl
    match l, hl with
    | [i], _ => exact h₁ i
    | i :: j :: l, _ => exact h₂ i (j :: l) (List.cons_ne_nil j l)

/-- Every alternating iterate is an iterate along some nonempty word. -/
theorem altKnows_eq_knowsIter (P : ι → Ω → Set Ω) (n : ℕ) :
    ∀ (a b : ι) (E : Set Ω), ∃ l : List ι, l ≠ [] ∧
      altKnows (knowledgeFn (P a)) (knowledgeFn (P b)) n E = knowsIter P l E := by
  induction n with
  | zero => exact fun a _ _ => ⟨[a], List.cons_ne_nil a [], rfl⟩
  | succ n ih =>
    intro a b E
    obtain ⟨l, -, hl⟩ := ih b a E
    exact ⟨a :: l, List.cons_ne_nil a l, by rw [altKnows_succ, hl, knowsIter_cons]⟩

/-- The all-words notion for two individuals implies Definition 73.1 (for any `P₁`, `P₂`). -/
theorem isCommonKnowledgeAlt_of_words {P₁ P₂ : Ω → Set Ω} {E : Set Ω} {ω : Ω}
    (h : IsCommonKnowledgeWords ![P₁, P₂] E ω) :
    IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂) E ω := by
  intro n
  obtain ⟨l, hl, he⟩ := altKnows_eq_knowsIter ![P₁, P₂] n 0 1 E
  obtain ⟨l', hl', he'⟩ := altKnows_eq_knowsIter ![P₁, P₂] n 1 0 E
  exact ⟨he ▸ h l hl, he' ▸ h l' hl'⟩

/-! ### Definition 73.2: self-evident events -/

/-- **Definition 73.2** (O&R, p. 73), for any set `ι` of individuals: the event `F` is
*self-evident* if `Pᵢ(ω) ⊆ F` for every individual `i` and every `ω ∈ F`. -/
def IsSelfEvident (P : ι → Ω → Set Ω) (F : Set Ω) : Prop :=
  ∀ i, ∀ ω ∈ F, P i ω ⊆ F

/-- **Definition 73.2** (O&R, p. 73), for any set `ι` of individuals: the event `E` is
*common knowledge in the state `ω`* if there is a self-evident event `F` with `ω ∈ F ⊆ E`. -/
def IsCommonKnowledge (P : ι → Ω → Set Ω) (E : Set Ω) (ω : Ω) : Prop :=
  ∃ F, IsSelfEvident P F ∧ ω ∈ F ∧ F ⊆ E

/-- Self-evidence for two individuals: `Pᵢ(ω) ⊆ F` for `i = 1, 2` and all `ω ∈ F`. -/
theorem isSelfEvident_two_iff (P₁ P₂ : Ω → Set Ω) (F : Set Ω) :
    IsSelfEvident ![P₁, P₂] F ↔ ∀ ω ∈ F, P₁ ω ⊆ F ∧ P₂ ω ⊆ F := by
  constructor
  · exact fun h ω hω => ⟨h 0 ω hω, h 1 ω hω⟩
  · intro h i ω hω
    fin_cases i
    · exact (h ω hω).1
    · exact (h ω hω).2

/-- **Definition 73.2** (O&R, p. 73), as printed for two individuals with information functions
`P₁` and `P₂`. -/
theorem definition_73_2 (P₁ P₂ : Ω → Set Ω) (F E : Set Ω) (ω : Ω) :
    (IsSelfEvident ![P₁, P₂] F ↔ ∀ ω ∈ F, P₁ ω ⊆ F ∧ P₂ ω ⊆ F) ∧
    (IsCommonKnowledge ![P₁, P₂] E ω ↔
      ∃ F, (∀ ω ∈ F, P₁ ω ⊆ F ∧ P₂ ω ⊆ F) ∧ ω ∈ F ∧ F ⊆ E) := by
  exact ⟨isSelfEvident_two_iff P₁ P₂ F,
    exists_congr fun F => and_congr_left' (isSelfEvident_two_iff P₁ P₂ F)⟩

/-- A self-evident event is one contained in every individual's knowledge of it. -/
theorem isSelfEvident_iff_subset (P : ι → Ω → Set Ω) (F : Set Ω) :
    IsSelfEvident P F ↔ ∀ i, F ⊆ knowledgeFn (P i) F :=
  Iff.rfl

/-- **Claim** (O&R, §5.2, p. 73). An event `F` is self-evident iff whenever it occurs it is
mutual knowledge (`F ⊆ K₁(F) ∩ K₂(F)` for two individuals); and `E` is common knowledge in
`ω` iff some self-evident event containing `ω` implies `E`. -/
theorem claim_5_2_c (P : ι → Ω → Set Ω) (F E : Set Ω) (ω : Ω) :
    (IsSelfEvident P F ↔ ∀ ω ∈ F, IsMutualKnowledge P F ω) ∧
    (IsCommonKnowledge P E ω ↔ ∃ F, IsSelfEvident P F ∧ ω ∈ F ∧ F ⊆ E) :=
  ⟨⟨fun h ω hω i => h i ω hω, fun h i ω hω => h ω hω i⟩, Iff.rfl⟩

/-- **Claim** (O&R, §5.2, p. 73), two individuals: `F` is self-evident iff
`F ⊆ K₁(F) ∩ K₂(F)`. -/
theorem claim_5_2_c_two (P₁ P₂ : Ω → Set Ω) (F : Set Ω) :
    IsSelfEvident ![P₁, P₂] F ↔ F ⊆ knowledgeFn P₁ F ∩ knowledgeFn P₂ F := by
  rw [isSelfEvident_two_iff]
  exact ⟨fun h ω hω => h ω hω, fun h ω hω => h hω⟩


/-! ### Properties of self-evident events and of common knowledge -/

theorem isSelfEvident_univ (P : ι → Ω → Set Ω) : IsSelfEvident P Set.univ :=
  fun _ _ _ => Set.subset_univ _

theorem isSelfEvident_empty (P : ι → Ω → Set Ω) : IsSelfEvident P ∅ :=
  fun _ _ h => absurd h (Set.notMem_empty _)

/-- Any union of self-evident events is self-evident. -/
theorem isSelfEvident_sUnion {P : ι → Ω → Set Ω} {S : Set (Set Ω)}
    (h : ∀ F ∈ S, IsSelfEvident P F) : IsSelfEvident P (⋃₀ S) := by
  intro i ω hω
  obtain ⟨F, hF, hωF⟩ := Set.mem_sUnion.mp hω
  exact (h F hF i ω hωF).trans (Set.subset_sUnion_of_mem hF)

/-- Any intersection of self-evident events is self-evident. -/
theorem isSelfEvident_sInter {P : ι → Ω → Set Ω} {S : Set (Set Ω)}
    (h : ∀ F ∈ S, IsSelfEvident P F) : IsSelfEvident P (⋂₀ S) :=
  fun i ω hω => Set.subset_sInter fun F hF => h F hF i ω (hω F hF)

theorem IsSelfEvident.inter {P : ι → Ω → Set Ω} {F G : Set Ω} (hF : IsSelfEvident P F)
    (hG : IsSelfEvident P G) : IsSelfEvident P (F ∩ G) :=
  fun i ω hω => Set.subset_inter (hF i ω hω.1) (hG i ω hω.2)

/-- A self-evident event is contained in each iterate of knowledge of itself. -/
theorem IsSelfEvident.subset_knowsIter {P : ι → Ω → Set Ω} {F : Set Ω} (h : IsSelfEvident P F)
    (l : List ι) : F ⊆ knowsIter P l F := by
  induction l with
  | nil => exact subset_refl F
  | cons i l ih => exact fun ω hω => (h i ω hω).trans ih

/-- Under P1 a self-evident event is known exactly where it occurs: `Kᵢ(F) = F`. -/
theorem IsSelfEvident.knowledgeFn_eq {P : ι → Ω → Set Ω} {F : Set Ω} (h : IsSelfEvident P F)
    {i : ι} (hi : InfoP1 (P i)) : knowledgeFn (P i) F = F :=
  Set.Subset.antisymm (knowledgeFn_subset hi F) (h i)

/-- A self-evident event is common knowledge in each of its states. -/
theorem IsSelfEvident.isCommonKnowledge {P : ι → Ω → Set Ω} {F : Set Ω} (h : IsSelfEvident P F)
    {ω : Ω} (hω : ω ∈ F) : IsCommonKnowledge P F ω :=
  ⟨F, h, hω, subset_refl F⟩

/-- An event that is common knowledge in `ω` occurs in `ω`. -/
theorem IsCommonKnowledge.mem {P : ι → Ω → Set Ω} {E : Set Ω} {ω : Ω}
    (h : IsCommonKnowledge P E ω) : ω ∈ E :=
  let ⟨_, _, hω, hFE⟩ := h
  hFE hω

theorem IsCommonKnowledge.mono {P : ι → Ω → Set Ω} {E E' : Set Ω} {ω : Ω}
    (h : IsCommonKnowledge P E ω) (hE : E ⊆ E') : IsCommonKnowledge P E' ω :=
  let ⟨F, hF, hω, hFE⟩ := h
  ⟨F, hF, hω, hFE.trans hE⟩

theorem IsCommonKnowledge.inter {P : ι → Ω → Set Ω} {E E' : Set Ω} {ω : Ω}
    (h : IsCommonKnowledge P E ω) (h' : IsCommonKnowledge P E' ω) :
    IsCommonKnowledge P (E ∩ E') ω :=
  let ⟨F, hF, hω, hFE⟩ := h
  let ⟨F', hF', hω', hFE'⟩ := h'
  ⟨F ∩ F', hF.inter hF', ⟨hω, hω'⟩, Set.inter_subset_inter hFE hFE'⟩

/-- If `E` is common knowledge in `ω`, so is the event "individual `i` knows `E`". -/
theorem IsCommonKnowledge.knows {P : ι → Ω → Set Ω} {E : Set Ω} {ω : Ω}
    (h : IsCommonKnowledge P E ω) (i : ι) : IsCommonKnowledge P (knowledgeFn (P i) E) ω :=
  let ⟨F, hF, hω, hFE⟩ := h
  ⟨F, hF, hω, ((isSelfEvident_iff_subset P F).mp hF i).trans (knowledgeFn_mono (P i) hFE)⟩

/-- If `E` is common knowledge in `ω`, it is common knowledge in every state that any
individual considers possible in `ω`. -/
theorem IsCommonKnowledge.of_mem_info {P : ι → Ω → Set Ω} {E : Set Ω} {ω ω' : Ω}
    (h : IsCommonKnowledge P E ω) (i : ι) (hω' : ω' ∈ P i ω) : IsCommonKnowledge P E ω' :=
  let ⟨F, hF, hω, hFE⟩ := h
  ⟨F, hF, hF i ω hω hω', hFE⟩

/-- The set of states in which `E` is common knowledge (Definition 73.2). -/
def commonKnowledgeSet (P : ι → Ω → Set Ω) (E : Set Ω) : Set Ω :=
  {ω | IsCommonKnowledge P E ω}

theorem mem_commonKnowledgeSet (P : ι → Ω → Set Ω) (E : Set Ω) (ω : Ω) :
    ω ∈ commonKnowledgeSet P E ↔ IsCommonKnowledge P E ω :=
  Iff.rfl

/-- The states in which `E` is common knowledge form a self-evident event. -/
theorem isSelfEvident_commonKnowledgeSet (P : ι → Ω → Set Ω) (E : Set Ω) :
    IsSelfEvident P (commonKnowledgeSet P E) :=
  fun i _ hω _ hω' => IsCommonKnowledge.of_mem_info hω i hω'

theorem commonKnowledgeSet_subset (P : ι → Ω → Set Ω) (E : Set Ω) :
    commonKnowledgeSet P E ⊆ E :=
  fun _ h => h.mem

/-- `commonKnowledgeSet P E` is the largest self-evident event contained in `E`. -/
theorem commonKnowledgeSet_isGreatest (P : ι → Ω → Set Ω) (E : Set Ω) :
    IsGreatest {F | IsSelfEvident P F ∧ F ⊆ E} (commonKnowledgeSet P E) :=
  ⟨⟨isSelfEvident_commonKnowledgeSet P E, commonKnowledgeSet_subset P E⟩,
    fun _ hF _ hω => ⟨_, hF.1, hω, hF.2⟩⟩

/-! ### Relations between the definitions -/

/-- Definition 73.2 implies the all-words notion, for any information functions. -/
theorem IsCommonKnowledge.words {P : ι → Ω → Set Ω} {E : Set Ω} {ω : Ω}
    (h : IsCommonKnowledge P E ω) : IsCommonKnowledgeWords P E ω :=
  let ⟨_, hF, hω, hFE⟩ := h
  fun l _ => knowsIter_mono P l hFE (hF.subset_knowsIter l hω)

/-- Under P1 (and with at least one individual) the all-words notion implies Definition 73.2:
the states at which it holds form a self-evident subset of `E`. No P2 is needed. -/
theorem IsCommonKnowledgeWords.isCommonKnowledge [Nonempty ι] {P : ι → Ω → Set Ω}
    (hP : ∀ i, InfoP1 (P i)) {E : Set Ω} {ω : Ω} (h : IsCommonKnowledgeWords P E ω) :
    IsCommonKnowledge P E ω := by
  refine ⟨{ω' | IsCommonKnowledgeWords P E ω'}, ?_, h, ?_⟩
  · intro i ω' hω' ω'' hω'' l hl
    exact hω' (i :: l) (List.cons_ne_nil i l) hω''
  · intro ω' hω'
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact knowledgeFn_subset (hP i) E (hω' [i] (List.cons_ne_nil i []))

/-- Under P1, with at least one individual, the all-words notion of common knowledge coincides
with Definition 73.2. -/
theorem isCommonKnowledgeWords_iff [Nonempty ι] {P : ι → Ω → Set Ω} (hP : ∀ i, InfoP1 (P i))
    (E : Set Ω) (ω : Ω) : IsCommonKnowledgeWords P E ω ↔ IsCommonKnowledge P E ω :=
  ⟨fun h => h.isCommonKnowledge hP, fun h => h.words⟩

/-- Definition 73.2 implies Definition 73.1, for any information functions `P₁`, `P₂`
(O&R, p. 75, second half of the proof of Proposition 74.2, which does not use partitionality). -/
theorem IsCommonKnowledge.alt {P₁ P₂ : Ω → Set Ω} {E : Set Ω} {ω : Ω}
    (h : IsCommonKnowledge ![P₁, P₂] E ω) :
    IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂) E ω :=
  isCommonKnowledgeAlt_of_words h.words

/-- Key step of Proposition 74.2: under P2 for `Pₐ`, every state of the intersection of the
alternating chain has its `Pₐ`-cell inside every member of the chain. -/
theorem altKnows_info_subset {Pa Pb : Ω → Set Ω} (ha : InfoP2 Pa) {E : Set Ω} {ω : Ω}
    (h : IsCommonKnowledgeAlt (knowledgeFn Pa) (knowledgeFn Pb) E ω) (n : ℕ) :
    Pa ω ⊆ altKnows (knowledgeFn Pa) (knowledgeFn Pb) n E ∧
      Pa ω ⊆ altKnows (knowledgeFn Pb) (knowledgeFn Pa) n E := by
  refine ⟨?_, (h (n + 1)).1⟩
  obtain ⟨X, hX⟩ := altKnows_eq_apply (knowledgeFn Pa) (knowledgeFn Pb) n E
  have hω := (h n).1
  rw [hX] at hω ⊢
  exact knowledgeK5_of_p2 ha X hω

/-- **Proposition 74.2** (O&R, pp. 74-75), for an arbitrary set `Ω` of states: if `P₁` and
`P₂` are partitional, `E` is common knowledge between 1 and 2 in `ω` according to
Definition 73.1 iff it is according to Definition 73.2. (The book assumes `Ω` finite, which is
not needed: the intersection of the whole alternating chain is self-evident.) -/
theorem proposition_74_2_general {P₁ P₂ : Ω → Set Ω} (h₁ : IsPartitional P₁)
    (h₂ : IsPartitional P₂) (E : Set Ω) (ω : Ω) :
    IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂) E ω ↔
      IsCommonKnowledge ![P₁, P₂] E ω := by
  refine ⟨fun h => ?_, fun h => h.alt⟩
  refine ⟨{ω' | IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂) E ω'}, ?_, h, ?_⟩
  · rw [isSelfEvident_two_iff]
    intro ω' hω'
    refine ⟨fun ω'' hω'' n => ?_, fun ω'' hω'' n => ?_⟩
    · have hs := altKnows_info_subset h₁.p2 hω' n
      exact ⟨hs.1 hω'', hs.2 hω''⟩
    · have hs := altKnows_info_subset h₂.p2 (IsCommonKnowledgeAlt.symm hω') n
      exact ⟨hs.2 hω'', hs.1 hω''⟩
  · exact fun ω' hω' => knowledgeFn_subset h₁.p1 E (hω' 0).1

/-- **Proposition 74.2** (O&R, pp. 74-75), as printed: `Ω` finite, `P₁` and `P₂` partitional;
then Definitions 73.1 and 73.2 agree. -/
theorem proposition_74_2 [Finite Ω] {P₁ P₂ : Ω → Set Ω} (h₁ : IsPartitional P₁)
    (h₂ : IsPartitional P₂) (E : Set Ω) (ω : Ω) :
    IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂) E ω ↔
      IsCommonKnowledge ![P₁, P₂] E ω :=
  proposition_74_2_general h₁ h₂ E ω

/-- For partitional `P₁`, `P₂`, all three notions of common knowledge between two individuals
coincide (Definition 73.1, the all-words notion, Definition 73.2). -/
theorem isCommonKnowledgeAlt_iff_words {P₁ P₂ : Ω → Set Ω} (h₁ : IsPartitional P₁)
    (h₂ : IsPartitional P₂) (E : Set Ω) (ω : Ω) :
    IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂) E ω ↔
      IsCommonKnowledgeWords ![P₁, P₂] E ω := by
  have hP : ∀ i, InfoP1 (![P₁, P₂] i) := by
    intro i
    fin_cases i
    · exact h₁.p1
    · exact h₂.p1
  rw [proposition_74_2_general h₁ h₂, isCommonKnowledgeWords_iff hP]

/-- Remark on Proposition 74.2 (O&R, p. 74): without P1, Definition 73.1 does not imply
Definition 73.2. On `Ω = {0, 1}` let `P₁ = P₂ ≡ {1}` (information functions satisfying P2 but
not P1) and `E = {1}`: every iterate of knowledge of `E` is `Ω`, so `E` is common knowledge at
`0` by Definition 73.1 (and in the all-words sense), but no self-evident `F` has `0 ∈ F ⊆ E`. -/
theorem proposition_74_2_not_p1 :
    IsInfoFn (fun _ : Fin 2 => ({1} : Set (Fin 2))) ∧
    InfoP2 (fun _ : Fin 2 => ({1} : Set (Fin 2))) ∧
    ¬InfoP1 (fun _ : Fin 2 => ({1} : Set (Fin 2))) ∧
    IsCommonKnowledgeAlt (knowledgeFn fun _ : Fin 2 => ({1} : Set (Fin 2)))
      (knowledgeFn fun _ : Fin 2 => ({1} : Set (Fin 2))) {1} 0 ∧
    IsCommonKnowledgeWords ![fun _ : Fin 2 => ({1} : Set (Fin 2)), fun _ => {1}] {1} 0 ∧
    ¬IsCommonKnowledge ![fun _ : Fin 2 => ({1} : Set (Fin 2)), fun _ => {1}] {1} 0 := by
  set K := knowledgeFn fun _ : Fin 2 => ({1} : Set (Fin 2)) with hK
  have hKE : K {1} = Set.univ :=
    Set.eq_univ_of_forall fun _ => (mem_knowledgeFn _ _ _).mpr subset_rfl
  have hall : ∀ n, altKnows K K n {1} = Set.univ := by
    intro n
    induction n with
    | zero => exact hKE
    | succ n ih => rw [altKnows_succ, ih, hK, knowledgeFn_univ]
  refine ⟨fun _ => Set.singleton_nonempty 1, fun _ _ _ => rfl, fun h => ?_,
    fun n => ⟨(hall n).symm ▸ Set.mem_univ 0, (hall n).symm ▸ Set.mem_univ 0⟩, ?_,
    fun h => absurd h.mem (by simp)⟩
  · have h0 := h 0
    simp at h0
  · have hstep : ∀ (i : Fin 2) (X : Set (Fin 2)), (1 : Fin 2) ∈ X → ∀ ω,
        ω ∈ knowledgeFn (![fun _ : Fin 2 => ({1} : Set (Fin 2)), fun _ => {1}] i) X := by
      intro i X hX ω
      fin_cases i <;> simpa using hX
    have hone : ∀ l : List (Fin 2), (1 : Fin 2) ∈
        knowsIter ![fun _ : Fin 2 => ({1} : Set (Fin 2)), fun _ => {1}] l {1} := by
      intro l
      induction l with
      | nil => exact Set.mem_singleton 1
      | cons i l ih => exact hstep i _ ih 1
    intro l hl
    obtain ⟨i, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    exact hstep i _ (hone l') 0

/-! ### Lemma 74.1 -/

/-- Lemma 74.1 (a) ⇒ (b), for any information functions: if `Kᵢ(E) = E` for every `i` then
`E` is self-evident. -/
theorem isSelfEvident_of_knowledgeFn_eq {P : ι → Ω → Set Ω} {E : Set Ω}
    (h : ∀ i, knowledgeFn (P i) E = E) : IsSelfEvident P E :=
  fun i ω hω => by
    have hK := hω
    rw [← h i] at hK
    exact hK

/-- Lemma 74.1 (b) ⇒ (c), under P1 only: a self-evident event is the union of the cells
`Pᵢ(ω)`, `ω ∈ E`, for every `i`. -/
theorem IsSelfEvident.eq_sUnion {P : ι → Ω → Set Ω} {E : Set Ω} (h : IsSelfEvident P E)
    {i : ι} (hi : InfoP1 (P i)) : E = ⋃₀ (P i '' E) := by
  refine Set.Subset.antisymm (fun ω hω => Set.mem_sUnion.mpr ⟨P i ω, ⟨ω, hω, rfl⟩, hi ω⟩) ?_
  rintro ω' hω'
  obtain ⟨_, ⟨ω, hω, rfl⟩, hω'P⟩ := Set.mem_sUnion.mp hω'
  exact h i ω hω hω'P

/-- **Lemma 74.1** (O&R, p. 74), for any set `ι` of individuals with partitional information
functions: for an event `E` the following are equivalent:
(a) `Kᵢ(E) = E` for every `i`; (b) `E` is self-evident; (c) for every `i`, `E` is a union of
members of the partition induced by `Pᵢ`. -/
theorem lemma_74_1 {P : ι → Ω → Set Ω} (hP : ∀ i, IsPartitional (P i)) (E : Set Ω) :
    ((∀ i, knowledgeFn (P i) E = E) ↔ IsSelfEvident P E) ∧
    (IsSelfEvident P E ↔ ∀ i, ∃ S ⊆ Set.range (P i), E = ⋃₀ S) := by
  refine ⟨⟨isSelfEvident_of_knowledgeFn_eq, fun h i => h.knowledgeFn_eq (hP i).p1⟩,
    ⟨fun h i => ⟨P i '' E, Set.image_subset_range _ _, h.eq_sUnion (hP i).p1⟩, fun h => ?_⟩⟩
  refine isSelfEvident_of_knowledgeFn_eq fun i => ?_
  obtain ⟨S, hS, hE⟩ := h i
  rw [hE]
  exact claim_5_1_l_union (hP i) hS

/-! ### Example 73.3 -/

/-- Individual 1's information function in Example 73.3 (O&R, p. 73), on `Ω = Fin 6`
(`ωₖ` is `k - 1`): partition `{{ω₁, ω₂}, {ω₃, ω₄, ω₅}, {ω₆}}`. -/
def example733P₁ : Fin 6 → Set (Fin 6) :=
  ![{0, 1}, {0, 1}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {5}]

/-- Individual 2's information function in Example 73.3 (O&R, p. 73): partition
`{{ω₁}, {ω₂, ω₃, ω₄}, {ω₅}, {ω₆}}`. -/
def example733P₂ : Fin 6 → Set (Fin 6) :=
  ![{0}, {1, 2, 3}, {1, 2, 3}, {1, 2, 3}, {4}, {5}]

/-- The information functions of Example 73.3 are partitional. -/
theorem example_73_3_partitional : IsPartitional example733P₁ ∧ IsPartitional example733P₂ := by
  refine ⟨IsPartitional.of_p1_p2 ?_ ?_, IsPartitional.of_p1_p2 ?_ ?_⟩
  · intro ω
    fin_cases ω <;> simp [example733P₁]
  · intro ω ω' h
    fin_cases ω <;> fin_cases ω' <;> simp [example733P₁] at h ⊢
  · intro ω
    fin_cases ω <;> simp [example733P₂]
  · intro ω ω' h
    fin_cases ω <;> fin_cases ω' <;> simp [example733P₂] at h ⊢

/-- **Example 73.3** (O&R, pp. 73-74), the printed iterates for `E = {ω₁, ω₂, ω₃, ω₄}`:
`K₁(E) = {ω₁, ω₂}`, `K₂(E) = E`, `K₂(K₁(E)) = {ω₁}`, `K₁(K₂(E)) = {ω₁, ω₂}`,
`K₁(K₂(K₁(E))) = ∅`, `K₂(K₁(K₂(E))) = {ω₁}`. -/
theorem example_73_3_iterates :
    knowledgeFn example733P₁ {0, 1, 2, 3} = {0, 1} ∧
    knowledgeFn example733P₂ {0, 1, 2, 3} = {0, 1, 2, 3} ∧
    knowledgeFn example733P₂ (knowledgeFn example733P₁ {0, 1, 2, 3}) = {0} ∧
    knowledgeFn example733P₁ (knowledgeFn example733P₂ {0, 1, 2, 3}) = {0, 1} ∧
    knowledgeFn example733P₁
      (knowledgeFn example733P₂ (knowledgeFn example733P₁ {0, 1, 2, 3})) = ∅ ∧
    knowledgeFn example733P₂
      (knowledgeFn example733P₁ (knowledgeFn example733P₂ {0, 1, 2, 3})) = {0} := by
  have h1 : knowledgeFn example733P₁ {0, 1, 2, 3} = {0, 1} := by
    ext ω
    fin_cases ω <;> simp [example733P₁, Set.insert_subset_iff]
  have h2 : knowledgeFn example733P₂ {0, 1, 2, 3} = {0, 1, 2, 3} := by
    ext ω
    fin_cases ω <;> simp [example733P₂]
  have h21 : knowledgeFn example733P₂ {0, 1} = {0} := by
    ext ω
    fin_cases ω <;> simp [example733P₂, Set.insert_subset_iff]
  have h121 : knowledgeFn example733P₁ {0} = ∅ := by
    ext ω
    fin_cases ω <;> simp [example733P₁]
  refine ⟨h1, h2, by rw [h1, h21], by rw [h2, h1], by rw [h1, h21, h121], by rw [h2, h1, h21]⟩

/-- **Example 73.3** (O&R, pp. 73-74): `E = {ω₁, ω₂, ω₃, ω₄}` is common knowledge in no state,
in the sense of Definition 73.1 (since `K₁(K₂(K₁(E))) = ∅`) and of Definition 73.2. -/
theorem example_73_3_not_commonKnowledge (ω : Fin 6) :
    ¬IsCommonKnowledgeAlt (knowledgeFn example733P₁) (knowledgeFn example733P₂)
        {0, 1, 2, 3} ω ∧
      ¬IsCommonKnowledge ![example733P₁, example733P₂] {0, 1, 2, 3} ω := by
  have hnot : ¬IsCommonKnowledgeAlt (knowledgeFn example733P₁) (knowledgeFn example733P₂)
      {0, 1, 2, 3} ω := by
    intro h
    have h2 := (h 2).1
    simp only [altKnows_succ, altKnows_zero] at h2
    rw [example_73_3_iterates.2.2.2.2.1] at h2
    exact h2
  exact ⟨hnot, fun h => hnot h.alt⟩

/-- **Example 73.3** (O&R, p. 73), corrected: `E = {ω₁, ω₂, ω₃, ω₄}` contains no *nonempty*
self-evident event. -/
theorem example_73_3_no_selfEvident (F : Set (Fin 6)) (hFE : F ⊆ {0, 1, 2, 3})
    (hF : IsSelfEvident ![example733P₁, example733P₂] F) : F = ∅ :=
  Set.eq_empty_of_forall_notMem fun ω hω =>
    (example_73_3_not_commonKnowledge ω).2 ⟨F, hF, hω, hFE⟩

/-- **Example 73.3** (O&R, p. 73), as printed, is false: the book says that `E` "does not contain
any event that is self-evident", but `∅ ⊆ E` is self-evident. -/
theorem example_73_3_printed_false :
    ¬∀ F ⊆ ({0, 1, 2, 3} : Set (Fin 6)), ¬IsSelfEvident ![example733P₁, example733P₂] F :=
  fun h => h ∅ (Set.empty_subset _) (isSelfEvident_empty _)

/-- **Example 73.3** (O&R, p. 74): `F = {ω₁, …, ω₅}` is self-evident, `K₁(F) = K₂(F) = F`, and
`F` is common knowledge at every state of `F` in the sense of both definitions. -/
theorem example_73_3_selfEvident :
    IsSelfEvident ![example733P₁, example733P₂] {0, 1, 2, 3, 4} ∧
    knowledgeFn example733P₁ {0, 1, 2, 3, 4} = {0, 1, 2, 3, 4} ∧
    knowledgeFn example733P₂ {0, 1, 2, 3, 4} = {0, 1, 2, 3, 4} ∧
    ∀ ω ∈ ({0, 1, 2, 3, 4} : Set (Fin 6)),
      IsCommonKnowledge ![example733P₁, example733P₂] {0, 1, 2, 3, 4} ω ∧
      IsCommonKnowledgeAlt (knowledgeFn example733P₁) (knowledgeFn example733P₂)
        {0, 1, 2, 3, 4} ω := by
  have h1 : knowledgeFn example733P₁ {0, 1, 2, 3, 4} = {0, 1, 2, 3, 4} := by
    ext ω
    fin_cases ω <;> simp [example733P₁, Set.insert_subset_iff]
  have h2 : knowledgeFn example733P₂ {0, 1, 2, 3, 4} = {0, 1, 2, 3, 4} := by
    ext ω
    fin_cases ω <;> simp [example733P₂, Set.insert_subset_iff]
  have hse : IsSelfEvident ![example733P₁, example733P₂] {0, 1, 2, 3, 4} := by
    rw [isSelfEvident_two_iff]
    intro ω hω
    exact ⟨(Set.ext_iff.mp h1 ω).mpr hω, (Set.ext_iff.mp h2 ω).mpr hω⟩
  exact ⟨hse, h1, h2, fun ω hω =>
    ⟨hse.isCommonKnowledge hω, (hse.isCommonKnowledge hω).alt⟩⟩

/-! ### Bridge to project 02's `IsCommonKnowledgeAt` -/

/-- Bridge to OR2 (`iteratedKnows`, p. 48): iterated knowledge for `Finset`-valued information
functions is `knowsIter` of their coercions to sets. -/
theorem iteratedKnows_eq_knowsIter (P : ι → Ω → Finset Ω) (l : List ι) (E : Set Ω) :
    MixedCorrelatedEvolutionary.iteratedKnows P l E =
      knowsIter (fun i ω => (P i ω : Set Ω)) l E :=
  rfl

/-- Bridge to OR2 (`IsCommonKnowledgeAt`, p. 48): OR2's common knowledge is the all-words
notion for the coerced information functions. -/
theorem isCommonKnowledgeAt_iff_words (P : ι → Ω → Finset Ω) (E : Set Ω) (ω : Ω) :
    MixedCorrelatedEvolutionary.IsCommonKnowledgeAt P E ω ↔
      IsCommonKnowledgeWords (fun i ω => (P i ω : Set Ω)) E ω :=
  Iff.rfl

/-- Bridge to OR2: for partitional `Finset`-valued information functions (P1 suffices) and at
least one individual, OR2's `IsCommonKnowledgeAt` is Definition 73.2. -/
theorem isCommonKnowledgeAt_iff [Nonempty ι] {P : ι → Ω → Finset Ω}
    (hP : ∀ i, MixedCorrelatedEvolutionary.IsPartitionalInfo (P i)) (E : Set Ω) (ω : Ω) :
    MixedCorrelatedEvolutionary.IsCommonKnowledgeAt P E ω ↔
      IsCommonKnowledge (fun i ω => (P i ω : Set Ω)) E ω :=
  isCommonKnowledgeWords_iff (fun i => ((isPartitionalInfo_iff (P i)).mp (hP i)).p1) E ω

/-- Bridge to OR2: for two individuals with partitional `Finset`-valued information functions,
OR2's `IsCommonKnowledgeAt` is Definition 73.1. -/
theorem isCommonKnowledgeAt_iff_alt {P : Fin 2 → Ω → Finset Ω}
    (hP : ∀ i, MixedCorrelatedEvolutionary.IsPartitionalInfo (P i)) (E : Set Ω) (ω : Ω) :
    MixedCorrelatedEvolutionary.IsCommonKnowledgeAt P E ω ↔
      IsCommonKnowledgeAlt (knowledgeFn fun ω => (P 0 ω : Set Ω))
        (knowledgeFn fun ω => (P 1 ω : Set Ω)) E ω := by
  have hfun : (fun i ω => (P i ω : Set Ω)) =
      ![fun ω => (P 0 ω : Set Ω), fun ω => (P 1 ω : Set Ω)] := by
    funext i
    fin_cases i <;> rfl
  rw [isCommonKnowledgeAt_iff_words, hfun,
    isCommonKnowledgeAlt_iff_words ((isPartitionalInfo_iff (P 0)).mp (hP 0))
      ((isPartitionalInfo_iff (P 1)).mp (hP 1))]

/-- The information functions of the gap example (`Fin 3`, `Finset` cells, as in OR2):
`P₁ ≡ {0}`, `P₂(0) = {0}`, `P₂(1) = {2}`, `P₂(2) = {1}` (neither satisfies P1). -/
def ckGapInfo : Fin 2 → Fin 3 → Finset (Fin 3) :=
  ![fun _ => {0}, ![{0}, {2}, {1}]]

/-- Without partitionality, Definition 73.1 is strictly weaker than the all-words notion (OR2's
`IsCommonKnowledgeAt`) and than Definition 73.2: in the gap example, `E = {0, 1}` is common
knowledge at `2` by Definition 73.1 (`K₁(E) = Ω`, `K₂(E) = {0, 2}`, and all later alternating
iterates are `Ω`), but `2 ∉ K₂(K₂(E)) = {0, 1}`. -/
theorem isCommonKnowledgeAlt_gap :
    IsCommonKnowledgeAlt (knowledgeFn fun ω => (ckGapInfo 0 ω : Set (Fin 3)))
        (knowledgeFn fun ω => (ckGapInfo 1 ω : Set (Fin 3))) {0, 1} 2 ∧
      ¬MixedCorrelatedEvolutionary.IsCommonKnowledgeAt ckGapInfo {0, 1} 2 ∧
      ¬IsCommonKnowledge (fun i ω => (ckGapInfo i ω : Set (Fin 3))) {0, 1} 2 := by
  set K₁ := knowledgeFn fun ω => (ckGapInfo 0 ω : Set (Fin 3)) with hK₁
  set K₂ := knowledgeFn fun ω => (ckGapInfo 1 ω : Set (Fin 3)) with hK₂
  have hK₁X : ∀ X : Set (Fin 3), (0 : Fin 3) ∈ X → K₁ X = Set.univ := by
    intro X hX
    refine Set.eq_univ_of_forall fun ω => ?_
    simpa [hK₁, ckGapInfo] using hX
  have hK₂E : (0 : Fin 3) ∈ K₂ {0, 1} ∧ (2 : Fin 3) ∈ K₂ {0, 1} := by
    simp [hK₂, ckGapInfo]
  have hall : ∀ n, altKnows K₁ K₂ n {0, 1} = Set.univ ∧
      ((0 : Fin 3) ∈ altKnows K₂ K₁ n {0, 1} ∧ (2 : Fin 3) ∈ altKnows K₂ K₁ n {0, 1}) := by
    intro n
    induction n with
    | zero => exact ⟨hK₁X _ (by simp), hK₂E⟩
    | succ n ih =>
      rw [altKnows_succ, altKnows_succ, hK₁X _ ih.2.1, ih.1, hK₂, knowledgeFn_univ]
      exact ⟨rfl, Set.mem_univ _, Set.mem_univ _⟩
  have hnot : ¬MixedCorrelatedEvolutionary.IsCommonKnowledgeAt ckGapInfo {0, 1} 2 := by
    intro h
    have h11 := h [1, 1] (List.cons_ne_nil 1 [1])
    rw [iteratedKnows_eq_knowsIter] at h11
    simp [ckGapInfo] at h11
  refine ⟨fun n => ⟨(hall n).1 ▸ Set.mem_univ 2, (hall n).2.2⟩, hnot, fun h => hnot ?_⟩
  exact (isCommonKnowledgeAt_iff_words ckGapInfo _ _).mpr h.words

/-! ### Claim 5.4 (u) -/

/-- **Claim** (O&R, §5.4, p. 81, Exercise 81.1): any fact that is true in all states is common
knowledge in every state, for any individuals and information functions, in the sense of
Definition 73.2 and of the all-words notion (and, for two individuals, of Definition 73.1). -/
theorem claim_5_4_u (P : ι → Ω → Set Ω) {E : Set Ω} (hE : ∀ ω, ω ∈ E) (ω : Ω) :
    IsCommonKnowledge P E ω ∧ IsCommonKnowledgeWords P E ω := by
  have h : IsCommonKnowledge P E ω :=
    ⟨Set.univ, isSelfEvident_univ P, Set.mem_univ ω, fun ω' _ => hE ω'⟩
  exact ⟨h, h.words⟩

/-- **Claim** (O&R, §5.4, p. 81), two individuals, Definition 73.1. -/
theorem claim_5_4_u_alt (P₁ P₂ : Ω → Set Ω) {E : Set Ω} (hE : ∀ ω, ω ∈ E) (ω : Ω) :
    IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂) E ω :=
  (claim_5_4_u ![P₁, P₂] hE ω).1.alt

/-- **Claim** (O&R, §5.4, p. 81), OR2 form: recovers OR2's `isCommonKnowledgeAt_univ` through the
bridge `isCommonKnowledgeAt_iff_words`. -/
theorem claim_5_4_u_or2 (P : ι → Ω → Finset Ω) (ω : Ω) :
    MixedCorrelatedEvolutionary.IsCommonKnowledgeAt P Set.univ ω :=
  (isCommonKnowledgeAt_iff_words P _ ω).mpr (claim_5_4_u _ Set.mem_univ ω).2

end OR.KnowledgeEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Can people agree to disagree? (O&R §5.3, pp. 75-76)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.3. A finite set `Ω` of
states, a common prior `ρ : Ω → ℝ` (nonnegative; normalisation is never needed) and
information functions `P : ι → Ω → Set Ω`.

* **Conditional probabilities and expectations** (`priorCondProb`, `priorCondExp`):
  `ρ(E | C) = ρ(E ∩ C)/ρ(C)` and `E[X | C]`, with Lean's convention `x / 0 = 0` on null sets;
  bridge `priorCondProb_coe` to OR2's `condProbFin`. The event "individual `i` assigns
  probability `η` to `E`" (`assignsProb`, `claim_5_3_d`).
* **Proposition 75.1** (Aumann's agreement theorem): for any set of individuals with
  Definition 73.2 (`agreement`), obtained from OR2's `claim_3_3_g_agreement` through the `Set`
  to `Finset` bridges; as printed for two individuals with Definition 73.1
  (`proposition_75_1`) and with Definition 73.2 (`proposition_75_1_selfEvident`). No
  positivity hypothesis on the cells is needed.
* **Claims 5.3**: the step of the proof on disjoint unions (`claim_5_3_e`,
  `claim_5_3_e_finset`), the Bayesian-game form (`claim_5_3_b`, `pmfProb_posterior_eq`) and the
  claim of OR1 §2.6.3 carried to this chapter (`claim_2_6_g_carried_i`,
  `claim_2_6_g_carried_ii`), and common knowledge of different beliefs under different priors
  (`claim_5_3_c`). Non-vacuity: `proposition_75_1_instance`, `claim_5_3_b_instance`.
* **Exercise 76.1**: posteriors can be commonly known to differ (`exercise_76_1_a`, on `Fin 4`),
  but it cannot be common knowledge that 1's posterior exceeds 2's (`exercise_76_1_b`).
* **Exercise 76.2**: the law of iterated expectations on self-evident events
  (`priorCondExp_tower`); no common knowledge that `E₁[X] > η > E₂[X]` (`exercise_76_2_a`);
  counterexamples without partitional information (`exercise_76_2_b`, P1 holds;
  `exercise_76_2_b_two`, two states).

Departures: the sentence before Proposition 75.1 ("cannot be common knowledge ... that they
assign different posterior probabilities") is false literally (`claim_5_3_b_printed_false`);
it holds for fixed values `η₁ ≠ η₂` (`claim_5_3_b`). The proof's step "for any nonempty
disjoint sets `C` and `D`" needs positive probability (for the conditional probabilities to be
defined); with the convention `x / 0 = 0` it needs no hypothesis at all (`claim_5_3_e`).
-/

namespace OR.KnowledgeEquilibrium

variable {Ω ι : Type*}

/-! ### Conditional probabilities on a finite set of states -/

/-- The conditional probability `ρ(E | C) = ρ(E ∩ C) / ρ(C)` (O&R, §5.3, p. 75) for a weight
`ρ : Ω → ℝ` on a finite set of states; it is `0` when `ρ(C) = 0`. -/
noncomputable def priorCondProb [Fintype Ω] (ρ : Ω → ℝ) (E C : Set Ω) : ℝ :=
  (∑ ω, (E ∩ C).indicator ρ ω) / ∑ ω, C.indicator ρ ω

/-- The conditional expectation `E[X | C] = (∑_{ω ∈ C} ρ(ω) X(ω)) / ρ(C)` of a lottery
(random variable) `X` (O&R, §5.3, p. 76); it is `0` when `ρ(C) = 0`. -/
noncomputable def priorCondExp [Fintype Ω] (ρ : Ω → ℝ) (X : Ω → ℝ) (C : Set Ω) : ℝ :=
  (∑ ω, C.indicator (fun ω => ρ ω * X ω) ω) / ∑ ω, C.indicator ρ ω

/-- The event "individual `i` (with information function `P`) assigns probability `η` to `E`"
(O&R, §5.3, p. 75). -/
def assignsProb [Fintype Ω] (ρ : Ω → ℝ) (P : Ω → Set Ω) (E : Set Ω) (η : ℝ) : Set Ω :=
  {ω | priorCondProb ρ E (P ω) = η}

/-- **Claim** (O&R, §5.3, p. 75). If `ρ(E | Pᵢ(ω)) = ηᵢ` then in `ω` individual `i` assigns
probability `ηᵢ` to `E`; the event "individual `i` assigns probability `ηᵢ` to `E`" is
`{ω ∈ Ω : ρ(E | Pᵢ(ω)) = ηᵢ}`. -/
theorem claim_5_3_d [Fintype Ω] (ρ : Ω → ℝ) (P : Ω → Set Ω) (E : Set Ω) (η : ℝ) (ω : Ω) :
    assignsProb ρ P E η = {ω | priorCondProb ρ E (P ω) = η} ∧
      (ω ∈ assignsProb ρ P E η ↔ priorCondProb ρ E (P ω) = η) :=
  ⟨rfl, Iff.rfl⟩

/-- The total weight `∑_{ω ∈ C} ρ(ω)` of a set of states. -/
theorem sum_indicator_eq_finset_sum [Fintype Ω] (ρ : Ω → ℝ) (C : Finset Ω) :
    ∑ ω, (C : Set Ω).indicator ρ ω = ∑ ω ∈ C, ρ ω :=
  Finset.sum_indicator_subset ρ (Finset.subset_univ C)

/-- Bridge to OR2 (`condProbFin`, p. 48): on `Finset` events and cells the conditional
probability is OR2's `condProbFin`. -/
theorem priorCondProb_coe [Fintype Ω] [DecidableEq Ω] (ρ : Ω → ℝ) (E C : Finset Ω) :
    priorCondProb ρ E C = MixedCorrelatedEvolutionary.condProbFin ρ E C := by
  unfold priorCondProb MixedCorrelatedEvolutionary.condProbFin
  rw [← Finset.coe_inter, sum_indicator_eq_finset_sum, sum_indicator_eq_finset_sum,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- Bridge to OR2 for `Set` events and cells: `ρ(E | C)` is `condProbFin` of the `Finset`s
of their members. -/
theorem priorCondProb_eq_condProbFin [Fintype Ω] [DecidableEq Ω] (ρ : Ω → ℝ) (E C : Set Ω)
    [DecidablePred (· ∈ E)] [DecidablePred (· ∈ C)] :
    priorCondProb ρ E C = MixedCorrelatedEvolutionary.condProbFin ρ
      (Finset.univ.filter (· ∈ E)) (Finset.univ.filter (· ∈ C)) := by
  rw [← priorCondProb_coe]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq]

/-- Conditional probabilities are conditional expectations of indicator lotteries. -/
theorem priorCondProb_eq_condExp [Fintype Ω] (ρ : Ω → ℝ) (E C : Set Ω) :
    priorCondProb ρ E C = priorCondExp ρ (E.indicator 1) C := by
  unfold priorCondProb priorCondExp
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hC : ω ∈ C <;> by_cases hE : ω ∈ E <;> simp [hC, hE]

/-- The partition cells as `Finset`s (for the bridges to OR2). -/
theorem isPartitionalInfo_filter [Fintype Ω] {P : Ω → Set Ω} (hP : IsPartitional P)
    [∀ ω, DecidablePred (· ∈ P ω)] :
    MixedCorrelatedEvolutionary.IsPartitionalInfo fun ω => Finset.univ.filter (· ∈ P ω) := by
  rw [isPartitionalInfo_iff]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq]
  exact hP

/-! ### Proposition 75.1 -/

/-- **Proposition 75.1** (O&R, pp. 75-76), for any set `ι` of individuals and common knowledge
in the sense of Definition 73.2: on a finite set of states with a common prior `ρ ≥ 0` and
partitional information functions, if it is common knowledge in some state `ω₀` that each
individual `i` assigns probability `ηᵢ` to the event `E`, then all the `ηᵢ` are equal. No
normalisation of `ρ` and no positivity of the cells is needed. Obtained from OR2's
`claim_3_3_g_agreement`. -/
theorem agreement [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) {P : ι → Ω → Set Ω}
    (hP : ∀ i, IsPartitional (P i)) (E : Set Ω) (η : ι → ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge P {ω | ∀ i, priorCondProb ρ E (P i ω) = η i} ω₀) (i j : ι) :
    η i = η j := by
  classical
  let Q : ι → Ω → Finset Ω := fun k ω => Finset.univ.filter (· ∈ P k ω)
  have hQ : (fun k ω => (Q k ω : Set Ω)) = P := by
    funext k ω
    simp only [Q, Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq]
  have hset : {ω | ∀ k, MixedCorrelatedEvolutionary.condProbFin ρ
      (Finset.univ.filter (· ∈ E)) (Q k ω) = η k} =
      {ω | ∀ k, priorCondProb ρ E (P k ω) = η k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Q, priorCondProb_eq_condProbFin]
  refine MixedCorrelatedEvolutionary.claim_3_3_g_agreement ρ hρ Q
    (fun k => isPartitionalInfo_filter (hP k)) (Finset.univ.filter (· ∈ E)) η ω₀ ?_ i j
  rw [isCommonKnowledgeAt_iff_words, hQ, hset]
  exact hck.words

/-- **Proposition 75.1** (O&R, pp. 75-76), as printed: `Ω` finite, individuals 1 and 2 with the
same prior and partitional information functions; if it is common knowledge between 1 and 2
(Definition 73.1) in some state `ω*` that 1 assigns probability `η₁` to `E` and 2 assigns
probability `η₂` to `E`, then `η₁ = η₂`. -/
theorem proposition_75_1 [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω) (η₁ η₂ : ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂)
      (assignsProb ρ P₁ E η₁ ∩ assignsProb ρ P₂ E η₂) ω₀) :
    η₁ = η₂ := by
  have hP : ∀ i, IsPartitional (![P₁, P₂] i) := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hset : assignsProb ρ P₁ E η₁ ∩ assignsProb ρ P₂ E η₂ =
      {ω | ∀ i, priorCondProb ρ E (![P₁, P₂] i ω) = ![η₁, η₂] i} := by
    ext ω
    simp [assignsProb, Fin.forall_fin_two]
  rw [proposition_74_2_general h₁ h₂, hset] at hck
  exact agreement ρ hρ hP E ![η₁, η₂] ω₀ hck 0 1

/-- **Proposition 75.1** (O&R, pp. 75-76), with common knowledge in the sense of
Definition 73.2 for the two individuals (equivalent by Proposition 74.2). -/
theorem proposition_75_1_selfEvident [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    {P₁ P₂ : Ω → Set Ω} (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω)
    (η₁ η₂ : ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge ![P₁, P₂] (assignsProb ρ P₁ E η₁ ∩ assignsProb ρ P₂ E η₂) ω₀) :
    η₁ = η₂ :=
  proposition_75_1 ρ hρ h₁ h₂ E η₁ η₂ ω₀ ((proposition_74_2_general h₁ h₂ _ ω₀).mpr hck)

/-! ### The step of the proof on disjoint unions (claim 5.3 (e)) -/

/-- `ρ(E ∩ C) = ρ(E | C) · ρ(C)` for a nonnegative weight `ρ` (also when `ρ(C) = 0`). -/
theorem sum_inter_indicator_eq_mul [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) (E C : Set Ω) :
    ∑ ω, (E ∩ C).indicator ρ ω = priorCondProb ρ E C * ∑ ω, C.indicator ρ ω := by
  by_cases hd : ∑ ω, C.indicator ρ ω = 0
  · rw [hd, mul_zero]
    refine le_antisymm ?_ (Finset.sum_nonneg fun ω _ => Set.indicator_nonneg (fun x _ => hρ x) ω)
    rw [← hd]
    exact Finset.sum_le_sum fun ω _ =>
      Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun x => hρ x) ω
  · exact (div_mul_cancel₀ _ hd).symm

/-- **Claim** (O&R, §5.3, p. 76, proof of Proposition 75.1). For disjoint sets `C` and `D` with
`ρ(E | C) = η` and `ρ(E | D) = η` we have `ρ(E | C ∪ D) = η`. The book asks for `C` and `D`
nonempty; what the textbook definition of `ρ(E | C)` needs is `ρ(C) > 0` and `ρ(D) > 0`. With
the convention `ρ(E | C) = 0` when `ρ(C) = 0` no hypothesis beyond disjointness is needed. -/
theorem claim_5_3_e [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) (E : Set Ω) {C D : Set Ω}
    (hCD : Disjoint C D) {η : ℝ} (hC : priorCondProb ρ E C = η) (hD : priorCondProb ρ E D = η) :
    priorCondProb ρ E (C ∪ D) = η := by
  have hnum : ∑ ω, (E ∩ (C ∪ D)).indicator ρ ω =
      ∑ ω, (E ∩ C).indicator ρ ω + ∑ ω, (E ∩ D).indicator ρ ω := by
    rw [Set.inter_union_distrib_left, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => congrFun (Set.indicator_union_of_disjoint
      (hCD.mono Set.inter_subset_right Set.inter_subset_right) ρ) ω
  have hden : ∑ ω, (C ∪ D).indicator ρ ω = ∑ ω, C.indicator ρ ω + ∑ ω, D.indicator ρ ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => congrFun (Set.indicator_union_of_disjoint hCD ρ) ω
  have hn := sum_inter_indicator_eq_mul hρ E (C ∪ D)
  rw [hnum, sum_inter_indicator_eq_mul hρ E C, sum_inter_indicator_eq_mul hρ E D, hC, hD] at hn
  by_cases hd : ∑ ω, (C ∪ D).indicator ρ ω = 0
  · have hC0 : ∑ ω, C.indicator ρ ω = 0 := by
      have h1 := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) =>
        Set.indicator_nonneg (fun x (_ : x ∈ C) => hρ x) ω
      have h2 := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) =>
        Set.indicator_nonneg (fun x (_ : x ∈ D) => hρ x) ω
      linarith
    rw [← hC]
    unfold priorCondProb
    rw [hd, hC0, div_zero, div_zero]
  · rw [hden] at hd hn
    have : η * (∑ ω, C.indicator ρ ω + ∑ ω, D.indicator ρ ω) =
        priorCondProb ρ E (C ∪ D) * (∑ ω, C.indicator ρ ω + ∑ ω, D.indicator ρ ω) := by
      rw [← hn]
      ring
    exact (mul_right_cancel₀ hd this).symm

/-- **Claim** (O&R, §5.3, p. 76, proof of Proposition 75.1), "by induction": for a nonempty
finite family of pairwise disjoint sets `A k` with `ρ(E | A k) = η` for every `k`, the union
`F = ⋃ₖ A k` has `ρ(E | F) = η`. -/
theorem claim_5_3_e_finset [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) (E : Set Ω)
    {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {A : κ → Set Ω}
    (hdisj : (s : Set κ).PairwiseDisjoint A) {η : ℝ}
    (hA : ∀ k ∈ s, priorCondProb ρ E (A k) = η) :
    priorCondProb ρ E (⋃ k ∈ s, A k) = η := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hA a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hdisj' : (s : Set κ).PairwiseDisjoint A :=
      hdisj.subset (by simp)
    rw [Finset.cons_eq_insert, Finset.set_biUnion_insert]
    refine claim_5_3_e hρ E ?_ (hA a (Finset.mem_cons_self a s))
      (ih hdisj' fun k hk => hA k (Finset.mem_cons_of_mem hk))
    refine Set.disjoint_iUnion₂_right.mpr fun k hk => ?_
    exact hdisj (by simp) (by simp [hk])
      (fun h => ha (h ▸ hk))

/-! ### Conditional expectations: the law of iterated expectations -/

/-- A conditional expectation is a combination of the conditional probabilities of the
states. -/
theorem priorCondExp_eq_sum [Fintype Ω] (ρ X : Ω → ℝ) (C : Set Ω) :
    priorCondExp ρ X C = ∑ v, X v * priorCondProb ρ {v} C := by
  classical
  unfold priorCondExp priorCondProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ ω, ({v} ∩ C).indicator ρ ω = C.indicator ρ v := by
    rw [Finset.sum_eq_single v (fun ω _ hω => by simp [hω]) (by simp)]
    by_cases hv : v ∈ C <;> simp [hv]
  rw [h]
  by_cases hv : v ∈ C <;> simp [hv]
  ring

/-- The law of iterated expectations for probabilities, with `Set` cells (from OR2's
`condProbFin_tower`): on an event `F` with `P(ω) ⊆ F` for all `ω ∈ F`,
`∑_{ω ∈ F} ρ(ω) ρ(E | P(ω)) = ρ(E ∩ F)`. -/
theorem priorCondProb_tower [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P : Ω → Set Ω}
    (hP : IsPartitional P) (E F : Set Ω) (hF : ∀ ω ∈ F, P ω ⊆ F) :
    ∑ ω, F.indicator (fun ω => ρ ω * priorCondProb ρ E (P ω)) ω =
      ∑ ω, (E ∩ F).indicator ρ ω := by
  classical
  have hFc : F = ((Finset.univ.filter (· ∈ F) : Finset Ω) : Set Ω) := by simp
  have hEF : E ∩ F = ((Finset.univ.filter (· ∈ F) ∩ Finset.univ.filter (· ∈ E) :
      Finset Ω) : Set Ω) := by
    ext ω
    simp [and_comm]
  have hT := MixedCorrelatedEvolutionary.condProbFin_tower ρ hρ _ (isPartitionalInfo_filter hP)
    (Finset.univ.filter (· ∈ E)) (Finset.univ.filter (· ∈ F)) (fun ω hω ω' hω' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω hω' ⊢
      exact hF ω hω hω')
  calc ∑ ω, F.indicator (fun ω => ρ ω * priorCondProb ρ E (P ω)) ω
      = ∑ ω ∈ Finset.univ.filter (· ∈ F), ρ ω * priorCondProb ρ E (P ω) := by
        conv_lhs => rw [hFc]
        exact sum_indicator_eq_finset_sum _ _
    _ = ∑ ω ∈ Finset.univ.filter (· ∈ F), ρ ω * MixedCorrelatedEvolutionary.condProbFin ρ
          (Finset.univ.filter (· ∈ E)) (Finset.univ.filter (· ∈ P ω)) :=
        Finset.sum_congr rfl fun ω _ => by rw [priorCondProb_eq_condProbFin]
    _ = ∑ ω ∈ Finset.univ.filter (· ∈ F),
          if ω ∈ Finset.univ.filter (· ∈ E) then ρ ω else 0 := hT
    _ = ∑ ω, (E ∩ F).indicator ρ ω := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hEF, sum_indicator_eq_finset_sum]

/-- The law of iterated expectations (O&R, §5.3, Exercise 76.2), with `Set` cells: on an event
`F` with `P(ω) ⊆ F` for all `ω ∈ F` (a union of cells of the partitional `P`),
`∑_{ω ∈ F} ρ(ω) E[X | P(ω)] = ∑_{ω ∈ F} ρ(ω) X(ω)`. Obtained from `priorCondProb_tower` (hence
OR2's `condProbFin_tower`) by linearity. -/
theorem priorCondExp_tower [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P : Ω → Set Ω}
    (hP : IsPartitional P) (X : Ω → ℝ) (F : Set Ω) (hF : ∀ ω ∈ F, P ω ⊆ F) :
    ∑ ω, F.indicator (fun ω => ρ ω * priorCondExp ρ X (P ω)) ω =
      ∑ ω, F.indicator (fun ω => ρ ω * X ω) ω := by
  classical
  calc ∑ ω, F.indicator (fun ω => ρ ω * priorCondExp ρ X (P ω)) ω
      = ∑ ω, ∑ v, X v * F.indicator (fun ω => ρ ω * priorCondProb ρ {v} (P ω)) ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : ω ∈ F
        · simp only [Set.indicator_of_mem hω]
          rw [priorCondExp_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
        · simp [hω]
    _ = ∑ v, X v * ∑ ω, F.indicator (fun ω => ρ ω * priorCondProb ρ {v} (P ω)) ω := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = ∑ v, X v * ∑ ω, ({v} ∩ F).indicator ρ ω := by
        simp_rw [priorCondProb_tower hρ hP _ F hF]
    _ = ∑ v, F.indicator (fun ω => ρ ω * X ω) v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single v (fun ω _ hω => by simp [hω]) (by simp)]
        by_cases hv : v ∈ F <;> simp [hv]
        ring

/-- The core of Exercises 76.1 and 76.2 (O&R, p. 76): with a common prior and partitional
information it cannot be common knowledge (Definition 73.2) between 1 and 2 that the
conditional expectation of a lottery `X` of individual 1 strictly exceeds that of
individual 2. No positivity hypothesis is needed. -/
theorem not_commonKnowledge_condExp_lt [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {P₁ P₂ : Ω → Set Ω} (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (X : Ω → ℝ) (ω₀ : Ω) :
    ¬IsCommonKnowledge ![P₁, P₂] {ω | priorCondExp ρ X (P₂ ω) < priorCondExp ρ X (P₁ ω)} ω₀ := by
  rintro ⟨F, hF, hω₀, hFS⟩
  have hF₁ : ∀ ω ∈ F, P₁ ω ⊆ F := fun ω hω => hF 0 ω hω
  have hF₂ : ∀ ω ∈ F, P₂ ω ⊆ F := fun ω hω => hF 1 ω hω
  have ht := (priorCondExp_tower hρ h₁ X F hF₁).trans (priorCondExp_tower hρ h₂ X F hF₂).symm
  by_cases hpos : ∃ ω ∈ F, 0 < ρ ω
  · obtain ⟨ω₁, hω₁F, hω₁⟩ := hpos
    refine absurd ht (ne_of_gt (Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₁, Finset.mem_univ _, ?_⟩))
    · by_cases hω : ω ∈ F
      · simp only [Set.indicator_of_mem hω]
        exact mul_le_mul_of_nonneg_left (hFS hω).le (hρ ω)
      · simp [hω]
    · simp only [Set.indicator_of_mem hω₁F]
      exact mul_lt_mul_of_pos_left (hFS hω₁F) hω₁
  · push Not at hpos
    have hzero : ∀ {Q : Ω → Set Ω}, (∀ ω ∈ F, Q ω ⊆ F) → priorCondExp ρ X (Q ω₀) = 0 := by
      intro Q hQ
      have hd : ∑ ω, (Q ω₀).indicator ρ ω = 0 := by
        refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases h : ω ∈ Q ω₀
        · rw [Set.indicator_of_mem h]
          exact le_antisymm (hpos ω (hQ ω₀ hω₀ h)) (hρ ω)
        · exact Set.indicator_of_notMem h ρ
      rw [priorCondExp, hd, div_zero]
    have h := hFS hω₀
    simp only [Set.mem_ofPred_eq, hzero hF₁, hzero hF₂, lt_self_iff_false] at h

/-- **Exercise 76.1** (O&R, p. 76), second part: if two individuals with partitional
information functions have the same prior, it cannot be common knowledge (Definition 73.2)
that the probability assigned to `E` by individual 1 exceeds that assigned by individual 2. -/
theorem exercise_76_1_b [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω) (ω₀ : Ω) :
    ¬IsCommonKnowledge ![P₁, P₂] {ω | priorCondProb ρ E (P₂ ω) < priorCondProb ρ E (P₁ ω)} ω₀ := by
  simp_rw [priorCondProb_eq_condExp]
  exact not_commonKnowledge_condExp_lt hρ h₁ h₂ _ ω₀

/-- **Exercise 76.1** (O&R, p. 76), second part, with common knowledge as in
Definition 73.1. -/
theorem exercise_76_1_b_alt [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω) (ω₀ : Ω) :
    ¬IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂)
      {ω | priorCondProb ρ E (P₂ ω) < priorCondProb ρ E (P₁ ω)} ω₀ := by
  rw [proposition_74_2_general h₁ h₂]
  exact exercise_76_1_b hρ h₁ h₂ E ω₀

/-- **Exercise 76.2** (O&R, p. 76), first part (Milgrom–Stokey): if two individuals with
partitional information functions have the same prior, it cannot be common knowledge
(Definition 73.2) that individual 1 believes the expectation of a lottery `X` to exceed `η`
while individual 2 believes it to be less than `η`. -/
theorem exercise_76_2_a [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (X : Ω → ℝ) (η : ℝ) (ω₀ : Ω) :
    ¬IsCommonKnowledge ![P₁, P₂]
      {ω | η < priorCondExp ρ X (P₁ ω) ∧ priorCondExp ρ X (P₂ ω) < η} ω₀ :=
  fun h => not_commonKnowledge_condExp_lt hρ h₁ h₂ X ω₀ (h.mono fun _ hω => hω.2.trans hω.1)

/-- **Exercise 76.2** (O&R, p. 76), first part, with common knowledge as in
Definition 73.1. -/
theorem exercise_76_2_a_alt [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (X : Ω → ℝ) (η : ℝ) (ω₀ : Ω) :
    ¬IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂)
      {ω | η < priorCondExp ρ X (P₁ ω) ∧ priorCondExp ρ X (P₂ ω) < η} ω₀ := by
  rw [proposition_74_2_general h₁ h₂]
  exact exercise_76_2_a hρ h₁ h₂ X η ω₀

/-! ### Exercise 76.1, first part: an example on `Fin 4` -/

/-- The signals of Exercise 76.1 (example ours), on `Ω = Fin 4` (the book-style states
`1, 2, 3, 4` are `0, 1, 2, 3`): individual 1 learns whether the state is in `{0, 1}` or
`{2, 3}`; individual 2 learns whether it is in `{0, 1, 2}` or is `3`. -/
def ex761Signal : Fin 2 → Fin 4 → Fin 2 :=
  ![![0, 0, 1, 1], ![0, 0, 0, 1]]

/-- The partitional information functions of the example: partitions `{{0, 1}, {2, 3}}` and
`{{0, 1, 2}, {3}}`. -/
def ex761Info (i : Fin 2) : Fin 4 → Set (Fin 4) :=
  infoOfSignal (ex761Signal i)

/-- The uniform prior on `Fin 4`. -/
noncomputable def ex761Prior : Fin 4 → ℝ :=
  fun _ => 1 / 4

/-- The event `E = {0, 3}` of the example. -/
def ex761Event : Set (Fin 4) :=
  {0, 3}

theorem ex761Info_partitional (i : Fin 2) : IsPartitional (ex761Info i) :=
  (isPartitional_infoOfSignal _).1

/-- In the example, individual 1 assigns probability `1/2` to `E` in every state. -/
theorem ex761_post₁ (ω : Fin 4) : priorCondProb ex761Prior ex761Event (ex761Info 0 ω) = 1 / 2 := by
  fin_cases ω <;>
    simp [priorCondProb, Fin.sum_univ_four, ex761Info, ex761Signal,
      ex761Prior, ex761Event] <;> norm_num

/-- In the example, individual 2 assigns probability `1/3` to `E` in the states `0, 1, 2` and
probability `1` in the state `3`. -/
theorem ex761_post₂ (ω : Fin 4) : priorCondProb ex761Prior ex761Event (ex761Info 1 ω) =
    if ω = 3 then 1 else 1 / 3 := by
  fin_cases ω <;>
    simp [priorCondProb, Fin.sum_univ_four, ex761Info, ex761Signal,
      ex761Prior, ex761Event] <;> norm_num

/-- **Exercise 76.1** (O&R, p. 76), first part: two individuals with partitional information
functions and the same (uniform) prior, for whom it is common knowledge in every state that
they assign different probabilities to the event `E`. On `Fin 4` with partitions
`{{0, 1}, {2, 3}}` and `{{0, 1, 2}, {3}}` and `E = {0, 3}`, individual 1 always assigns `1/2`
and individual 2 assigns `1/3` or `1`. Common knowledge holds in the sense of both
Definition 73.2 and Definition 73.1. -/
theorem exercise_76_1_a :
    (∀ i, IsPartitional (ex761Info i)) ∧ (∀ ω, 0 ≤ ex761Prior ω) ∧ ∑ ω, ex761Prior ω = 1 ∧
      ∀ ω, IsCommonKnowledge ![ex761Info 0, ex761Info 1]
          {ω | priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
            priorCondProb ex761Prior ex761Event (ex761Info 1 ω)} ω ∧
        IsCommonKnowledgeAlt (knowledgeFn (ex761Info 0)) (knowledgeFn (ex761Info 1))
          {ω | priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
            priorCondProb ex761Prior ex761Event (ex761Info 1 ω)} ω := by
  have huniv : {ω | priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
      priorCondProb ex761Prior ex761Event (ex761Info 1 ω)} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    change priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
      priorCondProb ex761Prior ex761Event (ex761Info 1 ω)
    rw [ex761_post₁, ex761_post₂]
    split_ifs <;> norm_num
  refine ⟨ex761Info_partitional, fun _ => by norm_num [ex761Prior], ?_, fun ω => ?_⟩
  · simp [ex761Prior]
  · rw [huniv]
    have hck := (isSelfEvident_univ ![ex761Info 0, ex761Info 1]).isCommonKnowledge
      (Set.mem_univ ω)
    exact ⟨hck, hck.alt⟩

/-! ### Exercise 76.2, second part: non-partitional counterexamples -/

/-- Individual 1's information function in the counterexample of Exercise 76.2 (ours), on
`Fin 4`: `P₁(0) = {0, 2, 3}`, `P₁(1) = {1, 2, 3}`, `P₁(2) = {2}`, `P₁(3) = {3}` (P1 holds, P2
fails). -/
def ex762Info₁ : Fin 4 → Set (Fin 4) :=
  ![{0, 2, 3}, {1, 2, 3}, {2}, {3}]

/-- Individual 2's information function in the counterexample of Exercise 76.2:
`P₂(0) = {0}`, `P₂(1) = {1}`, `P₂(2) = {0, 1, 2}`, `P₂(3) = {0, 1, 3}` (P1 holds, P2 fails). -/
def ex762Info₂ : Fin 4 → Set (Fin 4) :=
  ![{0}, {1}, {0, 1, 2}, {0, 1, 3}]

/-- The lottery `X = (0, 0, 1, 1)` of the counterexample. -/
def ex762Lottery : Fin 4 → ℝ :=
  ![0, 0, 1, 1]

/-- **Exercise 76.2** (O&R, p. 76), second part: the result depends on partitional
information. With the uniform prior on `Fin 4`, the lottery `X = (0, 0, 1, 1)`, `η = 1/2` and
the information functions `ex762Info₁`, `ex762Info₂` (both satisfy P1, neither is partitional),
individual 1's expectation of `X` is `2/3` or `1` and individual 2's is `0` or `1/3` in every
state, so it is common knowledge in every state (Definitions 73.2 and 73.1) that 1 believes
the expectation exceeds `η` while 2 believes it is less than `η`. -/
theorem exercise_76_2_b :
    InfoP1 ex762Info₁ ∧ InfoP1 ex762Info₂ ∧ ¬IsPartitional ex762Info₁ ∧
      ¬IsPartitional ex762Info₂ ∧
      ∀ ω, IsCommonKnowledge ![ex762Info₁, ex762Info₂]
          {ω | 1 / 2 < priorCondExp ex761Prior ex762Lottery (ex762Info₁ ω) ∧
            priorCondExp ex761Prior ex762Lottery (ex762Info₂ ω) < 1 / 2} ω ∧
        IsCommonKnowledgeAlt (knowledgeFn ex762Info₁) (knowledgeFn ex762Info₂)
          {ω | 1 / 2 < priorCondExp ex761Prior ex762Lottery (ex762Info₁ ω) ∧
            priorCondExp ex761Prior ex762Lottery (ex762Info₂ ω) < 1 / 2} ω := by
  have huniv : {ω | 1 / 2 < priorCondExp ex761Prior ex762Lottery (ex762Info₁ ω) ∧
      priorCondExp ex761Prior ex762Lottery (ex762Info₂ ω) < 1 / 2} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    fin_cases ω <;>
      simp [priorCondExp, Fin.sum_univ_four, ex762Info₁, ex762Info₂, ex762Lottery,
        ex761Prior] <;> norm_num
  refine ⟨fun ω => ?_, fun ω => ?_, fun h => ?_, fun h => ?_, fun ω => ?_⟩
  · fin_cases ω <;> simp [ex762Info₁]
  · fin_cases ω <;> simp [ex762Info₂]
  · have h2 := h.p2 0 2 (by simp [ex762Info₁])
    have h0 : (0 : Fin 4) ∈ ex762Info₁ 2 := by
      rw [h2]
      simp [ex762Info₁]
    simp [ex762Info₁] at h0
  · have h2 := h.p2 2 0 (by simp [ex762Info₂])
    have h1 : (1 : Fin 4) ∈ ex762Info₂ 0 := by
      rw [h2]
      simp [ex762Info₂]
    simp [ex762Info₂] at h1
  · rw [huniv]
    have hck := (isSelfEvident_univ ![ex762Info₁, ex762Info₂]).isCommonKnowledge
      (Set.mem_univ ω)
    exact ⟨hck, hck.alt⟩

/-- **Exercise 76.2** (O&R, p. 76), second part, a two-state variant in which P1 fails too:
on `Fin 2` with the uniform prior, `P₁ ≡ {0}`, `P₂ ≡ {1}` (information functions in the sense
of Definition 68.1, violating P1) and `X = (1, 0)`, individual 1's expectation is `1` and
individual 2's is `0` in every state, and this is common knowledge in every state. -/
theorem exercise_76_2_b_two :
    IsInfoFn (fun _ : Fin 2 => ({0} : Set (Fin 2))) ∧
      IsInfoFn (fun _ : Fin 2 => ({1} : Set (Fin 2))) ∧
      ¬InfoP1 (fun _ : Fin 2 => ({0} : Set (Fin 2))) ∧
      ¬InfoP1 (fun _ : Fin 2 => ({1} : Set (Fin 2))) ∧
      ∀ ω, IsCommonKnowledge ![fun _ => ({0} : Set (Fin 2)), fun _ => {1}]
        {ω | 1 / 2 < priorCondExp (fun _ => 1 / 2) ![1, 0] ((fun _ => ({0} : Set (Fin 2))) ω) ∧
          priorCondExp (fun _ => 1 / 2) ![1, 0] ((fun _ => ({1} : Set (Fin 2))) ω) < 1 / 2} ω := by
  refine ⟨fun _ => Set.singleton_nonempty _, fun _ => Set.singleton_nonempty _,
    fun h => by simpa using h 1, fun h => by simpa using h 0, fun ω => ?_⟩
  refine ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, fun ω' _ => ?_⟩
  simp [priorCondExp]
  norm_num

/-! ### Bayesian games (claim 5.3 (b) and OR1's claim 2.6 (g)) -/

/-- In a Bayesian game (OR1, Definition 25.1) with finitely many states, player `i`'s posterior
probability of `E` after his signal in `ω` is the conditional probability
`pᵢ(E | Pᵢ(ω))` for the information function `Pᵢ(ω) = τᵢ⁻¹(τᵢ(ω))` of his signal. -/
theorem pmfProb_posterior_eq [Fintype Ω] {A T : ι → Type*}
    (G : StrategicGames.BayesianGame ι Ω A T) (i : ι) (ω : Ω) (E : Set Ω) :
    StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E =
      priorCondProb (fun ω => (G.prior i ω).toReal) E (infoOfSignal (G.signal i) ω) := by
  classical
  have h1 : StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E =
      ∑ x, (G.posterior i (G.signal i ω) x).toReal * E.indicator 1 x := by
    rw [StrategicGames.pmfProb, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E <;> simp [hx]
    · intro x _
      by_cases hx : x ∈ E <;> simp [hx, PMF.apply_ne_top]
  have h2 : (G.typeProb i (G.signal i ω)).toReal =
      ∑ x, (infoOfSignal (G.signal i) ω).indicator (fun ω => (G.prior i ω).toReal) x := by
    rw [StrategicGames.BayesianGame.typeProb, PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : G.signal i x = G.signal i ω <;> simp [hx, infoOfSignal]
    · intro x _
      by_cases hx : G.signal i x = G.signal i ω <;>
        simp [hx, PMF.apply_ne_top]
  rw [h1, G.sum_posterior_mul, h2, priorCondProb]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hs : G.signal i x = G.signal i ω <;> by_cases hx : x ∈ E <;>
    simp [hs, hx, infoOfSignal]

/-- **Claim** (O&R, §5.3, p. 75), corrected reading. In a Bayesian game with finitely many
states in which the players have identical prior beliefs `p`, it cannot be common knowledge
(Definition 73.2, for the information functions `τᵢ⁻¹(τᵢ(ω))` of the signals) that the players
assign fixed, different posterior probabilities `ηᵢ ≠ ηⱼ` to the same event: such common
knowledge forces all the `ηᵢ` to be equal. -/
theorem claim_5_3_b [Finite Ω] {A T : ι → Type*} (G : StrategicGames.BayesianGame ι Ω A T)
    (p : PMF Ω) (hp : ∀ i, G.prior i = p) (E : Set Ω) (η : ι → ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge (fun i => infoOfSignal (G.signal i))
      {ω | ∀ i, StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E = η i} ω₀) (i j : ι) :
    η i = η j := by
  cases nonempty_fintype Ω
  have hset : {ω | ∀ i, StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E = η i} =
      {ω | ∀ i, priorCondProb (fun ω => (p ω).toReal) E (infoOfSignal (G.signal i) ω) = η i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, pmfProb_posterior_eq, hp]
  rw [hset] at hck
  exact agreement _ (fun _ => ENNReal.toReal_nonneg)
    (fun k => (isPartitional_infoOfSignal (G.signal k)).1) E η ω₀ hck i j

/-- **Claim** (O&R, §2.6.3, pp. 28-29, carried from OR1 claim 2.6 (g)), first half: after two
players of a Bayesian game with a common prior receive their signals, it cannot be common
knowledge between them that player 1 believes the probability of an event `E` to be `α` and
player 2 believes it to be `β ≠ α`. -/
theorem claim_2_6_g_carried_i [Finite Ω] {A T : Fin 2 → Type*}
    (G : StrategicGames.BayesianGame (Fin 2) Ω A T) (p : PMF Ω) (hp : ∀ i, G.prior i = p)
    (E : Set Ω) {α β : ℝ} (hαβ : β ≠ α) (ω₀ : Ω) :
    ¬IsCommonKnowledge (fun i => infoOfSignal (G.signal i))
      {ω | StrategicGames.pmfProb (G.posterior 0 (G.signal 0 ω)) E = α ∧
        StrategicGames.pmfProb (G.posterior 1 (G.signal 1 ω)) E = β} ω₀ := by
  intro hck
  have hset : {ω | StrategicGames.pmfProb (G.posterior 0 (G.signal 0 ω)) E = α ∧
      StrategicGames.pmfProb (G.posterior 1 (G.signal 1 ω)) E = β} =
      {ω | ∀ i, StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E = ![α, β] i} := by
    ext ω
    simp [Fin.forall_fin_two]
  rw [hset] at hck
  exact hαβ (claim_5_3_b G p hp E ![α, β] ω₀ hck 0 1).symm

/-- The uniform prior gives each signal value of the example of Exercise 76.1 positive
probability. -/
theorem ex761Signal_pos (i : Fin 2) (t : Fin 2) :
    0 < (PMF.uniformOfFintype (Fin 4)).toOuterMeasure (ex761Signal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    top_disjoint]
  have hex : ∃ ω, ex761Signal i ω = t := by
    fin_cases i <;> fin_cases t <;> decide
  obtain ⟨ω, hω⟩ := hex
  intro h
  have hmem : ω ∈ ex761Signal i ⁻¹' {t} := hω
  rw [h] at hmem
  exact hmem

/-- The model of Exercise 76.1 as a Bayesian game (OR1): two players, states `Fin 4`, the
uniform common prior, signals `ex761Signal`, a single action each and zero payoffs. -/
noncomputable def ex761Game :
    StrategicGames.BayesianGame (Fin 2) (Fin 4) (fun _ => Unit) (fun _ => Fin 2) :=
  StrategicGames.BayesianGame.ofExpectedPayoff ex761Signal
    (fun _ => PMF.uniformOfFintype (Fin 4)) ex761Signal_pos (fun _ _ => 0)

/-- In `ex761Game` the posterior probability of `E = {0, 3}` is the conditional probability of
Exercise 76.1 under the uniform prior. -/
theorem ex761Game_posterior (i : Fin 2) (ω : Fin 4) :
    StrategicGames.pmfProb (ex761Game.posterior i (ex761Game.signal i ω)) ex761Event =
      priorCondProb ex761Prior ex761Event (ex761Info i ω) := by
  rw [pmfProb_posterior_eq]
  congr 1
  funext x
  simp [ex761Game, StrategicGames.BayesianGame.ofExpectedPayoff, ex761Prior]

/-- **Claim** (O&R, §5.3, p. 75), as printed: "it cannot be common knowledge between the
players that they assign different posterior probabilities to the same event". Read literally
(the posteriors differ, without fixed values) it is false: in the Bayesian game `ex761Game`
with a common prior it is common knowledge in every state that the two posteriors of
`E = {0, 3}` differ (Exercise 76.1). The true statement is `claim_5_3_b`. -/
theorem claim_5_3_b_printed_false :
    (∀ i, ex761Game.prior i = PMF.uniformOfFintype (Fin 4)) ∧
      ∀ ω, IsCommonKnowledge (fun i => infoOfSignal (ex761Game.signal i))
        {ω | StrategicGames.pmfProb (ex761Game.posterior 0 (ex761Game.signal 0 ω)) ex761Event ≠
          StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 ω)) ex761Event} ω := by
  refine ⟨fun _ => rfl, fun ω => ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, ?_⟩⟩
  intro ω' _
  change StrategicGames.pmfProb (ex761Game.posterior 0 (ex761Game.signal 0 ω')) ex761Event ≠
    StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 ω')) ex761Event
  rw [ex761Game_posterior, ex761Game_posterior, ex761_post₁, ex761_post₂]
  split_ifs <;> norm_num

/-- **Claim** (O&R, §2.6.3, p. 29, carried from OR1 claim 2.6 (g)), second half: with a common
prior it is possible that player 1 believes the probability of an event to be `α`, player 2
believes it to be `β ≠ α`, and one of them is unsure about the other's belief. In `ex761Game`
in the state `3`, player 1's posterior of `E = {0, 3}` is `1/2`, player 2's is `1`, and player 1
does not know that player 2's posterior is `1` (in the state `2`, which player 1 cannot
distinguish from `3`, it is `1/3`). -/
theorem claim_2_6_g_carried_ii :
    (∀ i, ex761Game.prior i = PMF.uniformOfFintype (Fin 4)) ∧
      StrategicGames.pmfProb (ex761Game.posterior 0 (ex761Game.signal 0 3)) ex761Event = 1 / 2 ∧
      StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 3)) ex761Event = 1 ∧
      ¬ex761Game.Knows 0
        {ω | StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 ω)) ex761Event =
          1} 3 := by
  refine ⟨fun _ => rfl, ?_, ?_, fun h => ?_⟩
  · rw [ex761Game_posterior, ex761_post₁]
  · simp [ex761Game_posterior, ex761_post₂]
  · have h2 := h 2 rfl
    change StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 2)) ex761Event = 1
      at h2
    rw [ex761Game_posterior, ex761_post₂] at h2
    norm_num at h2

/-- Every signal value of a constant (uninformative) signal has positive probability. -/
theorem constSignal_pos (p : Fin 2 → PMF (Fin 2)) (i : Fin 2) (t : Unit) :
    0 < (p i).toOuterMeasure ((fun (_ : Fin 2) (_ : Fin 2) => ()) i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff]
  have huniv : (fun (_ : Fin 2) (_ : Fin 2) => ()) i ⁻¹' {t} = Set.univ := by
    ext ω
    simp
  rw [huniv, Set.disjoint_univ]
  exact (PMF.support_nonempty _).ne_empty

/-- A Bayesian game with different priors (claim 5.3 (c)): two players, states `Fin 2`, no
information (constant signals), player 1's prior uniform, player 2's prior the point mass on
the state `0`; a single action each and zero payoffs. -/
noncomputable def diffPriorGame :
    StrategicGames.BayesianGame (Fin 2) (Fin 2) (fun _ => Unit) (fun _ => Unit) :=
  StrategicGames.BayesianGame.ofExpectedPayoff (fun _ _ => ())
    ![PMF.uniformOfFintype (Fin 2), PMF.pure 0]
    (constSignal_pos ![PMF.uniformOfFintype (Fin 2), PMF.pure 0]) (fun _ _ => 0)

/-- **Claim** (O&R, §5.3, p. 75), instance: to model a situation in which differences in
beliefs are common knowledge one must assume different priors (by `claim_5_3_b`), and with
different priors this can happen: in `diffPriorGame` it is common knowledge in every state that
player 1 assigns probability `1/2` and player 2 probability `1` to the event `{0}`. -/
theorem claim_5_3_c :
    diffPriorGame.prior 0 ≠ diffPriorGame.prior 1 ∧
      ∀ ω, IsCommonKnowledge (fun i => infoOfSignal (diffPriorGame.signal i))
        {ω | StrategicGames.pmfProb (diffPriorGame.posterior 0 (diffPriorGame.signal 0 ω))
            {0} = 1 / 2 ∧
          StrategicGames.pmfProb (diffPriorGame.posterior 1 (diffPriorGame.signal 1 ω))
            {0} = 1} ω := by
  refine ⟨fun h => ?_, fun ω => ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, ?_⟩⟩
  · have h1 := congrArg (fun q : PMF (Fin 2) => q 1) h
    simp [diffPriorGame, StrategicGames.BayesianGame.ofExpectedPayoff] at h1
  · intro ω' _
    simp only [Set.mem_ofPred_eq, pmfProb_posterior_eq]
    simp [priorCondProb, diffPriorGame, StrategicGames.BayesianGame.ofExpectedPayoff,
      Fin.sum_univ_two]

/-! ### Non-vacuity of the hypotheses of Proposition 75.1 and claim 5.3 (b) -/

/-- In the model of Exercise 76.1 both individuals assign probability `1` to the sure event in
every state. -/
theorem ex761_post_univ (i : Fin 2) (ω : Fin 4) :
    priorCondProb ex761Prior Set.univ (ex761Info i ω) = 1 := by
  fin_cases i <;> fin_cases ω <;>
    simp [priorCondProb, Fin.sum_univ_four, ex761Info, ex761Signal, ex761Prior] <;> norm_num

/-- **Proposition 75.1** (O&R, p. 75), non-vacuity: in the model of Exercise 76.1 (partitional
information, uniform common prior) it is common knowledge (Definition 73.1) in every state that
individual 1 assigns probability `1` and individual 2 assigns probability `1` to the sure
event; Proposition 75.1 then gives `1 = 1`. -/
theorem proposition_75_1_instance (ω : Fin 4) :
    IsCommonKnowledgeAlt (knowledgeFn (ex761Info 0)) (knowledgeFn (ex761Info 1))
      (assignsProb ex761Prior (ex761Info 0) Set.univ 1 ∩
        assignsProb ex761Prior (ex761Info 1) Set.univ 1) ω := by
  have huniv : assignsProb ex761Prior (ex761Info 0) Set.univ 1 ∩
      assignsProb ex761Prior (ex761Info 1) Set.univ 1 = Set.univ :=
    Set.eq_univ_of_forall fun ω' => ⟨ex761_post_univ 0 ω', ex761_post_univ 1 ω'⟩
  rw [huniv]
  exact ((isSelfEvident_univ ![ex761Info 0, ex761Info 1]).isCommonKnowledge
    (Set.mem_univ ω)).alt

/-- **Claim** (O&R, §5.3, p. 75), non-vacuity of `claim_5_3_b`: in `ex761Game` (common uniform
prior) it is common knowledge in every state that both players assign posterior probability
`1` to the sure event. -/
theorem claim_5_3_b_instance (ω : Fin 4) :
    IsCommonKnowledge (fun i => infoOfSignal (ex761Game.signal i))
      {ω | ∀ i, StrategicGames.pmfProb (ex761Game.posterior i (ex761Game.signal i ω)) Set.univ =
        (fun _ => (1 : ℝ)) i} ω := by
  refine ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, fun ω' _ i => ?_⟩
  rw [pmfProb_posterior_eq, ← ex761_post_univ i ω']
  congr 1
  funext x
  simp [ex761Game, StrategicGames.BayesianGame.ofExpectedPayoff, ex761Prior]

end OR.KnowledgeEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Knowledge and solution concepts (O&R §5.4, pp. 76-81)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.4 "Knowledge and Solution
Concepts" (the example of Figure 79.1 is in a later module).

* **The epistemic model** (claim 5.4 (b)): `EpistemicModel ι Ω A` on an arbitrary set of states
  `Ω`, with fields `info` (player `i`'s partitional information function `Pᵢ`), `act`
  (`aᵢ(ω) ∈ Aᵢ`) and `belief` (`μᵢ(ω)`, a probability measure on `A₋ᵢ`: OR3's correlated
  `Belief A i`, a `PMF` on `OthersProfile A i`). The conditions of the section are predicates
  on a state: `KnowsOthersActions`, `IsConsistent` (the support of `μᵢ(ω)` lies in
  `{a₋ᵢ(ω') : ω' ∈ Pᵢ(ω)}`), `IsRational` (OR3's `IsBRToBelief`), `KnowsOwnAction`.
  `diracModel a` (one state, degenerate beliefs) and `EpistemicModel.ofPrior` (beliefs derived
  from a common prior) are reusable constructions.
* **Proposition 77.1** for any set of players in payoff form (`proposition_77_1`), and in
  preference form with rationality against every profile in the support
  (`proposition_77_1_pref`); the Dirac model shows the converse (`diracModel_conditions_iff`).
* **Proposition 78.1** for two players with finite action sets (`proposition_78_1`): the
  marginals of the beliefs (`beliefMixedProfile`, through OR3's `pmfToVec`) form a mixed
  strategy Nash equilibrium (OR2's `IsMixedNE`, via `lemma_33_2_pure`). The bridge
  `expectedPayoff_eq_beliefValue` identifies OR2's expected payoff with OR3's `beliefValue`.
* **Proposition 80.1** for any set of players (`claim_5_4_s`, with a self-evident event, and
  `proposition_80_1_commonKnowledge`, with Definition 73.2) and as printed for two players
  (`proposition_80_1`).
* **Beliefs from a common prior** (`IsDerivedFromPrior`, with the conditional probabilities
  `priorCondProb` of Agreement.lean): they are consistent with knowledge
  (`claim_5_4_i`, no positivity needed), and the prior gives every cell positive weight
  (`IsDerivedFromPrior.cell_pos`).
* **Exercise 81.1** (`exercise_81_1`, on a finite `Ω`): rationality in every state, beliefs
  derived from a common prior and knowledge of one's own action make
  `⟨(Ω, ρ), (𝒫ᵢ), (aᵢ)⟩` (`toCorrelatedStructure`) a correlated equilibrium (OR2's `IsCE`);
  claim 5.4 (v) (`claim_5_4_v`) adds OR2's `proposition_47_1`.

Departures: Proposition 77.1 is stated for a preference-form game but uses best responses to
beliefs; we prove it in payoff form and in a preference form with degenerate beliefs.
Proposition 78.1 assumes finite action sets (mixed strategies of Chapter 3). Exercise 81.1
needs `Ω` finite (Definition 45.1); its hypothesis `ρ(Pᵢ(ω)) > 0` follows from the beliefs
being derived from the prior.
-/

namespace OR.KnowledgeEquilibrium

/-! ### The epistemic model (claim 5.4 (b), pp. 76-77) -/

/-- **Claim** (O&R, §5.4, pp. 76-77). The states of §5.4: each state `ω ∈ Ω` specifies for
each player `i` his knowledge `Pᵢ(ω) ⊆ Ω` (`Pᵢ` a partitional information function), his
action `aᵢ(ω) ∈ Aᵢ` and his belief `μᵢ(ω)`, a probability measure on `A₋ᵢ` (correlation
allowed: OR3's `Belief A i`). The set `Ω` is arbitrary. -/
structure EpistemicModel (ι Ω : Type*) (A : ι → Type*) where
  /-- Player `i`'s information function `Pᵢ`. -/
  info : ι → Ω → Set Ω
  /-- Each `Pᵢ` is partitional (Definition 68.2). -/
  partitional : ∀ i, IsPartitional (info i)
  /-- The action `aᵢ(ω)` chosen by player `i` in state `ω`. -/
  act : (i : ι) → Ω → A i
  /-- The belief `μᵢ(ω)` of player `i` in state `ω` about the other players' actions. -/
  belief : (i : ι) → Ω → Rationalizability.Belief A i

namespace EpistemicModel

variable {ι Ω : Type*} {A : ι → Type*}

/-- The action profile `(aᵢ(ω))_{i ∈ N}` chosen in state `ω`. -/
def profile (M : EpistemicModel ι Ω A) (ω : Ω) : StrategicGames.Profile A :=
  fun i => M.act i ω

@[simp]
theorem profile_apply (M : EpistemicModel ι Ω A) (ω : Ω) (i : ι) : M.profile ω i = M.act i ω :=
  rfl

/-- Condition (a) of Proposition 77.1 (O&R, p. 77): in state `ω` player `i` *knows the other
players' actions*, `Pᵢ(ω) ⊆ {ω' : a₋ᵢ(ω') = a₋ᵢ(ω)}`. -/
def KnowsOthersActions (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  M.info i ω ⊆
    {ω' | StrategicGames.others (M.profile ω') i = StrategicGames.others (M.profile ω) i}

/-- Condition (b) of Proposition 77.1 (O&R, p. 77): player `i`'s belief in state `ω` is
*consistent with his knowledge*: the support of `μᵢ(ω)` is a subset of
`{a₋ᵢ(ω') : ω' ∈ Pᵢ(ω)}`. -/
def IsConsistent (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  (M.belief i ω).support ⊆ (fun ω' => StrategicGames.others (M.profile ω') i) '' M.info i ω

/-- Condition (c) of Proposition 77.1 (O&R, p. 77): player `i` is *rational* in state `ω`:
`aᵢ(ω)` is a best response to `μᵢ(ω)` (OR3's `IsBRToBelief`, expected payoff). -/
def IsRational [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  Rationalizability.IsBRToBelief N i (M.belief i ω) (M.act i ω)

/-- Player `i` knows his own action in state `ω`: `aᵢ(ω') = aᵢ(ω)` for all `ω' ∈ Pᵢ(ω)`
(O&R, Exercise 81.1, p. 81). -/
def KnowsOwnAction (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  ∀ ω' ∈ M.info i ω, M.act i ω' = M.act i ω

/-- Under conditions (a) and (b) of Proposition 77.1 the belief `μᵢ(ω)` is the degenerate
belief on `a₋ᵢ(ω)` (the proof of Proposition 77.1, p. 77). -/
theorem belief_eq_pure {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (ha : M.KnowsOthersActions i ω) (hb : M.IsConsistent i ω) :
    M.belief i ω = PMF.pure (StrategicGames.others (M.profile ω) i) := by
  set b₀ := StrategicGames.others (M.profile ω) i
  have hsub : (M.belief i ω).support ⊆ {b₀} := by
    intro b hb'
    obtain ⟨ω', hω', rfl⟩ := hb hb'
    exact ha hω'
  have hsupp : (M.belief i ω).support = {b₀} := by
    obtain ⟨c, hc⟩ := (M.belief i ω).support_nonempty
    have hcb : c = b₀ := hsub hc
    subst hcb
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hc)
  refine PMF.ext fun b => ?_
  rw [PMF.pure_apply]
  split_ifs with h
  · subst h
    exact (PMF.apply_eq_one_iff _ _).mpr hsupp
  · refine (PMF.apply_eq_zero_iff _ _).mpr fun hb' => h ?_
    exact hsub hb'

end EpistemicModel

variable {ι Ω : Type*} {A : ι → Type*}

/-! ### Proposition 77.1 (p. 77) -/

/-- **Proposition 77.1** (O&R, p. 77). If in the state `ω` every player (a) knows the other
players' actions, (b) has a belief consistent with his knowledge and (c) is rational, then the
action profile `(aᵢ(ω))_{i ∈ N}` is a Nash equilibrium of the game. Any set of players and
action sets; partitionality of the `Pᵢ` is not used. -/
theorem proposition_77_1 [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (ω : Ω) (ha : ∀ i, M.KnowsOthersActions i ω)
    (hb : ∀ i, M.IsConsistent i ω) (hc : ∀ i, M.IsRational N i ω) :
    (StrategicGames.StrategicGame.ofPayoff N).IsNashEquilibrium (M.profile ω) := by
  rw [StrategicGames.StrategicGame.isNashEquilibrium_iff_update]
  intro i x
  have h := hc i x
  rw [EpistemicModel.belief_eq_pure (ha i) (hb i), Rationalizability.beliefValue_pure,
    Rationalizability.beliefValue_pure, StrategicGames.combine_others,
    StrategicGames.combine_others] at h
  have he : Function.update (M.profile ω) i (M.act i ω) = M.profile ω :=
    Function.update_eq_self i (M.profile ω)
  rw [he] at h
  exact h

/-- Rationality in a preference-form game (O&R, Definition 11.1): `aᵢ(ω)` is a best response
(`StrategicGame.bestResponse`) to every profile `a₋ᵢ` in the support of `μᵢ(ω)`. For a
degenerate belief this is O&R's "best response to the belief" without lotteries. -/
def EpistemicModel.IsRationalPref (G : StrategicGames.StrategicGame ι A)
    (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  ∀ b ∈ (M.belief i ω).support, M.act i ω ∈ G.bestResponse i b

/-- **Proposition 77.1** (O&R, p. 77), in the preference form of the printed statement (a game
`⟨N, (Aᵢ), (≿ᵢ)⟩`, Definition 11.1): under (a) and (b) the belief is degenerate, so
rationality is `aᵢ(ω) ∈ Bᵢ(a₋ᵢ(ω))` and `(aᵢ(ω))` is a Nash equilibrium. -/
theorem proposition_77_1_pref (G : StrategicGames.StrategicGame ι A) (M : EpistemicModel ι Ω A)
    (ω : Ω) (ha : ∀ i, M.KnowsOthersActions i ω) (hb : ∀ i, M.IsConsistent i ω)
    (hc : ∀ i, M.IsRationalPref G i ω) : G.IsNashEquilibrium (M.profile ω) := by
  rw [StrategicGames.StrategicGame.claim_2_2_b]
  intro i
  obtain ⟨c, hcs⟩ := (M.belief i ω).support_nonempty
  have hc' := hc i c hcs
  obtain ⟨ω', hω', rfl⟩ := hb i hcs
  have he : StrategicGames.others (M.profile ω') i = StrategicGames.others (M.profile ω) i :=
    ha i hω'
  simp only [he] at hc'
  exact hc'

/-- For a payoff game and a degenerate belief, preference-form rationality (`IsRationalPref`)
is rationality in expected payoff (`IsRational`): the two forms of Proposition 77.1 agree. -/
theorem isRationalPref_ofPayoff_iff [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) (b₀ : StrategicGames.OthersProfile A i)
    (hμ : M.belief i ω = PMF.pure b₀) :
    M.IsRationalPref (StrategicGames.StrategicGame.ofPayoff N) i ω ↔ M.IsRational N i ω := by
  unfold EpistemicModel.IsRationalPref EpistemicModel.IsRational
    Rationalizability.IsBRToBelief
  rw [hμ, PMF.support_pure]
  simp only [Set.mem_singleton_iff, forall_eq, Rationalizability.beliefValue_pure]
  rw [StrategicGames.StrategicGame.claim_2_2_a]
  rfl

/-! ### The one-state model with degenerate beliefs -/

/-- The epistemic model with one state in which the players choose `a`, know everything and
hold the degenerate beliefs `μᵢ = δ_{a₋ᵢ}`. -/
noncomputable def diracModel (a : StrategicGames.Profile A) :
    EpistemicModel ι Unit A where
  info _ _ := Set.univ
  partitional _ := (isPartitional_iff _).mpr ⟨fun _ => trivial, fun _ _ _ => rfl⟩
  act i _ := a i
  belief i _ := PMF.pure (StrategicGames.others a i)

/-- In the one-state model the conditions (a)-(c) of Proposition 77.1 hold exactly when `a` is
a Nash equilibrium: the converse of Proposition 77.1, and the instances of its hypotheses. -/
theorem diracModel_conditions_iff [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (a : StrategicGames.Profile A) :
    (∀ i, (diracModel a).KnowsOthersActions i () ∧ (diracModel a).IsConsistent i () ∧
      (diracModel a).IsRational N i ()) ↔
      (StrategicGames.StrategicGame.ofPayoff N).IsNashEquilibrium a := by
  have hka : ∀ i, (diracModel a).KnowsOthersActions i () := fun i _ _ => rfl
  have hkb : ∀ i, (diracModel a).IsConsistent i () := by
    intro i b hb
    rw [show (diracModel a).belief i () = PMF.pure (StrategicGames.others a i) from rfl,
      PMF.support_pure] at hb
    exact ⟨(), trivial, hb.symm⟩
  constructor
  · intro h
    exact proposition_77_1 N (diracModel a) () hka hkb fun i => (h i).2.2
  · intro h i
    refine ⟨hka i, hkb i, fun y => ?_⟩
    change Rationalizability.beliefValue N i (PMF.pure (StrategicGames.others a i)) y ≤
      Rationalizability.beliefValue N i (PMF.pure (StrategicGames.others a i)) (a i)
    rw [Rationalizability.beliefValue_pure, Rationalizability.beliefValue_pure,
      StrategicGames.combine_others_self, StrategicGames.combine_others]
    exact (StrategicGames.StrategicGame.isNashEquilibrium_iff_update _ a).mp h i y

/-- A two-player game in which `true` is each player's dominant action: `uᵢ(a) = 1` if
`aᵢ = true` and `0` otherwise. -/
def soloGame : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Bool where
  payoff i a := if a i then 1 else 0

/-- The profile `(true, true)` of `soloGame`. -/
def soloNash : StrategicGames.Profile fun _ : Fin 2 => Bool := fun _ => true

/-- `(true, true)` is a Nash equilibrium of `soloGame`. -/
theorem soloGame_nash :
    (StrategicGames.StrategicGame.ofPayoff soloGame).IsNashEquilibrium soloNash := by
  rw [StrategicGames.StrategicGame.isNashEquilibrium_iff_update]
  intro i x
  change soloGame.payoff i (Function.update (fun _ => true) i x) ≤ soloGame.payoff i _
  simp only [soloGame, soloNash, Function.update_self]
  split_ifs <;> norm_num

/-- **Proposition 77.1** (O&R, p. 77), non-vacuity: the hypotheses (a)-(c) hold in the
one-state model of `soloGame` at `(true, true)`. -/
theorem proposition_77_1_instance :
    ∀ i, (diracModel soloNash).KnowsOthersActions i () ∧
      (diracModel soloNash).IsConsistent i () ∧ (diracModel soloNash).IsRational soloGame i () :=
  (diracModel_conditions_iff soloGame _).mpr soloGame_nash

/-! ### Proposition 80.1 (p. 80) -/

/-- **Claim** (O&R, §5.4, p. 80): Proposition 80.1 "does not depend essentially on the
assumption that there are two players". For any set of players: if `F ∋ ω` is self-evident and
in every state of `F` every player's belief is consistent with his knowledge and every player
is rational, then every action `aᵢ(ω)` is rationalizable (Definition 55.1, correlated beliefs);
the rationalizing sets are `Zⱼ = {aⱼ(ω') : ω' ∈ F}`. -/
theorem claim_5_4_s [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) {F : Set Ω} (hF : IsSelfEvident M.info F) {ω : Ω} (hω : ω ∈ F)
    (h : ∀ ω' ∈ F, ∀ i, M.IsConsistent i ω' ∧ M.IsRational N i ω') (i : ι) :
    Rationalizability.IsRationalizable N i (M.act i ω) := by
  refine ⟨fun j => M.act j '' F, fun j x hx => ?_, ⟨ω, hω, rfl⟩⟩
  obtain ⟨ω', hω', rfl⟩ := hx
  refine ⟨M.belief j ω', fun b hb => ?_, (h ω' hω' j).2⟩
  obtain ⟨ω'', hω'', rfl⟩ := (h ω' hω' j).1 hb
  exact fun k => ⟨ω'', hF j ω' hω' hω'', rfl⟩

/-- The event "each player's belief is consistent with his knowledge and each player is
rational" (O&R, §5.4, p. 80). -/
def EpistemicModel.rationalEvent [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) : Set Ω :=
  {ω | ∀ i, M.IsConsistent i ω ∧ M.IsRational N i ω}

/-- **Proposition 80.1** (O&R, p. 80), any set of players, with common knowledge as in
Definition 73.2: if in `ω` it is common knowledge that each player's belief is consistent with
his knowledge and that each player is rational, then each `aᵢ(ω)` is rationalizable. -/
theorem proposition_80_1_commonKnowledge [DecidableEq ι]
    (N : MWG.NoncooperativeGames.NormalForm ι A) (M : EpistemicModel ι Ω A) {ω : Ω}
    (hck : IsCommonKnowledge M.info (M.rationalEvent N) ω) (i : ι) :
    Rationalizability.IsRationalizable N i (M.act i ω) := by
  obtain ⟨F, hF, hω, hFE⟩ := hck
  exact claim_5_4_s N M hF hω (fun ω' hω' => hFE hω') i

/-- With two players, the other player of `i : Fin 2` is `i.rev`. -/
theorem fin2_ne_rev (i : Fin 2) : i ≠ i.rev := by
  fin_cases i <;> decide

/-- With two players, every `k ≠ i` is `i.rev`. -/
theorem fin2_eq_rev_of_ne : ∀ i k : Fin 2, k ≠ i → k = i.rev := by
  decide

/-- With two players, consistency of `μᵢ(ω)` with knowledge (condition (b), stated with
`A₋ᵢ`) is the printed condition with `Aⱼ`: every `aⱼ` in the support of `μᵢ(ω)` is `aⱼ(ω')`
for some `ω' ∈ Pᵢ(ω)`. -/
theorem isConsistent_two_iff {A : Fin 2 → Type*} (M : EpistemicModel (Fin 2) Ω A) (i : Fin 2)
    (ω : Ω) : M.IsConsistent i ω ↔ ∀ j (hji : j ≠ i), ∀ b ∈ (M.belief i ω).support,
      ∃ ω' ∈ M.info i ω, b ⟨j, hji⟩ = M.act j ω' := by
  constructor
  · intro h j hji b hb
    obtain ⟨ω', hω', rfl⟩ := h hb
    exact ⟨ω', hω', rfl⟩
  · intro h b hb
    obtain ⟨ω', hω', hb'⟩ := h i.rev (fin2_ne_rev i).symm b hb
    refine ⟨ω', hω', ?_⟩
    funext k
    obtain ⟨k, hk⟩ := k
    have e : k = i.rev := fin2_eq_rev_of_ne i k hk
    subst e
    exact hb'.symm

/-- **Proposition 80.1** (O&R, p. 80), as printed for two players: if `F ∋ ω` is self-evident
and for every `ω' ∈ F` and each `i` (with `j ≠ i`) (a) the support of `μᵢ(ω')` is a subset of
`{aⱼ(ω'') : ω'' ∈ Pᵢ(ω')}` and (b) `aᵢ(ω')` is a best response to `μᵢ(ω')`, then each `aᵢ(ω)`
is rationalizable. -/
theorem proposition_80_1 {A : Fin 2 → Type*} (N : MWG.NoncooperativeGames.NormalForm (Fin 2) A)
    (M : EpistemicModel (Fin 2) Ω A) {F : Set Ω} (hF : IsSelfEvident M.info F) {ω : Ω}
    (hω : ω ∈ F)
    (ha : ∀ ω' ∈ F, ∀ i j (hji : j ≠ i), ∀ b ∈ (M.belief i ω').support,
      ∃ ω'' ∈ M.info i ω', b ⟨j, hji⟩ = M.act j ω'')
    (hb : ∀ ω' ∈ F, ∀ i, M.IsRational N i ω') (i : Fin 2) :
    Rationalizability.IsRationalizable N i (M.act i ω) :=
  claim_5_4_s N M hF hω (fun ω' hω' k =>
    ⟨(isConsistent_two_iff M k ω').mpr (ha ω' hω' k), hb ω' hω' k⟩) i

/-- **Proposition 80.1** (O&R, p. 80), non-vacuity: in the one-state model of `soloGame` at
`(true, true)` the event `F = Ω` is self-evident and the hypotheses (a) and (b) hold in every
state of `F`. -/
theorem proposition_80_1_instance :
    IsSelfEvident (diracModel soloNash).info Set.univ ∧
      (∀ ω' ∈ (Set.univ : Set Unit), ∀ i j (hji : j ≠ i),
        ∀ b ∈ ((diracModel soloNash).belief i ω').support,
          ∃ ω'' ∈ (diracModel soloNash).info i ω', b ⟨j, hji⟩ = (diracModel soloNash).act j ω'') ∧
      ∀ ω' ∈ (Set.univ : Set Unit), ∀ i, (diracModel soloNash).IsRational soloGame i ω' := by
  refine ⟨isSelfEvident_univ _, fun ω' _ i => ?_, fun ω' _ i => ?_⟩
  · exact (isConsistent_two_iff _ i ω').mp ((proposition_77_1_instance i).2.1)
  · exact (proposition_77_1_instance i).2.2

/-! ### Proposition 78.1 (p. 78) -/

/-- The marginal on `Aⱼ` of a belief `μ` of player `i` about the other players' actions; with
two players it is `μ` itself read as a probability measure on `Aⱼ`. -/
noncomputable def beliefMarginal {i : ι} (μ : Rationalizability.Belief A i) (j : ι)
    (hji : j ≠ i) : PMF (A j) :=
  μ.map fun b => b ⟨j, hji⟩

/-- Change of variables for the probability vector of an image measure:
`Σ_y (f_*μ)(y) g(y) = Σ_x μ(x) g(f(x))` on finite sets. -/
theorem sum_pmfToVec_map_mul {X Y : Type*} [Fintype X] [Fintype Y] (μ : PMF X) (f : X → Y)
    (g : Y → ℝ) :
    ∑ y, Rationalizability.pmfToVec (μ.map f) y * g y = ∑ x, (μ x).toReal * g (f x) := by
  classical
  have h : ∀ y, Rationalizability.pmfToVec (μ.map f) y =
      ∑ x, if y = f x then (μ x).toReal else 0 := by
    intro y
    rw [Rationalizability.pmfToVec, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [μ.apply_ne_top]]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  simp only [h, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Bridge between OR2's expected payoffs and OR3's expected payoffs against a belief, for two
players: if player `j`'s mixed strategy is the belief `μ` of player `i` (read on `Aⱼ`), then
`Uᵢ(α₋ᵢ, e(y)) = Σ_{a₋ᵢ} μ(a₋ᵢ) uᵢ(a₋ᵢ, y)`. -/
theorem expectedPayoff_eq_beliefValue {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    [∀ k, DecidableEq (A k)] (N : MWG.NoncooperativeGames.NormalForm (Fin 2) A)
    (α : MixedCorrelatedEvolutionary.MixedProfile A) {i j : Fin 2} (hji : j ≠ i)
    (μ : Rationalizability.Belief A i)
    (hα : (α j).1 = Rationalizability.pmfToVec (beliefMarginal μ j hji)) (y : A i) :
    MixedCorrelatedEvolutionary.expectedPayoff N
        (Function.update α i (MixedCorrelatedEvolutionary.degenerate y)) i =
      Rationalizability.beliefValue N i μ y := by
  have hk : ∀ k : Fin 2, k = i ∨ k = j := by
    intro k
    rcases eq_or_ne k i with h | h
    · exact Or.inl h
    · exact Or.inr ((fin2_eq_rev_of_ne i k h).trans (fin2_eq_rev_of_ne i j hji).symm)
  set α' := Function.update α i (MixedCorrelatedEvolutionary.degenerate y) with hα'
  have hα'j : α' j = α j := Function.update_of_ne hji _ _
  rw [← Function.update_eq_self j α', MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum,
    hα'j, hα, beliefMarginal, sum_pmfToVec_map_mul, Rationalizability.beliefValue_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hdeg : Function.update α' j (MixedCorrelatedEvolutionary.degenerate (b ⟨j, hji⟩)) =
      fun k => MixedCorrelatedEvolutionary.degenerate (StrategicGames.combine b y k) := by
    funext k
    rcases hk k with rfl | rfl
    · rw [Function.update_of_ne hji.symm, hα', Function.update_self,
        StrategicGames.combine_self]
    · rw [Function.update_self, StrategicGames.combine_of_ne b y hji]
  rw [hdeg, MixedCorrelatedEvolutionary.expectedPayoff_degenerate]

/-- The mixed strategy profile `(α₁, α₂) = (μ₂(ω), μ₁(ω))` of Proposition 78.1: player `j`'s
mixed strategy is the other player's belief `μ_{j.rev}(ω)`, read on `Aⱼ`. -/
noncomputable def EpistemicModel.beliefMixedProfile {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    (M : EpistemicModel (Fin 2) Ω A) (ω : Ω) : MixedCorrelatedEvolutionary.MixedProfile A :=
  fun j => ⟨Rationalizability.pmfToVec (beliefMarginal (M.belief j.rev ω) j (fin2_ne_rev j)),
    Rationalizability.isMixedStrategy_pmfToVec _⟩

/-- The mixed strategy of `i.rev` in `beliefMixedProfile` is player `i`'s belief. -/
theorem beliefMixedProfile_rev {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    (M : EpistemicModel (Fin 2) Ω A) (ω : Ω) (i : Fin 2) :
    (M.beliefMixedProfile ω i.rev).1 =
      Rationalizability.pmfToVec (beliefMarginal (M.belief i ω) i.rev (fin2_ne_rev i).symm) := by
  fin_cases i <;> rfl

/-- Condition (a) of Proposition 78.1 (O&R, p. 78), for any players `i`, `j`: in state `ω`
player `i` *knows player `j`'s belief*, `Pᵢ(ω) ⊆ {ω' : μⱼ(ω') = μⱼ(ω)}`. -/
def EpistemicModel.KnowsBelief (M : EpistemicModel ι Ω A) (i j : ι) (ω : Ω) : Prop :=
  M.info i ω ⊆ {ω' | M.belief j ω' = M.belief j ω}

/-- Condition (c) of Proposition 78.1 (O&R, p. 78), for any players `i`, `j`: in state `ω`
player `i` *knows that `j` is rational*: `aⱼ(ω')` is a best response to `μⱼ(ω')` for every
`ω' ∈ Pᵢ(ω)`. -/
def EpistemicModel.KnowsRational [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (i j : ι) (ω : Ω) : Prop :=
  ∀ ω' ∈ M.info i ω, M.IsRational N j ω'

/-- **Proposition 78.1** (O&R, p. 78). Two players, finite action sets (mixed strategies of
Chapter 3), payoff functions. If in the state `ω` each player `i` (with `j ≠ i`) (a) knows the
other player's belief, `Pᵢ(ω) ⊆ {ω' : μⱼ(ω') = μⱼ(ω)}`, (b) has a belief consistent with his
knowledge, the support of `μᵢ(ω)` is a subset of `{aⱼ(ω') : ω' ∈ Pᵢ(ω)}`, and (c) knows that
the other is rational, `aⱼ(ω')` is a best response to `μⱼ(ω')` for all `ω' ∈ Pᵢ(ω)`, then
`(α₁, α₂) = (μ₂(ω), μ₁(ω))` is a mixed strategy Nash equilibrium. Partitionality is not
used. -/
theorem proposition_78_1 {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    (N : MWG.NoncooperativeGames.NormalForm (Fin 2) A) (M : EpistemicModel (Fin 2) Ω A) (ω : Ω)
    (ha : ∀ i j, j ≠ i → M.KnowsBelief i j ω)
    (hb : ∀ i j (hji : j ≠ i), ∀ b ∈ (M.belief i ω).support,
      ∃ ω' ∈ M.info i ω, b ⟨j, hji⟩ = M.act j ω')
    (hc : ∀ i j, j ≠ i → M.KnowsRational N i j ω) :
    MixedCorrelatedEvolutionary.IsMixedNE N (M.beliefMixedProfile ω) := by
  classical
  rw [MixedCorrelatedEvolutionary.lemma_33_2_pure]
  intro i a ha0 y
  have hne : i ≠ i.rev := fin2_ne_rev i
  have hsupp : a ∈ (beliefMarginal (M.belief i.rev ω) i hne).support := by
    rw [PMF.mem_support_iff]
    intro h0
    have h1 : (M.beliefMixedProfile ω i).1 a = 0 := by
      change (beliefMarginal (M.belief i.rev ω) i hne a).toReal = 0
      rw [h0, ENNReal.toReal_zero]
    exact ha0.ne' h1
  rw [beliefMarginal, PMF.support_map] at hsupp
  obtain ⟨b, hb', rfl⟩ := hsupp
  obtain ⟨ω', hω', hbω'⟩ := hb i.rev i hne b hb'
  have hrat := hc i.rev i hne ω' hω'
  have hbel : M.belief i ω' = M.belief i ω := ha i.rev i hne hω'
  rw [expectedPayoff_eq_beliefValue N _ hne.symm (M.belief i ω) (beliefMixedProfile_rev M ω i),
    expectedPayoff_eq_beliefValue N _ hne.symm (M.belief i ω) (beliefMixedProfile_rev M ω i)]
  dsimp only
  rw [hbω', ← hbel]
  exact hrat y

/-- **Proposition 78.1** (O&R, p. 78), non-vacuity: in the one-state model of `soloGame` at
`(true, true)` the hypotheses (a)-(c) hold, and the conclusion is the degenerate equilibrium. -/
theorem proposition_78_1_instance :
    (∀ i j, j ≠ i → (diracModel soloNash).KnowsBelief i j ()) ∧
      (∀ i j (hji : j ≠ i), ∀ b ∈ ((diracModel soloNash).belief i ()).support,
        ∃ ω' ∈ (diracModel soloNash).info i (), b ⟨j, hji⟩ = (diracModel soloNash).act j ω') ∧
      (∀ i j, j ≠ i → (diracModel soloNash).KnowsRational soloGame i j ()) ∧
      MixedCorrelatedEvolutionary.IsMixedNE soloGame
        ((diracModel soloNash).beliefMixedProfile ()) := by
  have ha : ∀ i j, j ≠ i → (diracModel soloNash).KnowsBelief i j () :=
    fun _ _ _ _ _ => rfl
  have hb : ∀ i j (hji : j ≠ i), ∀ b ∈ ((diracModel soloNash).belief i ()).support,
      ∃ ω' ∈ (diracModel soloNash).info i (), b ⟨j, hji⟩ = (diracModel soloNash).act j ω' :=
    fun i => (isConsistent_two_iff _ i ()).mp (proposition_77_1_instance i).2.1
  have hc : ∀ i j, j ≠ i → (diracModel soloNash).KnowsRational soloGame i j () :=
    fun _ j _ _ _ => (proposition_77_1_instance j).2.2
  exact ⟨ha, hb, hc, proposition_78_1 soloGame _ () ha hb hc⟩

/-! ### Beliefs derived from a common prior (claim 5.4 (i), p. 78) -/

/-- Player `i`'s belief in state `ω` is *derived from the prior* `ρ` (a weight on the finite
set `Ω`; O&R, §5.4, pp. 78 and 81): `μᵢ(ω)` is the image under `a₋ᵢ` of `ρ(· | Pᵢ(ω))`, that
is, `μᵢ(ω)(b) = ρ({ω' : a₋ᵢ(ω') = b} | Pᵢ(ω))` for every `b ∈ A₋ᵢ`. -/
def EpistemicModel.IsBeliefFromPrior [Fintype Ω] (ρ : Ω → ℝ) (M : EpistemicModel ι Ω A)
    (i : ι) (ω : Ω) : Prop :=
  ∀ b, (M.belief i ω b).toReal =
    priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i = b} (M.info i ω)

/-- Every player's belief in every state is derived from the common prior `ρ`. -/
def EpistemicModel.IsDerivedFromPrior [Fintype Ω] (ρ : Ω → ℝ) (M : EpistemicModel ι Ω A) :
    Prop :=
  ∀ i ω, M.IsBeliefFromPrior ρ i ω

/-- **Claim** (O&R, §5.4, p. 78). Beliefs derived from a common prior are consistent with
knowledge (condition (b) of Propositions 77.1 and 78.1). The book adds `ρ(Pᵢ(ω)) > 0`; it is
not needed (and is implied, `IsBeliefFromPrior.cell_pos`). -/
theorem claim_5_4_i [Fintype Ω] (ρ : Ω → ℝ) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) : M.IsConsistent i ω := by
  intro b hb
  have hne : (M.belief i ω b).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hb, PMF.apply_ne_top _ _⟩
  rw [h b, priorCondProb] at hne
  have hnum : ∑ ω', ({ω' | StrategicGames.others (M.profile ω') i = b} ∩ M.info i ω).indicator
      ρ ω' ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hne
    exact hne rfl
  obtain ⟨ω', _, hω'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum
  have hmem := Set.mem_of_indicator_ne_zero hω'
  exact ⟨ω', hmem.2, hmem.1⟩

/-- **Claim** (O&R, §5.4, p. 81): if `μᵢ(ω)` is derived from a nonnegative prior `ρ`, then
`ρ(Pᵢ(ω)) > 0` (the hypothesis of Exercise 81.1 is implied). -/
theorem EpistemicModel.IsBeliefFromPrior.cell_pos [Fintype Ω] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) : 0 < ∑ ω', (M.info i ω).indicator ρ ω' := by
  obtain ⟨b, hb⟩ := (M.belief i ω).support_nonempty
  have hne : (M.belief i ω b).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hb, PMF.apply_ne_top _ _⟩
  rw [h b, priorCondProb] at hne
  have hden : ∑ ω', (M.info i ω).indicator ρ ω' ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hne
    exact hne rfl
  exact lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ =>
    Set.indicator_nonneg (fun ω'' _ => hρ ω'') ω') (Ne.symm hden)

/-- The conditional probability `ρ(· | C)` as a probability mass function on the finite set
`Ω` (for a nonnegative weight `ρ` with `ρ(C) > 0`). -/
noncomputable def condPMF [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (C : Set Ω)
    (hC : 0 < ∑ ω, C.indicator ρ ω) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (C.indicator ρ ω / ∑ ω', C.indicator ρ ω')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ =>
        div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) ω) hC.le,
      ← Finset.sum_div, div_self hC.ne', ENNReal.ofReal_one])

/-- The epistemic model in which the beliefs are derived from a common prior `ρ` with
`ρ(Pᵢ(ω)) > 0` for all `i` and `ω`: `μᵢ(ω)` is the image of `ρ(· | Pᵢ(ω))` under `a₋ᵢ`. -/
noncomputable def EpistemicModel.ofPrior [Fintype Ω] (info : ι → Ω → Set Ω)
    (hinfo : ∀ i, IsPartitional (info i)) (act : (i : ι) → Ω → A i) (ρ : Ω → ℝ)
    (hρ : ∀ ω, 0 ≤ ρ ω) (hpos : ∀ i ω, 0 < ∑ ω', (info i ω).indicator ρ ω') :
    EpistemicModel ι Ω A where
  info := info
  partitional := hinfo
  act := act
  belief i ω := (condPMF ρ hρ (info i ω) (hpos i ω)).map
    fun ω' => StrategicGames.others (fun k => act k ω') i

/-- The beliefs of `EpistemicModel.ofPrior` are derived from the prior (the bundle
`IsDerivedFromPrior` is satisfied by every such model). -/
theorem EpistemicModel.ofPrior_isDerivedFromPrior [Fintype Ω] (info : ι → Ω → Set Ω)
    (hinfo : ∀ i, IsPartitional (info i)) (act : (i : ι) → Ω → A i) (ρ : Ω → ℝ)
    (hρ : ∀ ω, 0 ≤ ρ ω) (hpos : ∀ i ω, 0 < ∑ ω', (info i ω).indicator ρ ω') :
    (EpistemicModel.ofPrior info hinfo act ρ hρ hpos).IsDerivedFromPrior ρ := by
  classical
  intro i ω b
  change ((condPMF ρ hρ (info i ω) (hpos i ω)).map
    (fun ω' => StrategicGames.others (fun k => act k ω') i) b).toReal = _
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [PMF.apply_ne_top], priorCondProb,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have hnn : 0 ≤ (info i ω).indicator ρ ω' / ∑ ω'', (info i ω).indicator ρ ω'' :=
    div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) ω') (hpos i ω).le
  split_ifs with hb
  · rw [condPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
    by_cases hC : ω' ∈ info i ω
    · have hmem : ω' ∈ {ω' | StrategicGames.others
          ((EpistemicModel.ofPrior info hinfo act ρ hρ hpos).profile ω') i = b} ∩
          (EpistemicModel.ofPrior info hinfo act ρ hρ hpos).info i ω := ⟨hb.symm, hC⟩
      rw [Set.indicator_of_mem hC, Set.indicator_of_mem hmem]
      rfl
    · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem fun h => hC h.2]
      rfl
  · rw [ENNReal.toReal_zero, Set.indicator_of_notMem fun h => hb h.1.symm, zero_div]

/-! ### Exercise 81.1 (p. 81) and claim 5.4 (v) -/

/-- Under beliefs derived from a prior, player `i`'s expected payoff from `y` against `μᵢ(ω)`
is the conditional expectation `E[uᵢ(a₋ᵢ(·), y) | Pᵢ(ω)]` (any action sets). -/
theorem beliefValue_eq_priorCondExp [Fintype Ω] [DecidableEq ι]
    (N : MWG.NoncooperativeGames.NormalForm ι A) {M : EpistemicModel ι Ω A} {ρ : Ω → ℝ}
    {i : ι} {ω : Ω} (h : M.IsBeliefFromPrior ρ i ω) (y : A i) :
    Rationalizability.beliefValue N i (M.belief i ω) y =
      priorCondExp ρ (fun ω' => N.payoff i (Function.update (M.profile ω') i y))
        (M.info i ω) := by
  classical
  set f : Ω → StrategicGames.OthersProfile A i :=
    fun ω' => StrategicGames.others (M.profile ω') i with hfdef
  set C := M.info i ω with hCdef
  set g : StrategicGames.OthersProfile A i → ℝ :=
    fun b => N.payoff i (StrategicGames.combine b y) with hgdef
  set s : Finset (StrategicGames.OthersProfile A i) := Finset.univ.image f with hsdef
  have hE : ∀ b ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω' =
      if f ω' = b then C.indicator ρ ω' else 0 := by
    intro b ω'
    by_cases hb : f ω' = b
    · by_cases hC : ω' ∈ C
      · rw [Set.indicator_of_mem (show ω' ∈ {ω' | f ω' = b} ∩ C from ⟨hb, hC⟩),
          Set.indicator_of_mem hC, ite_eq_left_of_eq_true _ _ (eq_true hb)]
      · rw [Set.indicator_of_notMem fun hm => hC hm.2, Set.indicator_of_notMem hC,
          ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [Set.indicator_of_notMem fun hm => hb hm.1, ite_eq_right_of_eq_false _ _ (eq_false hb)]
  have hμ : ∀ b, (M.belief i ω b).toReal =
      (∑ ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω') / ∑ ω', C.indicator ρ ω' := h
  have hzero : ∀ b ∉ s, (M.belief i ω b).toReal * g b = 0 := by
    intro b hb
    have hnum : ∑ ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω' = 0 :=
      Finset.sum_eq_zero fun ω' _ => Set.indicator_of_notMem
        (fun hm => hb (Finset.mem_image.mpr ⟨ω', Finset.mem_univ _, hm.1⟩)) ρ
    rw [hμ b, hnum, zero_div, zero_mul]
  unfold Rationalizability.beliefValue
  rw [tsum_eq_sum (s := s) hzero]
  unfold priorCondExp
  calc ∑ b ∈ s, (M.belief i ω b).toReal * g b
      = ∑ b ∈ s, (∑ ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω' * g b) /
          ∑ ω', C.indicator ρ ω' :=
        Finset.sum_congr rfl fun b _ => by rw [hμ b, div_mul_eq_mul_div, Finset.sum_mul]
    _ = (∑ ω', ∑ b ∈ s, ({ω' | f ω' = b} ∩ C).indicator ρ ω' * g b) /
          ∑ ω', C.indicator ρ ω' := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ = (∑ ω', C.indicator (fun ω' => ρ ω' * N.payoff i (Function.update (M.profile ω') i y))
          ω') / ∑ ω', C.indicator ρ ω' := by
        congr 1
        refine Finset.sum_congr rfl fun ω' _ => ?_
        simp only [hE, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, ite_eq_left_of_eq_true _ _
          (eq_true (Finset.mem_image_of_mem f (Finset.mem_univ ω')))]
        by_cases hC : ω' ∈ C
        · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC, hgdef, hfdef]
          simp only [StrategicGames.combine_others]
        · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC, zero_mul]

/-- A conditional expectation depends only on the values of the random variable on the
conditioning event. -/
theorem priorCondExp_congr [Fintype Ω] (ρ : Ω → ℝ) {X Y : Ω → ℝ} {C : Set Ω}
    (h : ∀ ω ∈ C, X ω = Y ω) : priorCondExp ρ X C = priorCondExp ρ Y C := by
  unfold priorCondExp
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hC : ω ∈ C
  · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC, h ω hC]
  · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC]

/-- The correlated structure `⟨(Ω, ρ), (𝒫ᵢ), (aᵢ)⟩` of Exercise 81.1 (Definition 45.1, OR2's
`CorrelatedStructure`): `𝒫ᵢ` is the partition induced by `Pᵢ` (its range) and player `i`'s
strategy is `aᵢ`, measurable because each player knows his own action. -/
def EpistemicModel.toCorrelatedStructure [Fintype Ω] (M : EpistemicModel ι Ω A)
    (ρ : MixedCorrelatedEvolutionary.MixedStrategy Ω) (hown : ∀ i ω, M.KnowsOwnAction i ω) :
    MixedCorrelatedEvolutionary.CorrelatedStructure ι Ω A where
  prob := ρ
  info i := Set.range (M.info i)
  isPartition i := (isPartitionOf_range (M.partitional i)).1
  strategy := M.act
  measurable i := by
    rintro _ ⟨ω₀, rfl⟩ ω hω ω' hω'
    rw [hown i ω₀ ω hω, hown i ω₀ ω' hω']

/-- **Exercise 81.1** (O&R, p. 81). On a finite set of states (Definition 45.1 needs it): if
every player is rational in every state, every player's belief in every state is derived from
the common prior `ρ`, and `aᵢ(ω') = aᵢ(ω)` for each `i` and each `ω' ∈ Pᵢ(ω)`, then
`⟨(Ω, ρ), (𝒫ᵢ), (aᵢ)⟩` (`𝒫ᵢ` the partition induced by `Pᵢ`) is a correlated equilibrium. The
printed hypothesis `ρ(Pᵢ(ω)) > 0` is implied (`IsBeliefFromPrior.cell_pos`). -/
theorem exercise_81_1 [Fintype Ω] [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (ρ : MixedCorrelatedEvolutionary.MixedStrategy Ω)
    (hrat : ∀ i ω, M.IsRational N i ω) (hprior : M.IsDerivedFromPrior ρ.1)
    (hown : ∀ i ω, M.KnowsOwnAction i ω) :
    (M.toCorrelatedStructure ρ hown).IsCE N := by
  intro i τ hτ
  set S := M.toCorrelatedStructure ρ hown with hSdef
  have hρ : ∀ ω, 0 ≤ ρ.1 ω := ρ.2.1
  have key : ∀ σ : Ω → A i, MixedCorrelatedEvolutionary.IsInfoMeasurable (S.info i) σ →
      S.devPayoff N i σ =
        ∑ ω, ρ.1 ω * Rationalizability.beliefValue N i (M.belief i ω) (σ ω) := by
    intro σ hσ
    have htower := priorCondExp_tower hρ (M.partitional i)
      (fun ω => N.payoff i (Function.update (S.outcome ω) i (σ ω))) Set.univ
      (fun _ _ => Set.subset_univ _)
    simp only [Set.indicator_univ] at htower
    change ∑ ω, ρ.1 ω * N.payoff i (Function.update (S.outcome ω) i (σ ω)) = _
    rw [← htower]
    refine Finset.sum_congr rfl fun ω₀ _ => ?_
    congr 1
    rw [beliefValue_eq_priorCondExp N (hprior i ω₀)]
    refine priorCondExp_congr ρ.1 fun ω hω => ?_
    rw [hσ _ ⟨ω₀, rfl⟩ ω hω ω₀ ((M.partitional i).mem_self ω₀)]
    rfl
  rw [key τ hτ, ← S.devPayoff_self, key (S.strategy i) (S.measurable i)]
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hrat i ω (τ ω)) (hρ ω)

/-- **Claim** (O&R, §5.4, p. 81). Under the hypotheses of Exercise 81.1 (finite game), "the
distribution of the players' actions over `Ω` is a correlated equilibrium": the outcome
distribution `a_*ρ` satisfies the obedience constraints, and the canonical structure on it is a
correlated equilibrium with the same payoffs (OR2's `proposition_47_1`). -/
theorem claim_5_4_v [Fintype Ω] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (ρ : MixedCorrelatedEvolutionary.MixedStrategy Ω)
    (hrat : ∀ i ω, M.IsRational N i ω) (hprior : M.IsDerivedFromPrior ρ.1)
    (hown : ∀ i ω, M.KnowsOwnAction i ω) :
    MixedCorrelatedEvolutionary.IsObedient N (M.toCorrelatedStructure ρ hown).outcomeDist ∧
      (MixedCorrelatedEvolutionary.canonical
        (M.toCorrelatedStructure ρ hown).outcomeDist).IsCE N ∧
      ∀ i, (MixedCorrelatedEvolutionary.canonical
        (M.toCorrelatedStructure ρ hown).outcomeDist).payoff N i =
          (M.toCorrelatedStructure ρ hown).payoff N i := by
  have hce := exercise_81_1 N M ρ hrat hprior hown
  exact ⟨MixedCorrelatedEvolutionary.obedient_outcomeDist hce,
    (MixedCorrelatedEvolutionary.proposition_47_1 hce).1,
    (MixedCorrelatedEvolutionary.proposition_47_1 hce).2.2⟩

/-- The point mass on the single state of `Unit`, as a probability vector. -/
def unitPrior : MixedCorrelatedEvolutionary.MixedStrategy Unit :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

/-- **Exercise 81.1** (O&R, p. 81), non-vacuity: the one-state model of `soloGame` at
`(true, true)` satisfies all hypotheses (rationality everywhere, beliefs derived from the prior
`unitPrior`, knowledge of one's own action), so its correlated structure is a correlated
equilibrium. -/
theorem exercise_81_1_instance :
    (∀ i ω, (diracModel soloNash).IsRational soloGame i ω) ∧
      (diracModel soloNash).IsDerivedFromPrior unitPrior.1 ∧
      ∃ hown : ∀ i ω, (diracModel soloNash).KnowsOwnAction i ω,
        ((diracModel soloNash).toCorrelatedStructure unitPrior hown).IsCE soloGame := by
  have hrat : ∀ i ω, (diracModel soloNash).IsRational soloGame i ω :=
    fun i _ => (proposition_77_1_instance i).2.2
  have hprior : (diracModel soloNash).IsDerivedFromPrior unitPrior.1 := by
    intro i ω b
    change (PMF.pure (StrategicGames.others soloNash i) b).toReal = _
    rw [PMF.pure_apply, priorCondProb]
    by_cases hb : b = StrategicGames.others soloNash i
    · subst hb
      have hmem : ∀ ω', ω' ∈ ({ω' | StrategicGames.others ((diracModel soloNash).profile ω') i =
          StrategicGames.others soloNash i} ∩ (diracModel soloNash).info i ω) :=
        fun _ => ⟨rfl, trivial⟩
      rw [Set.eq_univ_of_forall hmem]
      simp [unitPrior, diracModel]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ENNReal.toReal_zero]
      have : ({ω' | StrategicGames.others ((diracModel soloNash).profile ω') i = b} ∩
          (diracModel soloNash).info i ω) = ∅ := by
        ext ω'
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun h _ => hb h.symm
      rw [this, Set.indicator_empty]
      simp
  have hown : ∀ i ω, (diracModel soloNash).KnowsOwnAction i ω := fun _ _ _ _ => rfl
  exact ⟨hrat, hprior, hown, exercise_81_1 soloGame _ unitPrior hrat hprior hown⟩

end OR.KnowledgeEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The three-player example of Figure 79.1 (O&R §5.4, pp. 78-80)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.4, Figure 79.1 and its
discussion: Proposition 78.1 has no analogue with more than two players.

Encoding. Players `0, 1, 2` are O&R's players 1, 2, 3; every action set is `Bool`, with
`true` = `U` (player 1), `L` (player 2), `A` (player 3) and `false` = `D`, `R`, `B`. The
states `α, β, γ, δ, ε, ξ` are `0, …, 5 : Fin 6`.

* **The data** (claim 5.4 (h)): `fig79Game` (from the literal table `fig79Table`), `fig79Prior`,
  `fig79Act`, `fig79Info`, and `fig79Model`, whose beliefs are derived from the common prior
  (Batch 5's `EpistemicModel.ofPrior`).
* **The conditions of Proposition 78.1 at `δ`** in their `n`-player form
  (`claim_5_4_m_conditions`), with the book's verifications `claim_5_4_i_fig79`,
  `claim_5_4_j`, `claim_5_4_k`, `claim_5_4_l`, `claim_5_4_m`; every player is rational in
  every state (`fig79_isRational`).
* **No Nash equilibrium** (claim 5.4 (n)): the beliefs about player 3 differ (`1/3` vs `2/3`);
  with `D` and `L`, player 3's `q` gives an equilibrium iff `2/5 ≤ q ≤ 3/5`
  (`claim_5_4_n_thresholds`, `fig79_isMixedNE_iff`), so neither belief does (`claim_5_4_n`).
* **Why** (claim 5.4 (o)): `δ ∉ K₁(K₂({ω : μ₁(ω) = μ₁(δ)}))` (`claim_5_4_o`).
* **Agreement** (claim 5.4 (q)): common knowledge of beliefs about a third player plus a common
  prior forces them to agree (`claim_5_4_q`, through Batch 4's `agreement`).
* **Aumann–Brandenburger** (claim 5.4 (p)): false as printed in the model of §5.4, where a
  player need not know his own action (`claim_5_4_p_printed_false`, a two-state three-player
  counterexample); true when players know their own actions and every player has an opponent
  (`claim_5_4_p`, with the independence lemma `ab_independence` and the `n`-player bridge
  `expectedPayoff_update_degenerate_eq_sum` between OR2's expected payoffs and OR3's
  `beliefValue`).
* **Non-degenerate instances** with genuinely mixed beliefs: the four-state Matching Pennies
  model `penniesModel` (each player knows only his own action) for Propositions 78.1 and 80.1
  and Exercise 81.1 (`proposition_78_1_instance_pennies`, `proposition_80_1_instance_pennies`,
  `exercise_81_1_instance_pennies`), and a three-player eight-state model for claim 5.4 (p)
  (`claim_5_4_p_instance_three`).

Departures: player 3's belief is `(D, L)` in every state but `α`, not only in `γ, δ, ε`; the
Aumann–Brandenburger theorem needs the hypothesis that each player knows his own action
(and at least two players for the equilibrium part).
-/

namespace OR.KnowledgeEquilibrium

/-! ### Generic facts about beliefs derived from a prior -/

/-- Two probability mass functions with the same real values are equal. -/
theorem pmf_ext_toReal {X : Type*} {p q : PMF X} (h : ∀ x, (p x).toReal = (q x).toReal) :
    p = q :=
  PMF.ext fun x => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x)
    (PMF.apply_ne_top q x)).mp (h x)

/-- The image of `ρ(· | C)` under `f` gives `x` the probability `ρ({ω : f(ω) = x} | C)`. -/
theorem condPMF_map_toReal {Ω X : Type*} [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (C : Set Ω) (hC : 0 < ∑ ω, C.indicator ρ ω) (f : Ω → X) (x : X) :
    ((condPMF ρ hρ C hC).map f x).toReal = priorCondProb ρ {ω | f ω = x} C := by
  classical
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ => by split_ifs <;> simp [PMF.apply_ne_top], priorCondProb,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hnn : 0 ≤ C.indicator ρ ω / ∑ ω', C.indicator ρ ω' :=
    div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) ω) hC.le
  split_ifs with hx
  · rw [condPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
    by_cases hω : ω ∈ C
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ {ω | f ω = x} ∩ C from
        ⟨hx.symm, hω⟩)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem fun h => hω h.2]
  · rw [ENNReal.toReal_zero, Set.indicator_of_notMem fun h => hx h.1.symm, zero_div]

variable {ι Ω : Type*} {A : ι → Type*}

/-- A belief derived from a nonnegative prior is the image of `ρ(· | Pᵢ(ω))` under `a₋ᵢ`. -/
theorem EpistemicModel.IsBeliefFromPrior.eq_condPMF_map [Fintype Ω] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) :
    M.belief i ω = (condPMF ρ hρ (M.info i ω) (h.cell_pos hρ)).map
      fun ω' => StrategicGames.others (M.profile ω') i :=
  pmf_ext_toReal fun b => by rw [h b, condPMF_map_toReal]

/-- Under a belief derived from a prior, the marginal probability that player `k` chooses `x`
is `ρ({ω' : aₖ(ω') = x} | Pᵢ(ω))`. -/
theorem beliefMarginal_toReal_of_prior [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω} (h : M.IsBeliefFromPrior ρ i ω) (k : ι)
    (hki : k ≠ i) (x : A k) :
    (beliefMarginal (M.belief i ω) k hki x).toReal =
      priorCondProb ρ {ω' | M.act k ω' = x} (M.info i ω) := by
  rw [beliefMarginal, h.eq_condPMF_map hρ, PMF.map_comp]
  exact condPMF_map_toReal ρ hρ _ _ _ x

/-- Two beliefs derived from the same prior coincide when they give every `a₋ᵢ` the same
conditional probability. -/
theorem belief_eq_of_priorCondProb_eq [Fintype Ω] {ρ : Ω → ℝ} {M : EpistemicModel ι Ω A}
    {i : ι} {ω₁ ω₂ : Ω} (h₁ : M.IsBeliefFromPrior ρ i ω₁) (h₂ : M.IsBeliefFromPrior ρ i ω₂)
    (h : ∀ b, priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i = b} (M.info i ω₁) =
      priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i = b} (M.info i ω₂)) :
    M.belief i ω₁ = M.belief i ω₂ :=
  pmf_ext_toReal fun b => by rw [h₁ b, h₂ b, h b]

/-! ### The data of Figure 79.1 (claim 5.4 (h)) -/

/-- The payoff table of Figure 79.1 (O&R, p. 79): `fig79Table x y z` is the payoff vector
`(u₁, u₂, u₃)` when player 1 chooses the row `x` (`true` = `U`), player 2 the column `y`
(`true` = `L`) and player 3 the table `z` (`true` = `A`). -/
def fig79Table : Bool → Bool → Bool → Fin 3 → ℝ
  | true, true, true => ![2, 3, 0]
  | true, false, true => ![2, 0, 0]
  | false, true, true => ![0, 3, 0]
  | false, false, true => ![0, 0, 0]
  | true, true, false => ![0, 0, 0]
  | true, false, false => ![0, 2, 0]
  | false, true, false => ![3, 0, 0]
  | false, false, false => ![3, 2, 0]

/-- The three-player game of Figure 79.1 (O&R, p. 79). -/
def fig79Game : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool where
  payoff i a := fig79Table (a 0) (a 1) (a 2) i

/-- Player 1's payoff: with `A` she gets `2` from `U` and `0` from `D`; with `B`, `0` and `3`;
it does not depend on player 2's action. -/
theorem fig79_payoff_zero (a : Fin 3 → Bool) :
    fig79Game.payoff 0 a = if a 2 then (if a 0 then 2 else 0) else (if a 0 then 0 else 3) := by
  change fig79Table (a 0) (a 1) (a 2) 0 = _
  rcases Bool.eq_false_or_eq_true (a 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (a 2) with h2 | h2 <;>
    simp [fig79Table, h0, h1, h2]

/-- Player 2's payoff: with `A` she gets `3` from `L` and `0` from `R`; with `B`, `0` and `2`;
it does not depend on player 1's action. -/
theorem fig79_payoff_one (a : Fin 3 → Bool) :
    fig79Game.payoff 1 a = if a 2 then (if a 1 then 3 else 0) else (if a 1 then 0 else 2) := by
  change fig79Table (a 0) (a 1) (a 2) 1 = _
  rcases Bool.eq_false_or_eq_true (a 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (a 2) with h2 | h2 <;>
    simp [fig79Table, h0, h1, h2]

/-- Player 3's payoff is always `0` (O&R, p. 78). -/
theorem fig79_payoff_two (a : Fin 3 → Bool) : fig79Game.payoff 2 a = 0 := by
  change fig79Table (a 0) (a 1) (a 2) 2 = _
  rcases Bool.eq_false_or_eq_true (a 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (a 2) with h2 | h2 <;>
    simp [fig79Table, h0, h1, h2]

/-- The prior of Figure 79.1: `(32, 16, 8, 4, 2, 1)/63` on `(α, β, γ, δ, ε, ξ)`. -/
noncomputable def fig79Prior : Fin 6 → ℝ :=
  fun ω => ![32, 16, 8, 4, 2, 1] ω / 63

/-- The action functions of Figure 79.1: player 1 chooses `U, D, D, D, D, D`, player 2 chooses
`L` everywhere and player 3 chooses `A, B, A, B, A, B`. -/
def fig79Act : (i : Fin 3) → Fin 6 → Bool :=
  ![![true, false, false, false, false, false], fun _ => true,
    ![true, false, true, false, true, false]]

/-- The information functions of Figure 79.1: player 1's partition is
`{{α}, {β, γ}, {δ, ε}, {ξ}}`, player 2's `{{α, β}, {γ, δ}, {ε, ξ}}`, player 3's the
singletons. -/
def fig79Info : Fin 3 → Fin 6 → Set (Fin 6) :=
  ![![{0}, {1, 2}, {1, 2}, {3, 4}, {3, 4}, {5}], ![{0, 1}, {0, 1}, {2, 3}, {2, 3}, {4, 5}, {4, 5}],
    fun ω => {ω}]

/-- The information functions of Figure 79.1 are partitional. -/
theorem fig79Info_partitional (i : Fin 3) : IsPartitional (fig79Info i) := by
  refine IsPartitional.of_p1_p2 (fun ω => ?_) (fun ω ω' h => ?_)
  · fin_cases i <;> fin_cases ω <;> simp [fig79Info]
  · fin_cases i <;> fin_cases ω <;> fin_cases ω' <;> simp [fig79Info] at h ⊢

/-- The prior is nonnegative. -/
theorem fig79Prior_nonneg (ω : Fin 6) : 0 ≤ fig79Prior ω := by
  fin_cases ω <;> simp [fig79Prior] <;> norm_num

/-- The prior is a probability vector. -/
theorem fig79Prior_sum : ∑ ω, fig79Prior ω = 1 := by
  simp [fig79Prior, Fin.sum_univ_six]
  norm_num

/-- Every cell of every partition has positive prior probability. -/
theorem fig79_cell_pos (i : Fin 3) (ω : Fin 6) :
    0 < ∑ ω', (fig79Info i ω).indicator fig79Prior ω' := by
  fin_cases i <;> fin_cases ω <;>
    simp [fig79Info, fig79Prior, Fin.sum_univ_six, Set.indicator_apply] <;> norm_num

/-- The epistemic model of Figure 79.1: the action and information functions of the table, and
beliefs derived from the common prior (O&R, p. 78). -/
noncomputable def fig79Model : EpistemicModel (Fin 3) (Fin 6) fun _ => Bool :=
  EpistemicModel.ofPrior fig79Info fig79Info_partitional fig79Act fig79Prior fig79Prior_nonneg
    fig79_cell_pos

/-- The beliefs of `fig79Model` are derived from the common prior. -/
theorem fig79Model_derived : fig79Model.IsDerivedFromPrior fig79Prior :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- **Claim** (O&R, §5.4, pp. 78-79, Figure 79.1). The data of the example: player 3's payoff
is always `0`; the information functions are partitional; the prior `(32, 16, 8, 4, 2, 1)/63`
is a probability vector giving every cell positive probability; and the beliefs of
`fig79Model` are derived from it. -/
theorem claim_5_4_h :
    (∀ a, fig79Game.payoff 2 a = 0) ∧ (∀ i, IsPartitional (fig79Info i)) ∧
      (∀ ω, 0 ≤ fig79Prior ω) ∧ ∑ ω, fig79Prior ω = 1 ∧
      (∀ i ω, 0 < ∑ ω', (fig79Info i ω).indicator fig79Prior ω') ∧
      fig79Model.IsDerivedFromPrior fig79Prior :=
  ⟨fig79_payoff_two, fig79Info_partitional, fig79Prior_nonneg, fig79Prior_sum, fig79_cell_pos,
    fig79Model_derived⟩

/-- The actions of `fig79Model` are those of the table. -/
@[simp]
theorem fig79Model_act (i : Fin 3) (ω : Fin 6) : fig79Model.act i ω = fig79Act i ω :=
  rfl

/-- The information functions of `fig79Model` are those of the table. -/
@[simp]
theorem fig79Model_info (i : Fin 3) (ω : Fin 6) : fig79Model.info i ω = fig79Info i ω :=
  rfl

/-- The profile `(a₂, a₃)` of player 1's opponents (`y` for player 2, `z` for player 3). -/
def fig79Opp0 (y z : Bool) : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 0 :=
  fun j => if j.1 = 1 then y else z

/-- The profile `(a₁, a₃)` of player 2's opponents (`x` for player 1, `z` for player 3). -/
def fig79Opp1 (x z : Bool) : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 1 :=
  fun j => if j.1 = 0 then x else z

/-- The profile `(a₁, a₂)` of player 3's opponents (`x` for player 1, `y` for player 2). -/
def fig79Opp2 (x y : Bool) : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 2 :=
  fun j => if j.1 = 0 then x else y

/-- Every profile of player 1's opponents is some `fig79Opp0 y z`. -/
theorem fig79Opp0_eta (b : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 0) :
    fig79Opp0 (b ⟨1, by decide⟩) (b ⟨2, by decide⟩) = b := by
  funext ⟨j, hj⟩
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

/-- Every profile of player 2's opponents is some `fig79Opp1 x z`. -/
theorem fig79Opp1_eta (b : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 1) :
    fig79Opp1 (b ⟨0, by decide⟩) (b ⟨2, by decide⟩) = b := by
  funext ⟨j, hj⟩
  fin_cases j
  · rfl
  · exact absurd rfl hj
  · rfl

/-- Every profile of player 3's opponents is some `fig79Opp2 x y`. -/
theorem fig79Opp2_eta (b : StrategicGames.OthersProfile (fun _ : Fin 3 => Bool) 2) :
    fig79Opp2 (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) = b := by
  funext ⟨j, hj⟩
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hj

/-- `a₋₁ = (y, z)` iff `a₂ = y` and `a₃ = z`. -/
theorem fig79_others_zero_eq_iff (a : Fin 3 → Bool) (y z : Bool) :
    StrategicGames.others a 0 = fig79Opp0 y z ↔ a 1 = y ∧ a 2 = z := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨1, by decide⟩, congrFun h ⟨2, by decide⟩⟩
  · rintro ⟨h1, h2⟩
    rw [← fig79Opp0_eta (StrategicGames.others a 0)]
    simp [h1, h2]

/-- `a₋₂ = (x, z)` iff `a₁ = x` and `a₃ = z`. -/
theorem fig79_others_one_eq_iff (a : Fin 3 → Bool) (x z : Bool) :
    StrategicGames.others a 1 = fig79Opp1 x z ↔ a 0 = x ∧ a 2 = z := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨2, by decide⟩⟩
  · rintro ⟨h0, h2⟩
    rw [← fig79Opp1_eta (StrategicGames.others a 1)]
    simp [h0, h2]

/-- `a₋₃ = (x, y)` iff `a₁ = x` and `a₂ = y`. -/
theorem fig79_others_two_eq_iff (a : Fin 3 → Bool) (x y : Bool) :
    StrategicGames.others a 2 = fig79Opp2 x y ↔ a 0 = x ∧ a 1 = y := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨1, by decide⟩⟩
  · rintro ⟨h0, h1⟩
    rw [← fig79Opp2_eta (StrategicGames.others a 2)]
    simp [h0, h1]

/-! ### The beliefs (claims 5.4 (j), (k), (m)) -/

/-- Player 1's belief in `β, γ, δ, ε`: players 2 and 3 choose `(L, A)` with probability `1/3`
and `(L, B)` with probability `2/3`. -/
theorem fig79_belief_zero (ω : Fin 6) (hω : ω ∈ ({1, 2, 3, 4} : Set (Fin 6))) (y z : Bool) :
    (fig79Model.belief 0 ω (fig79Opp0 y z)).toReal = if y then (if z then 1 / 3 else 2 / 3)
      else 0 := by
  rw [fig79Model_derived 0 ω]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 0 = fig79Opp0 y z} =
      {ω' | fig79Act 1 ω' = y ∧ fig79Act 2 ω' = z} := by
    ext ω'
    simp [fig79_others_zero_eq_iff]
  rw [hE]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;> cases y <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act] <;> norm_num

/-- Player 1's belief in `ξ`: players 2 and 3 choose `(L, B)` for sure. -/
theorem fig79_belief_zero_xi (y z : Bool) :
    (fig79Model.belief 0 5 (fig79Opp0 y z)).toReal = if y ∧ z = false then 1 else 0 := by
  rw [fig79Model_derived 0 5]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 0 = fig79Opp0 y z} =
      {ω' | fig79Act 1 ω' = y ∧ fig79Act 2 ω' = z} := by
    ext ω'
    simp [fig79_others_zero_eq_iff]
  rw [hE]
  cases y <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act]

/-- Player 2's belief in `γ, δ, ε, ξ`: players 1 and 3 choose `(D, A)` with probability `2/3`
and `(D, B)` with probability `1/3`. -/
theorem fig79_belief_one (ω : Fin 6) (hω : ω ∈ ({2, 3, 4, 5} : Set (Fin 6))) (x z : Bool) :
    (fig79Model.belief 1 ω (fig79Opp1 x z)).toReal = if x then 0
      else (if z then 2 / 3 else 1 / 3) := by
  rw [fig79Model_derived 1 ω]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 1 = fig79Opp1 x z} =
      {ω' | fig79Act 0 ω' = x ∧ fig79Act 2 ω' = z} := by
    ext ω'
    simp [fig79_others_one_eq_iff]
  rw [hE]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;> cases x <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act] <;> norm_num

/-- Player 3's belief in every state other than `α`: players 1 and 2 choose `(D, L)` for sure
(O&R state this for `γ, δ, ε`; it also holds in `β` and `ξ`). -/
theorem fig79_belief_two (ω : Fin 6) (hω : ω ≠ 0) (x y : Bool) :
    (fig79Model.belief 2 ω (fig79Opp2 x y)).toReal = if x = false ∧ y then 1 else 0 := by
  rw [fig79Model_derived 2 ω]
  have hE : {ω' | StrategicGames.others (fig79Model.profile ω') 2 = fig79Opp2 x y} =
      {ω' | fig79Act 0 ω' = x ∧ fig79Act 1 ω' = y} := by
    ext ω'
    simp [fig79_others_two_eq_iff]
  rw [hE]
  fin_cases ω
  · exact absurd rfl hω
  all_goals cases x <;> cases y <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior,
      fig79Act]

/-- `fig79Opp2` is injective. -/
theorem fig79Opp2_eq_iff (x y x' y' : Bool) :
    fig79Opp2 x y = fig79Opp2 x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨1, by decide⟩⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Player 3's belief in every state other than `α` is the point mass on `(D, L)`. -/
theorem fig79_belief_two_eq_pure (ω : Fin 6) (hω : ω ≠ 0) :
    fig79Model.belief 2 ω = PMF.pure (fig79Opp2 false true) := by
  refine pmf_ext_toReal fun b => ?_
  rw [← fig79Opp2_eta b, fig79_belief_two ω hω, PMF.pure_apply]
  generalize b ⟨0, by decide⟩ = x
  generalize b ⟨1, by decide⟩ = y
  cases x <;> cases y <;> simp [fig79Opp2_eq_iff]

/-! ### Rationality -/

/-- In Figure 79.1 every player is rational in every state (`aᵢ(ω)` is a best response to
`μᵢ(ω)`). -/
theorem fig79_isRational (i : Fin 3) (ω : Fin 6) : fig79Model.IsRational fig79Game i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp fig79Game (fig79Model_derived i ω),
    beliefValue_eq_priorCondExp fig79Game (fig79Model_derived i ω)]
  fin_cases i <;> fin_cases ω <;> cases y <;>
    simp [priorCondExp, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act,
      fig79_payoff_zero, fig79_payoff_one, fig79_payoff_two] <;>
    norm_num

/-- Player 2's expected payoffs against her belief in `γ, δ, ε, ξ`: `L` gives `3 · 2/3 = 2`
and `R` gives `2 · 1/3 = 2/3`. -/
theorem fig79_value_one (ω : Fin 6) (hω : ω ∈ ({2, 3, 4, 5} : Set (Fin 6))) :
    Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω) true = 2 ∧
      Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω) false = 2 / 3 := by
  rw [beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 1 ω),
    beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 1 ω)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;>
    simp [priorCondExp, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act,
      fig79_payoff_one] <;> norm_num

/-- Player 1's expected payoffs against her belief in `β, γ, δ, ε`: `U` gives `2 · 1/3 = 2/3`
and `D` gives `3 · 2/3 = 2`. -/
theorem fig79_value_zero (ω : Fin 6) (hω : ω ∈ ({1, 2, 3, 4} : Set (Fin 6))) :
    Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω) true = 2 / 3 ∧
      Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω) false = 2 := by
  rw [beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 0 ω),
    beliefValue_eq_priorCondExp fig79Game (fig79Model_derived 0 ω)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl | rfl <;>
    simp [priorCondExp, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act,
      fig79_payoff_zero] <;> norm_num

/-! ### The conditions of Proposition 78.1 at `δ` (claims 5.4 (i)-(m)) -/

/-- Player 1's belief is the same in `β, γ, δ, ε`. -/
theorem fig79_belief_zero_eq (ω : Fin 6) (hω : ω ∈ ({1, 2, 3, 4} : Set (Fin 6))) :
    fig79Model.belief 0 ω = fig79Model.belief 0 3 :=
  pmf_ext_toReal fun b => by
    rw [← fig79Opp0_eta b, fig79_belief_zero ω hω, fig79_belief_zero 3 (by simp)]

/-- Player 2's belief is the same in `γ, δ, ε, ξ`. -/
theorem fig79_belief_one_eq (ω : Fin 6) (hω : ω ∈ ({2, 3, 4, 5} : Set (Fin 6))) :
    fig79Model.belief 1 ω = fig79Model.belief 1 3 :=
  pmf_ext_toReal fun b => by
    rw [← fig79Opp1_eta b, fig79_belief_one ω hω, fig79_belief_one 3 (by simp)]

/-- Condition (a) of Proposition 78.1 for three players at `δ`: every player knows the belief
of every other player. -/
theorem fig79_knowsBelief : ∀ i j, j ≠ i → fig79Model.KnowsBelief i j 3 := by
  have hb2 : ∀ ω : Fin 6, ω ≠ 0 → fig79Model.belief 2 ω = fig79Model.belief 2 3 :=
    fun ω hω => by rw [fig79_belief_two_eq_pure ω hω, fig79_belief_two_eq_pure 3 (by decide)]
  have k01 : fig79Model.KnowsBelief 0 1 3 := fun ω' hω' => by
    rcases (show ω' = 3 ∨ ω' = 4 from hω') with rfl | rfl
    · rfl
    · exact fig79_belief_one_eq 4 (by simp)
  have k02 : fig79Model.KnowsBelief 0 2 3 := fun ω' hω' => by
    rcases (show ω' = 3 ∨ ω' = 4 from hω') with rfl | rfl
    · rfl
    · exact hb2 4 (by decide)
  have k10 : fig79Model.KnowsBelief 1 0 3 := fun ω' hω' => by
    rcases (show ω' = 2 ∨ ω' = 3 from hω') with rfl | rfl
    · exact fig79_belief_zero_eq 2 (by simp)
    · rfl
  have k12 : fig79Model.KnowsBelief 1 2 3 := fun ω' hω' => by
    rcases (show ω' = 2 ∨ ω' = 3 from hω') with rfl | rfl
    · exact hb2 2 (by decide)
    · rfl
  have k2 : ∀ j, fig79Model.KnowsBelief 2 j 3 := fun j ω' hω' => by
    rw [show ω' = 3 from hω']
    exact rfl
  intro i j hji
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hji | exact k01 | exact k02 | exact k10 | exact k12 | exact k2 _

/-- **Claim** (O&R, §5.4, p. 78), instance in Figure 79.1: condition (b) holds at `δ` (indeed
everywhere) because every player's belief is defined from the common prior (`claim_5_4_i`). -/
theorem claim_5_4_i_fig79 (i : Fin 3) (ω : Fin 6) : fig79Model.IsConsistent i ω :=
  claim_5_4_i fig79Prior (fig79Model_derived i ω)

/-- **Claim** (O&R, §5.4, pp. 78-79). At `δ` player 1 knows that player 2's information is
`{γ, δ}` or `{ε, ξ}`; in both cases player 2 believes that players 1 and 3 choose `(D, A)`
with probability `2/3` and `(D, B)` with probability `1/3`; against this belief `L` gives
`2` and `R` gives `2/3`, so `L` is optimal; hence player 1 knows that player 2 is rational. -/
theorem claim_5_4_j :
    (∀ ω' ∈ fig79Model.info 0 3, fig79Model.info 1 ω' = {2, 3} ∨ fig79Model.info 1 ω' = {4, 5}) ∧
      (∀ ω' ∈ fig79Model.info 0 3, ∀ x z, (fig79Model.belief 1 ω' (fig79Opp1 x z)).toReal =
        if x then 0 else (if z then 2 / 3 else 1 / 3)) ∧
      (∀ ω' ∈ fig79Model.info 0 3,
        Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω') true = 2 ∧
        Rationalizability.beliefValue fig79Game 1 (fig79Model.belief 1 ω') false = 2 / 3) ∧
      fig79Model.KnowsRational fig79Game 0 1 3 := by
  have hcell : ∀ ω' ∈ fig79Model.info 0 3, ω' ∈ ({2, 3, 4, 5} : Set (Fin 6)) := by
    intro ω' hω'
    simp only [fig79Model_info, fig79Info] at hω'
    simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω' ⊢
    rcases hω' with rfl | rfl <;> simp
  refine ⟨fun ω' hω' => ?_, fun ω' hω' => fig79_belief_one ω' (hcell ω' hω'),
    fun ω' hω' => fig79_value_one ω' (hcell ω' hω'), fun ω' _ => fig79_isRational 1 ω'⟩
  simp only [fig79Model_info, fig79Info] at hω' ⊢
  simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω'
  rcases hω' with rfl | rfl <;> simp

/-- **Claim** (O&R, §5.4, p. 79). At `δ` player 2 knows that player 1's information is
`{β, γ}` or `{δ, ε}`; in both cases player 1 believes that players 2 and 3 choose `(L, B)`
with probability `2/3` and `(L, A)` with probability `1/3`; against this belief `U` gives
`2/3` and `D` gives `2`, so `D` is optimal; hence player 2 knows that player 1 is rational. -/
theorem claim_5_4_k :
    (∀ ω' ∈ fig79Model.info 1 3, fig79Model.info 0 ω' = {1, 2} ∨ fig79Model.info 0 ω' = {3, 4}) ∧
      (∀ ω' ∈ fig79Model.info 1 3, ∀ y z, (fig79Model.belief 0 ω' (fig79Opp0 y z)).toReal =
        if y then (if z then 1 / 3 else 2 / 3) else 0) ∧
      (∀ ω' ∈ fig79Model.info 1 3,
        Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω') true = 2 / 3 ∧
        Rationalizability.beliefValue fig79Game 0 (fig79Model.belief 0 ω') false = 2) ∧
      fig79Model.KnowsRational fig79Game 1 0 3 := by
  have hcell : ∀ ω' ∈ fig79Model.info 1 3, ω' ∈ ({1, 2, 3, 4} : Set (Fin 6)) := by
    intro ω' hω'
    simp only [fig79Model_info, fig79Info] at hω'
    simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω' ⊢
    rcases hω' with rfl | rfl <;> simp
  refine ⟨fun ω' hω' => ?_, fun ω' hω' => fig79_belief_zero ω' (hcell ω' hω'),
    fun ω' hω' => fig79_value_zero ω' (hcell ω' hω'), fun ω' _ => fig79_isRational 0 ω'⟩
  simp only [fig79Model_info, fig79Info] at hω' ⊢
  simp only [Matrix.cons_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hω'
  rcases hω' with rfl | rfl <;> simp

/-- **Claim** (O&R, §5.4, p. 79). At `δ` player 3 knows that player 1's information is
`{δ, ε}` and player 2's is `{γ, δ}`, hence (by claims (j) and (k)) she knows that players 1
and 2 are rational. -/
theorem claim_5_4_l :
    (∀ ω' ∈ fig79Model.info 2 3, fig79Model.info 0 ω' = {3, 4} ∧
      fig79Model.info 1 ω' = {2, 3}) ∧
      fig79Model.KnowsRational fig79Game 2 0 3 ∧ fig79Model.KnowsRational fig79Game 2 1 3 := by
  refine ⟨fun ω' hω' => ?_, fun ω' _ => fig79_isRational 0 ω',
    fun ω' _ => fig79_isRational 1 ω'⟩
  simp only [fig79Model_info, fig79Info] at hω' ⊢
  simp only [Matrix.cons_val, Set.mem_singleton_iff] at hω'
  subst hω'
  simp

/-- Player 3 is rational in every state of any model of Figure 79.1's game: her payoff is
always `0`. -/
theorem fig79_rational_two (M : EpistemicModel (Fin 3) Ω fun _ => Bool) (ω : Ω) :
    M.IsRational fig79Game 2 ω := by
  intro y
  simp [Rationalizability.beliefValue, fig79_payoff_two]

/-- **Claim** (O&R, §5.4, p. 79). In the states `γ, δ, ε` (and also in `β` and `ξ`, which the
book does not mention) player 3 believes that players 1 and 2 choose `(D, L)`, so at `δ`
players 1 and 2 know her belief; they also know that she is rational, since her payoffs are
always `0`. -/
theorem claim_5_4_m :
    (∀ ω, ω ≠ 0 → fig79Model.belief 2 ω = PMF.pure (fig79Opp2 false true)) ∧
      fig79Model.KnowsBelief 0 2 3 ∧ fig79Model.KnowsBelief 1 2 3 ∧
      fig79Model.KnowsRational fig79Game 0 2 3 ∧ fig79Model.KnowsRational fig79Game 1 2 3 :=
  ⟨fig79_belief_two_eq_pure, fig79_knowsBelief 0 2 (by decide),
    fig79_knowsBelief 1 2 (by decide), fun ω' _ => fig79_rational_two _ ω',
    fun ω' _ => fig79_rational_two _ ω'⟩

/-- **Claim** (O&R, §5.4, pp. 78-79): at `δ` the three conditions of Proposition 78.1 hold, in
their `n`-player form: (a) every player knows every other player's belief, (b) every player's
belief is consistent with his knowledge, (c) every player knows that every other player is
rational. -/
theorem claim_5_4_m_conditions :
    (∀ i j, j ≠ i → fig79Model.KnowsBelief i j 3) ∧ (∀ i, fig79Model.IsConsistent i 3) ∧
      ∀ i j, j ≠ i → fig79Model.KnowsRational fig79Game i j 3 :=
  ⟨fig79_knowsBelief, fun i => claim_5_4_i_fig79 i 3,
    fun _ j _ ω' _ => fig79_isRational j ω'⟩

/-! ### The beliefs do not form a mixed strategy Nash equilibrium (claim 5.4 (n)) -/

/-- Updating a degenerate profile with a degenerate strategy gives a degenerate profile. -/
theorem fig79_update_degenerate (a : Fin 3 → Bool) (k : Fin 3) (x : Bool) :
    Function.update (fun j => MixedCorrelatedEvolutionary.degenerate (a j)) k
        (MixedCorrelatedEvolutionary.degenerate x) =
      fun j => MixedCorrelatedEvolutionary.degenerate (Function.update a k x j) := by
  funext j
  by_cases h : j = k
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The mixed strategy profile in which players 1 and 2 choose `D` and `L` and player 3 uses the
mixed strategy `σ` (`σ(true)` is the probability of `A`). -/
def fig79Mixed (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    MixedCorrelatedEvolutionary.MixedProfile fun _ : Fin 3 => Bool :=
  Function.update (fun j => MixedCorrelatedEvolutionary.degenerate (![false, true, true] j)) 2 σ

/-- Expected payoffs when players 1 and 2 choose pure actions and player 3 mixes. -/
theorem fig79_expectedPayoff (a : Fin 3 → Bool)
    (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (i : Fin 3) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fun j => MixedCorrelatedEvolutionary.degenerate (a j)) 2 σ) i =
      σ.1 true * fig79Game.payoff i (Function.update a 2 true) +
        σ.1 false * fig79Game.payoff i (Function.update a 2 false) := by
  rw [MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum, Fintype.sum_bool]
  simp only [MixedCorrelatedEvolutionary.expectedPayoff_degenerate_update]

/-- Player 1's expected payoff from `x` when player 2 chooses `L` and player 3 mixes with `σ`:
`U` gives `2σ(A)` and `D` gives `3σ(B)`. -/
theorem fig79_value_dev_zero (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (x : Bool) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 0 (MixedCorrelatedEvolutionary.degenerate x)) 0 =
      σ.1 true * (if x then 2 else 0) + σ.1 false * (if x then 0 else 3) := by
  rw [fig79Mixed, Function.update_comm (show (2 : Fin 3) ≠ 0 by decide), fig79_update_degenerate,
    fig79_expectedPayoff]
  simp [fig79_payoff_zero]

/-- Player 2's expected payoff from `y` when player 1 chooses `D` and player 3 mixes with `σ`:
`L` gives `3σ(A)` and `R` gives `2σ(B)`. -/
theorem fig79_value_dev_one (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (y : Bool) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 1 (MixedCorrelatedEvolutionary.degenerate y)) 1 =
      σ.1 true * (if y then 3 else 0) + σ.1 false * (if y then 0 else 2) := by
  rw [fig79Mixed, Function.update_comm (show (2 : Fin 3) ≠ 1 by decide), fig79_update_degenerate,
    fig79_expectedPayoff]
  simp [fig79_payoff_one]

/-- Player 3's expected payoff is `0` whatever she does. -/
theorem fig79_value_dev_two (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (z : Bool) :
    MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 2 (MixedCorrelatedEvolutionary.degenerate z)) 2 = 0 := by
  rw [fig79Mixed, Function.update_idem, fig79_update_degenerate,
    MixedCorrelatedEvolutionary.expectedPayoff_degenerate, fig79_payoff_two]

/-- The probabilities of a mixed strategy on `Bool` sum to one. -/
theorem fig79_mixed_sum (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    σ.1 true + σ.1 false = 1 := by
  have h := σ.2.2
  rwa [Fintype.sum_bool] at h

/-- **Claim** (O&R, §5.4, pp. 79-80; thresholds computed in the inventory). When player 2
chooses `L` and player 3 chooses `A` with probability `q`, `D` is a best response of player 1
iff `q ≤ 3/5`; when player 1 chooses `D`, `L` is a best response of player 2 iff `q ≥ 2/5`;
player 3 is always indifferent. -/
theorem claim_5_4_n_thresholds (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    ((∀ x, MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 0 (MixedCorrelatedEvolutionary.degenerate x)) 0 ≤
      MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 0 (MixedCorrelatedEvolutionary.degenerate false)) 0) ↔
      σ.1 true ≤ 3 / 5) ∧
    ((∀ y, MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 1 (MixedCorrelatedEvolutionary.degenerate y)) 1 ≤
      MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 1 (MixedCorrelatedEvolutionary.degenerate true)) 1) ↔
      2 / 5 ≤ σ.1 true) ∧
    ∀ z z', MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 2 (MixedCorrelatedEvolutionary.degenerate z)) 2 =
      MixedCorrelatedEvolutionary.expectedPayoff fig79Game
        (Function.update (fig79Mixed σ) 2 (MixedCorrelatedEvolutionary.degenerate z')) 2 := by
  have hs := fig79_mixed_sum σ
  refine ⟨?_, ?_, fun z z' => by rw [fig79_value_dev_two, fig79_value_dev_two]⟩
  · simp only [fig79_value_dev_zero, Bool.forall_bool]
    norm_num
    constructor <;> intro h <;> linarith
  · simp only [fig79_value_dev_one, Bool.forall_bool]
    norm_num
    constructor <;> intro h <;> linarith

/-- With players 1 and 2 choosing `D` and `L`, player 3's mixed strategy `σ` completes a mixed
strategy Nash equilibrium iff `2/5 ≤ σ(A) ≤ 3/5`. -/
theorem fig79_isMixedNE_iff (σ : MixedCorrelatedEvolutionary.MixedStrategy Bool) :
    MixedCorrelatedEvolutionary.IsMixedNE fig79Game (fig79Mixed σ) ↔
      2 / 5 ≤ σ.1 true ∧ σ.1 true ≤ 3 / 5 := by
  obtain ⟨h0, h1, h2⟩ := claim_5_4_n_thresholds σ
  have e0 : fig79Mixed σ 0 = MixedCorrelatedEvolutionary.degenerate false :=
    Function.update_of_ne (by decide) _ _
  have e1 : fig79Mixed σ 1 = MixedCorrelatedEvolutionary.degenerate true :=
    Function.update_of_ne (by decide) _ _
  rw [MixedCorrelatedEvolutionary.lemma_33_2_pure]
  constructor
  · intro h
    refine ⟨h1.mp (h 1 true ?_), h0.mp (h 0 false ?_)⟩
    · rw [e1]
      simp [MWG.NoncooperativeGames.pureMixed]
    · rw [e0]
      simp [MWG.NoncooperativeGames.pureMixed]
  · rintro ⟨hl, hu⟩ i a ha b
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · rw [e0] at ha
      have ha' : a = false := by
        by_contra hne
        simp [MWG.NoncooperativeGames.pureMixed, hne] at ha
      subst ha'
      exact h0.mpr hu b
    · rw [e1] at ha
      have ha' : a = true := by
        by_contra hne
        simp [MWG.NoncooperativeGames.pureMixed, hne] at ha
      subst ha'
      exact h1.mpr hl b
    · exact (h2 b a).le

/-- At `δ` the beliefs about players 1 and 2 agree with the actions `D` and `L`: players 2 and
3 believe that player 1 chooses `D`, players 1 and 3 that player 2 chooses `L`. -/
theorem claim_5_4_n_actions :
    (beliefMarginal (fig79Model.belief 1 3) 0 (by decide) false).toReal = 1 ∧
      (beliefMarginal (fig79Model.belief 2 3) 0 (by decide) false).toReal = 1 ∧
      (beliefMarginal (fig79Model.belief 0 3) 1 (by decide) true).toReal = 1 ∧
      (beliefMarginal (fig79Model.belief 2 3) 1 (by decide) true).toReal = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [beliefMarginal_toReal_of_prior fig79Prior_nonneg (fig79Model_derived _ _)] <;>
    simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act] <;>
    norm_num

/-- At `δ` player 1 believes that player 3 chooses `A` with probability `1/3`. -/
theorem fig79_marginal_zero :
    (beliefMarginal (fig79Model.belief 0 3) 2 (by decide) true).toReal = 1 / 3 := by
  rw [beliefMarginal_toReal_of_prior fig79Prior_nonneg (fig79Model_derived _ _)]
  simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act]
  norm_num

/-- At `δ` player 2 believes that player 3 chooses `A` with probability `2/3`. -/
theorem fig79_marginal_one :
    (beliefMarginal (fig79Model.belief 1 3) 2 (by decide) true).toReal = 2 / 3 := by
  rw [beliefMarginal_toReal_of_prior fig79Prior_nonneg (fig79Model_derived _ _)]
  simp [priorCondProb, Fin.sum_univ_six, Set.indicator_apply, fig79Info, fig79Prior, fig79Act]
  norm_num

/-- **Claim** (O&R, §5.4, pp. 79-80). In the state `δ` the beliefs do not define a Nash
equilibrium: the players' beliefs about player 3 do not even coincide (player 1 believes she
chooses `A` with probability `1/3`, player 2 with probability `2/3`), and neither of these
beliefs together with the actions `D` and `L` forms a mixed strategy Nash equilibrium
(`1/3 < 2/5` and `2/3 > 3/5`, `claim_5_4_n_thresholds`). -/
theorem claim_5_4_n :
    (beliefMarginal (fig79Model.belief 0 3) 2 (by decide) true).toReal = 1 / 3 ∧
      (beliefMarginal (fig79Model.belief 1 3) 2 (by decide) true).toReal = 2 / 3 ∧
      beliefMarginal (fig79Model.belief 0 3) 2 (by decide) ≠
        beliefMarginal (fig79Model.belief 1 3) 2 (by decide) ∧
      ¬MixedCorrelatedEvolutionary.IsMixedNE fig79Game (fig79Mixed
        ⟨Rationalizability.pmfToVec (beliefMarginal (fig79Model.belief 0 3) 2 (by decide)),
          Rationalizability.isMixedStrategy_pmfToVec _⟩) ∧
      ¬MixedCorrelatedEvolutionary.IsMixedNE fig79Game (fig79Mixed
        ⟨Rationalizability.pmfToVec (beliefMarginal (fig79Model.belief 1 3) 2 (by decide)),
          Rationalizability.isMixedStrategy_pmfToVec _⟩) := by
  refine ⟨fig79_marginal_zero, fig79_marginal_one, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := fig79_marginal_zero
    rw [h, fig79_marginal_one] at h'
    norm_num at h'
  · have h' := ((fig79_isMixedNE_iff _).mp h).1
    change 2 / 5 ≤ (beliefMarginal (fig79Model.belief 0 3) 2 _ true).toReal at h'
    rw [fig79_marginal_zero] at h'
    norm_num at h'
  · have h' := ((fig79_isMixedNE_iff _).mp h).2
    change (beliefMarginal (fig79Model.belief 1 3) 2 _ true).toReal ≤ 3 / 5 at h'
    rw [fig79_marginal_one] at h'
    norm_num at h'

/-- Non-vacuity of `fig79_isMixedNE_iff`: player 3 mixing `1/2`-`1/2` completes `(D, L)` to a
mixed strategy Nash equilibrium. -/
theorem fig79_isMixedNE_half :
    MixedCorrelatedEvolutionary.IsMixedNE fig79Game
      (fig79Mixed ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩) :=
  (fig79_isMixedNE_iff _).mpr ⟨by norm_num, by norm_num⟩

/-! ### What makes the example work (claim 5.4 (o)) -/

/-- Player 1's beliefs in `ξ` and in `δ` differ. -/
theorem fig79_belief_zero_xi_ne : fig79Model.belief 0 5 ≠ fig79Model.belief 0 3 := by
  intro h
  have h' := congrArg (fun μ : PMF _ => (μ (fig79Opp0 true false)).toReal) h
  simp only [fig79_belief_zero_xi, fig79_belief_zero 3 (by simp)] at h'
  norm_num at h'

/-- **Claim** (O&R, §5.4, p. 80). What makes the example work: in `δ` player 1 does not know
that player 2 knows her belief, `δ ∉ K₁(K₂({ω : μ₁(ω) = μ₁(δ)}))`. Player 1 thinks the state
might be `ε`, where `P₂(ε) = {ε, ξ}` and player 2 does not know whether player 1 believes that
player 3 chooses `B` (her belief in `ξ`) or `B` with probability `2/3` and `A` with probability
`1/3` (her belief in `ε`, the same as in `δ`). Player 2 does know player 1's belief at `δ`. -/
theorem claim_5_4_o :
    (3 : Fin 6) ∉ knowledgeFn (fig79Model.info 0)
        (knowledgeFn (fig79Model.info 1) {ω | fig79Model.belief 0 ω = fig79Model.belief 0 3}) ∧
      (4 : Fin 6) ∈ fig79Model.info 0 3 ∧ fig79Model.info 1 4 = {4, 5} ∧
      fig79Model.belief 0 4 = fig79Model.belief 0 3 ∧
      (∀ y z, (fig79Model.belief 0 5 (fig79Opp0 y z)).toReal = if y ∧ z = false then 1 else 0) ∧
      fig79Model.belief 0 5 ≠ fig79Model.belief 0 3 ∧ fig79Model.KnowsBelief 1 0 3 := by
  have h4 : (4 : Fin 6) ∈ fig79Model.info 0 3 := by simp [fig79Info]
  refine ⟨fun h => ?_, h4, by simp [fig79Info], fig79_belief_zero_eq 4 (by simp),
    fig79_belief_zero_xi, fig79_belief_zero_xi_ne, fig79_knowsBelief 1 0 (by decide)⟩
  have h' := (mem_knowledgeFn _ _ _).mp ((mem_knowledgeFn _ _ _).mp h h4)
    (show (5 : Fin 6) ∈ fig79Model.info 1 4 by simp [fig79Info])
  exact fig79_belief_zero_xi_ne h'

/-! ### Common knowledge of beliefs and a common prior (claim 5.4 (q)) -/

/-- **Claim** (O&R, §5.4, p. 80). "If the beliefs of players 1 and 2 about player 3's action
are common knowledge and if all the players share the same prior, then the beliefs must be the
same (by an argument like that in the proof of Proposition 75.1)." For any players `i`, `j`
and any third player `k` (any set of players, any action sets, a finite set of states): if the
beliefs are derived from a common prior `ρ ≥ 0` and it is common knowledge (Definition 73.2)
in `ω₀` that `i` assigns probability `ηᵢ` and `j` probability `ηⱼ` to `aₖ = x`, then
`ηᵢ = ηⱼ`. Obtained from `agreement` applied to the event `{ω : aₖ(ω) = x}`. -/
theorem claim_5_4_q [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A}
    (hM : M.IsDerivedFromPrior ρ) {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) (x : A k)
    (ηi ηj : ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge M.info {ω | (beliefMarginal (M.belief i ω) k hki x).toReal = ηi ∧
      (beliefMarginal (M.belief j ω) k hkj x).toReal = ηj} ω₀) :
    ηi = ηj := by
  obtain ⟨F, hF, hω, hFE⟩ := hck
  have hP : ∀ t, IsPartitional (![M.info i, M.info j] t) := by
    intro t
    fin_cases t
    · exact M.partitional i
    · exact M.partitional j
  refine agreement ρ hρ hP {ω | M.act k ω = x} ![ηi, ηj] ω₀ ⟨F, fun t ω' hω' => ?_, hω,
    fun ω' hω' t => ?_⟩ 0 1
  · fin_cases t
    · exact hF i ω' hω'
    · exact hF j ω' hω'
  · obtain ⟨h1, h2⟩ := hFE hω'
    fin_cases t
    · exact (beliefMarginal_toReal_of_prior hρ (hM i ω') k hki x).symm.trans h1
    · exact (beliefMarginal_toReal_of_prior hρ (hM j ω') k hkj x).symm.trans h2

/-- **Claim** (O&R, §5.4, p. 80), for the whole belief about player `k`: if the marginals of
`μᵢ` and `μⱼ` on `Aₖ` are common knowledge (equal to `βᵢ` and `βⱼ` throughout a self-evident
event containing `ω₀`), then `βᵢ = βⱼ`. -/
theorem claim_5_4_q_marginal [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {i j k : ι} (hki : k ≠ i)
    (hkj : k ≠ j) (βi βj : PMF (A k)) (ω₀ : Ω)
    (hck : IsCommonKnowledge M.info {ω | beliefMarginal (M.belief i ω) k hki = βi ∧
      beliefMarginal (M.belief j ω) k hkj = βj} ω₀) :
    βi = βj :=
  pmf_ext_toReal fun x => claim_5_4_q hρ hM hki hkj x _ _ ω₀ (hck.mono fun ω hω => by
    rw [Set.mem_ofPred_eq, hω.1, hω.2]
    exact ⟨rfl, rfl⟩)

/-- In Figure 79.1 the beliefs of players 1 and 2 about player 3 are not common knowledge at
`δ` (`claim_5_4_q`, since `1/3 ≠ 2/3`). -/
theorem fig79_not_commonKnowledge :
    ¬IsCommonKnowledge fig79Model.info
      {ω | (beliefMarginal (fig79Model.belief 0 ω) 2 (by decide) true).toReal = 1 / 3 ∧
        (beliefMarginal (fig79Model.belief 1 ω) 2 (by decide) true).toReal = 2 / 3} 3 := by
  intro h
  have := claim_5_4_q fig79Prior_nonneg fig79Model_derived (by decide) (by decide) true _ _ 3 h
  norm_num at this

/-- A one-state model with beliefs derived from the prior `1` (any players and actions). -/
noncomputable def unitPriorModel (a : StrategicGames.Profile A) : EpistemicModel ι Unit A :=
  EpistemicModel.ofPrior (fun _ _ => Set.univ)
    (fun _ => (isPartitional_iff _).mpr ⟨fun _ => trivial, fun _ _ _ => rfl⟩) (fun i _ => a i)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => by simp)

/-- **Claim** (O&R, §5.4, p. 80), non-vacuity of `claim_5_4_q`: in the one-state model with a
common prior (three players of Figure 79.1's game, profile `(D, L, A)`), the beliefs of players
1 and 2 that player 3 chooses `A` with probability `1` are common knowledge. -/
theorem claim_5_4_q_instance :
    (unitPriorModel (A := fun _ : Fin 3 => Bool) ![false, true, true]).IsDerivedFromPrior
        (fun _ => 1) ∧
      IsCommonKnowledge (unitPriorModel (A := fun _ : Fin 3 => Bool) ![false, true, true]).info
        {ω | (beliefMarginal ((unitPriorModel ![false, true, true]).belief 0 ω) 2 (by decide)
            true).toReal = 1 ∧
          (beliefMarginal ((unitPriorModel ![false, true, true]).belief 1 ω) 2 (by decide)
            true).toReal = 1} () := by
  have hM : (unitPriorModel (A := fun _ : Fin 3 => Bool) ![false, true, true]).IsDerivedFromPrior
      (fun _ => 1) := EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _
  refine ⟨hM, Set.univ, isSelfEvident_univ _, trivial, fun ω _ => ?_⟩
  rw [Set.mem_ofPred_eq, beliefMarginal_toReal_of_prior (fun _ => zero_le_one) (hM 0 ω),
    beliefMarginal_toReal_of_prior (fun _ => zero_le_one) (hM 1 ω)]
  simp [priorCondProb, unitPriorModel, EpistemicModel.ofPrior]

/-! ### The Aumann–Brandenburger theorem needs knowledge of one's own action (claim 5.4 (p)) -/

/-- A three-player game in which players 1 and 2 get `0` and player 3 gets `1` from `A` if
players 1 and 2 coordinate (`a₁ = a₂`), `0` from `A` otherwise, and `3/5` from `B`. -/
noncomputable def abGame : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool where
  payoff i a := if i = 2 then (if a 2 then (if a 0 = a 1 then 1 else 0) else 3 / 5) else 0

/-- The actions of the two-state counterexample: players 1 and 2 choose `true` in state `0` and
`false` in state `1` (perfectly correlated), player 3 chooses `A` (`true`). -/
def abAct : (i : Fin 3) → Fin 2 → Bool :=
  ![![true, false], ![true, false], fun _ => true]

/-- The two-state counterexample: nobody receives any information (`Pᵢ(ω) = Ω`), the common
prior is uniform, and beliefs are derived from it. -/
noncomputable def abModel : EpistemicModel (Fin 3) (Fin 2) fun _ => Bool :=
  EpistemicModel.ofPrior (fun _ _ => Set.univ)
    (fun _ => (isPartitional_iff _).mpr ⟨fun _ => trivial, fun _ _ _ => rfl⟩) abAct
    (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ _ => by simp)

/-- The beliefs of `abModel` are derived from the uniform prior. -/
theorem abModel_derived : abModel.IsDerivedFromPrior fun _ => 1 / 2 :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- The uniform mixed strategy on `Bool`. -/
noncomputable def halfMixed : MixedCorrelatedEvolutionary.MixedStrategy Bool :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩

/-- Expected payoff in a three-player game on `Bool` when players 1 and 2 mix with `σ₀`, `σ₁`
and player 3 chooses `z`. -/
theorem expectedPayoff_three_bool (N : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool)
    (σ₀ σ₁ : MixedCorrelatedEvolutionary.MixedStrategy Bool) (z : Bool) (i : Fin 3) :
    MixedCorrelatedEvolutionary.expectedPayoff N (Function.update (Function.update
        (fun j => MixedCorrelatedEvolutionary.degenerate (![true, true, z] j)) 0 σ₀) 1 σ₁) i =
      ∑ a₁, ∑ a₀, σ₁.1 a₁ * (σ₀.1 a₀ * N.payoff i ![a₀, a₁, z]) := by
  rw [MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Function.update_comm (show (0 : Fin 3) ≠ 1 by decide), fig79_update_degenerate,
    MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  have hX : Function.update (Function.update ![true, true, z] 1 a₁) 0 a₀ = ![a₀, a₁, z] := by
    funext j
    fin_cases j <;> rfl
  rw [MixedCorrelatedEvolutionary.expectedPayoff_degenerate_update, hX]

/-- The profile in which players 1 and 2 mix `1/2`-`1/2` and player 3 chooses `z`. -/
noncomputable def abMixed (z : Bool) : MixedCorrelatedEvolutionary.MixedProfile
    fun _ : Fin 3 => Bool :=
  Function.update (Function.update
    (fun j => MixedCorrelatedEvolutionary.degenerate (![true, true, z] j)) 0 halfMixed) 1 halfMixed

/-- Player 3's deviations from `abMixed true`. -/
theorem abMixed_update_two (z : Bool) :
    Function.update (abMixed true) 2 (MixedCorrelatedEvolutionary.degenerate z) = abMixed z := by
  rw [abMixed, Function.update_comm (show (1 : Fin 3) ≠ 2 by decide),
    Function.update_comm (show (0 : Fin 3) ≠ 2 by decide), fig79_update_degenerate, abMixed]
  congr 3
  funext j
  fin_cases j <;> rfl

/-- `abMixed true` is not a mixed strategy Nash equilibrium of `abGame`: against independent
`1/2`-`1/2` mixing by players 1 and 2, `A` gives player 3 only `1/2 < 3/5`. -/
theorem abMixed_not_isMixedNE : ¬MixedCorrelatedEvolutionary.IsMixedNE abGame (abMixed true) := by
  intro h
  have hpos : 0 < (abMixed true 2).1 true := by
    rw [abMixed, Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    simp [MWG.NoncooperativeGames.pureMixed]
  have h' := (MixedCorrelatedEvolutionary.lemma_33_2_pure abGame _).mp h 2 true hpos false
  rw [abMixed_update_two, abMixed_update_two, abMixed, abMixed, expectedPayoff_three_bool,
    expectedPayoff_three_bool] at h'
  simp [abGame, halfMixed] at h'
  norm_num at h'

/-- In `abModel` every player is rational in every state. -/
theorem abModel_isRational (i : Fin 3) (ω : Fin 2) : abModel.IsRational abGame i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp abGame (abModel_derived i ω),
    beliefValue_eq_priorCondExp abGame (abModel_derived i ω)]
  fin_cases i <;> cases y <;>
    simp [priorCondExp, abGame, abAct, abModel, EpistemicModel.ofPrior]
  all_goals norm_num

/-- In `abModel` every player's belief is the same in both states. -/
theorem abModel_belief_const (i : Fin 3) (ω : Fin 2) : abModel.belief i ω = abModel.belief i 0 :=
  rfl

/-- The beliefs of `abModel` about each player `j`: players 1 and 2 are believed to mix
`1/2`-`1/2`, player 3 to choose `A`. -/
theorem abModel_marginal (i j : Fin 3) (hji : j ≠ i) (x : Bool) :
    (beliefMarginal (abModel.belief i 0) j hji x).toReal = (abMixed true j).1 x := by
  rw [beliefMarginal_toReal_of_prior (fun _ => by norm_num) (abModel_derived i 0)]
  fin_cases j <;> cases x <;>
    simp [priorCondProb, Fin.sum_univ_two, abAct, abModel, EpistemicModel.ofPrior, abMixed,
      halfMixed, MWG.NoncooperativeGames.pureMixed]

/-- **Claim** (O&R, §5.4, p. 80), the Aumann–Brandenburger theorem as printed, is false in the
model of §5.4, where a player need not know his own action. In `abModel` (three players, two
states, uniform common prior, no information) every player is rational in every state, so
rationality is mutual (indeed common) knowledge; the beliefs are constant, so they are common
knowledge in every state; the beliefs of all the other players about each player `j` agree
(`abMixed true j`). Yet `abMixed true` is not a mixed strategy Nash equilibrium: player 3's
belief is the correlated `½(true, true) + ½(false, false)`, against which `A` is optimal, but
the product of its marginals makes `B` better. The players do not know their own actions. -/
theorem claim_5_4_p_printed_false :
    abModel.IsDerivedFromPrior (fun _ => 1 / 2) ∧
      (∀ i, ∀ ω' ∈ abModel.info i 0, ∀ j, abModel.IsRational abGame j ω') ∧
      IsCommonKnowledge abModel.info {ω' | ∀ i, abModel.belief i ω' = abModel.belief i 0} 0 ∧
      (∀ i j (hji : j ≠ i), (abMixed true j).1 =
        Rationalizability.pmfToVec (beliefMarginal (abModel.belief i 0) j hji)) ∧
      ¬MixedCorrelatedEvolutionary.IsMixedNE abGame (abMixed true) ∧
      ¬abModel.KnowsOwnAction 0 0 := by
  refine ⟨abModel_derived, fun _ ω' _ j => abModel_isRational j ω',
    ⟨Set.univ, isSelfEvident_univ _, trivial, fun ω' _ i => abModel_belief_const i ω'⟩,
    fun i j hji => funext fun x => (abModel_marginal i j hji x).symm, abMixed_not_isMixedNE,
    fun h => ?_⟩
  have := h 1 trivial
  exact absurd this (by decide)

/-! ### The Aumann–Brandenburger theorem (claim 5.4 (p)) -/

/-- `ρ(· | C)` gives the event `E` the probability `ρ(E | C)`. -/
theorem condPMF_toOuterMeasure_toReal [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (C : Set Ω)
    (hC : 0 < ∑ ω, C.indicator ρ ω) (E : Set Ω) :
    ((condPMF ρ hρ C hC).toOuterMeasure E).toReal = priorCondProb ρ E C := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => by
      by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx,
        PMF.apply_ne_top],
    priorCondProb, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hnn : 0 ≤ C.indicator ρ x / ∑ ω', C.indicator ρ ω' :=
    div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) x) hC.le
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, condPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
    by_cases hxC : x ∈ C
    · rw [Set.indicator_of_mem hxC, Set.indicator_of_mem (show x ∈ E ∩ C from ⟨hx, hxC⟩)]
    · rw [Set.indicator_of_notMem hxC, Set.indicator_of_notMem fun h => hxC h.2]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx h.1, ENNReal.toReal_zero,
      zero_div]

/-- Under a belief derived from a prior, the probability that the others' actions lie in `B`
is `ρ({ω' : a₋ᵢ(ω') ∈ B} | Pᵢ(ω))`. -/
theorem EpistemicModel.IsBeliefFromPrior.toOuterMeasure_toReal [Fintype Ω] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) (B : Set (StrategicGames.OthersProfile A i)) :
    ((M.belief i ω).toOuterMeasure B).toReal =
      priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i ∈ B} (M.info i ω) := by
  rw [h.eq_condPMF_map hρ, PMF.toOuterMeasure_map_apply]
  exact condPMF_toOuterMeasure_toReal ρ hρ _ _ _

/-- If `ρ(E | P(ω)) = c` throughout a union `G` of cells of the partitional `P`, then
`ρ(E ∩ G) = c ρ(G)` (law of iterated expectations, `priorCondProb_tower`). -/
theorem weight_inter_eq_mul_of_const [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {P : Ω → Set Ω} (hP : IsPartitional P) {E G : Set Ω} (hG : ∀ ω ∈ G, P ω ⊆ G) {c : ℝ}
    (hc : ∀ ω ∈ G, priorCondProb ρ E (P ω) = c) :
    ∑ ω, (E ∩ G).indicator ρ ω = c * ∑ ω, G.indicator ρ ω := by
  rw [← priorCondProb_tower hρ hP E G hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ G
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hc ω hω]
    ring
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]

/-- The step of Aumann and Brandenburger's independence argument: on a self-evident `F` on
which player `j`'s belief is constant and `j` knows his own action, an event `E` about the
other players' actions and the event `{aⱼ = x}` are independent conditional on `F`:
`ρ(E ∩ F ∩ {aⱼ = x}) ρ(F) = ρ(E ∩ F) ρ(F ∩ {aⱼ = x})`. -/
theorem ab_independence_step [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {F : Set Ω}
    (hF : IsSelfEvident M.info F) {ω₀ : Ω} (j : ι)
    (hconst : ∀ ω' ∈ F, M.belief j ω' = M.belief j ω₀)
    (hown : ∀ ω' ∈ F, M.KnowsOwnAction j ω') (B : Set (StrategicGames.OthersProfile A j))
    (x : A j) :
    (∑ ω', ({ω' | StrategicGames.others (M.profile ω') j ∈ B} ∩ (F ∩ {ω' | M.act j ω' = x})
        ).indicator ρ ω') * ∑ ω', F.indicator ρ ω' =
      (∑ ω', ({ω' | StrategicGames.others (M.profile ω') j ∈ B} ∩ F).indicator ρ ω') *
        ∑ ω', (F ∩ {ω' | M.act j ω' = x}).indicator ρ ω' := by
  set c := ((M.belief j ω₀).toOuterMeasure B).toReal
  have hc : ∀ ω' ∈ F, priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') j ∈ B}
      (M.info j ω') = c := by
    intro ω' hω'
    rw [← (hM j ω').toOuterMeasure_toReal hρ B, hconst ω' hω']
  have h1 := weight_inter_eq_mul_of_const hρ (M.partitional j) (hF j) hc
  have hG : ∀ ω' ∈ F ∩ {ω' | M.act j ω' = x}, M.info j ω' ⊆ F ∩ {ω' | M.act j ω' = x} := by
    rintro ω' ⟨hω'F, hω'x⟩ ω'' hω''
    exact ⟨hF j ω' hω'F hω'', (hown ω' hω'F ω'' hω'').trans hω'x⟩
  have h2 := weight_inter_eq_mul_of_const hρ (M.partitional j) hG fun ω' hω' => hc ω' hω'.1
  rw [h1, h2]
  ring

/-- Aumann and Brandenburger's independence lemma: on a self-evident `F` of positive prior
probability on which every player's belief is constant and every player knows his own action,
the players' actions are independent conditional on `F`:
`ρ(aₖ = cₖ for all k ∈ S | F) = ∏_{k ∈ S} ρ(aₖ = cₖ | F)`. -/
theorem ab_independence [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {F : Set Ω}
    (hF : IsSelfEvident M.info F) (hFpos : 0 < ∑ ω, F.indicator ρ ω) {ω₀ : Ω}
    (hconst : ∀ j, ∀ ω' ∈ F, M.belief j ω' = M.belief j ω₀)
    (hown : ∀ j, ∀ ω' ∈ F, M.KnowsOwnAction j ω') (c : StrategicGames.Profile A)
    (S : Finset ι) :
    priorCondProb ρ {ω' | ∀ k ∈ S, M.act k ω' = c k} F =
      ∏ k ∈ S, priorCondProb ρ {ω' | M.act k ω' = c k} F := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
      Finset.prod_empty, priorCondProb, Set.univ_inter]
    exact div_self hFpos.ne'
  | insert j S hjS ih =>
    rw [Finset.prod_insert hjS, ← ih]
    set G := {ω' | ∀ k ∈ S, M.act k ω' = c k}
    set H := {ω' | M.act j ω' = c j}
    have hGB : G = {ω' | StrategicGames.others (M.profile ω') j ∈
        {b : StrategicGames.OthersProfile A j | ∀ k : {k // k ≠ j}, k.1 ∈ S → b k = c k}} := by
      ext ω'
      constructor
      · intro h k hk
        exact h k.1 hk
      · intro h k hk
        exact h ⟨k, fun e => hjS (e ▸ hk)⟩ hk
    have hstep := ab_independence_step hρ hM hF j (hconst j) (hown j)
      {b : StrategicGames.OthersProfile A j | ∀ k : {k // k ≠ j}, k.1 ∈ S → b k = c k} (c j)
    rw [← hGB] at hstep
    have hset : {ω' | ∀ k ∈ insert j S, M.act k ω' = c k} ∩ F = G ∩ (F ∩ H) := by
      ext ω'
      simp only [Finset.forall_mem_insert, Set.mem_inter_iff, Set.mem_ofPred_eq, G, H]
      tauto
    have hset' : H ∩ F = F ∩ H := Set.inter_comm _ _
    unfold priorCondProb
    rw [hset, hset']
    field_simp
    linarith [hstep]

/-- Under the hypotheses of the independence lemma, every player's belief is the product of
the conditional distributions of the other players' actions given `F`. -/
theorem ab_belief_eq_prod [Fintype Ω] [Fintype ι] [DecidableEq ι] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ) {F : Set Ω}
    (hF : IsSelfEvident M.info F) (hFpos : 0 < ∑ ω, F.indicator ρ ω) {ω₀ : Ω}
    (hconst : ∀ j, ∀ ω' ∈ F, M.belief j ω' = M.belief j ω₀)
    (hown : ∀ j, ∀ ω' ∈ F, M.KnowsOwnAction j ω') (i : ι)
    (b : StrategicGames.OthersProfile A i) (y : A i) :
    (M.belief i ω₀ b).toReal = ∏ k ∈ Finset.univ.erase i,
      priorCondProb ρ {ω' | M.act k ω' = StrategicGames.combine b y k} F := by
  have hE : {ω' | StrategicGames.others (M.profile ω') i = b} =
      {ω' | ∀ k ∈ Finset.univ.erase i, M.act k ω' = StrategicGames.combine b y k} := by
    ext ω'
    simp only [Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro rfl k hk
      rw [StrategicGames.combine_of_ne _ _ hk]
      rfl
    · intro h
      funext k
      rw [StrategicGames.others_apply, EpistemicModel.profile_apply, h k.1 k.2,
        StrategicGames.combine_of_ne _ _ k.2]
  have hw := weight_inter_eq_mul_of_const hρ (M.partitional i) (hF i)
    (E := {ω' | StrategicGames.others (M.profile ω') i = b})
    (c := (M.belief i ω₀ b).toReal) fun ω' hω' => by rw [← hM i ω' b, hconst i ω' hω']
  rw [← ab_independence hρ hM hF hFpos hconst hown _ _, ← hE, priorCondProb, hw]
  field_simp

/-- Player `i`'s expected payoff from the pure action `y` against the mixed strategies `α₋ᵢ`
(OR2's `expectedPayoff`, any number of players) is the expected payoff against the product
belief `∏_{k ≠ i} αₖ`. -/
theorem expectedPayoff_update_degenerate_eq_sum [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (α : MixedCorrelatedEvolutionary.MixedProfile A) (i : ι) (y : A i) :
    MixedCorrelatedEvolutionary.expectedPayoff N
        (Function.update α i (MixedCorrelatedEvolutionary.degenerate y)) i =
      ∑ b : StrategicGames.OthersProfile A i,
        (∏ k ∈ Finset.univ.erase i, (α k).1 (StrategicGames.combine b y k)) *
          N.payoff i (StrategicGames.combine b y) := by
  rw [MixedCorrelatedEvolutionary.expectedPayoff_update]
  unfold MWG.NoncooperativeGames.NormalForm.mixedPayoff
  rw [← (Equiv.piSplitAt i A).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b y i) = 1 := by
      simp [MWG.NoncooperativeGames.pureMixed]
    change Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b y i) * _ * _ = _
    rw [h1, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rfl
  · intro x _ hx
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h0 : Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b x i) = 0 := by
      simp [MWG.NoncooperativeGames.pureMixed, hx]
    change Function.update (MixedCorrelatedEvolutionary.mixedVals α) i
        (MixedCorrelatedEvolutionary.degenerate y).1 i (StrategicGames.combine b x i) * _ * _ = _
    rw [h0, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- **Claim** (O&R, §5.4, p. 80): the theorem of Aumann and Brandenburger (1995), corrected.
A finite game with any number of players, a finite set of states, beliefs derived from a
common prior `ρ ≥ 0`, and players who know their own actions (this hypothesis is missing from
the printed statement, see `claim_5_4_p_printed_false`). If in the state `ω` rationality is
mutual knowledge (every player knows that every player is rational) and the players' beliefs
are common knowledge (Definition 73.2), then (i) for each player `j` all the other players'
beliefs about `j` coincide, and (ii) when every player has an opponent, the mixed strategy
profile they define is a mixed strategy Nash equilibrium. The proof is Aumann and
Brandenburger's: beliefs are conditional distributions given the common-knowledge event `F`
(`weight_inter_eq_mul_of_const`), these are products (`ab_independence`), and every action in
the support of `αᵢ` is played by a rational `i` with the same belief somewhere in `Pⱼ(ω)`. -/
theorem claim_5_4_p [Fintype Ω] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (N : MWG.NoncooperativeGames.NormalForm ι A) {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} (hM : M.IsDerivedFromPrior ρ)
    (hown : ∀ i ω', M.KnowsOwnAction i ω') {ω : Ω}
    (hrat : ∀ i, ∀ ω' ∈ M.info i ω, ∀ j, M.IsRational N j ω')
    (hck : IsCommonKnowledge M.info {ω' | ∀ i, M.belief i ω' = M.belief i ω} ω) :
    (∀ j i i' (hi : j ≠ i) (hi' : j ≠ i'),
      beliefMarginal (M.belief i ω) j hi = beliefMarginal (M.belief i' ω) j hi') ∧
    ∀ α : MixedCorrelatedEvolutionary.MixedProfile A,
      (∀ i j (hji : j ≠ i),
        (α j).1 = Rationalizability.pmfToVec (beliefMarginal (M.belief i ω) j hji)) →
      (∀ i : ι, ∃ j, j ≠ i) → MixedCorrelatedEvolutionary.IsMixedNE N α := by
  classical
  obtain ⟨F, hF, hωF, hFE⟩ := hck
  have hconst : ∀ j, ∀ ω' ∈ F, M.belief j ω' = M.belief j ω := fun j _ h => hFE h j
  have hFpos : ∀ i : ι, 0 < ∑ ω', F.indicator ρ ω' := fun i =>
    lt_of_lt_of_le ((hM i ω).cell_pos hρ) (Finset.sum_le_sum fun ω' _ =>
      Set.indicator_le_indicator_of_subset (hF i ω hωF) hρ ω')
  have hmarg : ∀ i j (hji : j ≠ i) x, (beliefMarginal (M.belief i ω) j hji x).toReal =
      priorCondProb ρ {ω' | M.act j ω' = x} F := by
    intro i j hji x
    have hw := weight_inter_eq_mul_of_const hρ (M.partitional i) (hF i)
      (E := {ω' | M.act j ω' = x}) (c := (beliefMarginal (M.belief i ω) j hji x).toReal)
      fun ω' hω' => by rw [← beliefMarginal_toReal_of_prior hρ (hM i ω') j hji x,
        hconst i ω' hω']
    rw [priorCondProb, hw]
    field_simp [(hFpos i).ne']
  refine ⟨fun j i i' hi hi' => pmf_ext_toReal fun x => by rw [hmarg, hmarg], ?_⟩
  intro α hα hn
  have hαval : ∀ k x, (α k).1 x = priorCondProb ρ {ω' | M.act k ω' = x} F := by
    intro k x
    obtain ⟨j, hj⟩ := hn k
    rw [hα j k hj.symm]
    exact hmarg j k hj.symm x
  have hbridge : ∀ i (z : A i), MixedCorrelatedEvolutionary.expectedPayoff N
      (Function.update α i (MixedCorrelatedEvolutionary.degenerate z)) i =
      Rationalizability.beliefValue N i (M.belief i ω) z := by
    intro i z
    rw [expectedPayoff_update_degenerate_eq_sum, Rationalizability.beliefValue_eq_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ab_belief_eq_prod hρ hM hF (hFpos i) hconst (fun j ω' _ => hown j ω') i b z]
    congr 1
    exact Finset.prod_congr rfl fun k _ => hαval k _
  rw [MixedCorrelatedEvolutionary.lemma_33_2_pure]
  intro i a ha y
  obtain ⟨j, hj⟩ := hn i
  rw [hα j i hj.symm] at ha
  change 0 < (beliefMarginal (M.belief j ω) i hj.symm a).toReal at ha
  rw [beliefMarginal_toReal_of_prior hρ (hM j ω) i hj.symm a, priorCondProb] at ha
  have hnum : ∑ ω', ({ω' | M.act i ω' = a} ∩ M.info j ω).indicator ρ ω' ≠ 0 := by
    intro h0
    rw [h0, zero_div] at ha
    exact lt_irrefl 0 ha
  obtain ⟨ω', _, hω'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum
  obtain ⟨hω'a, hω'P⟩ := Set.mem_of_indicator_ne_zero hω'
  have hr := hrat j ω' hω'P i y
  rw [hconst i ω' (hF j ω hωF hω'P), show M.act i ω' = a from hω'a] at hr
  rw [hbridge, hbridge]
  exact hr

/-- **Claim** (O&R, §5.4, p. 80), non-vacuity of `claim_5_4_p`: in the one-state model of
`soloGame` at `(true, true)` with the prior `1`, beliefs are derived from the prior, players
know their own actions, rationality is mutual knowledge and beliefs are common knowledge; the
profile `(e(true), e(true))` agrees with the beliefs, so it is a mixed strategy Nash
equilibrium. -/
theorem claim_5_4_p_instance :
    (unitPriorModel soloNash).IsDerivedFromPrior (fun _ => 1) ∧
      (∀ i ω', (unitPriorModel soloNash).KnowsOwnAction i ω') ∧
      (∀ i, ∀ ω' ∈ (unitPriorModel soloNash).info i (), ∀ j,
        (unitPriorModel soloNash).IsRational soloGame j ω') ∧
      IsCommonKnowledge (unitPriorModel soloNash).info
        {ω' | ∀ i, (unitPriorModel soloNash).belief i ω' = (unitPriorModel soloNash).belief i ()}
        () ∧
      (∀ i j (hji : j ≠ i), (MixedCorrelatedEvolutionary.degenerate (soloNash j)).1 =
        Rationalizability.pmfToVec (beliefMarginal ((unitPriorModel soloNash).belief i ()) j hji)) ∧
      MixedCorrelatedEvolutionary.IsMixedNE soloGame
        fun j => MixedCorrelatedEvolutionary.degenerate (soloNash j) := by
  have hM : (unitPriorModel soloNash).IsDerivedFromPrior (fun _ => 1) :=
    EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _
  have hown : ∀ i ω', (unitPriorModel soloNash).KnowsOwnAction i ω' := fun _ _ _ _ => rfl
  have hrat : ∀ i, ∀ ω' ∈ (unitPriorModel soloNash).info i (), ∀ j,
      (unitPriorModel soloNash).IsRational soloGame j ω' := by
    intro _ ω' _ j y
    rw [beliefValue_eq_priorCondExp soloGame (hM j ω'),
      beliefValue_eq_priorCondExp soloGame (hM j ω')]
    cases y <;> simp [priorCondExp, soloGame, soloNash, unitPriorModel, EpistemicModel.ofPrior]
  have hck : IsCommonKnowledge (unitPriorModel soloNash).info
      {ω' | ∀ i, (unitPriorModel soloNash).belief i ω' = (unitPriorModel soloNash).belief i ()}
      () := ⟨Set.univ, isSelfEvident_univ _, trivial, fun _ _ _ => rfl⟩
  have hα : ∀ i j (hji : j ≠ i), (MixedCorrelatedEvolutionary.degenerate (soloNash j)).1 =
      Rationalizability.pmfToVec
        (beliefMarginal ((unitPriorModel soloNash).belief i ()) j hji) := by
    intro i j hji
    funext x
    change _ = (beliefMarginal ((unitPriorModel soloNash).belief i ()) j hji x).toReal
    rw [beliefMarginal_toReal_of_prior (fun _ => zero_le_one) (hM i ()) j hji x]
    cases x <;> simp [priorCondProb, soloNash, unitPriorModel, EpistemicModel.ofPrior,
      MWG.NoncooperativeGames.pureMixed]
  exact ⟨hM, hown, hrat, hck, hα, (claim_5_4_p soloGame (fun _ => zero_le_one) hM hown hrat
    hck).2 _ hα fun i => ⟨i.rev, (fin2_ne_rev i).symm⟩⟩

/-! ### Non-degenerate instances: Matching Pennies and a three-player game -/

/-- Matching Pennies on `Bool` (O&R, §3.2.1, p. 38; `true` = Head): player 1 gets `1` if the
two actions match and `-1` otherwise, player 2 the negative. -/
def penniesGame : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Bool where
  payoff i a := if i = 0 then (if a 0 = a 1 then 1 else -1) else (if a 0 = a 1 then -1 else 1)

/-- The actions of the four-state Matching Pennies model: the states `0, 1, 2, 3` are the
profiles `(H, H)`, `(H, T)`, `(T, H)`, `(T, T)`. -/
def penniesAct : (i : Fin 2) → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, false, true, false]]

/-- In the Matching Pennies model each player observes exactly his own action. -/
def penniesInfo (i : Fin 2) : Fin 4 → Set (Fin 4) :=
  infoOfSignal (penniesAct i)

/-- Every cell of the Matching Pennies model has positive probability under the uniform
prior. -/
theorem penniesInfo_cell_pos (i : Fin 2) (ω : Fin 4) :
    0 < ∑ ω', (penniesInfo i ω).indicator (fun _ => (1 : ℝ) / 4) ω' := by
  fin_cases i <;> fin_cases ω <;>
    simp [penniesInfo, penniesAct, Fin.sum_univ_four]

/-- The four-state Matching Pennies model: uniform common prior, each player knows his own
action and nothing else, beliefs derived from the prior. -/
noncomputable def penniesModel : EpistemicModel (Fin 2) (Fin 4) fun _ => Bool :=
  EpistemicModel.ofPrior penniesInfo (fun i => (isPartitional_infoOfSignal _).1) penniesAct
    (fun _ => 1 / 4) (fun _ => by norm_num) penniesInfo_cell_pos

/-- The actions of `penniesModel`. -/
theorem penniesModel_act (i : Fin 2) (ω : Fin 4) : penniesModel.act i ω = penniesAct i ω :=
  rfl

/-- The information functions of `penniesModel`. -/
theorem penniesModel_info (i : Fin 2) (ω : Fin 4) : penniesModel.info i ω = penniesInfo i ω :=
  rfl

/-- The beliefs of `penniesModel` are derived from the uniform prior. -/
theorem penniesModel_derived : penniesModel.IsDerivedFromPrior fun _ => 1 / 4 :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- In `penniesModel` every player knows his own action in every state. -/
theorem penniesModel_knowsOwnAction (i : Fin 2) (ω : Fin 4) :
    penniesModel.KnowsOwnAction i ω :=
  fun _ h => h

/-- In `penniesModel` every player believes in every state that the other player chooses each
action with probability `1/2`. -/
theorem penniesModel_belief (i : Fin 2) (ω : Fin 4)
    (b : StrategicGames.OthersProfile (fun _ : Fin 2 => Bool) i) :
    (penniesModel.belief i ω b).toReal = 1 / 2 := by
  rw [penniesModel_derived i ω]
  have hE : {ω' | StrategicGames.others (penniesModel.profile ω') i = b} =
      {ω' | penniesAct i.rev ω' = b ⟨i.rev, (fin2_ne_rev i).symm⟩} := by
    ext ω'
    constructor
    · intro h
      rw [← Set.mem_ofPred_eq.mp h]
      rfl
    · intro h
      funext ⟨k, hk⟩
      obtain rfl := fin2_eq_rev_of_ne i k hk
      exact h
  rw [hE, penniesModel_info]
  generalize b ⟨i.rev, (fin2_ne_rev i).symm⟩ = x
  fin_cases i <;> fin_cases ω <;> cases x <;>
    simp [priorCondProb, Fin.sum_univ_four, penniesInfo, penniesAct] <;>
    norm_num

/-- In `penniesModel` every player's belief is the same in every state. -/
theorem penniesModel_belief_const (i : Fin 2) (ω : Fin 4) :
    penniesModel.belief i ω = penniesModel.belief i 0 :=
  pmf_ext_toReal fun b => by rw [penniesModel_belief, penniesModel_belief]

/-- In `penniesModel` every player is rational in every state (he is indifferent). -/
theorem penniesModel_isRational (i : Fin 2) (ω : Fin 4) :
    penniesModel.IsRational penniesGame i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp penniesGame (penniesModel_derived i ω),
    beliefValue_eq_priorCondExp penniesGame (penniesModel_derived i ω), penniesModel_info]
  fin_cases i <;> fin_cases ω <;> cases y <;>
    simp [priorCondExp, Fin.sum_univ_four, penniesInfo, penniesAct,
      penniesGame, penniesModel_act]

/-- In `penniesModel` the mixed strategy profile `(μ₂(ω), μ₁(ω))` of Proposition 78.1 is the
uniform profile. -/
theorem penniesModel_beliefMixedProfile (ω : Fin 4) (j : Fin 2) :
    (penniesModel.beliefMixedProfile ω j).1 = halfMixed.1 := by
  funext x
  change (beliefMarginal (penniesModel.belief j.rev ω) j (fin2_ne_rev j) x).toReal = 1 / 2
  rw [beliefMarginal_toReal_of_prior (fun _ => by norm_num) (penniesModel_derived j.rev ω),
    penniesModel_info]
  fin_cases j <;> fin_cases ω <;> cases x <;>
    simp [priorCondProb, Fin.sum_univ_four, penniesInfo, penniesAct,
      penniesModel_act] <;> norm_num

/-- **Proposition 78.1** (O&R, p. 78), a non-degenerate instance: in the four-state Matching
Pennies model at the state `(H, H)` each player knows the other's belief, has a belief
consistent with his knowledge and knows that the other is rational, although he does not know
the other's action; the conclusion is the genuinely mixed equilibrium `(½, ½)`. -/
theorem proposition_78_1_instance_pennies :
    (∀ i j, j ≠ i → penniesModel.KnowsBelief i j 0) ∧
      (∀ i j (hji : j ≠ i), ∀ b ∈ (penniesModel.belief i 0).support,
        ∃ ω' ∈ penniesModel.info i 0, b ⟨j, hji⟩ = penniesModel.act j ω') ∧
      (∀ i j, j ≠ i → penniesModel.KnowsRational penniesGame i j 0) ∧
      (∀ i, ¬penniesModel.KnowsOthersActions i 0) ∧
      (∀ j, (penniesModel.beliefMixedProfile 0 j).1 = halfMixed.1) ∧
      MixedCorrelatedEvolutionary.IsMixedNE penniesGame (penniesModel.beliefMixedProfile 0) := by
  have ha : ∀ i j, j ≠ i → penniesModel.KnowsBelief i j 0 :=
    fun _ j _ ω' _ => penniesModel_belief_const j ω'
  have hb : ∀ i j (hji : j ≠ i), ∀ b ∈ (penniesModel.belief i 0).support,
      ∃ ω' ∈ penniesModel.info i 0, b ⟨j, hji⟩ = penniesModel.act j ω' :=
    fun i => (isConsistent_two_iff _ i 0).mp (claim_5_4_i _ (penniesModel_derived i 0))
  have hc : ∀ i j, j ≠ i → penniesModel.KnowsRational penniesGame i j 0 :=
    fun _ j _ ω' _ => penniesModel_isRational j ω'
  have hnot : ∀ i, ¬penniesModel.KnowsOthersActions i 0 := by
    intro i h
    fin_cases i
    · have h1 := h (show penniesAct 0 1 = penniesAct 0 0 from rfl)
      exact absurd (congrFun h1 ⟨1, by decide⟩) (by decide)
    · have h2 := h (show penniesAct 1 2 = penniesAct 1 0 from rfl)
      exact absurd (congrFun h2 ⟨0, by decide⟩) (by decide)
  exact ⟨ha, hb, hc, hnot, penniesModel_beliefMixedProfile 0,
    proposition_78_1 penniesGame _ 0 ha hb hc⟩

/-- **Proposition 80.1** (O&R, p. 80), a non-degenerate instance: in the Matching Pennies model
the event `F = Ω` is self-evident and in every state of `F` every belief is consistent with
knowledge and every player is rational; the conclusion covers both actions of each player. -/
theorem proposition_80_1_instance_pennies :
    IsSelfEvident penniesModel.info Set.univ ∧
      (∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i j (hji : j ≠ i),
        ∀ b ∈ (penniesModel.belief i ω').support,
          ∃ ω'' ∈ penniesModel.info i ω', b ⟨j, hji⟩ = penniesModel.act j ω'') ∧
      (∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i, penniesModel.IsRational penniesGame i ω') ∧
      ∀ i x, Rationalizability.IsRationalizable penniesGame i x := by
  have ha : ∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i j (hji : j ≠ i),
      ∀ b ∈ (penniesModel.belief i ω').support,
        ∃ ω'' ∈ penniesModel.info i ω', b ⟨j, hji⟩ = penniesModel.act j ω'' :=
    fun ω' _ i => (isConsistent_two_iff _ i ω').mp (claim_5_4_i _ (penniesModel_derived i ω'))
  have hb : ∀ ω' ∈ (Set.univ : Set (Fin 4)), ∀ i, penniesModel.IsRational penniesGame i ω' :=
    fun ω' _ i => penniesModel_isRational i ω'
  refine ⟨isSelfEvident_univ _, ha, hb, fun i x => ?_⟩
  have hx : ∃ ω, penniesModel.act i ω = x := by
    fin_cases i <;> cases x
    exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
  obtain ⟨ω, rfl⟩ := hx
  exact proposition_80_1 penniesGame penniesModel (isSelfEvident_univ _) (Set.mem_univ ω) ha hb i

/-- The uniform probability vector on four states. -/
noncomputable def uniformFour : MixedCorrelatedEvolutionary.MixedStrategy (Fin 4) :=
  ⟨fun _ => 1 / 4, fun _ => by norm_num, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num⟩

/-- **Exercise 81.1** (O&R, p. 81), a non-degenerate instance: in the four-state Matching
Pennies model with the uniform prior every player is rational in every state, beliefs are
derived from the prior and each player knows his own action, so the induced correlated
structure (four equally likely states, each player's partition into two cells) is a correlated
equilibrium. -/
theorem exercise_81_1_instance_pennies :
    (∀ i ω, penniesModel.IsRational penniesGame i ω) ∧
      penniesModel.IsDerivedFromPrior uniformFour.1 ∧
      ∃ hown : ∀ i ω, penniesModel.KnowsOwnAction i ω,
        (penniesModel.toCorrelatedStructure uniformFour hown).IsCE penniesGame :=
  ⟨penniesModel_isRational, penniesModel_derived, penniesModel_knowsOwnAction,
    exercise_81_1 penniesGame _ uniformFour penniesModel_isRational penniesModel_derived
      penniesModel_knowsOwnAction⟩

/-- The next player in the cyclic order `1 → 2 → 3 → 1`. -/
def matchNextPlayer : Fin 3 → Fin 3 :=
  ![1, 2, 0]

/-- A three-player game on `Bool`: player `i` gets `1` if his action matches the action of the
next player (`1 → 2 → 3 → 1`) and `0` otherwise. -/
def matchNextGame : MWG.NoncooperativeGames.NormalForm (Fin 3) fun _ => Bool where
  payoff i a := if a i = a (matchNextPlayer i) then 1 else 0

/-- The actions of the eight-state model: the states are the eight profiles in binary order. -/
def matchNextAct : (i : Fin 3) → Fin 8 → Bool :=
  ![![true, true, true, true, false, false, false, false],
    ![true, true, false, false, true, true, false, false],
    ![true, false, true, false, true, false, true, false]]

/-- In the eight-state model each player observes exactly his own action. -/
def matchNextInfo (i : Fin 3) : Fin 8 → Set (Fin 8) :=
  infoOfSignal (matchNextAct i)

/-- Every cell of the eight-state model has positive probability under the uniform prior. -/
theorem matchNextInfo_cell_pos (i : Fin 3) (ω : Fin 8) :
    0 < ∑ ω', (matchNextInfo i ω).indicator (fun _ => (1 : ℝ) / 8) ω' := by
  fin_cases i <;> fin_cases ω <;>
    simp [matchNextInfo, matchNextAct, Fin.sum_univ_eight] <;> norm_num

/-- The eight-state model of `matchNextGame`: uniform common prior, each player knows his own
action and nothing else, beliefs derived from the prior. -/
noncomputable def matchNextModel : EpistemicModel (Fin 3) (Fin 8) fun _ => Bool :=
  EpistemicModel.ofPrior matchNextInfo (fun i => (isPartitional_infoOfSignal _).1) matchNextAct
    (fun _ => 1 / 8) (fun _ => by norm_num) matchNextInfo_cell_pos

/-- The actions of `matchNextModel`. -/
theorem matchNextModel_act (i : Fin 3) (ω : Fin 8) : matchNextModel.act i ω = matchNextAct i ω :=
  rfl

/-- The information functions of `matchNextModel`. -/
theorem matchNextModel_info (i : Fin 3) (ω : Fin 8) :
    matchNextModel.info i ω = matchNextInfo i ω :=
  rfl

/-- The beliefs of `matchNextModel` are derived from the uniform prior. -/
theorem matchNextModel_derived : matchNextModel.IsDerivedFromPrior fun _ => 1 / 8 :=
  EpistemicModel.ofPrior_isDerivedFromPrior _ _ _ _ _ _

/-- Player 1's belief in `matchNextModel`: uniform on the opponents' four profiles. -/
theorem matchNextModel_belief_zero (ω : Fin 8) (y z : Bool) :
    (matchNextModel.belief 0 ω (fig79Opp0 y z)).toReal = 1 / 4 := by
  rw [matchNextModel_derived 0 ω]
  have hE : {ω' | StrategicGames.others (matchNextModel.profile ω') 0 = fig79Opp0 y z} =
      {ω' | matchNextAct 1 ω' = y ∧ matchNextAct 2 ω' = z} := by
    ext ω'
    simp [fig79_others_zero_eq_iff, matchNextModel_act]
  rw [hE, matchNextModel_info]
  fin_cases ω <;> cases y <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
      matchNextAct] <;> norm_num

/-- Player 2's belief in `matchNextModel`: uniform on the opponents' four profiles. -/
theorem matchNextModel_belief_one (ω : Fin 8) (x z : Bool) :
    (matchNextModel.belief 1 ω (fig79Opp1 x z)).toReal = 1 / 4 := by
  rw [matchNextModel_derived 1 ω]
  have hE : {ω' | StrategicGames.others (matchNextModel.profile ω') 1 = fig79Opp1 x z} =
      {ω' | matchNextAct 0 ω' = x ∧ matchNextAct 2 ω' = z} := by
    ext ω'
    simp [fig79_others_one_eq_iff, matchNextModel_act]
  rw [hE, matchNextModel_info]
  fin_cases ω <;> cases x <;> cases z <;>
    simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
      matchNextAct] <;> norm_num

/-- Player 3's belief in `matchNextModel`: uniform on the opponents' four profiles. -/
theorem matchNextModel_belief_two (ω : Fin 8) (x y : Bool) :
    (matchNextModel.belief 2 ω (fig79Opp2 x y)).toReal = 1 / 4 := by
  rw [matchNextModel_derived 2 ω]
  have hE : {ω' | StrategicGames.others (matchNextModel.profile ω') 2 = fig79Opp2 x y} =
      {ω' | matchNextAct 0 ω' = x ∧ matchNextAct 1 ω' = y} := by
    ext ω'
    simp [fig79_others_two_eq_iff, matchNextModel_act]
  rw [hE, matchNextModel_info]
  fin_cases ω <;> cases x <;> cases y <;>
    simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
      matchNextAct] <;> norm_num

/-- In `matchNextModel` every player's belief is the same in every state. -/
theorem matchNextModel_belief_const (i : Fin 3) (ω : Fin 8) :
    matchNextModel.belief i ω = matchNextModel.belief i 0 := by
  fin_cases i
  · change matchNextModel.belief 0 ω = matchNextModel.belief 0 0
    exact pmf_ext_toReal fun b => by
      rw [← fig79Opp0_eta b, matchNextModel_belief_zero, matchNextModel_belief_zero]
  · change matchNextModel.belief 1 ω = matchNextModel.belief 1 0
    exact pmf_ext_toReal fun b => by
      rw [← fig79Opp1_eta b, matchNextModel_belief_one, matchNextModel_belief_one]
  · change matchNextModel.belief 2 ω = matchNextModel.belief 2 0
    exact pmf_ext_toReal fun b => by
      rw [← fig79Opp2_eta b, matchNextModel_belief_two, matchNextModel_belief_two]

/-- In `matchNextModel` every player is rational in every state (he is indifferent). -/
theorem matchNextModel_isRational (i : Fin 3) (ω : Fin 8) :
    matchNextModel.IsRational matchNextGame i ω := by
  intro y
  rw [beliefValue_eq_priorCondExp matchNextGame (matchNextModel_derived i ω),
    beliefValue_eq_priorCondExp matchNextGame (matchNextModel_derived i ω), matchNextModel_info]
  fin_cases i <;> fin_cases ω <;> cases y <;>
    simp [priorCondExp, Fin.sum_univ_eight, matchNextInfo, matchNextAct,
      matchNextGame, matchNextPlayer, matchNextModel_act]

/-- **Claim** (O&R, §5.4, p. 80), a non-degenerate three-player instance of `claim_5_4_p`: in
the eight-state model of `matchNextGame` (uniform common prior, each player knows only his own
action) beliefs are derived from the prior, players know their own actions, rationality is
mutual knowledge, beliefs are common knowledge, no player knows another's action, and all
beliefs about each player are `½`-`½`; the theorem gives the mixed strategy Nash equilibrium
in which every player mixes `½`-`½`. -/
theorem claim_5_4_p_instance_three :
    matchNextModel.IsDerivedFromPrior (fun _ => 1 / 8) ∧
      (∀ i ω', matchNextModel.KnowsOwnAction i ω') ∧
      (∀ i, ∀ ω' ∈ matchNextModel.info i 0, ∀ j, matchNextModel.IsRational matchNextGame j ω') ∧
      IsCommonKnowledge matchNextModel.info
        {ω' | ∀ i, matchNextModel.belief i ω' = matchNextModel.belief i 0} 0 ∧
      (∀ i, ¬matchNextModel.KnowsOthersActions i 0) ∧
      (∀ i j (hji : j ≠ i), halfMixed.1 =
        Rationalizability.pmfToVec (beliefMarginal (matchNextModel.belief i 0) j hji)) ∧
      MixedCorrelatedEvolutionary.IsMixedNE matchNextGame fun _ => halfMixed := by
  have hown : ∀ i ω', matchNextModel.KnowsOwnAction i ω' := fun _ _ _ h => h
  have hrat : ∀ i, ∀ ω' ∈ matchNextModel.info i 0, ∀ j,
      matchNextModel.IsRational matchNextGame j ω' :=
    fun _ ω' _ j => matchNextModel_isRational j ω'
  have hck : IsCommonKnowledge matchNextModel.info
      {ω' | ∀ i, matchNextModel.belief i ω' = matchNextModel.belief i 0} 0 :=
    ⟨Set.univ, isSelfEvident_univ _, trivial, fun ω' _ i => matchNextModel_belief_const i ω'⟩
  have hnot : ∀ i, ¬matchNextModel.KnowsOthersActions i 0 := by
    intro i h
    fin_cases i
    · have h1 := h (show matchNextAct 0 1 = matchNextAct 0 0 from rfl)
      exact absurd (congrFun h1 ⟨2, by decide⟩) (by decide)
    · have h1 := h (show matchNextAct 1 1 = matchNextAct 1 0 from rfl)
      exact absurd (congrFun h1 ⟨2, by decide⟩) (by decide)
    · have h1 := h (show matchNextAct 2 2 = matchNextAct 2 0 from rfl)
      exact absurd (congrFun h1 ⟨1, by decide⟩) (by decide)
  have hα : ∀ i j (hji : j ≠ i), halfMixed.1 =
      Rationalizability.pmfToVec (beliefMarginal (matchNextModel.belief i 0) j hji) := by
    intro i j hji
    funext x
    change 1 / 2 = (beliefMarginal (matchNextModel.belief i 0) j hji x).toReal
    rw [beliefMarginal_toReal_of_prior (fun _ => by norm_num) (matchNextModel_derived i 0),
      matchNextModel_info]
    fin_cases i <;> fin_cases j <;> cases x <;>
      first
      | exact absurd rfl hji
      | (simp [priorCondProb, Fin.sum_univ_eight, matchNextInfo,
          matchNextAct, matchNextModel_act]; norm_num)
  exact ⟨matchNextModel_derived, hown, hrat, hck, hnot, hα,
    (claim_5_4_p matchNextGame (fun _ => by norm_num) matchNextModel_derived hown hrat
      hck).2 _ (fun i j hji => hα i j hji) fun i => ⟨matchNextPlayer i, by fin_cases i <;> decide⟩⟩

end OR.KnowledgeEquilibrium

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The electronic mail game (O&R §5.5, pp. 81-84)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.5 "The Electronic Mail Game",
and the Notes (pp. 84-85).

Encoding. Players `0, 1 : Fin 2` are O&R's players 1 and 2; actions are `Bool` with
`false` = `A` and `true` = `B`; the component game index is `Bool` with `false` = `G_a` and
`true` = `G_b`. `emailOwn M L g x y` is a player's payoff in `G_g` when he plays `x` and his
partner plays `y` (Figure 81.1; both component games are symmetric).

* **Component games** (claims 5.5 (a), (b)): `componentGame M L g`, OR1's payoff game; `A` is
  strictly dominant in `G_a` and `(A, A)` is best there, `(B, B)` is best in `G_b`, where both
  `(A, A)` and `(B, B)` are Nash equilibria; `B` is a best response in `G_b` iff the partner
  plays `B` with probability at least `L/(L + M - 1) > 1/2`.
* **No communication and full communication** (claims 5.5 (c), (d)): two-state Bayesian games
  (OR1's `BayesianGame.ofExpectedPayoff`) whose types are the cells of the information
  partitions; without communication the unique equilibrium is "always `A`" with ex-ante payoff
  `(1 - p)M`; with full communication "`A` in `a`, `B` in `b`" is an equilibrium with payoff `M`.
* **The electronic mail game** (claims 5.5 (f)-(m), Proposition 83.1). The state
  `(Q₁, Q₂) ∈ Ω = {(Q₁, Q₂) : Q₁ = Q₂ ∨ Q₁ = Q₂ + 1}` is encoded by `n = Q₁ + Q₂ ∈ ℕ`
  (`emailState n = (⌈n/2⌉, ⌊n/2⌋)` is a bijection onto `Ω`, `emailState_bijective`); the
  signals are `τ₁(n) = ⌈n/2⌉`, `τ₂(n) = ⌊n/2⌋`; the common prior is `p(0) = 1 - p`,
  `p(n) = pε(1 - ε)^{n-1}`. We prove: the prior sums to one, and every type has positive
  probability iff `0 < p` and `ε < 1` (claim 5.5 (k)); the information functions and knowledge
  of the game (claims (f)-(h)); every word of `n - 1` knowledge operators holds at `n`, some word
  of `n` operators fails, and `G_b` is never common knowledge (the only self-evident events are
  `∅` and `Ω`) (claim (i)); the posteriors `1/(2 - ε) > 1/2` (claim (l)); and
  **Proposition 83.1**: the game has exactly one Nash equilibrium, "always `A`"
  (`proposition_83_1`), including the existence half the book does not check.

Departures: the book needs `0 < p` and `ε < 1` (unstated) for every type to have positive prior
probability (Definition 25.1), prints `P₁`, `P₂` only at the states `(q, q)`, and does not verify
that "always `A`" is an equilibrium; the states are indexed by `Q₁ + Q₂`.
-/

namespace OR.KnowledgeEquilibrium

/-! ### The component games (Figure 81.1) -/

/-- **Figure 81.1** (O&R, p. 81). A player's payoff `emailOwn M L g x y` in the component game
`G_a` (`g = false`) or `G_b` (`g = true`) when he chooses `x` and his partner chooses `y`
(`false` = `A`, `true` = `B`). Both games are symmetric. -/
def emailOwn (M L : ℝ) : Bool → Bool → Bool → ℝ
  | false, false, false => M
  | true, false, false => 0
  | _, false, true => 1
  | _, true, false => -L
  | false, true, true => 0
  | true, true, true => M

/-- The payoff functions of the component game `G_g` (players `0`, `1`). -/
def componentPayoff (M L : ℝ) (g : Bool) : MWG.NoncooperativeGames.NormalForm (Fin 2)
    fun _ => Bool :=
  ⟨fun i a => emailOwn M L g (a i) (a (1 - i))⟩

/-- **Figure 81.1** (O&R, p. 81). The component game `G_g` as a strategic game (OR1). -/
def componentGame (M L : ℝ) (g : Bool) : StrategicGames.StrategicGame (Fin 2) fun _ => Bool :=
  StrategicGames.StrategicGame.ofPayoff (componentPayoff M L g)

/-- **Figure 81.1** (O&R, p. 81). The payoff table: in `G_a`, `(A,A) ↦ (M,M)`, `(A,B) ↦ (1,-L)`,
`(B,A) ↦ (-L,1)`, `(B,B) ↦ (0,0)`; in `G_b`, `(A,A) ↦ (0,0)`, `(A,B) ↦ (1,-L)`,
`(B,A) ↦ (-L,1)`, `(B,B) ↦ (M,M)`. -/
theorem figure_81_1 (M L : ℝ) :
    ((componentPayoff M L false).payoff 0 ![false, false] = M ∧
      (componentPayoff M L false).payoff 1 ![false, false] = M ∧
      (componentPayoff M L false).payoff 0 ![false, true] = 1 ∧
      (componentPayoff M L false).payoff 1 ![false, true] = -L ∧
      (componentPayoff M L false).payoff 0 ![true, false] = -L ∧
      (componentPayoff M L false).payoff 1 ![true, false] = 1 ∧
      (componentPayoff M L false).payoff 0 ![true, true] = 0 ∧
      (componentPayoff M L false).payoff 1 ![true, true] = 0) ∧
    ((componentPayoff M L true).payoff 0 ![false, false] = 0 ∧
      (componentPayoff M L true).payoff 1 ![false, false] = 0 ∧
      (componentPayoff M L true).payoff 0 ![false, true] = 1 ∧
      (componentPayoff M L true).payoff 1 ![false, true] = -L ∧
      (componentPayoff M L true).payoff 0 ![true, false] = -L ∧
      (componentPayoff M L true).payoff 1 ![true, false] = 1 ∧
      (componentPayoff M L true).payoff 0 ![true, true] = M ∧
      (componentPayoff M L true).payoff 1 ![true, true] = M) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A profile is a Nash equilibrium of `G_g` iff no player gains by switching his action. -/
theorem componentGame_isNashEquilibrium_iff (M L : ℝ) (g : Bool) (a : Fin 2 → Bool) :
    (componentGame M L g).IsNashEquilibrium a ↔
      ∀ i (x : Bool), emailOwn M L g x (a (1 - i)) ≤ emailOwn M L g (a i) (a (1 - i)) := by
  rw [componentGame, StrategicGames.StrategicGame.isNashEquilibrium_iff_update]
  refine forall_congr' fun i => forall_congr' fun x => ?_
  have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  simp only [StrategicGames.StrategicGame.ofPayoff, Kreps.ChoicePreferenceUtility.UtilityPref,
    componentPayoff, Function.update_self, Function.update_of_ne hne]

/-- **Claim** (O&R, §5.5, p. 81). With `L > M > 1`: in `G_a` the action `A` is strictly dominant
for each player and `(A, A)` gives each player his highest payoff; in `G_b` the outcome
`(B, B)` gives each player his highest payoff, and both `(A, A)` and `(B, B)` are Nash
equilibria of `G_b`. -/
theorem claim_5_5_a {M L : ℝ} (hM : 1 < M) (hML : M < L) :
    (∀ y, emailOwn M L false true y < emailOwn M L false false y) ∧
    (∀ i (b : Fin 2 → Bool), (componentPayoff M L false).payoff i b ≤
      (componentPayoff M L false).payoff i fun _ => false) ∧
    (∀ i (b : Fin 2 → Bool), (componentPayoff M L true).payoff i b ≤
      (componentPayoff M L true).payoff i fun _ => true) ∧
    (componentGame M L true).IsNashEquilibrium (fun _ => false) ∧
    (componentGame M L true).IsNashEquilibrium (fun _ => true) := by
  refine ⟨fun y => ?_, fun i b => ?_, fun i b => ?_, ?_, ?_⟩
  · cases y <;> simp only [emailOwn] <;> linarith
  · simp only [componentPayoff]
    cases b i <;> cases b (1 - i) <;> simp only [emailOwn] <;> linarith
  · simp only [componentPayoff]
    cases b i <;> cases b (1 - i) <;> simp only [emailOwn] <;> linarith
  · rw [componentGame_isNashEquilibrium_iff]
    intro i x
    cases x <;> simp only [emailOwn] <;> linarith
  · rw [componentGame_isNashEquilibrium_iff]
    intro i x
    cases x <;> simp only [emailOwn] <;> linarith

/-- **Claim** (O&R, §5.5, p. 81). Even when sure the game is `G_b`, `B` is risky: if the partner
plays `B` with probability `q`, `B` is a best response iff `q ≥ L/(L + M - 1)`, a threshold
above `1/2`. -/
theorem claim_5_5_b {M L : ℝ} (hM : 1 < M) (hML : M < L) (q : ℝ) :
    ((1 - q) * emailOwn M L true false false + q * emailOwn M L true false true ≤
        (1 - q) * emailOwn M L true true false + q * emailOwn M L true true true ↔
      L / (L + M - 1) ≤ q) ∧ 1 / 2 < L / (L + M - 1) := by
  have hpos : 0 < L + M - 1 := by linarith
  simp only [emailOwn]
  constructor
  · rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hpos]
    linarith

/-! ### Bayesian games with expected payoffs: equilibrium by unnormalised sums -/

/-- In a Bayesian game with expected payoffs (OR1's `ofExpectedPayoff`), `a*` is a Nash
equilibrium iff no type `(i, tᵢ)` gains by a deviation, where gains are measured by the
unnormalised sum `∑_{ω : τᵢ(ω) = tᵢ} pᵢ(ω) uᵢ(a*(τ(ω)), ω)` (the posterior divided by the
positive constant `pᵢ(τᵢ⁻¹(tᵢ))`). -/
theorem ofExpectedPayoff_isNashEquilibrium_iff {ι Ω : Type*} {A T : ι → Type*}
    [∀ i, DecidableEq (T i)] (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → StrategicGames.Profile A × Ω → ℝ) (a : (k : Σ i, T i) → A k.1) :
    (StrategicGames.BayesianGame.ofExpectedPayoff signal prior hpos u).IsNashEquilibrium a ↔
      ∀ i (t : T i) (b : (k : Σ i, T i) → A k.1), (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
        ∑' ω, (if signal i ω = t then
            (prior i ω).toReal * u i (fun j => b ⟨j, signal j ω⟩, ω) else 0) ≤
          ∑' ω, (if signal i ω = t then
            (prior i ω).toReal * u i (fun j => a ⟨j, signal j ω⟩, ω) else 0) := by
  set G := StrategicGames.BayesianGame.ofExpectedPayoff signal prior hpos u with hG
  have hexp : ∀ i (t : T i) (c : (k : Σ i, T i) → A k.1),
      StrategicGames.pmfExpectation (G.lottery i c t) (u i) =
        (∑' ω, (if signal i ω = t then
          (prior i ω).toReal * u i (fun j => c ⟨j, signal j ω⟩, ω) else 0)) /
          (G.typeProb i t).toReal := by
    intro i t c
    rw [G.pmfExpectation_lottery, ← tsum_div_const]
    refine tsum_congr fun ω => ?_
    by_cases h : signal i ω = t
    · rw [G.posterior_apply_of_eq h, ENNReal.toReal_div]
      simp only [h, ↓reduceIte]
      rw [div_mul_eq_mul_div]
      rfl
    · rw [G.posterior_apply_of_ne h]
      simp only [h, ↓reduceIte, ENNReal.toReal_zero, zero_mul, zero_div]
  have htp : ∀ i (t : T i), 0 < (G.typeProb i t).toReal := fun i t =>
    ENNReal.toReal_pos (G.typeProb_ne_zero i t) (G.typeProb_ne_top i t)
  rw [StrategicGames.BayesianGame.definition_26_1]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun b =>
    imp_congr Iff.rfl ?_
  change StrategicGames.pmfExpectation (G.lottery i b t) (u i) ≤
    StrategicGames.pmfExpectation (G.lottery i a t) (u i) ↔ _
  rw [hexp, hexp, div_le_div_iff_of_pos_right (htp i t)]

/-- A probability mass function given by nonnegative real weights summing to one. -/
noncomputable def emailRealPMF {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : HasSum f 1) : PMF X :=
  ⟨fun x => ENNReal.ofReal (f x), by
    have h := ENNReal.ofReal_tsum_of_nonneg hf0 hf.summable
    rw [hf.tsum_eq, ENNReal.ofReal_one] at h
    rw [h]
    exact ENNReal.summable.hasSum⟩

theorem emailRealPMF_apply {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : HasSum f 1)
    (x : X) : emailRealPMF f hf0 hf x = ENNReal.ofReal (f x) :=
  rfl

theorem emailRealPMF_toReal {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : HasSum f 1)
    (x : X) : (emailRealPMF f hf0 hf x).toReal = f x :=
  ENNReal.toReal_ofReal (hf0 x)

/-- The probability of a finite event under `emailRealPMF` is the sum of the weights. -/
theorem emailRealPMF_toOuterMeasure_finset {X : Type*} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : HasSum f 1) (s : Finset X) :
    (emailRealPMF f hf0 hf).toOuterMeasure ↑s = ENNReal.ofReal (∑ x ∈ s, f x) := by
  rw [PMF.toOuterMeasure_apply_finset, ENNReal.ofReal_sum_of_nonneg fun x _ => hf0 x]
  rfl

/-- An event containing a state of positive probability has positive probability. -/
theorem pmf_toOuterMeasure_pos_of_mem {X : Type*} (q : PMF X) {s : Set X} {x : X} (hx : x ∈ s)
    (hq : q x ≠ 0) : 0 < q.toOuterMeasure s := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  exact ⟨x, (PMF.mem_support_iff q x).mpr hq, hx⟩

/-- A sufficient condition for equilibrium with finitely many states: for every type and every
deviation, the deviation gains nothing in any state the type considers possible. -/
theorem ofExpectedPayoff_isNashEquilibrium_of_forall {ι Ω : Type*} {A T : ι → Type*} [Finite Ω]
    (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → StrategicGames.Profile A × Ω → ℝ) (a : (k : Σ i, T i) → A k.1)
    (h : ∀ i (t : T i) (b : (k : Σ i, T i) → A k.1), (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
      ∀ ω, signal i ω = t →
        u i (fun j => b ⟨j, signal j ω⟩, ω) ≤ u i (fun j => a ⟨j, signal j ω⟩, ω)) :
    (StrategicGames.BayesianGame.ofExpectedPayoff signal prior hpos u).IsNashEquilibrium a := by
  classical
  have := Fintype.ofFinite Ω
  rw [ofExpectedPayoff_isNashEquilibrium_iff]
  intro i t b hb
  rw [tsum_fintype, tsum_fintype]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : signal i ω = t
  · simp only [hω, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (h i t b hb ω hω) ENNReal.toReal_nonneg
  · simp only [hω, ↓reduceIte, le_refl]

/-! ### No communication and full communication (claims 5.5 (c), (d)) -/

/-- The common prior `(1 - p, p)` on the states `a` (`false`, game `G_a`) and `b` (`true`,
game `G_b`). -/
noncomputable def twoStatePrior (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  emailRealPMF (fun ω => if ω then p else 1 - p)
    (fun ω => by cases ω <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith)
    (by
      convert hasSum_fintype (fun ω : Bool => if ω then p else 1 - p) using 1
      simp)

theorem twoStatePrior_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Bool) :
    (twoStatePrior p hp0 hp1 ω).toReal = if ω then p else 1 - p :=
  emailRealPMF_toReal _ _ _ ω

/-- With `0 < p < 1` every cell of any information structure on `{a, b}` has positive prior
probability. -/
theorem twoState_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (info : Fin 2 → Bool → Set Bool) :
    ∀ i (t : Set.range (info i)), 0 < (twoStatePrior p hp0.le hp1.le).toOuterMeasure
      ((fun (j : Fin 2) (ω : Bool) => (⟨info j ω, ω, rfl⟩ : Set.range (info j))) i ⁻¹' {t}) := by
  rintro i ⟨S, ω, rfl⟩
  refine pmf_toOuterMeasure_pos_of_mem _ (x := ω) rfl ?_
  rw [twoStatePrior, emailRealPMF_apply, Ne, ENNReal.ofReal_eq_zero, not_le]
  cases ω <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- **Claim** (O&R, §5.5, p. 82). The Bayesian game with two states `a`, `b` (prior `(1 - p, p)`,
`G(a) = G_a`, `G(b) = G_b`) in which player `i`'s type is his information cell `info i ω`. -/
noncomputable def twoStateGame (M L p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (info : Fin 2 → Bool → Set Bool) :
    StrategicGames.BayesianGame (Fin 2) Bool (fun _ => Bool) fun i => Set.range (info i) :=
  StrategicGames.BayesianGame.ofExpectedPayoff
    (fun j ω => (⟨info j ω, ω, rfl⟩ : Set.range (info j)))
    (fun _ => twoStatePrior p hp0.le hp1.le) (fun i => twoState_pos p hp0 hp1 info i)
    (fun i x => emailOwn M L x.2 (x.1 i) (x.1 (1 - i)))

/-- The ex-ante expected payoff `(1 - p) uᵢ(a*(a), a) + p uᵢ(a*(b), b)` of player `i`. -/
noncomputable def twoStateExAnte (M L p : ℝ) (info : Fin 2 → Bool → Set Bool)
    (a : (k : Σ i, Set.range (info i)) → Bool) (i : Fin 2) : ℝ :=
  ∑ ω : Bool, (if ω then p else 1 - p) *
    emailOwn M L ω (a ⟨i, ⟨info i ω, ω, rfl⟩⟩) (a ⟨1 - i, ⟨info (1 - i) ω, ω, rfl⟩⟩)

/-- No communication: player 1's partition is `{{a}, {b}}`, player 2's is `{{a, b}}`. -/
def noCommInfo : Fin 2 → Bool → Set Bool :=
  ![fun ω => {ω}, fun _ => Set.univ]

/-- Full communication: both partitions are `{{a}, {b}}`. -/
def fullCommInfo : Fin 2 → Bool → Set Bool :=
  fun _ ω => {ω}

open Classical in
/-- The profile "choose `A` in state `a` and `B` in state `b`" (for full communication). -/
noncomputable def fullCommProfile (k : Σ i, Set.range (fullCommInfo i)) : Bool :=
  if true ∈ (k.2 : Set Bool) then true else false

/-- Equilibrium in a two-state game: no type gains by deviating, payoffs summed over the states
in the type's cell with weights `(1 - p, p)`. -/
theorem twoStateGame_isNashEquilibrium_iff (M L p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (info : Fin 2 → Bool → Set Bool) [∀ i, DecidableEq (Set.range (info i))]
    (a : (k : Σ i, Set.range (info i)) → Bool) :
    (twoStateGame M L p hp0 hp1 info).IsNashEquilibrium a ↔
      ∀ i (t : Set.range (info i)) (b : (k : Σ i, Set.range (info i)) → Bool),
        (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
        ∑ ω : Bool, (if (⟨info i ω, ω, rfl⟩ : Set.range (info i)) = t then
            (if ω then p else 1 - p) *
              emailOwn M L ω (b ⟨i, ⟨info i ω, ω, rfl⟩⟩) (b ⟨1 - i, ⟨info (1 - i) ω, ω, rfl⟩⟩)
            else 0) ≤
          ∑ ω : Bool, (if (⟨info i ω, ω, rfl⟩ : Set.range (info i)) = t then
            (if ω then p else 1 - p) *
              emailOwn M L ω (a ⟨i, ⟨info i ω, ω, rfl⟩⟩) (a ⟨1 - i, ⟨info (1 - i) ω, ω, rfl⟩⟩)
            else 0) := by
  unfold twoStateGame
  rw [ofExpectedPayoff_isNashEquilibrium_iff]
  simp only [tsum_fintype, twoStatePrior_toReal]

/-- The type `{a}` of player 1 without communication. -/
def noCommA : Set.range (noCommInfo 0) := ⟨{false}, false, rfl⟩

/-- The type `{b}` of player 1 without communication. -/
def noCommB : Set.range (noCommInfo 0) := ⟨{true}, true, rfl⟩

/-- The single type `{a, b}` of player 2 without communication. -/
def noCommU : Set.range (noCommInfo 1) := ⟨Set.univ, false, rfl⟩

theorem noComm_types (k : Σ i, Set.range (noCommInfo i)) :
    k = ⟨0, noCommA⟩ ∨ k = ⟨0, noCommB⟩ ∨ k = ⟨1, noCommU⟩ := by
  obtain ⟨i, S, ω, rfl⟩ := k
  fin_cases i <;> cases ω
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)

theorem noCommB_ne_A : noCommB ≠ noCommA := by
  intro h
  have h1 := congrArg (fun t : Set.range (noCommInfo 0) => true ∈ (t : Set Bool)) h
  simp [noCommA, noCommB] at h1

theorem noComm_sum_A (M L p : ℝ) (b : (k : Σ i, Set.range (noCommInfo i)) → Bool) :
    ∑ ω : Bool, (if (⟨noCommInfo 0 ω, ω, rfl⟩ : Set.range (noCommInfo 0)) = noCommA then
        (if ω then p else 1 - p) * emailOwn M L ω (b ⟨0, ⟨noCommInfo 0 ω, ω, rfl⟩⟩)
          (b ⟨1 - 0, ⟨noCommInfo (1 - 0) ω, ω, rfl⟩⟩) else 0) =
      (1 - p) * emailOwn M L false (b ⟨0, noCommA⟩) (b ⟨1, noCommU⟩) := by
  have h1 : (⟨noCommInfo 0 true, true, rfl⟩ : Set.range (noCommInfo 0)) ≠ noCommA :=
    noCommB_ne_A
  have h2 : (⟨noCommInfo 0 false, false, rfl⟩ : Set.range (noCommInfo 0)) = noCommA := rfl
  rw [Fintype.sum_bool]
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, zero_add]
  rfl

theorem noComm_sum_B (M L p : ℝ) (b : (k : Σ i, Set.range (noCommInfo i)) → Bool) :
    ∑ ω : Bool, (if (⟨noCommInfo 0 ω, ω, rfl⟩ : Set.range (noCommInfo 0)) = noCommB then
        (if ω then p else 1 - p) * emailOwn M L ω (b ⟨0, ⟨noCommInfo 0 ω, ω, rfl⟩⟩)
          (b ⟨1 - 0, ⟨noCommInfo (1 - 0) ω, ω, rfl⟩⟩) else 0) =
      p * emailOwn M L true (b ⟨0, noCommB⟩) (b ⟨1, noCommU⟩) := by
  have h1 : (⟨noCommInfo 0 true, true, rfl⟩ : Set.range (noCommInfo 0)) = noCommB := rfl
  have h2 : (⟨noCommInfo 0 false, false, rfl⟩ : Set.range (noCommInfo 0)) ≠ noCommB :=
    fun h => noCommB_ne_A h.symm
  rw [Fintype.sum_bool]
  simp only [h1, h2, ↓reduceIte, add_zero]
  rfl

theorem noComm_sum_U (M L p : ℝ) (b : (k : Σ i, Set.range (noCommInfo i)) → Bool) :
    ∑ ω : Bool, (if (⟨noCommInfo 1 ω, ω, rfl⟩ : Set.range (noCommInfo 1)) = noCommU then
        (if ω then p else 1 - p) * emailOwn M L ω (b ⟨1, ⟨noCommInfo 1 ω, ω, rfl⟩⟩)
          (b ⟨1 - 1, ⟨noCommInfo (1 - 1) ω, ω, rfl⟩⟩) else 0) =
      p * emailOwn M L true (b ⟨1, noCommU⟩) (b ⟨0, noCommB⟩) +
        (1 - p) * emailOwn M L false (b ⟨1, noCommU⟩) (b ⟨0, noCommA⟩) := by
  have h1 : (⟨noCommInfo 1 true, true, rfl⟩ : Set.range (noCommInfo 1)) = noCommU := rfl
  have h2 : (⟨noCommInfo 1 false, false, rfl⟩ : Set.range (noCommInfo 1)) = noCommU := rfl
  rw [Fintype.sum_bool]
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
  rfl

theorem fin2_sigma_ne {T : Fin 2 → Type*} (i : Fin 2) (s : T (1 - i)) (t : T i) :
    (⟨1 - i, s⟩ : Σ j, T j) ≠ ⟨i, t⟩ := fun h =>
  (by fin_cases i <;> decide : (1 - i : Fin 2) ≠ i) (congrArg Sigma.fst h)

/-- **Claim** (O&R, §5.5, p. 82). Without communication (player 1's partition `{{a}, {b}}`,
player 2's `{{a, b}}`), with `0 < p < 1/2` and `L > M > 1`, the Bayesian game has a unique
Nash equilibrium, in which both players always choose `A`; each player's expected payoff is
`(1 - p)M`. -/
theorem claim_5_5_c {M L p : ℝ} (hM : 1 < M) (hML : M < L) (hp0 : 0 < p) (hp : p < 1 / 2) :
    (∀ a, (twoStateGame M L p hp0 (by linarith) noCommInfo).IsNashEquilibrium a ↔
      ∀ k, a k = false) ∧
    ∀ i, twoStateExAnte M L p noCommInfo (fun _ => false) i = (1 - p) * M := by
  classical
  have h1p : 0 < 1 - p := by linarith
  refine ⟨fun a => ⟨fun h => ?_, fun h => ?_⟩, fun i => ?_⟩
  · have hNE := (twoStateGame_isNashEquilibrium_iff _ _ _ _ _ _ a).mp h
    have dev : ∀ (k : Σ i, Set.range (noCommInfo i)) (x : Bool),
        ∀ k', k' ≠ k → Function.update a k x k' = a k' :=
      fun k x k' hk' => Function.update_of_ne hk' _ _
    have hUA : (⟨1, noCommU⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨0, noCommA⟩ :=
      fin2_sigma_ne 0 _ _
    have hUB : (⟨1, noCommU⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨0, noCommB⟩ :=
      fin2_sigma_ne 0 _ _
    have hAU : (⟨0, noCommA⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨1, noCommU⟩ :=
      fin2_sigma_ne 1 _ _
    have hBU : (⟨0, noCommB⟩ : Σ i, Set.range (noCommInfo i)) ≠ ⟨1, noCommU⟩ :=
      fin2_sigma_ne 1 _ _
    have hA : a ⟨0, noCommA⟩ = false := by
      have e := hNE 0 noCommA _ (dev ⟨0, noCommA⟩ false)
      rw [noComm_sum_A, noComm_sum_A, Function.update_self,
        Function.update_of_ne hUA] at e
      cases hx : a ⟨0, noCommA⟩
      · rfl
      · rw [hx] at e
        generalize a ⟨1, noCommU⟩ = y at e
        cases y <;> simp only [emailOwn] at e <;> nlinarith
    have hU : a ⟨1, noCommU⟩ = false := by
      have e := hNE 1 noCommU _ (dev ⟨1, noCommU⟩ false)
      rw [noComm_sum_U, noComm_sum_U, Function.update_self, Function.update_of_ne hAU,
        Function.update_of_ne hBU, hA] at e
      cases hx : a ⟨1, noCommU⟩
      · rfl
      · rw [hx] at e
        generalize a ⟨0, noCommB⟩ = y at e
        cases y <;> simp only [emailOwn] at e <;> nlinarith
    have hB : a ⟨0, noCommB⟩ = false := by
      have e := hNE 0 noCommB _ (dev ⟨0, noCommB⟩ false)
      rw [noComm_sum_B, noComm_sum_B, Function.update_self,
        Function.update_of_ne hUB, hU] at e
      cases hx : a ⟨0, noCommB⟩
      · rfl
      · rw [hx] at e
        simp only [emailOwn] at e
        nlinarith
    intro k
    rcases noComm_types k with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hU
  · have ha : a = fun _ => false := funext h
    subst ha
    unfold twoStateGame
    apply ofExpectedPayoff_isNashEquilibrium_of_forall
    intro i t b hb ω _
    dsimp only
    rw [hb ⟨1 - i, _⟩ (fin2_sigma_ne (T := fun j => Set.range (noCommInfo j)) i _ t)]
    cases ω <;> cases b ⟨i, ⟨noCommInfo i _, _, rfl⟩⟩ <;> simp only [emailOwn] <;> linarith
  · simp only [twoStateExAnte, Fintype.sum_bool, emailOwn, ↓reduceIte, Bool.false_eq_true]
    ring

theorem fullCommProfile_apply (j : Fin 2) (ω : Bool) :
    fullCommProfile ⟨j, ⟨fullCommInfo j ω, ω, rfl⟩⟩ = ω := by
  cases ω <;> simp [fullCommProfile, fullCommInfo]

/-- **Claim** (O&R, §5.5, p. 82). With full communication (both partitions `{{a}, {b}}`) the
profile in which each player chooses `A` in state `a` and `B` in state `b` is a Nash
equilibrium, and each player's expected payoff is `M`. -/
theorem claim_5_5_d {M L p : ℝ} (hM : 1 < M) (hML : M < L) (hp0 : 0 < p) (hp1 : p < 1) :
    (twoStateGame M L p hp0 hp1 fullCommInfo).IsNashEquilibrium fullCommProfile ∧
    ∀ i, twoStateExAnte M L p fullCommInfo fullCommProfile i = M := by
  refine ⟨?_, fun i => ?_⟩
  · unfold twoStateGame
    apply ofExpectedPayoff_isNashEquilibrium_of_forall
    intro i t b hb ω _
    dsimp only
    rw [hb ⟨1 - i, _⟩ (fin2_sigma_ne (T := fun j => Set.range (fullCommInfo j)) i _ t),
      fullCommProfile_apply, fullCommProfile_apply]
    cases ω <;> cases b ⟨i, ⟨fullCommInfo i _, _, rfl⟩⟩ <;> simp only [emailOwn] <;> linarith
  · simp only [twoStateExAnte, Fintype.sum_bool, fullCommProfile_apply, emailOwn, ↓reduceIte,
      Bool.false_eq_true]
    ring

/-! ### The electronic mail game: states, signals and the prior -/

/-- **Claim** (O&R, §5.5, p. 83). The signal functions `τᵢ(Q₁, Q₂) = Qᵢ`, with the state
`(Q₁, Q₂)` indexed by `n = Q₁ + Q₂`: `τ₁(n) = ⌈n/2⌉`, `τ₂(n) = ⌊n/2⌋`. -/
def emailSignal (i : Fin 2) (n : ℕ) : ℕ :=
  if i = 0 then (n + 1) / 2 else n / 2

@[simp]
theorem emailSignal_zero (n : ℕ) : emailSignal 0 n = (n + 1) / 2 := by
  simp [emailSignal]

@[simp]
theorem emailSignal_one (n : ℕ) : emailSignal 1 n = n / 2 := by
  simp [emailSignal]

/-- The state `(Q₁, Q₂)` with index `n`: `(⌈n/2⌉, ⌊n/2⌋)`. -/
def emailState (n : ℕ) : ℕ × ℕ :=
  (emailSignal 0 n, emailSignal 1 n)

/-- **Claim** (O&R, §5.5, p. 82). The set of states `Ω = {(Q₁, Q₂) : Q₁ = Q₂ or Q₁ = Q₂ + 1}`. -/
def emailOmega : Set (ℕ × ℕ) :=
  {x | x.1 = x.2 ∨ x.1 = x.2 + 1}

/-- The indexing `n ↦ emailState n` is a bijection from `ℕ` onto `Ω`, with inverse
`(Q₁, Q₂) ↦ Q₁ + Q₂`; in it the signals are the coordinates. -/
theorem emailState_bijective :
    Function.Injective emailState ∧ Set.range emailState = emailOmega ∧
      (∀ n, (emailState n).1 + (emailState n).2 = n) ∧
      ∀ n, (emailState n).1 = emailSignal 0 n ∧ (emailState n).2 = emailSignal 1 n := by
  refine ⟨fun n m h => ?_, ?_, fun n => ?_, fun n => ⟨rfl, rfl⟩⟩
  · simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq] at h
    omega
  · ext x
    constructor
    · rintro ⟨n, rfl⟩
      simp only [emailOmega, emailState, emailSignal_zero, emailSignal_one, Set.mem_ofPred_eq]
      omega
    · intro hx
      refine ⟨x.1 + x.2, Prod.ext ?_ ?_⟩ <;>
        simp only [emailOmega, Set.mem_ofPred_eq] at hx <;>
        simp only [emailState, emailSignal_zero, emailSignal_one] <;> omega
  · simp only [emailState, emailSignal_zero, emailSignal_one]
    omega

theorem emailState_even (q : ℕ) : emailState (2 * q) = (q, q) := by
  simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq]
  omega

theorem emailState_odd (q : ℕ) : emailState (2 * q + 1) = (q + 1, q) := by
  simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq]
  omega

theorem emailState_even_succ (q : ℕ) : emailState (2 * q + 2) = (q + 1, q + 1) := by
  simp only [emailState, emailSignal_zero, emailSignal_one, Prod.mk.injEq]
  omega

/-- The game played in the state with index `n`: `G(0, 0) = G_a` (`false`), otherwise `G_b`. -/
def emailGameIndex (n : ℕ) : Bool :=
  decide (n ≠ 0)

@[simp]
theorem emailGameIndex_zero : emailGameIndex 0 = false :=
  rfl

theorem emailGameIndex_of_ne {n : ℕ} (h : n ≠ 0) : emailGameIndex n = true :=
  decide_eq_true h

/-- **Claim** (O&R, §5.5, p. 83). The common prior on states, as real weights:
`p(0, 0) = 1 - p` and `p(n) = pε(1 - ε)^{n-1}` for `n ≥ 1`. -/
noncomputable def emailPriorR (p ε : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 - p else p * ε * (1 - ε) ^ (n - 1)

theorem emailPriorR_of_ne (p ε : ℝ) {n : ℕ} (h : n ≠ 0) :
    emailPriorR p ε n = p * ε * (1 - ε) ^ (n - 1) := by
  simp only [emailPriorR, h, ↓reduceIte]

/-- **Claim** (O&R, §5.5, p. 83). The prior as printed: `p(0, 0) = 1 - p`,
`p(q + 1, q) = pε(1 - ε)^{2q}` and `p(q + 1, q + 1) = pε(1 - ε)^{2q+1}`. -/
theorem emailPriorR_book (p ε : ℝ) (q : ℕ) :
    emailState 0 = (0, 0) ∧ emailPriorR p ε 0 = 1 - p ∧
    emailState (2 * q + 1) = (q + 1, q) ∧
      emailPriorR p ε (2 * q + 1) = p * ε * (1 - ε) ^ (2 * q) ∧
    emailState (2 * q + 2) = (q + 1, q + 1) ∧
      emailPriorR p ε (2 * q + 2) = p * ε * (1 - ε) ^ (2 * q + 1) := by
  refine ⟨rfl, rfl, emailState_odd q, ?_, emailState_even_succ q, ?_⟩
  · rw [emailPriorR_of_ne p ε (by omega), show 2 * q + 1 - 1 = 2 * q by omega]
  · rw [emailPriorR_of_ne p ε (by omega), show 2 * q + 2 - 1 = 2 * q + 1 by omega]

theorem emailPriorR_nonneg {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (n : ℕ) : 0 ≤ emailPriorR p ε n := by
  unfold emailPriorR
  split_ifs
  · linarith
  · exact mul_nonneg (mul_nonneg hp0 hε0) (pow_nonneg (by linarith) _)

/-- **Claim** (O&R, §5.5, p. 83). For `0 < ε ≤ 1` the prior sums to one:
`(1 - p) + Σₙ pε(1 - ε)ⁿ = 1`. -/
theorem emailPriorR_hasSum (p : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasSum (emailPriorR p ε) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  have hg := (hasSum_geometric_of_lt_one (r := 1 - ε) (by linarith) (by linarith)).mul_left
    (p * ε)
  convert hg using 1
  · funext n
    rw [emailPriorR_of_ne p ε (by omega), Nat.add_sub_cancel]
  · simp only [Finset.range_one, Finset.sum_singleton, emailPriorR, ↓reduceIte, sub_sub_cancel]
    field_simp

/-- Without losses (`ε = 0`) the weights sum to `1 - p`: the prior is a probability only if
`ε > 0` or `p = 0`. -/
theorem emailPriorR_hasSum_eps_zero (p : ℝ) : HasSum (emailPriorR p 0) (1 - p) := by
  have h : HasSum (emailPriorR p 0) (emailPriorR p 0 0) := hasSum_single 0 fun n hn => by
    rw [emailPriorR_of_ne p 0 hn, mul_zero, zero_mul]
  exact h

/-- The common prior of the electronic mail game, for `0 ≤ p ≤ 1` and `0 < ε ≤ 1`. -/
noncomputable def emailPriorPMF (p ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : PMF ℕ :=
  emailRealPMF (emailPriorR p ε) (emailPriorR_nonneg hp0 hp1 hε0.le hε1)
    (emailPriorR_hasSum p hε0 hε1)

/-- The cell `τᵢ⁻¹(t)` of player `i`'s type `t`, as a finite set of state indices. -/
def emailCell (i : Fin 2) (t : ℕ) : Finset ℕ :=
  (Finset.range (2 * t + 2)).filter fun n => emailSignal i n = t

theorem emailSignal_eq_iff_mem (i : Fin 2) (t n : ℕ) :
    emailSignal i n = t ↔ n ∈ emailCell i t := by
  simp only [emailCell, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, emailSignal_zero, emailSignal_one] at h <;>
    omega

theorem emailSignal_preimage (i : Fin 2) (t : ℕ) :
    emailSignal i ⁻¹' {t} = ↑(emailCell i t) := by
  ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, emailSignal_eq_iff_mem]

theorem emailCell_zero_zero : emailCell 0 0 = {0} := by
  ext n
  rw [← emailSignal_eq_iff_mem, emailSignal_zero, Finset.mem_singleton]
  omega

theorem emailCell_zero_succ (q : ℕ) : emailCell 0 (q + 1) = {2 * q + 1, 2 * q + 2} := by
  ext n
  rw [← emailSignal_eq_iff_mem, emailSignal_zero, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem emailCell_one (q : ℕ) : emailCell 1 q = {2 * q, 2 * q + 1} := by
  ext n
  rw [← emailSignal_eq_iff_mem, emailSignal_one, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A sum over the states in which player `i` receives the signal `t` is a sum over the cell. -/
theorem email_tsum_ite_eq (i : Fin 2) (t : ℕ) (f : ℕ → ℝ) :
    ∑' n, (if emailSignal i n = t then f n else 0) = ∑ n ∈ emailCell i t, f n := by
  rw [tsum_eq_sum (s := emailCell i t) fun n hn => ?_]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [(emailSignal_eq_iff_mem i t n).mpr hn, ↓reduceIte]
  · have h : ¬emailSignal i n = t := fun h => hn ((emailSignal_eq_iff_mem i t n).mp h)
    simp only [h, ↓reduceIte]

/-- **Claim** (O&R, §5.5, p. 83; Definition 25.1). For `0 ≤ p < 1` and `0 < ε ≤ 1` the prior
is a probability distribution, and every type of both players has positive prior probability
(as Definition 25.1 requires) iff `0 < p` and `ε < 1` (unstated in the book). -/
theorem claim_5_5_k {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasSum (emailPriorR p ε) 1 ∧
    ((∀ i t, 0 < (emailPriorPMF p ε hp0 hp1.le hε0 hε1).toOuterMeasure
        (emailSignal i ⁻¹' {t})) ↔ 0 < p ∧ ε < 1) := by
  refine ⟨emailPriorR_hasSum p hε0 hε1, ?_⟩
  simp only [emailSignal_preimage, emailPriorPMF, emailRealPMF_toOuterMeasure_finset,
    ENNReal.ofReal_pos]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hp
      have hp' : p = 0 := by linarith
      have h1 := h 0 1
      rw [emailCell_zero_succ, Finset.sum_pair (by omega), emailPriorR_of_ne _ _ (by omega),
        emailPriorR_of_ne _ _ (by omega), hp'] at h1
      simp at h1
    · by_contra hε
      have hε' : ε = 1 := by linarith
      have h1 := h 0 2
      rw [emailCell_zero_succ, Finset.sum_pair (by omega), emailPriorR_of_ne _ _ (by omega),
        emailPriorR_of_ne _ _ (by omega), hε'] at h1
      simp at h1
  · rintro ⟨hp, hε⟩ i t
    have hpos : ∀ n, 0 < emailPriorR p ε n := by
      intro n
      unfold emailPriorR
      split_ifs
      · linarith
      · exact mul_pos (mul_pos hp hε0) (pow_pos (by linarith) _)
    refine Finset.sum_pos (fun n _ => hpos n) ⟨2 * t, ?_⟩
    rw [← emailSignal_eq_iff_mem]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, emailSignal_zero, emailSignal_one] <;>
      omega

/-- **Claim** (O&R, §5.5, p. 83), as printed: the stated conditions `p < 1/2` and `ε > 0` (with
`0 ≤ p`, `ε ≤ 1` so that the weights form a prior) do not give every type positive probability,
as Definition 25.1 requires: with `p = 0` player 1's type `1` has probability zero. -/
theorem claim_5_5_k_printed_false :
    ∃ (p ε : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1),
      ∃ i t, (emailPriorPMF p ε hp0 (by linarith) hε0 hε1).toOuterMeasure
        (emailSignal i ⁻¹' {t}) = 0 := by
  refine ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  by_contra h
  push Not at h
  have := (claim_5_5_k (p := 0) (ε := 1 / 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num)).2.mp fun i t => pos_iff_ne_zero.mpr (h i t)
  exact lt_irrefl 0 this.1

/-- The electronic mail game has infinitely many states, so it is a Bayesian game only in OR1's
general sense (`BayesianGame`, no finiteness), not in the printed finite Definition 25.1. -/
theorem email_not_isBayesianGameData (prior : Fin 2 → PMF ℕ)
    (pref : Fin 2 → PMF (StrategicGames.Profile (fun _ : Fin 2 => Bool) × ℕ) →
      PMF (StrategicGames.Profile (fun _ : Fin 2 => Bool) × ℕ) → Prop) :
    ¬StrategicGames.IsBayesianGameData (Fin 2) ℕ (fun _ => Bool) (fun _ => ℕ) emailSignal prior
      pref := fun h =>
  have : Finite ℕ := h.2.1
  not_finite ℕ

/-! ### The electronic mail game as a Bayesian game -/

/-- The parameters of the electronic mail game: `0 < p < 1/2` (Figure 81.1 states only
`p < 1/2`), `0 < ε < 1` (the book states `ε > 0`), and `L > M > 1`. -/
structure EmailParams where
  /-- The probability `p` of the game `G_b`. -/
  p : ℝ
  /-- The probability `ε` that a message is lost. -/
  ε : ℝ
  /-- The payoff `M`. -/
  M : ℝ
  /-- The loss `L`. -/
  L : ℝ
  p_pos : 0 < p
  p_lt : p < 1 / 2
  ε_pos : 0 < ε
  ε_lt : ε < 1
  one_lt_M : 1 < M
  M_lt_L : M < L

/-- A concrete instance: `p = 1/4`, `ε = 1/10`, `M = 2`, `L = 3`. -/
noncomputable def emailParamsExample : EmailParams :=
  ⟨1 / 4, 1 / 10, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

namespace EmailParams

variable (P : EmailParams)

/-- The common prior of the electronic mail game. -/
noncomputable def prior : PMF ℕ :=
  emailPriorPMF P.p P.ε P.p_pos.le (by linarith [P.p_lt]) P.ε_pos P.ε_lt.le

theorem prior_toReal (n : ℕ) : (P.prior n).toReal = emailPriorR P.p P.ε n :=
  ENNReal.toReal_ofReal (emailPriorR_nonneg P.p_pos.le (by linarith [P.p_lt]) P.ε_pos.le
    P.ε_lt.le n)

theorem priorR_pos (n : ℕ) : 0 < emailPriorR P.p P.ε n := by
  unfold emailPriorR
  split_ifs
  · linarith [P.p_lt]
  · exact mul_pos (mul_pos P.p_pos P.ε_pos) (pow_pos (by linarith [P.ε_lt]) _)

/-- Every type has positive prior probability (Definition 25.1). -/
theorem prior_pos (i : Fin 2) (t : ℕ) : 0 < P.prior.toOuterMeasure (emailSignal i ⁻¹' {t}) :=
  ((claim_5_5_k P.p_pos.le (by linarith [P.p_lt]) P.ε_pos P.ε_lt.le).2.mpr
    ⟨P.p_pos, P.ε_lt⟩) i t

end EmailParams

/-- **Claim** (O&R, §5.5, p. 83). The *electronic mail game*: states `ℕ` (the state `n` is
`emailState n = (Q₁, Q₂)`), types `ℕ` (the number on the screen), signals `τᵢ(Q₁, Q₂) = Qᵢ`,
the common prior `p(0, 0) = 1 - p`, `p(n) = pε(1 - ε)^{n-1}`, and in each state the payoffs of
the game `G(Q₁, Q₂)`, compared by expected payoff. -/
noncomputable def emailGame (P : EmailParams) :
    StrategicGames.BayesianGame (Fin 2) ℕ (fun _ => Bool) fun _ => ℕ :=
  StrategicGames.BayesianGame.ofExpectedPayoff emailSignal (fun _ => P.prior) P.prior_pos
    fun i x => emailOwn P.M P.L (emailGameIndex x.2) (x.1 i) (x.1 (1 - i))

/-- The unnormalised expected payoff of type `(i, t)` under the profile `b`:
`Σ_{n : τᵢ(n) = t} p(n) uᵢ(b(τ(n)), n)`. -/
noncomputable def emailS (P : EmailParams) (i : Fin 2) (t : ℕ)
    (b : (k : Σ _ : Fin 2, ℕ) → Bool) : ℝ :=
  ∑' n, (if emailSignal i n = t then emailPriorR P.p P.ε n *
    emailOwn P.M P.L (emailGameIndex n) (b ⟨i, emailSignal i n⟩)
      (b ⟨1 - i, emailSignal (1 - i) n⟩) else 0)

/-- Equilibrium of the electronic mail game: no type gains by a deviation, gains measured by
the unnormalised expected payoff `emailS`. -/
theorem emailGame_isNashEquilibrium_iff (P : EmailParams) (a : (k : Σ _ : Fin 2, ℕ) → Bool) :
    (emailGame P).IsNashEquilibrium a ↔
      ∀ i t (b : (k : Σ _ : Fin 2, ℕ) → Bool), (∀ k, k ≠ ⟨i, t⟩ → b k = a k) →
        emailS P i t b ≤ emailS P i t a := by
  unfold emailGame
  rw [ofExpectedPayoff_isNashEquilibrium_iff]
  simp only [EmailParams.prior_toReal]
  rfl

theorem emailS_zero_zero (P : EmailParams) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 0 0 b = (1 - P.p) * emailOwn P.M P.L false (b ⟨0, 0⟩) (b ⟨1, 0⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_zero_zero, Finset.sum_singleton]
  rfl

theorem emailS_zero_succ (P : EmailParams) (q : ℕ) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 0 (q + 1) b =
      P.p * P.ε * (1 - P.ε) ^ (2 * q) *
          emailOwn P.M P.L true (b ⟨0, q + 1⟩) (b ⟨1, q⟩) +
        P.p * P.ε * (1 - P.ε) ^ (2 * q + 1) *
          emailOwn P.M P.L true (b ⟨0, q + 1⟩) (b ⟨1, q + 1⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_zero_succ, Finset.sum_pair (by omega),
    (emailPriorR_book P.p P.ε q).2.2.2.1, (emailPriorR_book P.p P.ε q).2.2.2.2.2,
    emailGameIndex_of_ne (by omega), emailGameIndex_of_ne (by omega)]
  have h1 : emailSignal 0 (2 * q + 1) = q + 1 := by simp only [emailSignal_zero]; omega
  have h2 : emailSignal (1 - 0) (2 * q + 1) = q := by
    simp only [sub_zero, emailSignal_one]; omega
  have h3 : emailSignal 0 (2 * q + 2) = q + 1 := by simp only [emailSignal_zero]; omega
  have h4 : emailSignal (1 - 0) (2 * q + 2) = q + 1 := by
    simp only [sub_zero, emailSignal_one]; omega
  rw [h1, h2, h3, h4]
  rfl

theorem emailS_one_zero (P : EmailParams) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 1 0 b = (1 - P.p) * emailOwn P.M P.L false (b ⟨1, 0⟩) (b ⟨0, 0⟩) +
      P.p * P.ε * emailOwn P.M P.L true (b ⟨1, 0⟩) (b ⟨0, 1⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_one, Finset.sum_pair (by omega)]
  have h1 : emailPriorR P.p P.ε (2 * 0 + 1) = P.p * P.ε := by
    rw [emailPriorR_of_ne _ _ (by omega)]
    simp
  have h2 : emailGameIndex (2 * 0 + 1) = true := emailGameIndex_of_ne (by omega)
  rw [h1, h2]
  rfl

theorem emailS_one_succ (P : EmailParams) (q : ℕ) (b : (k : Σ _ : Fin 2, ℕ) → Bool) :
    emailS P 1 (q + 1) b =
      P.p * P.ε * (1 - P.ε) ^ (2 * q + 1) *
          emailOwn P.M P.L true (b ⟨1, q + 1⟩) (b ⟨0, q + 1⟩) +
        P.p * P.ε * (1 - P.ε) ^ (2 * q + 2) *
          emailOwn P.M P.L true (b ⟨1, q + 1⟩) (b ⟨0, q + 2⟩) := by
  rw [emailS, email_tsum_ite_eq, emailCell_one, Finset.sum_pair (by omega),
    emailGameIndex_of_ne (by omega), emailGameIndex_of_ne (by omega),
    emailPriorR_of_ne _ _ (by omega), emailPriorR_of_ne _ _ (by omega)]
  have h1 : emailSignal 1 (2 * (q + 1)) = q + 1 := by simp only [emailSignal_one]; omega
  have h2 : emailSignal (1 - 1) (2 * (q + 1)) = q + 1 := by
    simp only [sub_self, emailSignal_zero]; omega
  have h3 : emailSignal 1 (2 * (q + 1) + 1) = q + 1 := by simp only [emailSignal_one]; omega
  have h4 : emailSignal (1 - 1) (2 * (q + 1) + 1) = q + 2 := by
    simp only [sub_self, emailSignal_zero]; omega
  have h5 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  have h6 : 2 * (q + 1) + 1 - 1 = 2 * q + 2 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  rfl

/-! ### Proposition 83.1 -/

/-- The key step of the proof of Proposition 83.1 (O&R, p. 84): a type of either player with
signal `q ≥ 1` (game `G_b`) puts weight `c` on the state in which the partner chooses `A` and
`c(1 - ε)` on the other; then `B` is strictly worse than `A`, whatever the partner does in the
other state. -/
theorem email_key_step {M L c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 1 < M)
    (hML : M < L) (y : Bool) :
    c * emailOwn M L true true false + c * (1 - ε) * emailOwn M L true true y <
      c * emailOwn M L true false false + c * (1 - ε) * emailOwn M L true false y := by
  have hc1 : 0 < c * (1 - ε) := mul_pos hc (by linarith)
  have h1 : (1 - ε) * (M - 1) < L := by nlinarith [mul_pos hε0 (sub_pos.2 hM)]
  have h2 := mul_lt_mul_of_pos_left h1 hc
  have key : c * (1 - ε) * M < c * L + c * (1 - ε) := by nlinarith
  cases y <;> simp only [emailOwn] <;> nlinarith

/-- The base step for player 2 (O&R, p. 83): with no message, player 2 puts weight `1 - p` on
`(0, 0)` (where player 1 chooses `A`) and `pε` on `(1, 0)`; since `p < 1/2`, `B` is strictly
worse than `A`: `(1 - p)(M + L) > pεM`. -/
theorem email_base_step {M L p ε : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hM : 1 < M) (hML : M < L) (y : Bool) :
    (1 - p) * emailOwn M L false true false + p * ε * emailOwn M L true true y <
      (1 - p) * emailOwn M L false false false + p * ε * emailOwn M L true false y := by
  have hpe : 0 < p * ε := mul_pos hp0 hε0
  have hpe1 : p * ε < 1 - p := by nlinarith
  have k1 : p * ε * M < (1 - p) * M := by nlinarith
  have k2 : 0 < (1 - p) * L := mul_pos (by linarith) (by linarith)
  cases y <;> simp only [emailOwn] <;> nlinarith

/-- The weights `pε(1 - ε)^k` are positive. -/
theorem EmailParams.weight_pos (P : EmailParams) (k : ℕ) : 0 < P.p * P.ε * (1 - P.ε) ^ k :=
  mul_pos (mul_pos P.p_pos P.ε_pos) (pow_pos (by linarith [P.ε_lt]) _)

theorem email_sigma_ne {i j : Fin 2} (h : i ≠ j) (s t : ℕ) :
    (⟨i, s⟩ : Σ _ : Fin 2, ℕ) ≠ ⟨j, t⟩ :=
  fun e => h (congrArg Sigma.fst e)

/-- **Proposition 83.1** (O&R, p. 83), uniqueness: in every Nash equilibrium of the electronic
mail game both players choose `A` after every signal. The proof is the book's induction (here on
the signal `q`: first player 1 with `q`, using player 2 with `q - 1`, then player 2 with `q`). -/
theorem proposition_83_1_unique (P : EmailParams) (a : (k : Σ _ : Fin 2, ℕ) → Bool)
    (h : (emailGame P).IsNashEquilibrium a) : ∀ k, a k = false := by
  classical
  have hNE := (emailGame_isNashEquilibrium_iff P a).mp h
  have dev : ∀ (k : Σ _ : Fin 2, ℕ) (x : Bool), ∀ k', k' ≠ k → Function.update a k x k' = a k' :=
    fun k x k' hk' => Function.update_of_ne hk' _ _
  have hM := P.one_lt_M
  have hML := P.M_lt_L
  have h00 : a ⟨0, 0⟩ = false := by
    have e := hNE 0 0 _ (dev ⟨0, 0⟩ false)
    rw [emailS_zero_zero, emailS_zero_zero, Function.update_self,
      Function.update_of_ne (email_sigma_ne (by decide) 0 0)] at e
    cases hx : a ⟨0, 0⟩
    · rfl
    · rw [hx] at e
      have h1p : 0 < 1 - P.p := by linarith [P.p_lt]
      generalize a ⟨1, 0⟩ = y at e
      cases y <;> simp only [emailOwn] at e <;> nlinarith
  have h10 : a ⟨1, 0⟩ = false := by
    have e := hNE 1 0 _ (dev ⟨1, 0⟩ false)
    rw [emailS_one_zero, emailS_one_zero, Function.update_self,
      Function.update_of_ne (email_sigma_ne (by decide) 0 0),
      Function.update_of_ne (email_sigma_ne (by decide) 1 0), h00] at e
    cases hx : a ⟨1, 0⟩
    · rfl
    · rw [hx] at e
      exact absurd e (not_le.mpr (email_base_step P.p_pos P.p_lt P.ε_pos P.ε_lt hM hML _))
  have step : ∀ q, a ⟨0, q⟩ = false ∧ a ⟨1, q⟩ = false := by
    intro q
    induction q with
    | zero => exact ⟨h00, h10⟩
    | succ q ih =>
      have h0 : a ⟨0, q + 1⟩ = false := by
        have e := hNE 0 (q + 1) _ (dev ⟨0, q + 1⟩ false)
        rw [emailS_zero_succ, emailS_zero_succ, Function.update_self,
          Function.update_of_ne (email_sigma_ne (by decide) q (q + 1)),
          Function.update_of_ne (email_sigma_ne (by decide) (q + 1) (q + 1)), ih.2,
          pow_succ, ← mul_assoc] at e
        cases hx : a ⟨0, q + 1⟩
        · rfl
        · rw [hx] at e
          exact absurd e (not_le.mpr (email_key_step (P.weight_pos (2 * q)) P.ε_pos P.ε_lt
            hM hML _))
      refine ⟨h0, ?_⟩
      have e := hNE 1 (q + 1) _ (dev ⟨1, q + 1⟩ false)
      rw [emailS_one_succ, emailS_one_succ, Function.update_self,
        Function.update_of_ne (email_sigma_ne (by decide) (q + 1) (q + 1)),
        Function.update_of_ne (email_sigma_ne (by decide) (q + 2) (q + 1)), h0,
        show 2 * q + 2 = 2 * q + 1 + 1 by omega, pow_succ (1 - P.ε) (2 * q + 1),
        ← mul_assoc] at e
      cases hx : a ⟨1, q + 1⟩
      · rfl
      · rw [hx] at e
        exact absurd e (not_le.mpr (email_key_step (P.weight_pos (2 * q + 1)) P.ε_pos P.ε_lt
          hM hML _))
  rintro ⟨i, q⟩
  fin_cases i
  · exact (step q).1
  · exact (step q).2

/-- **Proposition 83.1** (O&R, p. 83), existence (not checked in the book's proof): the profile
in which both players always choose `A` is a Nash equilibrium of the electronic mail game. -/
theorem proposition_83_1_exists (P : EmailParams) :
    (emailGame P).IsNashEquilibrium (fun _ : Σ _ : Fin 2, ℕ => false) := by
  rw [emailGame_isNashEquilibrium_iff]
  have hM := P.one_lt_M
  have hML := P.M_lt_L
  have h1p : 0 < 1 - P.p := by linarith [P.p_lt]
  have hpe : 0 < P.p * P.ε := mul_pos P.p_pos P.ε_pos
  intro i t b hb
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · cases t with
    | zero =>
      rw [emailS_zero_zero, emailS_zero_zero, hb ⟨1, 0⟩ (email_sigma_ne (by decide) 0 0)]
      generalize b ⟨0, 0⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith
    | succ q =>
      rw [emailS_zero_succ, emailS_zero_succ, hb ⟨1, q⟩ (email_sigma_ne (by decide) q (q + 1)),
        hb ⟨1, q + 1⟩ (email_sigma_ne (by decide) (q + 1) (q + 1))]
      have w1 := P.weight_pos (2 * q)
      have w2 := P.weight_pos (2 * q + 1)
      generalize b ⟨0, q + 1⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith
  · cases t with
    | zero =>
      rw [emailS_one_zero, emailS_one_zero, hb ⟨0, 0⟩ (email_sigma_ne (by decide) 0 0),
        hb ⟨0, 1⟩ (email_sigma_ne (by decide) 1 0)]
      generalize b ⟨1, 0⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith
    | succ q =>
      rw [emailS_one_succ, emailS_one_succ,
        hb ⟨0, q + 1⟩ (email_sigma_ne (by decide) (q + 1) (q + 1)),
        hb ⟨0, q + 2⟩ (email_sigma_ne (by decide) (q + 2) (q + 1))]
      have w1 := P.weight_pos (2 * q + 1)
      have w2 := P.weight_pos (2 * q + 2)
      generalize b ⟨1, q + 1⟩ = x
      cases x <;> simp only [emailOwn] <;> nlinarith

/-- **Proposition 83.1** (O&R, p. 83). The electronic mail game has a unique Nash equilibrium,
in which both players always choose `A`: a profile is an equilibrium iff every type chooses
`A`. -/
theorem proposition_83_1 (P : EmailParams) :
    (∀ a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame P).IsNashEquilibrium a ↔ ∀ k, a k = false) ∧
    ∃! a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame P).IsNashEquilibrium a := by
  have hiff : ∀ a : (k : Σ _ : Fin 2, ℕ) → Bool,
      (emailGame P).IsNashEquilibrium a ↔ ∀ k, a k = false := by
    intro a
    refine ⟨proposition_83_1_unique P a, fun h => ?_⟩
    have ha : a = fun _ => false := funext h
    rw [ha]
    exact proposition_83_1_exists P
  exact ⟨hiff, ⟨fun _ => false, proposition_83_1_exists P, fun a h => funext ((hiff a).mp h)⟩⟩

/-- Proposition 83.1 for the concrete parameters `p = 1/4`, `ε = 1/10`, `M = 2`, `L = 3`. -/
theorem proposition_83_1_instance :
    ∃! a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame emailParamsExample).IsNashEquilibrium a :=
  (proposition_83_1 emailParamsExample).2

/-! ### Knowledge in the electronic mail game (claims 5.5 (f)-(i)) -/

/-- The information functions of the two players: `Pᵢ(ω) = τᵢ⁻¹(τᵢ(ω))`. -/
def emailInfo (i : Fin 2) : ℕ → Set ℕ :=
  infoOfSignal (emailSignal i)

/-- The event "the game is `G_b`": `{(Q₁, Q₂) : Q₁ + Q₂ ≥ 1}`. -/
def emailEb : Set ℕ :=
  {n | n ≠ 0}

/-- The event `{(Q₁, Q₂) : Q₁ + Q₂ ≥ m}`. -/
def emailUp (m : ℕ) : Set ℕ :=
  {n | m ≤ n}

theorem emailEb_eq : emailEb = emailUp 1 := by
  ext n
  simp only [emailEb, emailUp, Set.mem_ofPred_eq]
  omega

/-- **Claim** (O&R, §5.5, p. 82). The information functions are partitional and are those of
the book: `P₁(0, 0) = {(0, 0)}`, `P₁(q, q) = P₁(q, q - 1) = {(q, q), (q, q - 1)}` for `q ≥ 1`,
`P₂(q, q) = P₂(q + 1, q) = {(q, q), (q + 1, q)}`. (The book prints `Pᵢ` only at the states
`(q, q)`; the values at `(q + 1, q)` follow from the signals.) -/
theorem claim_5_5_f (q : ℕ) :
    (∀ i, IsPartitional (emailInfo i)) ∧
    emailInfo 0 0 = {0} ∧
    emailInfo 0 (2 * q + 2) = {2 * q + 1, 2 * q + 2} ∧
    emailInfo 0 (2 * q + 1) = emailInfo 0 (2 * q + 2) ∧
    emailInfo 1 (2 * q) = {2 * q, 2 * q + 1} ∧
    emailInfo 1 (2 * q + 1) = emailInfo 1 (2 * q) ∧
    emailState '' emailInfo 0 (2 * q + 2) = {(q + 1, q), (q + 1, q + 1)} ∧
    emailState '' emailInfo 1 (2 * q) = {(q, q), (q + 1, q)} := by
  have h0 : emailInfo 0 (2 * q + 2) = {2 * q + 1, 2 * q + 2} := by
    ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  have h1 : emailInfo 1 (2 * q) = {2 * q, 2 * q + 1} := by
    ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  refine ⟨fun i => (isPartitional_infoOfSignal _).1, ?_, h0, ?_, h1, ?_, ?_, ?_⟩
  · ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero, Set.mem_singleton_iff]
    omega
  · ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero]
    omega
  · ext n
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one]
    omega
  · rw [h0, Set.image_insert_eq, Set.image_singleton, emailState_odd, emailState_even_succ]
  · rw [h1, Set.image_insert_eq, Set.image_singleton, emailState_even, emailState_odd]

/-- **Claim** (O&R, §5.5, p. 82). Player 1 knows the game in every state; player 2 knows it
exactly in the states other than `(0, 0)` and `(1, 0)`. -/
theorem claim_5_5_g :
    (∀ n, n ∈ knowledgeFn (emailInfo 0) {m | emailGameIndex m = emailGameIndex n}) ∧
    ∀ n, n ∈ knowledgeFn (emailInfo 1) {m | emailGameIndex m = emailGameIndex n} ↔ 2 ≤ n := by
  refine ⟨fun n m hm => ?_, fun n => ⟨fun h => ?_, fun hn m hm => ?_⟩⟩
  · simp only [emailInfo, mem_infoOfSignal, emailSignal_zero] at hm
    simp only [Set.mem_ofPred_eq, emailGameIndex, decide_eq_decide]
    omega
  · by_contra hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have h1 := h (show 1 ∈ emailInfo 1 0 by
        simp only [emailInfo, mem_infoOfSignal, emailSignal_one])
      simp [emailGameIndex] at h1
    · have h1 := h (show 0 ∈ emailInfo 1 1 by
        simp only [emailInfo, mem_infoOfSignal, emailSignal_one])
      simp [emailGameIndex] at h1
  · simp only [emailInfo, mem_infoOfSignal, emailSignal_one] at hm
    simp only [Set.mem_ofPred_eq, emailGameIndex, decide_eq_decide]
    omega

/-- Player 1's knowledge of `{Q₁ + Q₂ ≥ m}`: it is `{Q₁ + Q₂ ≥ m}` if `m` is `0` or odd, and
`{Q₁ + Q₂ ≥ m + 1}` if `m ≥ 2` is even. -/
theorem email_knows_zero_up (m : ℕ) :
    knowledgeFn (emailInfo 0) (emailUp m) =
      emailUp (m + if m ≠ 0 ∧ m % 2 = 0 then 1 else 0) := by
  ext n
  simp only [mem_knowledgeFn, emailUp, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hmin := h (show (if n = 0 then 0 else 2 * ((n + 1) / 2) - 1) ∈ emailInfo 0 n by
      simp only [emailInfo, mem_infoOfSignal, emailSignal_zero]
      split_ifs <;> omega)
    simp only [Set.mem_ofPred_eq] at hmin
    split_ifs at hmin ⊢ <;> omega
  · intro hn n' hn'
    simp only [emailInfo, mem_infoOfSignal, emailSignal_zero] at hn'
    simp only [Set.mem_ofPred_eq]
    split_ifs at hn <;> omega

/-- Player 2's knowledge of `{Q₁ + Q₂ ≥ m}`: it is `{Q₁ + Q₂ ≥ m}` if `m` is even and
`{Q₁ + Q₂ ≥ m + 1}` if `m` is odd. -/
theorem email_knows_one_up (m : ℕ) :
    knowledgeFn (emailInfo 1) (emailUp m) = emailUp (m + if m % 2 = 1 then 1 else 0) := by
  ext n
  simp only [mem_knowledgeFn, emailUp, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hmin := h (show 2 * (n / 2) ∈ emailInfo 1 n by
      simp only [emailInfo, mem_infoOfSignal, emailSignal_one]
      omega)
    simp only [Set.mem_ofPred_eq] at hmin
    split_ifs <;> omega
  · intro hn n' hn'
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one] at hn'
    simp only [Set.mem_ofPred_eq]
    split_ifs at hn <;> omega

/-- **Claim** (O&R, §5.5, pp. 82-83). In the states `(1, 0)` and `(1, 1)` player 1 knows that the
game is `G_b` but does not know that player 2 knows it; in the states `(1, 1)` and `(2, 1)`
player 2 knows that the game is `G_b` but does not know whether player 1 knows that player 2
knows it (he knows neither that event nor its complement). -/
theorem claim_5_5_h :
    (1 ∈ knowledgeFn (emailInfo 0) emailEb ∧ 2 ∈ knowledgeFn (emailInfo 0) emailEb ∧
      1 ∉ knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb) ∧
      2 ∉ knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb)) ∧
    (2 ∈ knowledgeFn (emailInfo 1) emailEb ∧ 3 ∈ knowledgeFn (emailInfo 1) emailEb ∧
      ∀ n ∈ ({2, 3} : Set ℕ),
        n ∉ knowledgeFn (emailInfo 1)
          (knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb)) ∧
        n ∉ knowledgeFn (emailInfo 1)
          (knowledgeFn (emailInfo 0) (knowledgeFn (emailInfo 1) emailEb))ᶜ) := by
  have e1 : knowledgeFn (emailInfo 0) emailEb = emailUp 1 := by
    rw [emailEb_eq, email_knows_zero_up]
    rfl
  have e2 : knowledgeFn (emailInfo 1) emailEb = emailUp 2 := by
    rw [emailEb_eq, email_knows_one_up]
    rfl
  have e3 : knowledgeFn (emailInfo 0) (emailUp 2) = emailUp 3 := by
    rw [email_knows_zero_up]
    rfl
  have e4 : knowledgeFn (emailInfo 1) (emailUp 3) = emailUp 4 := by
    rw [email_knows_one_up]
    rfl
  rw [e1, e2, e3, e4]
  refine ⟨⟨by simp [emailUp], by simp [emailUp], by simp [emailUp], by simp [emailUp]⟩,
    by simp [emailUp], by simp [emailUp], ?_⟩
  intro n hn
  have h23 : n = 2 ∨ n = 3 := hn
  refine ⟨by rcases h23 with rfl | rfl <;> simp [emailUp], fun h => ?_⟩
  have h3 : 3 ∈ emailInfo 1 n := by
    simp only [emailInfo, mem_infoOfSignal, emailSignal_one]
    omega
  have := h h3
  simp [emailUp] at this

/-- Every knowledge operator raises the threshold of `{Q₁ + Q₂ ≥ m}` by at most one. -/
theorem email_up_succ_subset_knows (i : Fin 2) (m : ℕ) :
    emailUp (m + 1) ⊆ knowledgeFn (emailInfo i) (emailUp m) := by
  intro n hn
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [email_knows_zero_up]
    simp only [emailUp, Set.mem_ofPred_eq] at hn ⊢
    split_ifs <;> omega
  · rw [email_knows_one_up]
    simp only [emailUp, Set.mem_ofPred_eq] at hn ⊢
    split_ifs <;> omega

/-- The only self-evident events of the electronic mail game are `∅` and `Ω`: the cells chain
`(0,0)–(1,0)–(1,1)–(2,1)–…`. -/
theorem email_isSelfEvident_iff (F : Set ℕ) :
    IsSelfEvident emailInfo F ↔ F = ∅ ∨ F = Set.univ := by
  constructor
  · intro hF
    have hstep : ∀ n, n ∈ F ↔ n + 1 ∈ F := by
      intro n
      obtain ⟨i, hi⟩ : ∃ i, emailSignal i (n + 1) = emailSignal i n := by
        by_cases h : n % 2 = 0
        · exact ⟨1, by simp only [emailSignal_one]; omega⟩
        · exact ⟨0, by simp only [emailSignal_zero]; omega⟩
      constructor
      · intro hn
        exact hF i n hn (show n + 1 ∈ emailInfo i n from hi)
      · intro hn
        exact hF i (n + 1) hn (show n ∈ emailInfo i (n + 1) from hi.symm)
    have hall : ∀ n, n ∈ F ↔ 0 ∈ F := by
      intro n
      induction n with
      | zero => exact Iff.rfl
      | succ n ih => exact (hstep n).symm.trans ih
    by_cases h0 : 0 ∈ F
    · exact Or.inr (Set.eq_univ_of_forall fun n => (hall n).mpr h0)
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun n hn => h0 ((hall n).mp hn))
  · rintro (rfl | rfl)
    · exact isSelfEvident_empty _
    · exact isSelfEvident_univ _

/-- **Claim** (O&R, §5.5, p. 83). The larger `Q₁ + Q₂`, the more statements "player `i` knows
that player `j` knows that … the game is `G_b`" are true: in the state with index `n` every such
statement with fewer than `n` knowledge operators holds, and some statement with `n` operators
fails; yet in no state is it common knowledge that the game is `G_b` (Definition 73.2, and
equivalently Definition 73.1), because the only self-evident events are `∅` and `Ω`. -/
theorem claim_5_5_i :
    (∀ (l : List (Fin 2)) n, l.length < n → n ∈ knowsIter emailInfo l emailEb) ∧
    (∀ n, ∃ l : List (Fin 2), l.length = n ∧ knowsIter emailInfo l emailEb = emailUp (n + 1) ∧
      n ∉ knowsIter emailInfo l emailEb) ∧
    (∀ F, IsSelfEvident emailInfo F ↔ F = ∅ ∨ F = Set.univ) ∧
    (∀ n, ¬IsCommonKnowledge emailInfo emailEb n) ∧
    ∀ n, ¬IsCommonKnowledgeAlt (knowledgeFn (emailInfo 0)) (knowledgeFn (emailInfo 1))
      emailEb n := by
  have hlow : ∀ l : List (Fin 2), emailUp (l.length + 1) ⊆ knowsIter emailInfo l emailEb := by
    intro l
    induction l with
    | nil => exact emailEb_eq.symm.subset
    | cons i l ih =>
      rw [knowsIter_cons, List.length_cons]
      exact (email_up_succ_subset_knows i _).trans (knowledgeFn_mono _ ih)
  have hnoCK : ∀ n, ¬IsCommonKnowledge emailInfo emailEb n := by
    rintro n ⟨F, hF, hn, hFE⟩
    rcases (email_isSelfEvident_iff F).mp hF with rfl | rfl
    · exact hn
    · exact hFE (Set.mem_univ 0) rfl
  refine ⟨fun l n hn => hlow l (by simp only [emailUp, Set.mem_ofPred_eq]; omega), ?_,
    email_isSelfEvident_iff, hnoCK, fun n h => hnoCK n ?_⟩
  · intro n
    have hex : ∃ l : List (Fin 2), l.length = n ∧
        knowsIter emailInfo l emailEb = emailUp (n + 1) := by
      induction n with
      | zero => exact ⟨[], rfl, emailEb_eq⟩
      | succ n ih =>
        obtain ⟨l, hl, he⟩ := ih
        by_cases hpar : (n + 1) % 2 = 1
        · refine ⟨1 :: l, by rw [List.length_cons, hl], ?_⟩
          rw [knowsIter_cons, he, email_knows_one_up]
          simp only [hpar, ↓reduceIte]
        · refine ⟨0 :: l, by rw [List.length_cons, hl], ?_⟩
          rw [knowsIter_cons, he, email_knows_zero_up]
          have hc : (n + 1 ≠ 0 ∧ (n + 1) % 2 = 0) := ⟨by omega, by omega⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    obtain ⟨l, hl, he⟩ := hex
    refine ⟨l, hl, he, ?_⟩
    rw [he]
    simp [emailUp]
  · have hP : emailInfo = ![emailInfo 0, emailInfo 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hP]
    exact (proposition_74_2_general ((claim_5_5_f 0).1 0) ((claim_5_5_f 0).1 1) emailEb n).mp h

/-! ### Posteriors (claim 5.5 (l)) and the paradox (claim 5.5 (m)) -/

/-- The posterior of type `(i, t)` in the electronic mail game: `p(n)` divided by the prior
probability of the cell `τᵢ⁻¹(t)`. -/
theorem emailGame_posterior_toReal (P : EmailParams) {i : Fin 2} {t n : ℕ}
    (h : emailSignal i n = t) :
    ((emailGame P).posterior i t n).toReal =
      emailPriorR P.p P.ε n / ∑ m ∈ emailCell i t, emailPriorR P.p P.ε m := by
  rw [(emailGame P).posterior_apply_of_eq h, ENNReal.toReal_div]
  have h1 : ((emailGame P).prior i n).toReal = emailPriorR P.p P.ε n := P.prior_toReal n
  have h2 : (emailGame P).typeProb i t =
      ENNReal.ofReal (∑ m ∈ emailCell i t, emailPriorR P.p P.ε m) := by
    change P.prior.toOuterMeasure (emailSignal i ⁻¹' {t}) = _
    rw [emailSignal_preimage]
    exact emailRealPMF_toOuterMeasure_finset (emailPriorR P.p P.ε)
      (emailPriorR_nonneg P.p_pos.le (by linarith [P.p_lt]) P.ε_pos.le P.ε_lt.le)
      (emailPriorR_hasSum P.p P.ε_pos P.ε_lt.le) _
  rw [h1, h2, ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ => (P.priorR_pos m).le)]

/-- **Claim** (O&R, §5.5, p. 84, proof of Proposition 83.1). Player 1 with signal `q ≥ 1`
assigns probability `z = ε/[ε + (1 - ε)ε] = 1/(2 - ε) > 1/2` to `Q₂ = q - 1` (her last message
was lost); player 2 with signal `q ≥ 1` assigns `1/(2 - ε)` to `Q₁ = q`; player 2 with signal
`0` assigns `(1 - p)/[(1 - p) + pε]` to the state `(0, 0)`. -/
theorem claim_5_5_l (P : EmailParams) (q : ℕ) :
    ((emailGame P).posterior 0 (q + 1) (2 * q + 1)).toReal = 1 / (2 - P.ε) ∧
    1 / (2 - P.ε) = P.ε / (P.ε + (1 - P.ε) * P.ε) ∧
    1 / 2 < 1 / (2 - P.ε) ∧
    ((emailGame P).posterior 1 (q + 1) (2 * q + 2)).toReal = 1 / (2 - P.ε) ∧
    ((emailGame P).posterior 1 0 0).toReal = (1 - P.p) / ((1 - P.p) + P.p * P.ε) := by
  have hε0 := P.ε_pos
  have hε1 := P.ε_lt
  have h2ε : 0 < 2 - P.ε := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [emailGame_posterior_toReal P (by simp only [emailSignal_zero]; omega),
      emailCell_zero_succ, Finset.sum_pair (by omega), (emailPriorR_book P.p P.ε q).2.2.2.1,
      (emailPriorR_book P.p P.ε q).2.2.2.2.2, pow_succ]
    have hc := P.weight_pos (2 * q)
    rw [div_eq_div_iff (by nlinarith) h2ε.ne']
    ring
  · rw [div_eq_div_iff h2ε.ne' (by nlinarith)]
    ring
  · rw [div_lt_div_iff₀ (by norm_num) h2ε]
    linarith
  · rw [show 2 * q + 2 = 2 * (q + 1) by ring,
      emailGame_posterior_toReal P (by simp only [emailSignal_one]; omega),
      emailCell_one, Finset.sum_pair (by omega), emailPriorR_of_ne _ _ (by omega),
      emailPriorR_of_ne _ _ (by omega), show 2 * (q + 1) - 1 = 2 * q + 1 by omega,
      show 2 * (q + 1) + 1 - 1 = 2 * q + 1 + 1 by omega, pow_succ (1 - P.ε) (2 * q + 1)]
    have hc := P.weight_pos (2 * q + 1)
    rw [div_eq_div_iff (by nlinarith) h2ε.ne']
    ring
  · rw [emailGame_posterior_toReal P (by simp only [emailSignal_one]),
      emailCell_one, Finset.sum_pair (by omega)]
    have h1 : emailPriorR P.p P.ε (2 * 0 + 1) = P.p * P.ε := by
      rw [emailPriorR_of_ne _ _ (by omega)]
      simp
    rw [h1]
    rfl

/-- The ex-ante expected payoff `Σₙ p(n) uᵢ(b(τ(n)), n)` of player `i` under the profile `b`. -/
noncomputable def emailExAnte (P : EmailParams) (b : (k : Σ _ : Fin 2, ℕ) → Bool) (i : Fin 2) :
    ℝ :=
  ∑' n, emailPriorR P.p P.ε n *
    emailOwn P.M P.L (emailGameIndex n) (b ⟨i, emailSignal i n⟩) (b ⟨1 - i, emailSignal (1 - i) n⟩)

/-- **Claim** (O&R, §5.5, p. 84). Even if both players know that the game is `G_b` (in every
state `(Q₁, Q₂)` with `Q₁ + Q₂ ≥ 2`) and however small the loss probability `ε` is, the unique
equilibrium has both players choose `A` after every signal, as in the absence of the electronic
mail system: each player's ex-ante payoff is `(1 - p)M`, the payoff without communication
(claim 5.5 (c)), not the payoff `M` of full communication (claim 5.5 (d)). -/
theorem claim_5_5_m (P : EmailParams) :
    (∀ n, 2 ≤ n → n ∈ knowledgeFn (emailInfo 0) emailEb ∧ n ∈ knowledgeFn (emailInfo 1) emailEb) ∧
    (∀ a : (k : Σ _ : Fin 2, ℕ) → Bool, (emailGame P).IsNashEquilibrium a ↔ ∀ k, a k = false) ∧
    (∀ i, emailExAnte P (fun _ => false) i = (1 - P.p) * P.M) ∧
    ∀ i, twoStateExAnte P.M P.L P.p noCommInfo (fun _ => false) i = (1 - P.p) * P.M := by
  refine ⟨fun n hn => ⟨?_, ?_⟩, (proposition_83_1 P).1, fun i => ?_, fun i =>
    (claim_5_5_c P.one_lt_M P.M_lt_L P.p_pos P.p_lt).2 i⟩
  · rw [emailEb_eq, email_knows_zero_up]
    simp only [emailUp, Set.mem_ofPred_eq]
    split_ifs <;> omega
  · rw [emailEb_eq, email_knows_one_up]
    simp only [emailUp, Set.mem_ofPred_eq]
    split_ifs <;> omega
  · rw [emailExAnte, tsum_eq_single 0 fun n hn => ?_]
    · rfl
    · rw [emailGameIndex_of_ne hn]
      simp only [emailOwn, mul_zero]

end OR.KnowledgeEquilibrium

set_option linter.style.longLine false
#print axioms OR.KnowledgeEquilibrium.IsInfoFn
#print axioms OR.KnowledgeEquilibrium.definition_68_1
#print axioms OR.KnowledgeEquilibrium.InfoP1
#print axioms OR.KnowledgeEquilibrium.InfoP2
#print axioms OR.KnowledgeEquilibrium.claim_5_1_c
#print axioms OR.KnowledgeEquilibrium.InfoP1.isInfoFn
#print axioms OR.KnowledgeEquilibrium.IsPartitional
#print axioms OR.KnowledgeEquilibrium.definition_68_2
#print axioms OR.KnowledgeEquilibrium.isPartitional_iff
#print axioms OR.KnowledgeEquilibrium.lemma_68_3
#print axioms OR.KnowledgeEquilibrium.IsPartitional.p1
#print axioms OR.KnowledgeEquilibrium.IsPartitional.p2
#print axioms OR.KnowledgeEquilibrium.IsPartitional.isInfoFn
#print axioms OR.KnowledgeEquilibrium.IsPartitional.of_p1_p2
#print axioms OR.KnowledgeEquilibrium.IsPartitional.mem_self
#print axioms OR.KnowledgeEquilibrium.IsPartitional.eq_of_mem
#print axioms OR.KnowledgeEquilibrium.IsPartitional.eq_iff_mem
#print axioms OR.KnowledgeEquilibrium.IsPartitional.mem_comm
#print axioms OR.KnowledgeEquilibrium.IsPartitional.eq_or_disjoint
#print axioms OR.KnowledgeEquilibrium.infoOfSetoid
#print axioms OR.KnowledgeEquilibrium.mem_infoOfSetoid
#print axioms OR.KnowledgeEquilibrium.isPartitional_infoOfSetoid
#print axioms OR.KnowledgeEquilibrium.setoidOfInfo
#print axioms OR.KnowledgeEquilibrium.setoidOfInfo_apply
#print axioms OR.KnowledgeEquilibrium.partitionalEquivSetoid
#print axioms OR.KnowledgeEquilibrium.claim_5_1_f
#print axioms OR.KnowledgeEquilibrium.isPartitional_iff_exists_setoid
#print axioms OR.KnowledgeEquilibrium.isPartitionOf_range
#print axioms OR.KnowledgeEquilibrium.infoOfSignal
#print axioms OR.KnowledgeEquilibrium.mem_infoOfSignal
#print axioms OR.KnowledgeEquilibrium.isPartitional_infoOfSignal
#print axioms OR.KnowledgeEquilibrium.fourDigitInfo
#print axioms OR.KnowledgeEquilibrium.example_68_4
#print axioms OR.KnowledgeEquilibrium.example_68_4_cell
#print axioms OR.KnowledgeEquilibrium.agreeFirst
#print axioms OR.KnowledgeEquilibrium.exercise_69_1_i
#print axioms OR.KnowledgeEquilibrium.exercise_69_1_ii
#print axioms OR.KnowledgeEquilibrium.exercise_69_1_iii
#print axioms OR.KnowledgeEquilibrium.nearbyInfo
#print axioms OR.KnowledgeEquilibrium.exercise_69_2
#print axioms OR.KnowledgeEquilibrium.knowledgeFn
#print axioms OR.KnowledgeEquilibrium.mem_knowledgeFn
#print axioms OR.KnowledgeEquilibrium.claim_5_1_g
#print axioms OR.KnowledgeEquilibrium.KnowledgeK1
#print axioms OR.KnowledgeEquilibrium.KnowledgeK2
#print axioms OR.KnowledgeEquilibrium.KnowledgeK3
#print axioms OR.KnowledgeEquilibrium.KnowledgeK4
#print axioms OR.KnowledgeEquilibrium.KnowledgeK5
#print axioms OR.KnowledgeEquilibrium.KnowledgeK6
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_univ
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_mono
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_inter
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_iInter
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_sInter
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_empty
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_empty_of_isInfoFn
#print axioms OR.KnowledgeEquilibrium.claim_5_1_h
#print axioms OR.KnowledgeEquilibrium.claim_5_1_h_iInter
#print axioms OR.KnowledgeEquilibrium.claim_5_1_j
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_subset
#print axioms OR.KnowledgeEquilibrium.claim_5_1_k
#print axioms OR.KnowledgeEquilibrium.claim_5_1_l_union
#print axioms OR.KnowledgeEquilibrium.knowledgeK5_of_p2
#print axioms OR.KnowledgeEquilibrium.claim_5_1_l
#print axioms OR.KnowledgeEquilibrium.knowledgeK6_of_p2
#print axioms OR.KnowledgeEquilibrium.claim_5_1_m
#print axioms OR.KnowledgeEquilibrium.claim_5_1_n
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_knowledgeFn
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_compl_knowledgeFn
#print axioms OR.KnowledgeEquilibrium.infoOfKnowledge
#print axioms OR.KnowledgeEquilibrium.mem_infoOfKnowledge
#print axioms OR.KnowledgeEquilibrium.claim_5_1_p
#print axioms OR.KnowledgeEquilibrium.claim_5_1_p_empty
#print axioms OR.KnowledgeEquilibrium.exercise_71_1_a
#print axioms OR.KnowledgeEquilibrium.knowledgeFn_infoOfKnowledge
#print axioms OR.KnowledgeEquilibrium.knowledge_mem_sInter_finset
#print axioms OR.KnowledgeEquilibrium.knowledge_mem_infoOfKnowledge
#print axioms OR.KnowledgeEquilibrium.exercise_71_1_b
#print axioms OR.KnowledgeEquilibrium.exercise_71_1_b_of_sInter
#print axioms OR.KnowledgeEquilibrium.cofiniteKnowledge
#print axioms OR.KnowledgeEquilibrium.exercise_71_1_b_printed_false
#print axioms OR.KnowledgeEquilibrium.exercise_71_1_b_isInfoFn_iff
#print axioms OR.KnowledgeEquilibrium.knowsEvent_eq_knowledgeFn
#print axioms OR.KnowledgeEquilibrium.isPartitionalInfo_iff
#print axioms OR.KnowledgeEquilibrium.bayesianGame_knows_iff
#print axioms OR.KnowledgeEquilibrium.IsAct
#print axioms OR.KnowledgeEquilibrium.actValue
#print axioms OR.KnowledgeEquilibrium.IsCoarserInfo
#print axioms OR.KnowledgeEquilibrium.IsBestAct
#print axioms OR.KnowledgeEquilibrium.isAct_of_coarser
#print axioms OR.KnowledgeEquilibrium.exercise_71_2
#print axioms OR.KnowledgeEquilibrium.exists_isBestAct
#print axioms OR.KnowledgeEquilibrium.isCoarserInfo_univ
#print axioms OR.KnowledgeEquilibrium.exercise_71_2_strict
#print axioms OR.KnowledgeEquilibrium.claim_5_1_q
#print axioms OR.KnowledgeEquilibrium.claim_5_1_r
#print axioms OR.KnowledgeEquilibrium.numWhite
#print axioms OR.KnowledgeEquilibrium.numWhite_update
#print axioms OR.KnowledgeEquilibrium.numWhite_update_true
#print axioms OR.KnowledgeEquilibrium.numWhite_update_false
#print axioms OR.KnowledgeEquilibrium.exists_white_of_pos
#print axioms OR.KnowledgeEquilibrium.exists_numWhite_eq
#print axioms OR.KnowledgeEquilibrium.claim_5_1_t
#print axioms OR.KnowledgeEquilibrium.hatInfo
#print axioms OR.KnowledgeEquilibrium.hatKnows
#print axioms OR.KnowledgeEquilibrium.claim_5_1_v
#print axioms OR.KnowledgeEquilibrium.eq_update_of_agree
#print axioms OR.KnowledgeEquilibrium.hatInfo_eq
#print axioms OR.KnowledgeEquilibrium.hatInfo_p2
#print axioms OR.KnowledgeEquilibrium.self_mem_hatInfo
#print axioms OR.KnowledgeEquilibrium.hatInfo_isPartitional
#print axioms OR.KnowledgeEquilibrium.claim_5_1_u
#print axioms OR.KnowledgeEquilibrium.hatKnows_hatInfo_iff
#print axioms OR.KnowledgeEquilibrium.hatInfo_subset_hatKnows_iff
#print axioms OR.KnowledgeEquilibrium.claim_5_1_w
#print axioms OR.KnowledgeEquilibrium.hatRaised
#print axioms OR.KnowledgeEquilibrium.hatRaised_hatInfo
#print axioms OR.KnowledgeEquilibrium.hatInfo_succ
#print axioms OR.KnowledgeEquilibrium.hatProcess
#print axioms OR.KnowledgeEquilibrium.hatProcess_eq
#print axioms OR.KnowledgeEquilibrium.claim_5_1_x
#print axioms OR.KnowledgeEquilibrium.claim_5_1_y
#print axioms OR.KnowledgeEquilibrium.claim_5_1_y_first
#print axioms OR.KnowledgeEquilibrium.IsMutualKnowledge
#print axioms OR.KnowledgeEquilibrium.claim_5_2_a
#print axioms OR.KnowledgeEquilibrium.altKnows
#print axioms OR.KnowledgeEquilibrium.altKnows_zero
#print axioms OR.KnowledgeEquilibrium.altKnows_succ
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledgeAlt
#print axioms OR.KnowledgeEquilibrium.definition_73_1
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledgeAlt.symm
#print axioms OR.KnowledgeEquilibrium.altKnows_eq_apply
#print axioms OR.KnowledgeEquilibrium.altKnows_mono
#print axioms OR.KnowledgeEquilibrium.claim_5_2_d
#print axioms OR.KnowledgeEquilibrium.knowsIter
#print axioms OR.KnowledgeEquilibrium.knowsIter_nil
#print axioms OR.KnowledgeEquilibrium.knowsIter_cons
#print axioms OR.KnowledgeEquilibrium.knowsIter_append
#print axioms OR.KnowledgeEquilibrium.knowsIter_mono
#print axioms OR.KnowledgeEquilibrium.knowsIter_subset
#print axioms OR.KnowledgeEquilibrium.knowsIter_univ
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledgeWords
#print axioms OR.KnowledgeEquilibrium.claim_5_2_b
#print axioms OR.KnowledgeEquilibrium.altKnows_eq_knowsIter
#print axioms OR.KnowledgeEquilibrium.isCommonKnowledgeAlt_of_words
#print axioms OR.KnowledgeEquilibrium.IsSelfEvident
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_two_iff
#print axioms OR.KnowledgeEquilibrium.definition_73_2
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_iff_subset
#print axioms OR.KnowledgeEquilibrium.claim_5_2_c
#print axioms OR.KnowledgeEquilibrium.claim_5_2_c_two
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_univ
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_empty
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_sUnion
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_sInter
#print axioms OR.KnowledgeEquilibrium.IsSelfEvident.inter
#print axioms OR.KnowledgeEquilibrium.IsSelfEvident.subset_knowsIter
#print axioms OR.KnowledgeEquilibrium.IsSelfEvident.knowledgeFn_eq
#print axioms OR.KnowledgeEquilibrium.IsSelfEvident.isCommonKnowledge
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge.mem
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge.mono
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge.inter
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge.knows
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge.of_mem_info
#print axioms OR.KnowledgeEquilibrium.commonKnowledgeSet
#print axioms OR.KnowledgeEquilibrium.mem_commonKnowledgeSet
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_commonKnowledgeSet
#print axioms OR.KnowledgeEquilibrium.commonKnowledgeSet_subset
#print axioms OR.KnowledgeEquilibrium.commonKnowledgeSet_isGreatest
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge.words
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledgeWords.isCommonKnowledge
#print axioms OR.KnowledgeEquilibrium.isCommonKnowledgeWords_iff
#print axioms OR.KnowledgeEquilibrium.IsCommonKnowledge.alt
#print axioms OR.KnowledgeEquilibrium.altKnows_info_subset
#print axioms OR.KnowledgeEquilibrium.proposition_74_2_general
#print axioms OR.KnowledgeEquilibrium.proposition_74_2
#print axioms OR.KnowledgeEquilibrium.isCommonKnowledgeAlt_iff_words
#print axioms OR.KnowledgeEquilibrium.proposition_74_2_not_p1
#print axioms OR.KnowledgeEquilibrium.isSelfEvident_of_knowledgeFn_eq
#print axioms OR.KnowledgeEquilibrium.IsSelfEvident.eq_sUnion
#print axioms OR.KnowledgeEquilibrium.lemma_74_1
#print axioms OR.KnowledgeEquilibrium.example733P₁
#print axioms OR.KnowledgeEquilibrium.example733P₂
#print axioms OR.KnowledgeEquilibrium.example_73_3_partitional
#print axioms OR.KnowledgeEquilibrium.example_73_3_iterates
#print axioms OR.KnowledgeEquilibrium.example_73_3_not_commonKnowledge
#print axioms OR.KnowledgeEquilibrium.example_73_3_no_selfEvident
#print axioms OR.KnowledgeEquilibrium.example_73_3_printed_false
#print axioms OR.KnowledgeEquilibrium.example_73_3_selfEvident
#print axioms OR.KnowledgeEquilibrium.iteratedKnows_eq_knowsIter
#print axioms OR.KnowledgeEquilibrium.isCommonKnowledgeAt_iff_words
#print axioms OR.KnowledgeEquilibrium.isCommonKnowledgeAt_iff
#print axioms OR.KnowledgeEquilibrium.isCommonKnowledgeAt_iff_alt
#print axioms OR.KnowledgeEquilibrium.ckGapInfo
#print axioms OR.KnowledgeEquilibrium.isCommonKnowledgeAlt_gap
#print axioms OR.KnowledgeEquilibrium.claim_5_4_u
#print axioms OR.KnowledgeEquilibrium.claim_5_4_u_alt
#print axioms OR.KnowledgeEquilibrium.claim_5_4_u_or2
#print axioms OR.KnowledgeEquilibrium.priorCondProb
#print axioms OR.KnowledgeEquilibrium.priorCondExp
#print axioms OR.KnowledgeEquilibrium.assignsProb
#print axioms OR.KnowledgeEquilibrium.claim_5_3_d
#print axioms OR.KnowledgeEquilibrium.sum_indicator_eq_finset_sum
#print axioms OR.KnowledgeEquilibrium.priorCondProb_coe
#print axioms OR.KnowledgeEquilibrium.priorCondProb_eq_condProbFin
#print axioms OR.KnowledgeEquilibrium.priorCondProb_eq_condExp
#print axioms OR.KnowledgeEquilibrium.isPartitionalInfo_filter
#print axioms OR.KnowledgeEquilibrium.agreement
#print axioms OR.KnowledgeEquilibrium.proposition_75_1
#print axioms OR.KnowledgeEquilibrium.proposition_75_1_selfEvident
#print axioms OR.KnowledgeEquilibrium.sum_inter_indicator_eq_mul
#print axioms OR.KnowledgeEquilibrium.claim_5_3_e
#print axioms OR.KnowledgeEquilibrium.claim_5_3_e_finset
#print axioms OR.KnowledgeEquilibrium.priorCondExp_eq_sum
#print axioms OR.KnowledgeEquilibrium.priorCondProb_tower
#print axioms OR.KnowledgeEquilibrium.priorCondExp_tower
#print axioms OR.KnowledgeEquilibrium.not_commonKnowledge_condExp_lt
#print axioms OR.KnowledgeEquilibrium.exercise_76_1_b
#print axioms OR.KnowledgeEquilibrium.exercise_76_1_b_alt
#print axioms OR.KnowledgeEquilibrium.exercise_76_2_a
#print axioms OR.KnowledgeEquilibrium.exercise_76_2_a_alt
#print axioms OR.KnowledgeEquilibrium.ex761Signal
#print axioms OR.KnowledgeEquilibrium.ex761Info
#print axioms OR.KnowledgeEquilibrium.ex761Prior
#print axioms OR.KnowledgeEquilibrium.ex761Event
#print axioms OR.KnowledgeEquilibrium.ex761Info_partitional
#print axioms OR.KnowledgeEquilibrium.ex761_post₁
#print axioms OR.KnowledgeEquilibrium.ex761_post₂
#print axioms OR.KnowledgeEquilibrium.exercise_76_1_a
#print axioms OR.KnowledgeEquilibrium.ex762Info₁
#print axioms OR.KnowledgeEquilibrium.ex762Info₂
#print axioms OR.KnowledgeEquilibrium.ex762Lottery
#print axioms OR.KnowledgeEquilibrium.exercise_76_2_b
#print axioms OR.KnowledgeEquilibrium.exercise_76_2_b_two
#print axioms OR.KnowledgeEquilibrium.pmfProb_posterior_eq
#print axioms OR.KnowledgeEquilibrium.claim_5_3_b
#print axioms OR.KnowledgeEquilibrium.claim_2_6_g_carried_i
#print axioms OR.KnowledgeEquilibrium.ex761Signal_pos
#print axioms OR.KnowledgeEquilibrium.ex761Game
#print axioms OR.KnowledgeEquilibrium.ex761Game_posterior
#print axioms OR.KnowledgeEquilibrium.claim_5_3_b_printed_false
#print axioms OR.KnowledgeEquilibrium.claim_2_6_g_carried_ii
#print axioms OR.KnowledgeEquilibrium.constSignal_pos
#print axioms OR.KnowledgeEquilibrium.diffPriorGame
#print axioms OR.KnowledgeEquilibrium.claim_5_3_c
#print axioms OR.KnowledgeEquilibrium.ex761_post_univ
#print axioms OR.KnowledgeEquilibrium.proposition_75_1_instance
#print axioms OR.KnowledgeEquilibrium.claim_5_3_b_instance
#print axioms OR.KnowledgeEquilibrium.EpistemicModel
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.mk
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.info
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.partitional
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.act
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.belief
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.profile
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.profile_apply
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.KnowsOthersActions
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsConsistent
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsRational
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.KnowsOwnAction
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.belief_eq_pure
#print axioms OR.KnowledgeEquilibrium.proposition_77_1
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsRationalPref
#print axioms OR.KnowledgeEquilibrium.proposition_77_1_pref
#print axioms OR.KnowledgeEquilibrium.isRationalPref_ofPayoff_iff
#print axioms OR.KnowledgeEquilibrium.diracModel
#print axioms OR.KnowledgeEquilibrium.diracModel_conditions_iff
#print axioms OR.KnowledgeEquilibrium.soloGame
#print axioms OR.KnowledgeEquilibrium.soloNash
#print axioms OR.KnowledgeEquilibrium.soloGame_nash
#print axioms OR.KnowledgeEquilibrium.proposition_77_1_instance
#print axioms OR.KnowledgeEquilibrium.claim_5_4_s
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.rationalEvent
#print axioms OR.KnowledgeEquilibrium.proposition_80_1_commonKnowledge
#print axioms OR.KnowledgeEquilibrium.fin2_ne_rev
#print axioms OR.KnowledgeEquilibrium.fin2_eq_rev_of_ne
#print axioms OR.KnowledgeEquilibrium.isConsistent_two_iff
#print axioms OR.KnowledgeEquilibrium.proposition_80_1
#print axioms OR.KnowledgeEquilibrium.proposition_80_1_instance
#print axioms OR.KnowledgeEquilibrium.beliefMarginal
#print axioms OR.KnowledgeEquilibrium.sum_pmfToVec_map_mul
#print axioms OR.KnowledgeEquilibrium.expectedPayoff_eq_beliefValue
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.beliefMixedProfile
#print axioms OR.KnowledgeEquilibrium.beliefMixedProfile_rev
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.KnowsBelief
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.KnowsRational
#print axioms OR.KnowledgeEquilibrium.proposition_78_1
#print axioms OR.KnowledgeEquilibrium.proposition_78_1_instance
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsBeliefFromPrior
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsDerivedFromPrior
#print axioms OR.KnowledgeEquilibrium.claim_5_4_i
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsBeliefFromPrior.cell_pos
#print axioms OR.KnowledgeEquilibrium.condPMF
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.ofPrior
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.ofPrior_isDerivedFromPrior
#print axioms OR.KnowledgeEquilibrium.beliefValue_eq_priorCondExp
#print axioms OR.KnowledgeEquilibrium.priorCondExp_congr
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.toCorrelatedStructure
#print axioms OR.KnowledgeEquilibrium.exercise_81_1
#print axioms OR.KnowledgeEquilibrium.claim_5_4_v
#print axioms OR.KnowledgeEquilibrium.unitPrior
#print axioms OR.KnowledgeEquilibrium.exercise_81_1_instance
#print axioms OR.KnowledgeEquilibrium.pmf_ext_toReal
#print axioms OR.KnowledgeEquilibrium.condPMF_map_toReal
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsBeliefFromPrior.eq_condPMF_map
#print axioms OR.KnowledgeEquilibrium.beliefMarginal_toReal_of_prior
#print axioms OR.KnowledgeEquilibrium.belief_eq_of_priorCondProb_eq
#print axioms OR.KnowledgeEquilibrium.fig79Table
#print axioms OR.KnowledgeEquilibrium.fig79Game
#print axioms OR.KnowledgeEquilibrium.fig79_payoff_zero
#print axioms OR.KnowledgeEquilibrium.fig79_payoff_one
#print axioms OR.KnowledgeEquilibrium.fig79_payoff_two
#print axioms OR.KnowledgeEquilibrium.fig79Prior
#print axioms OR.KnowledgeEquilibrium.fig79Act
#print axioms OR.KnowledgeEquilibrium.fig79Info
#print axioms OR.KnowledgeEquilibrium.fig79Info_partitional
#print axioms OR.KnowledgeEquilibrium.fig79Prior_nonneg
#print axioms OR.KnowledgeEquilibrium.fig79Prior_sum
#print axioms OR.KnowledgeEquilibrium.fig79_cell_pos
#print axioms OR.KnowledgeEquilibrium.fig79Model
#print axioms OR.KnowledgeEquilibrium.fig79Model_derived
#print axioms OR.KnowledgeEquilibrium.claim_5_4_h
#print axioms OR.KnowledgeEquilibrium.fig79Model_act
#print axioms OR.KnowledgeEquilibrium.fig79Model_info
#print axioms OR.KnowledgeEquilibrium.fig79Opp0
#print axioms OR.KnowledgeEquilibrium.fig79Opp1
#print axioms OR.KnowledgeEquilibrium.fig79Opp2
#print axioms OR.KnowledgeEquilibrium.fig79Opp0_eta
#print axioms OR.KnowledgeEquilibrium.fig79Opp1_eta
#print axioms OR.KnowledgeEquilibrium.fig79Opp2_eta
#print axioms OR.KnowledgeEquilibrium.fig79_others_zero_eq_iff
#print axioms OR.KnowledgeEquilibrium.fig79_others_one_eq_iff
#print axioms OR.KnowledgeEquilibrium.fig79_others_two_eq_iff
#print axioms OR.KnowledgeEquilibrium.fig79_belief_zero
#print axioms OR.KnowledgeEquilibrium.fig79_belief_zero_xi
#print axioms OR.KnowledgeEquilibrium.fig79_belief_one
#print axioms OR.KnowledgeEquilibrium.fig79_belief_two
#print axioms OR.KnowledgeEquilibrium.fig79Opp2_eq_iff
#print axioms OR.KnowledgeEquilibrium.fig79_belief_two_eq_pure
#print axioms OR.KnowledgeEquilibrium.fig79_isRational
#print axioms OR.KnowledgeEquilibrium.fig79_value_one
#print axioms OR.KnowledgeEquilibrium.fig79_value_zero
#print axioms OR.KnowledgeEquilibrium.fig79_belief_zero_eq
#print axioms OR.KnowledgeEquilibrium.fig79_belief_one_eq
#print axioms OR.KnowledgeEquilibrium.fig79_knowsBelief
#print axioms OR.KnowledgeEquilibrium.claim_5_4_i_fig79
#print axioms OR.KnowledgeEquilibrium.claim_5_4_j
#print axioms OR.KnowledgeEquilibrium.claim_5_4_k
#print axioms OR.KnowledgeEquilibrium.claim_5_4_l
#print axioms OR.KnowledgeEquilibrium.fig79_rational_two
#print axioms OR.KnowledgeEquilibrium.claim_5_4_m
#print axioms OR.KnowledgeEquilibrium.claim_5_4_m_conditions
#print axioms OR.KnowledgeEquilibrium.fig79_update_degenerate
#print axioms OR.KnowledgeEquilibrium.fig79Mixed
#print axioms OR.KnowledgeEquilibrium.fig79_expectedPayoff
#print axioms OR.KnowledgeEquilibrium.fig79_value_dev_zero
#print axioms OR.KnowledgeEquilibrium.fig79_value_dev_one
#print axioms OR.KnowledgeEquilibrium.fig79_value_dev_two
#print axioms OR.KnowledgeEquilibrium.fig79_mixed_sum
#print axioms OR.KnowledgeEquilibrium.claim_5_4_n_thresholds
#print axioms OR.KnowledgeEquilibrium.fig79_isMixedNE_iff
#print axioms OR.KnowledgeEquilibrium.claim_5_4_n_actions
#print axioms OR.KnowledgeEquilibrium.fig79_marginal_zero
#print axioms OR.KnowledgeEquilibrium.fig79_marginal_one
#print axioms OR.KnowledgeEquilibrium.claim_5_4_n
#print axioms OR.KnowledgeEquilibrium.fig79_isMixedNE_half
#print axioms OR.KnowledgeEquilibrium.fig79_belief_zero_xi_ne
#print axioms OR.KnowledgeEquilibrium.claim_5_4_o
#print axioms OR.KnowledgeEquilibrium.claim_5_4_q
#print axioms OR.KnowledgeEquilibrium.claim_5_4_q_marginal
#print axioms OR.KnowledgeEquilibrium.fig79_not_commonKnowledge
#print axioms OR.KnowledgeEquilibrium.unitPriorModel
#print axioms OR.KnowledgeEquilibrium.claim_5_4_q_instance
#print axioms OR.KnowledgeEquilibrium.abGame
#print axioms OR.KnowledgeEquilibrium.abAct
#print axioms OR.KnowledgeEquilibrium.abModel
#print axioms OR.KnowledgeEquilibrium.abModel_derived
#print axioms OR.KnowledgeEquilibrium.halfMixed
#print axioms OR.KnowledgeEquilibrium.expectedPayoff_three_bool
#print axioms OR.KnowledgeEquilibrium.abMixed
#print axioms OR.KnowledgeEquilibrium.abMixed_update_two
#print axioms OR.KnowledgeEquilibrium.abMixed_not_isMixedNE
#print axioms OR.KnowledgeEquilibrium.abModel_isRational
#print axioms OR.KnowledgeEquilibrium.abModel_belief_const
#print axioms OR.KnowledgeEquilibrium.abModel_marginal
#print axioms OR.KnowledgeEquilibrium.claim_5_4_p_printed_false
#print axioms OR.KnowledgeEquilibrium.condPMF_toOuterMeasure_toReal
#print axioms OR.KnowledgeEquilibrium.EpistemicModel.IsBeliefFromPrior.toOuterMeasure_toReal
#print axioms OR.KnowledgeEquilibrium.weight_inter_eq_mul_of_const
#print axioms OR.KnowledgeEquilibrium.ab_independence_step
#print axioms OR.KnowledgeEquilibrium.ab_independence
#print axioms OR.KnowledgeEquilibrium.ab_belief_eq_prod
#print axioms OR.KnowledgeEquilibrium.expectedPayoff_update_degenerate_eq_sum
#print axioms OR.KnowledgeEquilibrium.claim_5_4_p
#print axioms OR.KnowledgeEquilibrium.claim_5_4_p_instance
#print axioms OR.KnowledgeEquilibrium.penniesGame
#print axioms OR.KnowledgeEquilibrium.penniesAct
#print axioms OR.KnowledgeEquilibrium.penniesInfo
#print axioms OR.KnowledgeEquilibrium.penniesInfo_cell_pos
#print axioms OR.KnowledgeEquilibrium.penniesModel
#print axioms OR.KnowledgeEquilibrium.penniesModel_act
#print axioms OR.KnowledgeEquilibrium.penniesModel_info
#print axioms OR.KnowledgeEquilibrium.penniesModel_derived
#print axioms OR.KnowledgeEquilibrium.penniesModel_knowsOwnAction
#print axioms OR.KnowledgeEquilibrium.penniesModel_belief
#print axioms OR.KnowledgeEquilibrium.penniesModel_belief_const
#print axioms OR.KnowledgeEquilibrium.penniesModel_isRational
#print axioms OR.KnowledgeEquilibrium.penniesModel_beliefMixedProfile
#print axioms OR.KnowledgeEquilibrium.proposition_78_1_instance_pennies
#print axioms OR.KnowledgeEquilibrium.proposition_80_1_instance_pennies
#print axioms OR.KnowledgeEquilibrium.uniformFour
#print axioms OR.KnowledgeEquilibrium.exercise_81_1_instance_pennies
#print axioms OR.KnowledgeEquilibrium.matchNextPlayer
#print axioms OR.KnowledgeEquilibrium.matchNextGame
#print axioms OR.KnowledgeEquilibrium.matchNextAct
#print axioms OR.KnowledgeEquilibrium.matchNextInfo
#print axioms OR.KnowledgeEquilibrium.matchNextInfo_cell_pos
#print axioms OR.KnowledgeEquilibrium.matchNextModel
#print axioms OR.KnowledgeEquilibrium.matchNextModel_act
#print axioms OR.KnowledgeEquilibrium.matchNextModel_info
#print axioms OR.KnowledgeEquilibrium.matchNextModel_derived
#print axioms OR.KnowledgeEquilibrium.matchNextModel_belief_zero
#print axioms OR.KnowledgeEquilibrium.matchNextModel_belief_one
#print axioms OR.KnowledgeEquilibrium.matchNextModel_belief_two
#print axioms OR.KnowledgeEquilibrium.matchNextModel_belief_const
#print axioms OR.KnowledgeEquilibrium.matchNextModel_isRational
#print axioms OR.KnowledgeEquilibrium.claim_5_4_p_instance_three
#print axioms OR.KnowledgeEquilibrium.emailOwn
#print axioms OR.KnowledgeEquilibrium.componentPayoff
#print axioms OR.KnowledgeEquilibrium.componentGame
#print axioms OR.KnowledgeEquilibrium.figure_81_1
#print axioms OR.KnowledgeEquilibrium.componentGame_isNashEquilibrium_iff
#print axioms OR.KnowledgeEquilibrium.claim_5_5_a
#print axioms OR.KnowledgeEquilibrium.claim_5_5_b
#print axioms OR.KnowledgeEquilibrium.ofExpectedPayoff_isNashEquilibrium_iff
#print axioms OR.KnowledgeEquilibrium.emailRealPMF
#print axioms OR.KnowledgeEquilibrium.emailRealPMF_apply
#print axioms OR.KnowledgeEquilibrium.emailRealPMF_toReal
#print axioms OR.KnowledgeEquilibrium.emailRealPMF_toOuterMeasure_finset
#print axioms OR.KnowledgeEquilibrium.pmf_toOuterMeasure_pos_of_mem
#print axioms OR.KnowledgeEquilibrium.ofExpectedPayoff_isNashEquilibrium_of_forall
#print axioms OR.KnowledgeEquilibrium.twoStatePrior
#print axioms OR.KnowledgeEquilibrium.twoStatePrior_toReal
#print axioms OR.KnowledgeEquilibrium.twoState_pos
#print axioms OR.KnowledgeEquilibrium.twoStateGame
#print axioms OR.KnowledgeEquilibrium.twoStateExAnte
#print axioms OR.KnowledgeEquilibrium.noCommInfo
#print axioms OR.KnowledgeEquilibrium.fullCommInfo
#print axioms OR.KnowledgeEquilibrium.fullCommProfile
#print axioms OR.KnowledgeEquilibrium.twoStateGame_isNashEquilibrium_iff
#print axioms OR.KnowledgeEquilibrium.noCommA
#print axioms OR.KnowledgeEquilibrium.noCommB
#print axioms OR.KnowledgeEquilibrium.noCommU
#print axioms OR.KnowledgeEquilibrium.noComm_types
#print axioms OR.KnowledgeEquilibrium.noCommB_ne_A
#print axioms OR.KnowledgeEquilibrium.noComm_sum_A
#print axioms OR.KnowledgeEquilibrium.noComm_sum_B
#print axioms OR.KnowledgeEquilibrium.noComm_sum_U
#print axioms OR.KnowledgeEquilibrium.fin2_sigma_ne
#print axioms OR.KnowledgeEquilibrium.claim_5_5_c
#print axioms OR.KnowledgeEquilibrium.fullCommProfile_apply
#print axioms OR.KnowledgeEquilibrium.claim_5_5_d
#print axioms OR.KnowledgeEquilibrium.emailSignal
#print axioms OR.KnowledgeEquilibrium.emailSignal_zero
#print axioms OR.KnowledgeEquilibrium.emailSignal_one
#print axioms OR.KnowledgeEquilibrium.emailState
#print axioms OR.KnowledgeEquilibrium.emailOmega
#print axioms OR.KnowledgeEquilibrium.emailState_bijective
#print axioms OR.KnowledgeEquilibrium.emailState_even
#print axioms OR.KnowledgeEquilibrium.emailState_odd
#print axioms OR.KnowledgeEquilibrium.emailState_even_succ
#print axioms OR.KnowledgeEquilibrium.emailGameIndex
#print axioms OR.KnowledgeEquilibrium.emailGameIndex_zero
#print axioms OR.KnowledgeEquilibrium.emailGameIndex_of_ne
#print axioms OR.KnowledgeEquilibrium.emailPriorR
#print axioms OR.KnowledgeEquilibrium.emailPriorR_of_ne
#print axioms OR.KnowledgeEquilibrium.emailPriorR_book
#print axioms OR.KnowledgeEquilibrium.emailPriorR_nonneg
#print axioms OR.KnowledgeEquilibrium.emailPriorR_hasSum
#print axioms OR.KnowledgeEquilibrium.emailPriorR_hasSum_eps_zero
#print axioms OR.KnowledgeEquilibrium.emailPriorPMF
#print axioms OR.KnowledgeEquilibrium.emailCell
#print axioms OR.KnowledgeEquilibrium.emailSignal_eq_iff_mem
#print axioms OR.KnowledgeEquilibrium.emailSignal_preimage
#print axioms OR.KnowledgeEquilibrium.emailCell_zero_zero
#print axioms OR.KnowledgeEquilibrium.emailCell_zero_succ
#print axioms OR.KnowledgeEquilibrium.emailCell_one
#print axioms OR.KnowledgeEquilibrium.email_tsum_ite_eq
#print axioms OR.KnowledgeEquilibrium.claim_5_5_k
#print axioms OR.KnowledgeEquilibrium.claim_5_5_k_printed_false
#print axioms OR.KnowledgeEquilibrium.email_not_isBayesianGameData
#print axioms OR.KnowledgeEquilibrium.EmailParams
#print axioms OR.KnowledgeEquilibrium.EmailParams.mk
#print axioms OR.KnowledgeEquilibrium.EmailParams.p
#print axioms OR.KnowledgeEquilibrium.EmailParams.ε
#print axioms OR.KnowledgeEquilibrium.EmailParams.M
#print axioms OR.KnowledgeEquilibrium.EmailParams.L
#print axioms OR.KnowledgeEquilibrium.EmailParams.p_pos
#print axioms OR.KnowledgeEquilibrium.EmailParams.p_lt
#print axioms OR.KnowledgeEquilibrium.EmailParams.ε_pos
#print axioms OR.KnowledgeEquilibrium.EmailParams.ε_lt
#print axioms OR.KnowledgeEquilibrium.EmailParams.one_lt_M
#print axioms OR.KnowledgeEquilibrium.EmailParams.M_lt_L
#print axioms OR.KnowledgeEquilibrium.emailParamsExample
#print axioms OR.KnowledgeEquilibrium.EmailParams.prior
#print axioms OR.KnowledgeEquilibrium.EmailParams.prior_toReal
#print axioms OR.KnowledgeEquilibrium.EmailParams.priorR_pos
#print axioms OR.KnowledgeEquilibrium.EmailParams.prior_pos
#print axioms OR.KnowledgeEquilibrium.emailGame
#print axioms OR.KnowledgeEquilibrium.emailS
#print axioms OR.KnowledgeEquilibrium.emailGame_isNashEquilibrium_iff
#print axioms OR.KnowledgeEquilibrium.emailS_zero_zero
#print axioms OR.KnowledgeEquilibrium.emailS_zero_succ
#print axioms OR.KnowledgeEquilibrium.emailS_one_zero
#print axioms OR.KnowledgeEquilibrium.emailS_one_succ
#print axioms OR.KnowledgeEquilibrium.email_key_step
#print axioms OR.KnowledgeEquilibrium.email_base_step
#print axioms OR.KnowledgeEquilibrium.EmailParams.weight_pos
#print axioms OR.KnowledgeEquilibrium.email_sigma_ne
#print axioms OR.KnowledgeEquilibrium.proposition_83_1_unique
#print axioms OR.KnowledgeEquilibrium.proposition_83_1_exists
#print axioms OR.KnowledgeEquilibrium.proposition_83_1
#print axioms OR.KnowledgeEquilibrium.proposition_83_1_instance
#print axioms OR.KnowledgeEquilibrium.emailInfo
#print axioms OR.KnowledgeEquilibrium.emailEb
#print axioms OR.KnowledgeEquilibrium.emailUp
#print axioms OR.KnowledgeEquilibrium.emailEb_eq
#print axioms OR.KnowledgeEquilibrium.claim_5_5_f
#print axioms OR.KnowledgeEquilibrium.claim_5_5_g
#print axioms OR.KnowledgeEquilibrium.email_knows_zero_up
#print axioms OR.KnowledgeEquilibrium.email_knows_one_up
#print axioms OR.KnowledgeEquilibrium.claim_5_5_h
#print axioms OR.KnowledgeEquilibrium.email_up_succ_subset_knows
#print axioms OR.KnowledgeEquilibrium.email_isSelfEvident_iff
#print axioms OR.KnowledgeEquilibrium.claim_5_5_i
#print axioms OR.KnowledgeEquilibrium.emailGame_posterior_toReal
#print axioms OR.KnowledgeEquilibrium.claim_5_5_l
#print axioms OR.KnowledgeEquilibrium.emailExAnte
#print axioms OR.KnowledgeEquilibrium.claim_5_5_m
