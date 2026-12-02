/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORKnowledgeEquilibrium.Information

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
