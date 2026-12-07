/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORShapleyValue.BalancedContributions

/-!
# The axiomatic characterisation of the Shapley value (O&R, §14.4.2–14.4.3, pp. 292–297)

**Setting.** O&R fix the player set `N` and identify a game with its worth function. We keep
project 13's `TUGame U` and call `G` a *game on `N`* when `G.N = N`. A *value on `N`* is a map
`ψ : TUGame U → U → ℝ` that is efficient on the games on `N` (`IsValueOn`); the axioms are
quantified over the games on `N` and the players in `N`. Since a `TUGame` carries worths of
all finite sets of `U`, a game on `N` also has worths of sets that are not subsets of `N`; these
are irrelevant: a map with DUM and ADD gives the same payoffs to a game and to its restriction
`v(S ∩ N)` (`value_eq_restrict`), and the Shapley value of Definition 291.2 only reads
subsets of `N`.

* Dummies and interchangeable players, SYM, DUM, ADD, game sums (claim 14.4 n). The two forms
  of "interchangeable" agree when the first quantifies over all subsets of `N ∖ {i, j}`,
  including `∅` (claim 14.4 o); with the empty set excluded they do not, and the Shapley value
  then fails SYM (`claim_14_4_o_printed_false`).
* **Proposition 293.1**: the Shapley value satisfies SYM (through the book's swap of `i` and
  `j` in each ordering, claim 14.4 q), DUM (claim 14.4 r) and ADD (claim 14.4 s), and it is
  the only value on `N` that does (`proposition_293_1_unique`, `proposition_293_1`).
* Unanimity games form a basis (claim 14.4 t): existence with the Harsanyi dividends (through
  MWG 22's `sum_dividend` and the relabelling of project 13) and uniqueness by the book's
  minimal-coalition argument. SYM, DUM and efficiency fix the value of `α v_T` for every real
  `α` (claim 14.4 u; the book says `α ≥ 0` and "by SYM and DUM", but efficiency is needed:
  `claim_14_4_u_needs_efficiency`). The decomposition into positive and negative parts and
  ADD then determine `ψ(v)` (claim 14.4 v).
* Comparison with MWG: MWG's dummy axiom (`CoopDummy`) concerns null players, which are the
  O&R dummies with `v({i}) = 0`, so O&R's DUM is the stronger axiom
  (`coopDummy_of_mwgORDum`, `mwgORDum_strictly_stronger`); MWG's symmetry axioms
  (`CoopSymmetric`, `MWGSymmetric`) imply O&R's SYM but not conversely
  (`mwgORSym_of_coopSymmetric`, `mwgORSym_of_mwgSymmetric`, `mwgORSym_not_symmetric`). MWG's
  characterisation theorems therefore do not apply to O&R's axioms; uniqueness is proved
  from O&R's axioms.
* **Exercise 294.2**: independence of the axioms (each map is a value on `N`; the failures
  need two distinct players, and on a one-player set every value is `φ`).
* Cost-sharing (§14.4.3): claims 14.4 w–x as instances.

Claims 14.4 p and y are verbal.
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u}

/-! ### Games on a fixed player set; sums of games -/

/-- A *value on `N`* (O&R, §14.4.2, p. 292): efficient on every game with player set `N`. -/
def IsValueOn (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, G.N = N → ∑ i ∈ N, ψ G i = G.v N

/-- **Claim** (O&R, §14.4.2, p. 292). The sum of two games, `(v + w)(S) = v(S) + w(S)`
(player set that of the first game). -/
def gameAdd (G H : TUGame U) : TUGame U where
  N := G.N
  v S := G.v S + H.v S
  v_empty := by rw [G.v_empty, H.v_empty, add_zero]

/-- The zero game on `N`. -/
def zeroGame (N : Finset U) : TUGame U where
  N := N
  v _ := 0
  v_empty := rfl

/-- The sum of finitely many games, as a game on `N`. -/
def gameSum {ι : Type*} (N : Finset U) (s : Finset ι) (f : ι → TUGame U) : TUGame U where
  N := N
  v S := ∑ k ∈ s, (f k).v S
  v_empty := Finset.sum_eq_zero fun k _ => (f k).v_empty

/-- Two TU games with the same players and worths are equal. -/
theorem tuGame_eq {G H : TUGame U} (hN : G.N = H.N) (hv : ∀ S, G.v S = H.v S) : G = H := by
  obtain ⟨GN, Gv, Ge⟩ := G
  obtain ⟨HN, Hv, He⟩ := H
  have e : Gv = Hv := funext hv
  simp only at hN
  subst hN e
  rfl

/-- **Claim** (O&R, §14.4.2, p. 292). ADD (Additivity): `ψᵢ(v + w) = ψᵢ(v) + ψᵢ(w)` for all
games `v, w` on `N` and all `i ∈ N`. -/
def SatisfiesADD (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G H : TUGame U, G.N = N → H.N = N → ∀ i ∈ N, ψ (gameAdd G H) i = ψ G i + ψ H i

/-- ADD gives the zero game the payoff `0`. -/
theorem SatisfiesADD.zero {N : Finset U} {ψ : TUGame U → U → ℝ} (hA : SatisfiesADD N ψ)
    {i : U} (hi : i ∈ N) : ψ (zeroGame N) i = 0 := by
  have e : gameAdd (zeroGame N) (zeroGame N) = zeroGame N :=
    tuGame_eq rfl fun _ => add_zero (0 : ℝ)
  have h := hA (zeroGame N) (zeroGame N) rfl rfl i hi
  rw [e] at h
  linarith

/-- ADD extends to finite sums of games on `N` (the induction implicit in O&R, p. 294). -/
theorem SatisfiesADD.sum {N : Finset U} {ψ : TUGame U → U → ℝ} (hA : SatisfiesADD N ψ)
    {ι : Type*} (s : Finset ι) (f : ι → TUGame U) (hf : ∀ k ∈ s, (f k).N = N) {i : U}
    (hi : i ∈ N) : ψ (gameSum N s f) i = ∑ k ∈ s, ψ (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : gameSum N (∅ : Finset ι) f = zeroGame N := tuGame_eq rfl fun _ => rfl
    rw [e, hA.zero hi, Finset.sum_empty]
  | insert a s ha ih =>
    have hfa : (f a).N = N := hf a (Finset.mem_insert_self a s)
    have e : gameSum N (insert a s) f = gameAdd (f a) (gameSum N s f) :=
      tuGame_eq hfa.symm fun S => by
        simp only [gameSum, gameAdd]
        rw [Finset.sum_insert ha]
    rw [e, hA _ _ hfa rfl i hi, ih fun k hk => hf k (Finset.mem_insert_of_mem hk),
      Finset.sum_insert ha]

/-- The nonempty subsets of `N` (O&R's coalitions `𝒞`). -/
def nonemptySubsets (N : Finset U) : Finset (Finset U) :=
  N.powerset.filter fun T => T.Nonempty

/-- Membership in the coalitions of `N`. -/
theorem mem_nonemptySubsets {N T : Finset U} : T ∈ nonemptySubsets N ↔ T ⊆ N ∧ T.Nonempty := by
  simp only [nonemptySubsets, Finset.mem_filter, Finset.mem_powerset]

/-- **Exercise 294.2(b)** (O&R, p. 294). The equal split `ψᵢ(v) = v(N)/|N|`. -/
noncomputable def exerciseB (G : TUGame U) (_i : U) : ℝ :=
  G.v G.N / G.N.card

variable [DecidableEq U]

/-! ### Claim 14.4 n: dummies, interchangeable players, the axioms -/

/-- **Claim** (O&R, §14.4.2, p. 292). Player `i` is a *dummy* in `v` if `Δᵢ(S) = v({i})` for
every `S ⊆ N` that excludes `i` (for `S = ∅` this holds automatically). -/
def IsDummy (G : TUGame U) (i : U) : Prop :=
  ∀ S ⊆ G.N.erase i, margContrib G S i = G.v {i}

/-- **Claim** (O&R, §14.4.2, p. 292). Players `i` and `j` are *interchangeable* in `v` if
`Δᵢ(S) = Δⱼ(S)` for every `S ⊆ N` that contains neither `i` nor `j` — including `S = ∅`
(see `claim_14_4_o_printed_false`). -/
def IsInterchangeable (G : TUGame U) (i j : U) : Prop :=
  ∀ S ⊆ (G.N.erase i).erase j, margContrib G S i = margContrib G S j

/-- The printed reading of "interchangeable" if coalitions are nonempty: `Δᵢ(S) = Δⱼ(S)` only
for nonempty `S ⊆ N ∖ {i, j}`. -/
def IsInterchangeableNonempty (G : TUGame U) (i j : U) : Prop :=
  ∀ S ⊆ (G.N.erase i).erase j, S.Nonempty → margContrib G S i = margContrib G S j

/-- **Claim** (O&R, §14.4.2, p. 292). SYM (Symmetry): if `i` and `j` are interchangeable in a
game `v` on `N` then `ψᵢ(v) = ψⱼ(v)`. -/
def SatisfiesSYM (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, G.N = N → ∀ i ∈ N, ∀ j ∈ N, IsInterchangeable G i j → ψ G i = ψ G j

/-- **Claim** (O&R, §14.4.2, p. 292). DUM (Dummy player): if `i` is a dummy in a game `v` on
`N` then `ψᵢ(v) = v({i})`. -/
def SatisfiesDUM (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, G.N = N → ∀ i ∈ N, IsDummy G i → ψ G i = G.v {i}

/-- **Claim** (O&R, §14.4.2, p. 292). The definitions, written out: dummies, interchangeable
players, and the sum of two games. -/
theorem claim_14_4_n (G H : TUGame U) (i j : U) :
    (IsDummy G i ↔ ∀ S ⊆ G.N.erase i, G.v (insert i S) - G.v S = G.v {i}) ∧
      (IsInterchangeable G i j ↔ ∀ S ⊆ (G.N.erase i).erase j,
        G.v (insert i S) - G.v S = G.v (insert j S) - G.v S) ∧
      ∀ S, (gameAdd G H).v S = G.v S + H.v S :=
  ⟨Iff.rfl, Iff.rfl, fun _ => rfl⟩

/-- **Claim** (O&R, §14.4.2, p. 292). The axioms, written out. -/
theorem claim_14_4_n_axioms (N : Finset U) (ψ : TUGame U → U → ℝ) :
    (SatisfiesSYM N ψ ↔ ∀ G : TUGame U, G.N = N → ∀ i ∈ N, ∀ j ∈ N,
        IsInterchangeable G i j → ψ G i = ψ G j) ∧
      (SatisfiesDUM N ψ ↔ ∀ G : TUGame U, G.N = N → ∀ i ∈ N, IsDummy G i → ψ G i = G.v {i}) ∧
      (SatisfiesADD N ψ ↔ ∀ G H : TUGame U, G.N = N → H.N = N → ∀ i ∈ N,
        ψ (gameAdd G H) i = ψ G i + ψ H i) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Interchangeability is symmetric. -/
theorem IsInterchangeable.symm {G : TUGame U} {i j : U} (h : IsInterchangeable G i j) :
    IsInterchangeable G j i := fun S hS =>
  (h S (by rwa [Finset.erase_right_comm])).symm

/-- Interchangeable players have the same worth alone (`S = ∅`). -/
theorem IsInterchangeable.singleton {G : TUGame U} {i j : U} (h : IsInterchangeable G i j) :
    G.v {i} = G.v {j} := by
  have e := h ∅ (Finset.empty_subset _)
  simp only [margContrib, Finset.insert_empty, G.v_empty, sub_zero] at e
  exact e

/-! ### Claim 14.4 o -/

/-- **Claim** (O&R, §14.4.2, p. 292). For `i ∈ N`: `i` and `j` are interchangeable iff
`v((S ∖ {i}) ∪ {j}) = v(S)` for every `S ⊆ N` with `i ∈ S`, `j ∉ S`. -/
theorem claim_14_4_o (G : TUGame U) {i j : U} (hi : i ∈ G.N) :
    IsInterchangeable G i j ↔
      ∀ S ⊆ G.N, i ∈ S → j ∉ S → G.v (insert j (S.erase i)) = G.v S := by
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ S _ h1 h2 => absurd h1 h2, fun _ S _ => rfl⟩
  constructor
  · intro h S hS hiS hjS
    have hT : S.erase i ⊆ (G.N.erase i).erase j := by
      intro x hx
      obtain ⟨hxi, hxS⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_erase.2 ⟨fun e => hjS (e ▸ hxS), Finset.mem_erase.2 ⟨hxi, hS hxS⟩⟩
    have e := h _ hT
    simp only [margContrib, Finset.insert_erase hiS] at e
    linarith
  · intro h S hS
    have hiS : i ∉ S := fun hx => by simpa using hS hx
    have hjS : j ∉ S := fun hx => by simpa using hS hx
    have hsub : insert i S ⊆ G.N :=
      Finset.insert_subset hi (hS.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    have hj' : j ∉ insert i S := by
      rw [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hij, hjS⟩
    have e := h (insert i S) hsub (Finset.mem_insert_self i S) hj'
    rw [Finset.erase_insert hiS] at e
    simp only [margContrib]
    linarith

/-! ### Unanimity games -/

/-- **Claim** (O&R, §14.4.2, p. 293). The unanimity game `c · v_T` on `N`: worth `c` if
`S ⊇ T` and `0` otherwise (for nonempty `T`; `T = ∅` gives the zero game). -/
def unanimityGame (N T : Finset U) (c : ℝ) : TUGame U where
  N := N
  v S := if T.Nonempty ∧ T ⊆ S then c else 0
  v_empty := by
    split_ifs with h
    · exact absurd (Finset.subset_empty.1 h.2) h.1.ne_empty
    · rfl

/-- The worth of a unanimity game. -/
theorem unanimity_v (N T : Finset U) (c : ℝ) (S : Finset U) :
    (unanimityGame N T c).v S = if T.Nonempty ∧ T ⊆ S then c else 0 := rfl

/-- A player outside `T` adds nothing in `c · v_T`. -/
theorem unanimity_null {N T : Finset U} {c : ℝ} {i : U} (hiT : i ∉ T) (S : Finset U) :
    (unanimityGame N T c).v (insert i S) = (unanimityGame N T c).v S := by
  simp only [unanimity_v, Finset.subset_insert_iff_of_notMem hiT]

/-- The marginal contribution in `c · v_T` is `0` if some member of `T` is missing from
`S ∪ {i}`. -/
theorem unanimity_margContrib_eq_zero {N T : Finset U} {c : ℝ} {S : Finset U} {i j : U}
    (hjT : j ∈ T) (hj : j ∉ insert i S) : margContrib (unanimityGame N T c) S i = 0 := by
  have h1 : ¬(T.Nonempty ∧ T ⊆ insert i S) := fun h => hj (h.2 hjT)
  have h2 : ¬(T.Nonempty ∧ T ⊆ S) := fun h => hj (Finset.mem_insert_of_mem (h.2 hjT))
  simp only [margContrib, unanimity_v, h1, h2, ↓reduceIte, sub_self]

/-- The marginal contribution in `c · v_T` is `c` if `i` completes `T`. -/
theorem unanimity_margContrib_eq {N T : Finset U} {c : ℝ} {S : Finset U} {i : U}
    (hT : T.Nonempty) (h1 : T ⊆ insert i S) (h2 : ¬T ⊆ S) :
    margContrib (unanimityGame N T c) S i = c := by
  simp only [margContrib, unanimity_v, hT, h1, h2, and_self, and_false, ↓reduceIte, sub_zero]

/-- A null player (`v(S ∪ {i}) = v(S)` for all `S`) is a dummy with `v({i}) = 0`. -/
theorem isDummy_of_null {G : TUGame U} {i : U} (h : ∀ S, G.v (insert i S) = G.v S) :
    IsDummy G i ∧ G.v {i} = 0 := by
  have h0 : G.v {i} = 0 := by
    rw [← Finset.insert_empty, h ∅, G.v_empty]
  exact ⟨fun S _ => by rw [margContrib, h S, sub_self, h0], h0⟩

/-- A player outside `T` is a dummy in `c · v_T`, with `v({i}) = 0`. -/
theorem unanimity_isDummy_of_notMem {N T : Finset U} {c : ℝ} {i : U} (hiT : i ∉ T) :
    IsDummy (unanimityGame N T c) i ∧ (unanimityGame N T c).v {i} = 0 :=
  isDummy_of_null (unanimity_null hiT)

/-- Two members of `T` are interchangeable in `c · v_T`. -/
theorem unanimity_interchangeable {N T : Finset U} {c : ℝ} {i j : U} (hi : i ∈ T)
    (hj : j ∈ T) : IsInterchangeable (unanimityGame N T c) i j := by
  intro S hS
  by_cases hij : i = j
  · subst hij
    rfl
  have hjS : j ∉ S := fun h => by simpa using hS h
  have hiS : i ∉ S := fun h => by simpa using hS h
  have h1 : j ∉ insert i S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hij, hjS⟩
  have h2 : i ∉ insert j S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hij, hiS⟩
  rw [unanimity_margContrib_eq_zero hj h1, unanimity_margContrib_eq_zero hi h2]

/-! ### Proposition 293.1: the Shapley value satisfies the axioms (claims 14.4 q–s) -/

/-- Players preceding `a` lie in `N ∖ {a}`. -/
theorem predecessors_subset_erase {N : Finset U} (R : Ordering N) (a : N) :
    predecessors R a ⊆ N.erase a := fun x hx =>
  Finset.mem_erase.2 ⟨fun e => notMem_predecessors R a (e ▸ hx),
    ((mem_predecessors R a x).1 hx).1⟩

omit [DecidableEq U] in
/-- Membership of a player of `N` in `Sₐ(R)`. -/
theorem coe_mem_predecessors {N : Finset U} (R : Ordering N) (y a : N) :
    (y : U) ∈ predecessors R a ↔ R y < R a := by
  rw [mem_predecessors]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

/-- The ordering `R′` of the proof of Proposition 293.1: `R` with the positions of `a` and `b`
exchanged. -/
def swapOrdering {N : Finset U} (a b : N) (R : Ordering N) : Ordering N :=
  (Equiv.swap a b).trans R

/-- The position of `x` in `R′` is that of its swap in `R`. -/
theorem swapOrdering_apply {N : Finset U} (a b : N) (R : Ordering N) (x : N) :
    swapOrdering a b R x = R (Equiv.swap a b x) := rfl

/-- `R ↦ R′` is a bijection of the orderings (an involution). -/
def swapOrderingEquiv {N : Finset U} (a b : N) : Ordering N ≃ Ordering N where
  toFun := swapOrdering a b
  invFun := swapOrdering a b
  left_inv R := by
    ext x
    simp only [swapOrdering_apply, Equiv.swap_apply_self]
  right_inv R := by
    ext x
    simp only [swapOrdering_apply, Equiv.swap_apply_self]

/-- **Claim** (O&R, §14.4.2, p. 293). If `a` and `b` are interchangeable, then for every
ordering `R`, `Δₐ(Sₐ(R)) = Δ_b(S_b(R′))`, where `R′` exchanges the positions of `a` and `b`. -/
theorem claim_14_4_q (G : TUGame U) (a b : G.N) (h : IsInterchangeable G a b)
    (R : Ordering G.N) :
    margContrib G (predecessors R a) a =
      margContrib G (predecessors (swapOrdering a b R) b) b := by
  by_cases hab : a = b
  · subst hab
    simp only [swapOrdering, Equiv.swap_self, Equiv.refl_trans]
  set P := predecessors R a with hP
  have hmem : ∀ y : G.N, (y : U) ∈ predecessors (swapOrdering a b R) b ↔
      R (Equiv.swap a b y) < R a := by
    intro y
    rw [coe_mem_predecessors, swapOrdering_apply, swapOrdering_apply, Equiv.swap_apply_right]
  have hP' : ∀ y : G.N, (y : U) ∈ P ↔ R y < R a := fun y => coe_mem_predecessors R y a
  have hsubP : P ⊆ G.N.erase a := predecessors_subset_erase R a
  have hsubQ : predecessors (swapOrdering a b R) b ⊆ G.N :=
    (predecessors_subset_erase _ b).trans (Finset.erase_subset _ _)
  have haP : (a : U) ∉ P := notMem_predecessors R a
  by_cases hbP : (b : U) ∈ P
  · have e : predecessors (swapOrdering a b R) b = insert (a : U) (P.erase b) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x := ⟨⟨x, hsubQ hx⟩, rfl⟩
        rw [hmem] at hx
        by_cases hya : y = a
        · rw [hya]
          exact Finset.mem_insert_self _ _
        by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right] at hx
          exact absurd hx (lt_irrefl _)
        rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hx
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨fun e => hyb (Subtype.ext e), (hP' y).2 hx⟩)
      · intro hx
        rcases Finset.mem_insert.1 hx with hx | hx
        · rw [hx, hmem, Equiv.swap_apply_left]
          exact (hP' b).1 hbP
        · obtain ⟨hxb, hxP⟩ := Finset.mem_erase.1 hx
          obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x :=
            ⟨⟨x, (Finset.erase_subset _ _) (hsubP hxP)⟩, rfl⟩
          have hya : y ≠ a := fun e => haP (by rw [← e]; exact hxP)
          have hyb : y ≠ b := fun e => hxb (congrArg Subtype.val e)
          rw [hmem, Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact (hP' y).1 hxP
    have hab' : (a : U) ≠ b := fun e => hab (Subtype.ext e)
    have hT : P.erase b ⊆ (G.N.erase a).erase b := by
      intro x hx
      obtain ⟨hxb, hxP⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_erase.2 ⟨hxb, hsubP hxP⟩
    have hint := h _ hT
    rw [e]
    simp only [margContrib] at hint ⊢
    conv_lhs => rw [← Finset.insert_erase hbP]
    rw [Finset.insert_comm (a : U) (b : U)]
    linarith
  · have e : predecessors (swapOrdering a b R) b = P := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x := ⟨⟨x, hsubQ hx⟩, rfl⟩
        rw [hmem] at hx
        by_cases hya : y = a
        · rw [hya, Equiv.swap_apply_left] at hx
          exact absurd ((hP' b).2 hx) hbP
        by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right] at hx
          exact absurd hx (lt_irrefl _)
        rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hx
        exact (hP' y).2 hx
      · intro hxP
        obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x :=
          ⟨⟨x, (Finset.erase_subset _ _) (hsubP hxP)⟩, rfl⟩
        have hya : y ≠ a := fun e => haP (by rw [← e]; exact hxP)
        have hyb : y ≠ b := fun e => hbP (by rw [← e]; exact hxP)
        rw [hmem, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact (hP' y).1 hxP
    have hT : P ⊆ (G.N.erase a).erase b := by
      intro x hx
      exact Finset.mem_erase.2 ⟨fun e => hbP (e ▸ hx), hsubP hx⟩
    rw [e]
    exact h P hT

/-- Interchangeable players of `N` have the same Shapley value (summing claim 14.4 q over the
bijection `R ↦ R′`). -/
theorem shapley_eq_of_interchangeable (G : TUGame U) (a b : G.N)
    (h : IsInterchangeable G a b) : shapley G a = shapley G b := by
  rw [definition_291_2 G a.2, definition_291_2 G b.2]
  congr 1
  exact Fintype.sum_equiv (swapOrderingEquiv a b) _ _ fun R => claim_14_4_q G a b h R

/-- **Proposition 293.1(a)** (O&R, p. 293). The Shapley value satisfies SYM. -/
theorem proposition_293_1_sym (N : Finset U) : SatisfiesSYM N (shapley (U := U)) := by
  intro G hG i hi j hj h
  subst hG
  exact shapley_eq_of_interchangeable G ⟨i, hi⟩ ⟨j, hj⟩ h

/-- **Claim** (O&R, §14.4.2, p. 293). The Shapley value of a dummy `i ∈ N` is `v({i})`: each of
his marginal contributions is `v({i})`. -/
theorem claim_14_4_r (G : TUGame U) {i : U} (hi : i ∈ G.N) (hd : IsDummy G i) :
    shapley G i = G.v {i} := by
  rw [definition_291_2 G hi,
    Finset.sum_congr rfl fun R _ => hd _ (predecessors_subset_erase R ⟨i, hi⟩),
    Finset.sum_const, Finset.card_univ, card_ordering, nsmul_eq_mul]
  have : (G.N.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-- **Proposition 293.1(b)** (O&R, p. 293). The Shapley value satisfies DUM. -/
theorem proposition_293_1_dum (N : Finset U) : SatisfiesDUM N (shapley (U := U)) := by
  intro G hG i hi hd
  subst hG
  exact claim_14_4_r G hi hd

/-- **Claim** (O&R, §14.4.2, p. 293). Marginal contributions are additive:
`u(S ∪ {i}) − u(S) = v(S ∪ {i}) − v(S) + w(S ∪ {i}) − w(S)` for `u = v + w`. -/
theorem claim_14_4_s (G H : TUGame U) (S : Finset U) (i : U) :
    margContrib (gameAdd G H) S i = margContrib G S i + margContrib H S i := by
  simp only [margContrib, gameAdd]
  ring

/-- **Proposition 293.1(c)** (O&R, p. 293). The Shapley value satisfies ADD. -/
theorem proposition_293_1_add (N : Finset U) : SatisfiesADD N (shapley (U := U)) := by
  intro G H hG hH i hi
  subst hG
  have hi' : i ∈ (gameAdd G H).N := hi
  rw [shapley_eq_sum_subsets _ hi', shapley_eq_sum_subsets G hi,
    shapley_eq_sum_subsets H (hH ▸ hi), hH, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [claim_14_4_s, mul_add]
  rfl

/-- The Shapley value is a value on `N`. -/
theorem shapley_isValueOn (N : Finset U) : IsValueOn N (shapley (U := U)) := by
  intro G hG
  subst hG
  exact shapley_efficient G

/-! ### Claim 14.4 t: unanimity games form a basis -/

/-- The Harsanyi dividend `α_T = ∑_{R ⊆ T} (−1)^{|T|−|R|} v(R)`: the coefficient of `v_T`. -/
noncomputable def harsanyi (G : TUGame U) (T : Finset U) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * G.v R

omit [DecidableEq U] in
/-- The dividend of the empty set is `0`. -/
theorem harsanyi_empty (G : TUGame U) : harsanyi G ∅ = 0 := by
  simp [harsanyi, G.v_empty]

omit [DecidableEq U] in
/-- The subsets of an image are the images of the subsets. -/
theorem powerset_map_labels (N : Finset U) (T : Finset (Fin N.card)) :
    (T.map (labelEmb N)).powerset =
      T.powerset.map ⟨fun R => R.map (labelEmb N), Finset.map_injective (labelEmb N)⟩ := by
  classical
  ext W
  simp only [Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hW
    refine ⟨T.filter fun a => labelEmb N a ∈ W, Finset.filter_subset _ _, ?_⟩
    ext b
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ha
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hW hb)
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact Finset.map_subset_map.2 hR

omit [DecidableEq U] in
/-- **Bridge** to MWG 22: the dividend of the relabelled game is the Harsanyi dividend. -/
theorem dividend_toMWG (G : TUGame U) (T : Finset (Fin G.N.card)) :
    MWG.WelfareBargaining.dividend G.toMWG T = harsanyi G (T.map (labelEmb G.N)) := by
  rw [harsanyi, powerset_map_labels, Finset.sum_map]
  simp only [MWG.WelfareBargaining.dividend, Function.Embedding.coeFn_mk, Finset.card_map,
    TUGame.toMWG]

omit [DecidableEq U] in
/-- Möbius inversion (through MWG 22's `sum_dividend`): `v(S) = ∑_{T ⊆ S} α_T` for `S ⊆ N`. -/
theorem harsanyi_sum (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) :
    ∑ T ∈ S.powerset, harsanyi G T = G.v S := by
  obtain ⟨S', rfl⟩ := exists_map_labelEmb G.N hS
  rw [powerset_map_labels, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, ← dividend_toMWG]
  exact MWG.WelfareBargaining.sum_dividend G.toMWG S'

/-- **Claim** (O&R, §14.4.2, p. 293), existence: every game is a combination of unanimity
games on the subsets of `N`: `v(S) = ∑_{T ∈ 𝒞} α_T v_T(S)` for `S ⊆ N`. -/
theorem claim_14_4_t_exists (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) :
    G.v S = ∑ T ∈ nonemptySubsets G.N, (unanimityGame G.N T (harsanyi G T)).v S := by
  have h1 : ∀ T ∈ nonemptySubsets G.N, (unanimityGame G.N T (harsanyi G T)).v S =
      if T ⊆ S then harsanyi G T else 0 := by
    intro T hT
    simp only [unanimity_v, (mem_nonemptySubsets.1 hT).2, true_and]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← harsanyi_sum G hS,
    ← Finset.sum_filter_add_sum_filter_not S.powerset fun T => T.Nonempty]
  have h0 : ∑ T ∈ S.powerset.filter (fun T => ¬T.Nonempty), harsanyi G T = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hT
    rw [hT.2, harsanyi_empty]
  rw [h0, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [Finset.mem_filter, mem_nonemptySubsets, Finset.mem_powerset]
  exact ⟨fun h => ⟨⟨h.1.trans hS, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- A unanimity game on a subset of `N` does not see worths outside `N`. -/
theorem unanimity_inter {N T : Finset U} (hTN : T ⊆ N) (c : ℝ) (S : Finset U) :
    (unanimityGame N T c).v (S ∩ N) = (unanimityGame N T c).v S := by
  simp only [unanimity_v, Finset.subset_inter_iff, hTN, and_true]

/-- The restriction of a game to the subsets of `N`: `v(S ∩ N)`. -/
def restrictGame (G : TUGame U) : TUGame U where
  N := G.N
  v S := G.v (S ∩ G.N)
  v_empty := by rw [Finset.empty_inter, G.v_empty]

/-- **Claim** (O&R, §14.4.2, p. 293), existence as an identity of games: the restriction of `v`
to the subsets of `N` is `∑_{T ∈ 𝒞} α_T v_T`. -/
theorem claim_14_4_t_game (G : TUGame U) :
    restrictGame G = gameSum G.N (nonemptySubsets G.N)
      (fun T => unanimityGame G.N T (harsanyi G T)) := by
  refine tuGame_eq rfl fun S => ?_
  simp only [restrictGame, gameSum]
  rw [claim_14_4_t_exists G Finset.inter_subset_right]
  exact Finset.sum_congr rfl fun T hT =>
    unanimity_inter (mem_nonemptySubsets.1 hT).1 _ S

/-- Unanimity games are linear in the coefficient. -/
theorem unanimity_sub (N T : Finset U) (c d : ℝ) (S : Finset U) :
    (unanimityGame N T (c - d)).v S = (unanimityGame N T c).v S - (unanimityGame N T d).v S := by
  simp only [unanimity_v]
  split_ifs <;> ring

/-- **Claim** (O&R, §14.4.2, p. 293), linear independence: if `∑_{T ∈ 𝒞} β_T v_T = 0` on the
subsets of `N` then every `β_T = 0` (a coalition `T` with `β_T ≠ 0` all of whose proper
subcoalitions have `β = 0` would give `∑ β_S v_S(T) = β_T ≠ 0`). -/
theorem claim_14_4_t_linearIndependent (N : Finset U) (β : Finset U → ℝ)
    (h : ∀ S ⊆ N, ∑ T ∈ nonemptySubsets N, (unanimityGame N T (β T)).v S = 0) :
    ∀ T ∈ nonemptySubsets N, β T = 0 := by
  suffices H : ∀ n, ∀ T ∈ nonemptySubsets N, T.card = n → β T = 0 from
    fun T hT => H _ T hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT hcard
    have hTN := (mem_nonemptySubsets.1 hT).1
    have hTne := (mem_nonemptySubsets.1 hT).2
    have e := h T hTN
    rw [Finset.sum_eq_single T] at e
    · simpa only [unanimity_v, hTne, Finset.Subset.refl, and_self, ↓reduceIte] using e
    · intro T' hT' hne
      simp only [unanimity_v]
      split_ifs with hsub
      · have hlt : T'.card < n :=
          hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub.2, hne⟩)
        exact ih _ hlt T' hT' rfl
      · rfl
    · intro h'
      exact absurd hT h'

/-- **Claim** (O&R, §14.4.2, p. 293), uniqueness: any coefficients representing `v` on the
subsets of `N` are the Harsanyi dividends. -/
theorem claim_14_4_t_unique (G : TUGame U) (c : Finset U → ℝ)
    (hc : ∀ S ⊆ G.N, G.v S = ∑ T ∈ nonemptySubsets G.N, (unanimityGame G.N T (c T)).v S) :
    ∀ T ∈ nonemptySubsets G.N, c T = harsanyi G T := by
  have H := claim_14_4_t_linearIndependent G.N (fun T => c T - harsanyi G T) fun S hS => by
    simp only [unanimity_sub, Finset.sum_sub_distrib]
    rw [← hc S hS, ← claim_14_4_t_exists G hS, sub_self]
  intro T hT
  linarith [H T hT]

/-- **Claim** (O&R, §14.4.2, p. 293). `(v_T)_{T ∈ 𝒞}` is a basis: every game on `N` is, on the
subsets of `N`, a combination `∑_{T ∈ 𝒞} α_T v_T`, with unique coefficients. -/
theorem claim_14_4_t (G : TUGame U) :
    (∀ S ⊆ G.N, G.v S = ∑ T ∈ nonemptySubsets G.N,
        (unanimityGame G.N T (harsanyi G T)).v S) ∧
      ∀ c : Finset U → ℝ, (∀ S ⊆ G.N, G.v S = ∑ T ∈ nonemptySubsets G.N,
        (unanimityGame G.N T (c T)).v S) → ∀ T ∈ nonemptySubsets G.N, c T = harsanyi G T :=
  ⟨fun _ hS => claim_14_4_t_exists G hS, claim_14_4_t_unique G⟩

/-! ### Claim 14.4 u -/

/-- **Claim** (O&R, §14.4.2, p. 293). If a value on `N` satisfies SYM and DUM, then for
nonempty `T ⊆ N` and every real `α`, `ψᵢ(α v_T) = α/|T|` for `i ∈ T` and `0` otherwise. (The
book states it for `α ≥ 0` and cites SYM and DUM; efficiency is also used.) -/
theorem claim_14_4_u {N T : Finset U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn N ψ)
    (hS : SatisfiesSYM N ψ) (hD : SatisfiesDUM N ψ) (hT : T.Nonempty) (hTN : T ⊆ N) (α : ℝ)
    {i : U} (hi : i ∈ N) :
    ψ (unanimityGame N T α) i = if i ∈ T then α / T.card else 0 := by
  have hnon : ∀ j ∈ N, j ∉ T → ψ (unanimityGame N T α) j = 0 := by
    intro j hj hjT
    obtain ⟨hd, h0⟩ := unanimity_isDummy_of_notMem (N := N) (c := α) hjT
    rw [hD _ rfl j hj hd, h0]
  have heq : ∀ j ∈ T, ∀ k ∈ T, ψ (unanimityGame N T α) j = ψ (unanimityGame N T α) k :=
    fun j hj k hk => hS _ rfl j (hTN hj) k (hTN hk) (unanimity_interchangeable hj hk)
  have hsum := hv (unanimityGame N T α) rfl
  have hval : (unanimityGame N T α).v N = α := by
    simp only [unanimity_v, hT, hTN, and_self, ↓reduceIte]
  obtain ⟨t, ht⟩ := hT
  have hsplit : ∑ j ∈ N, ψ (unanimityGame N T α) j = T.card * ψ (unanimityGame N T α) t := by
    rw [← Finset.sum_subset hTN fun j hj hjT => hnon j hj hjT,
      Finset.sum_congr rfl fun j hj => heq j hj t ht, Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨t, ht⟩)
  split_ifs with hiT
  · rw [heq i hiT t ht]
    rw [hsplit, hval] at hsum
    field_simp
    linarith
  · exact hnon i hi hiT

open Classical in
/-- The map "`v({i})` for dummies, `0` otherwise" (used to show that claim 14.4 u needs
efficiency). -/
noncomputable def dummyOnly (G : TUGame U) (i : U) : ℝ :=
  if IsDummy G i then G.v {i} else 0

/-- A player interchangeable with a dummy is a dummy (needed for Exercise 294.2(c)). -/
theorem isDummy_of_interchangeable {G : TUGame U} {i j : U} (hi : i ∈ G.N)
    (h : IsInterchangeable G i j) (hd : IsDummy G j) : IsDummy G i := by
  by_cases hij : i = j
  · subst hij
    exact hd
  intro S hS
  rw [h.singleton]
  by_cases hjS : j ∈ S
  · set T := S.erase j with hTdef
    have hT : T ⊆ (G.N.erase i).erase j := by
      intro x hx
      obtain ⟨hxj, hxS⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_erase.2 ⟨hxj, hS hxS⟩
    have hiT : insert i T ⊆ G.N.erase j := by
      refine Finset.insert_subset (Finset.mem_erase.2 ⟨hij, hi⟩) fun x hx => ?_
      obtain ⟨hxj, hx'⟩ := Finset.mem_erase.1 (hT hx)
      exact Finset.mem_erase.2 ⟨hxj, (Finset.mem_erase.1 hx').2⟩
    have e1 := hd _ hiT
    have e2 := h T hT
    simp only [margContrib] at e1 e2 ⊢
    rw [← Finset.insert_erase hjS, ← hTdef, Finset.insert_comm]
    linarith
  · have hS' : S ⊆ (G.N.erase i).erase j := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hjS (e ▸ hx), hS hx⟩
    have hSj : S ⊆ G.N.erase j := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hjS (e ▸ hx), (Finset.mem_erase.1 (hS hx)).2⟩
    rw [h S hS', hd S hSj]

/-- In the pair game `c · v_{p,q}` (`c ≠ 0`), `p` is not a dummy. -/
theorem unanimity_pair_not_dummy {N : Finset U} {p q : U} (hq : q ∈ N) (hpq : p ≠ q)
    {c : ℝ} (hc : c ≠ 0) : ¬IsDummy (unanimityGame N {p, q} c) p := by
  intro hd
  have e := hd {q} (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨Ne.symm hpq, hq⟩))
  have hne : ({p, q} : Finset U) ≠ {p} := fun h => hpq (Eq.symm (Finset.mem_singleton.1
    (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))))
  simp only [margContrib, unanimity_v, Finset.insert_nonempty, Std.le_refl, and_self,
    ↓reduceIte, Finset.subset_singleton_iff, Finset.insert_ne_empty, Finset.insert_eq_self,
    Finset.mem_singleton, hpq, or_self, and_false, sub_zero, false_or, true_and,
    left_eq_ite_iff] at e
  exact hc (e hne)

/-- **Claim** (O&R, §14.4.2, p. 293), imprecision: SYM and DUM alone do not give claim 14.4 u.
The map `dummyOnly` (`v({i})` for dummies, `0` otherwise) satisfies SYM and DUM, but assigns
`0 ≠ 1/2` to a member of a two-player unanimity coalition; efficiency is needed. -/
theorem claim_14_4_u_needs_efficiency {N : Finset U} {p q : U} (hq : q ∈ N) (hpq : p ≠ q) :
    SatisfiesSYM N dummyOnly ∧ SatisfiesDUM N dummyOnly ∧
      dummyOnly (unanimityGame N {p, q} 1) p ≠ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G hG i hi j hj h
    subst hG
    by_cases hdi : IsDummy G i
    · have hdj : IsDummy G j := isDummy_of_interchangeable hj h.symm hdi
      simp only [dummyOnly, hdi, hdj, ↓reduceIte, h.singleton]
    · have hdj : ¬IsDummy G j := fun hdj => hdi (isDummy_of_interchangeable hi h hdj)
      simp only [dummyOnly, hdi, hdj, ↓reduceIte]
  · intro G _ i _ hd
    simp only [dummyOnly, hd, ↓reduceIte]
  · simp only [dummyOnly, unanimity_pair_not_dummy hq hpq one_ne_zero, ↓reduceIte]
    norm_num

/-! ### Claim 14.4 v and the uniqueness part of Proposition 293.1 -/

/-- The part of a game outside the subsets of `N`: `v(S) − v(S ∩ N)`. -/
def outsideGame (G : TUGame U) : TUGame U where
  N := G.N
  v S := G.v S - G.v (S ∩ G.N)
  v_empty := by rw [Finset.empty_inter, G.v_empty, sub_self]

/-- Under DUM and ADD, worths of sets that are not subsets of `N` do not matter:
`ψᵢ(v) = ψᵢ(v(· ∩ N))` (every player of `N` is a dummy with worth `0` in the remainder). -/
theorem value_eq_restrict {N : Finset U} {ψ : TUGame U → U → ℝ} (hD : SatisfiesDUM N ψ)
    (hA : SatisfiesADD N ψ) (G : TUGame U) (hG : G.N = N) {i : U} (hi : i ∈ N) :
    ψ G i = ψ (restrictGame G) i := by
  subst hG
  have e : G = gameAdd (restrictGame G) (outsideGame G) :=
    tuGame_eq rfl fun S => by
      simp only [gameAdd, restrictGame, outsideGame]
      ring
  have h0 : (outsideGame G).v {i} = 0 := by
    simp only [outsideGame, Finset.singleton_inter_of_mem hi, sub_self]
  have hd : IsDummy (outsideGame G) i := by
    intro S hS
    have h1 : insert i S ∩ G.N = insert i S :=
      Finset.inter_eq_left.2 (Finset.insert_subset hi (hS.trans (Finset.erase_subset _ _)))
    have h2 : S ∩ G.N = S := Finset.inter_eq_left.2 (hS.trans (Finset.erase_subset _ _))
    rw [h0]
    simp only [margContrib, outsideGame, h1, h2, sub_self]
  conv_lhs => rw [e]
  rw [hA (restrictGame G) (outsideGame G) rfl rfl i hi, hD (outsideGame G) rfl i hi hd, h0,
    add_zero]

/-- The coalitions with positive dividend. -/
noncomputable def harsanyiPos (G : TUGame U) : Finset (Finset U) :=
  (nonemptySubsets G.N).filter fun T => 0 < harsanyi G T

/-- The coalitions with negative dividend. -/
noncomputable def harsanyiNeg (G : TUGame U) : Finset (Finset U) :=
  (nonemptySubsets G.N).filter fun T => harsanyi G T < 0

/-- **Claim** (O&R, §14.4.2, p. 294). On the subsets of `N`,
`v = ∑_{α_T > 0} α_T v_T − ∑_{α_T < 0} (−α_T v_T)`. -/
theorem claim_14_4_v (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) :
    G.v S = ∑ T ∈ harsanyiPos G, (unanimityGame G.N T (harsanyi G T)).v S -
      ∑ T ∈ harsanyiNeg G, (unanimityGame G.N T (-harsanyi G T)).v S := by
  rw [claim_14_4_t_exists G hS, harsanyiPos, harsanyiNeg, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [unanimity_v]
  split_ifs <;> linarith

/-- **Claim** (O&R, §14.4.2, p. 294), as an identity of games:
`v + ∑_{α_T < 0} (−α_T v_T) = ∑_{α_T > 0} α_T v_T` (with `v` restricted to the subsets of `N`). -/
theorem claim_14_4_v_game (G : TUGame U) :
    gameAdd (restrictGame G)
        (gameSum G.N (harsanyiNeg G) fun T => unanimityGame G.N T (-harsanyi G T)) =
      gameSum G.N (harsanyiPos G) fun T => unanimityGame G.N T (harsanyi G T) := by
  refine tuGame_eq rfl fun S => ?_
  simp only [gameAdd, restrictGame, gameSum]
  rw [claim_14_4_v G Finset.inter_subset_right]
  have hp : ∑ T ∈ harsanyiPos G, (unanimityGame G.N T (harsanyi G T)).v (S ∩ G.N) =
      ∑ T ∈ harsanyiPos G, (unanimityGame G.N T (harsanyi G T)).v S :=
    Finset.sum_congr rfl fun T hT =>
      unanimity_inter (mem_nonemptySubsets.1 (Finset.mem_filter.1 hT).1).1 _ S
  have hn : ∑ T ∈ harsanyiNeg G, (unanimityGame G.N T (-harsanyi G T)).v (S ∩ G.N) =
      ∑ T ∈ harsanyiNeg G, (unanimityGame G.N T (-harsanyi G T)).v S :=
    Finset.sum_congr rfl fun T hT =>
      unanimity_inter (mem_nonemptySubsets.1 (Finset.mem_filter.1 hT).1).1 _ S
  rw [hp, hn]
  ring

/-- **Claim** (O&R, §14.4.2, p. 294). A value on `N` with SYM, DUM and ADD is determined:
`ψᵢ(v) = ∑_{α_T > 0} [i ∈ T] α_T/|T| − ∑_{α_T < 0} [i ∈ T] (−α_T)/|T|` (ADD applied to
`v + ∑_{α_T<0} (−α_T v_T) = ∑_{α_T>0} α_T v_T`, then claim 14.4 u with nonnegative weights). -/
theorem claim_14_4_v_value {N : Finset U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn N ψ)
    (hS : SatisfiesSYM N ψ) (hD : SatisfiesDUM N ψ) (hA : SatisfiesADD N ψ) (G : TUGame U)
    (hG : G.N = N) {i : U} (hi : i ∈ N) :
    ψ G i = ∑ T ∈ harsanyiPos G, (if i ∈ T then harsanyi G T / T.card else 0) -
      ∑ T ∈ harsanyiNeg G, (if i ∈ T then -harsanyi G T / T.card else 0) := by
  have h1 := value_eq_restrict hD hA G hG hi
  subst hG
  have h2 := congrArg (fun K => ψ K i) (claim_14_4_v_game G)
  rw [hA (restrictGame G)
      (gameSum G.N (harsanyiNeg G) fun T => unanimityGame G.N T (-harsanyi G T)) rfl rfl i hi,
    hA.sum (harsanyiNeg G) (fun T => unanimityGame G.N T (-harsanyi G T)) (fun _ _ => rfl) hi,
    hA.sum (harsanyiPos G) (fun T => unanimityGame G.N T (harsanyi G T)) (fun _ _ => rfl) hi]
    at h2
  have hp : ∑ T ∈ harsanyiPos G, ψ (unanimityGame G.N T (harsanyi G T)) i =
      ∑ T ∈ harsanyiPos G, (if i ∈ T then harsanyi G T / T.card else 0) :=
    Finset.sum_congr rfl fun T hT => by
      obtain ⟨hT', _⟩ := Finset.mem_filter.1 hT
      exact claim_14_4_u hv hS hD (mem_nonemptySubsets.1 hT').2 (mem_nonemptySubsets.1 hT').1
        _ hi
  have hn : ∑ T ∈ harsanyiNeg G, ψ (unanimityGame G.N T (-harsanyi G T)) i =
      ∑ T ∈ harsanyiNeg G, (if i ∈ T then -harsanyi G T / T.card else 0) :=
    Finset.sum_congr rfl fun T hT => by
      obtain ⟨hT', _⟩ := Finset.mem_filter.1 hT
      exact claim_14_4_u hv hS hD (mem_nonemptySubsets.1 hT').2 (mem_nonemptySubsets.1 hT').1
        _ hi
  linarith

/-- **Proposition 293.1(d)** (O&R, p. 293). The Shapley value is the only value on `N` that
satisfies SYM, DUM and ADD: any such value agrees with `φ` on every game on `N`. -/
theorem proposition_293_1_unique {N : Finset U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn N ψ)
    (hS : SatisfiesSYM N ψ) (hD : SatisfiesDUM N ψ) (hA : SatisfiesADD N ψ) (G : TUGame U)
    (hG : G.N = N) {i : U} (hi : i ∈ N) : ψ G i = shapley G i := by
  rw [claim_14_4_v_value hv hS hD hA G hG hi,
    claim_14_4_v_value (shapley_isValueOn N) (proposition_293_1_sym N)
      (proposition_293_1_dum N) (proposition_293_1_add N) G hG hi]

/-- **Proposition 293.1** (O&R, p. 293). A map is a value on `N` satisfying SYM, DUM and ADD
iff it coincides with the Shapley value on the games on `N`. -/
theorem proposition_293_1 (N : Finset U) (ψ : TUGame U → U → ℝ) :
    (IsValueOn N ψ ∧ SatisfiesSYM N ψ ∧ SatisfiesDUM N ψ ∧ SatisfiesADD N ψ) ↔
      ∀ G : TUGame U, G.N = N → ∀ i ∈ N, ψ G i = shapley G i := by
  constructor
  · rintro ⟨hv, hS, hD, hA⟩ G hG i hi
    exact proposition_293_1_unique hv hS hD hA G hG hi
  · intro h
    refine ⟨fun G hG => ?_, fun G hG i hi j hj hij => ?_, fun G hG i hi hd => ?_,
      fun G H hG hH i hi => ?_⟩
    · rw [Finset.sum_congr rfl fun i hi => h G hG i hi]
      exact shapley_isValueOn N G hG
    · rw [h G hG i hi, h G hG j hj]
      exact proposition_293_1_sym N G hG i hi j hj hij
    · rw [h G hG i hi]
      exact proposition_293_1_dum N G hG i hi hd
    · rw [h (gameAdd G H) hG i hi, h G hG i hi, h H hH i hi]
      exact proposition_293_1_add N G H hG hH i hi

/-! ### Comparison with MWG's axioms -/

/-- O&R's dummy notion for an MWG game on `Fin n`: `v(S ∪ {i}) − v(S) = v({i})` for `i ∉ S`. -/
def MWGIsORDummy {n : ℕ} (v : MWG.WelfareBargaining.Game n) (i : Fin n) : Prop :=
  ∀ S, i ∉ S → v (insert i S) - v S = v {i}

/-- O&R's interchangeability for an MWG game on `Fin n`. -/
def MWGIsORInterchangeable {n : ℕ} (v : MWG.WelfareBargaining.Game n) (i j : Fin n) : Prop :=
  ∀ S, i ∉ S → j ∉ S → v (insert i S) - v S = v (insert j S) - v S

/-- O&R's SYM for a solution on MWG games. -/
def MWGORSym {n : ℕ} (f : MWG.WelfareBargaining.Game n → Fin n → ℝ) : Prop :=
  ∀ v : MWG.WelfareBargaining.Game n, v ∅ = 0 → ∀ i j, MWGIsORInterchangeable v i j →
    f v i = f v j

/-- O&R's DUM for a solution on MWG games. -/
def MWGORDum {n : ℕ} (f : MWG.WelfareBargaining.Game n → Fin n → ℝ) : Prop :=
  ∀ v : MWG.WelfareBargaining.Game n, v ∅ = 0 → ∀ i, MWGIsORDummy v i → f v i = v {i}

omit [DecidableEq U] in
/-- MWG's dummy (a null player, `v(S ∪ {i}) = v(S)` for all `S`) is exactly an O&R dummy with
`v({i}) = 0`. -/
theorem mwg_null_iff_orDummy {n : ℕ} (v : MWG.WelfareBargaining.Game n) (hv : v ∅ = 0)
    (i : Fin n) : (∀ S, v (insert i S) = v S) ↔ MWGIsORDummy v i ∧ v {i} = 0 := by
  constructor
  · intro h
    have h0 : v {i} = 0 := by rw [← Finset.insert_empty, h ∅, hv]
    exact ⟨fun S _ => by rw [h S, sub_self, h0], h0⟩
  · rintro ⟨hd, h0⟩ S
    by_cases hiS : i ∈ S
    · rw [Finset.insert_eq_of_mem hiS]
    · linarith [hd S hiS]

omit [DecidableEq U] in
/-- O&R's DUM implies MWG's dummy axiom `CoopDummy`. -/
theorem coopDummy_of_mwgORDum {n : ℕ} {f : MWG.WelfareBargaining.Game n → Fin n → ℝ}
    (hf : MWGORDum f) : MWG.WelfareBargaining.CoopDummy f := by
  intro v i hv hnull
  obtain ⟨hd, h0⟩ := (mwg_null_iff_orDummy v hv i).1 hnull
  rw [hf v hv i hd, h0]

omit [DecidableEq U] in
/-- MWG's dummy axiom does not imply O&R's DUM: the zero solution on one-player games satisfies
`CoopDummy` but not DUM (in `v(S) = |S|` the player is an O&R dummy with `v({0}) = 1`). -/
theorem mwgORDum_strictly_stronger :
    MWG.WelfareBargaining.CoopDummy (fun (_ : MWG.WelfareBargaining.Game 1) (_ : Fin 1) =>
      (0 : ℝ)) ∧
      ¬MWGORDum (fun (_ : MWG.WelfareBargaining.Game 1) (_ : Fin 1) => (0 : ℝ)) := by
  refine ⟨fun _ _ _ _ => rfl, fun h => ?_⟩
  have hd : MWGIsORDummy (fun S : Finset (Fin 1) => (S.card : ℝ)) 0 := by
    intro S hS
    change ((insert 0 S).card : ℝ) - S.card = (({0} : Finset (Fin 1)).card : ℝ)
    rw [Finset.card_insert_of_notMem hS, Finset.card_singleton]
    push_cast
    ring
  have := h (fun S : Finset (Fin 1) => (S.card : ℝ)) (by simp) 0 hd
  simp at this

omit [DecidableEq U] in
/-- An O&R-interchangeable pair is invariant under the transposition of the two players. -/
theorem map_swap_of_mwgIsORInterchangeable {n : ℕ} {v : MWG.WelfareBargaining.Game n}
    {i j : Fin n} (h : MWGIsORInterchangeable v i j) (S : Finset (Fin n)) :
    v (S.map (Equiv.swap i j).toEmbedding) = v S := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [MWG.CoreFoundations.map_swap_of_iff (iff_of_true hi hj)]
  · rw [MWG.CoreFoundations.map_swap_of_mem_notMem hi hj]
    have e := h (S.erase i) (Finset.notMem_erase i S)
      (fun hx => hj (Finset.mem_of_mem_erase hx))
    rw [Finset.insert_erase hi] at e
    linarith
  · rw [Equiv.swap_comm, MWG.CoreFoundations.map_swap_of_mem_notMem hj hi]
    have e := h (S.erase j) (fun hx => hi (Finset.mem_of_mem_erase hx))
      (Finset.notMem_erase j S)
    rw [Finset.insert_erase hj] at e
    linarith
  · rw [MWG.CoreFoundations.map_swap_of_iff (iff_of_false hi hj)]

omit [DecidableEq U] in
/-- MWG's anonymity (`CoopSymmetric`) implies O&R's SYM. -/
theorem mwgORSym_of_coopSymmetric {n : ℕ} {f : MWG.WelfareBargaining.Game n → Fin n → ℝ}
    (hf : MWG.WelfareBargaining.CoopSymmetric f) : MWGORSym f := by
  intro v hv i j h
  have e := hf v (Equiv.swap i j) hv i
  rw [Equiv.swap_apply_left] at e
  have hfun : (fun S => v (S.map (Equiv.swap i j).toEmbedding)) = v :=
    funext (map_swap_of_mwgIsORInterchangeable h)
  rw [hfun] at e
  exact e

omit [DecidableEq U] in
/-- MWG 18's symmetry (`MWGSymmetric`, roles permuted) implies O&R's SYM. -/
theorem mwgORSym_of_mwgSymmetric {n : ℕ} {f : MWG.WelfareBargaining.Game n → Fin n → ℝ}
    (hf : MWG.CoreFoundations.MWGSymmetric f) : MWGORSym f := fun v hv i j h =>
  hf v v i j hv ((MWG.CoreFoundations.rolesPermuted_iff v v i j).2 fun S =>
    (map_swap_of_mwgIsORInterchangeable h S).symm)

omit [DecidableEq U] in
/-- O&R's SYM does not imply MWG's symmetry axioms: on two-player games, `f(v)ᵢ = v({0})`
satisfies SYM (all payoffs are equal) but neither `CoopSymmetric` nor `MWGSymmetric`. -/
theorem mwgORSym_not_symmetric :
    MWGORSym (fun (v : MWG.WelfareBargaining.Game 2) (_ : Fin 2) => v {0}) ∧
      ¬MWG.WelfareBargaining.CoopSymmetric
        (fun (v : MWG.WelfareBargaining.Game 2) (_ : Fin 2) => v {0}) ∧
      ¬MWG.CoreFoundations.MWGSymmetric
        (fun (v : MWG.WelfareBargaining.Game 2) (_ : Fin 2) => v {0}) := by
  set w : MWG.WelfareBargaining.Game 2 := fun S => if (1 : Fin 2) ∈ S then 1 else 0 with hw
  have hw0 : w ∅ = 0 := by simp [hw]
  have hmap : ({0} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {1} := by
    simp
  refine ⟨fun _ _ _ _ _ => rfl, fun h => ?_, fun h => ?_⟩
  · have e := h w (Equiv.swap 0 1) hw0 0
    simp only [hmap] at e
    simp [hw] at e
  · have hr : MWG.CoreFoundations.RolesPermuted w
        (fun S => w (S.map (Equiv.swap (0 : Fin 2) 1).toEmbedding)) 0 1 := by
      refine (MWG.CoreFoundations.rolesPermuted_iff _ _ 0 1).2 fun S => ?_
      rw [Finset.map_map]
      congr 1
      ext x
      simp
    have e := h _ _ 0 1 hw0 hr
    simp only [hmap] at e
    simp [hw] at e

/-- On a game on `N`, the MWG null-player property is the O&R dummy property with
`v({i}) = 0`. -/
theorem null_iff_isDummy_zero (G : TUGame U) (i : U) :
    (∀ S ⊆ G.N, G.v (insert i S) = G.v S) ↔ IsDummy G i ∧ G.v {i} = 0 := by
  constructor
  · intro h
    have h0 : G.v {i} = 0 := by
      rw [← Finset.insert_empty, h ∅ (Finset.empty_subset _), G.v_empty]
    refine ⟨fun S hS => ?_, h0⟩
    rw [margContrib, h S (hS.trans (Finset.erase_subset _ _)), sub_self, h0]
  · rintro ⟨hd, h0⟩ S hS
    by_cases hiS : i ∈ S
    · rw [Finset.insert_eq_of_mem hiS]
    · have hS' : S ⊆ G.N.erase i := fun x hx =>
        Finset.mem_erase.2 ⟨fun e => hiS (e ▸ hx), hS hx⟩
      have e := hd S hS'
      simp only [margContrib] at e
      linarith

/-! ### Exercise 294.2: independence of the axioms -/

/-- **Exercise 294.2(a)** (O&R, p. 294). The orderings of `N` in which `p` is first. -/
def firstOrderings (N : Finset U) (p : U) : Finset (Ordering N) :=
  Finset.univ.filter fun R => ∀ j : N, (j : U) = p ∨ p ∈ predecessors R j

/-- There is an ordering of `N` with `p` first (if `p ∈ N`). -/
theorem firstOrderings_nonempty {N : Finset U} {p : U} (hp : p ∈ N) :
    (firstOrderings N p).Nonempty := by
  have hpos : 0 < N.card := Finset.card_pos.2 ⟨p, hp⟩
  refine ⟨N.equivFin.trans (Equiv.swap (N.equivFin ⟨p, hp⟩) ⟨0, hpos⟩),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩⟩
  by_cases hj : (j : U) = p
  · exact Or.inl hj
  · right
    rw [mem_predecessors]
    refine ⟨hp, ?_⟩
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    have hjk : N.equivFin j ≠ N.equivFin ⟨p, hp⟩ := fun e =>
      hj (congrArg Subtype.val (N.equivFin.injective e))
    have hne : Equiv.swap (N.equivFin ⟨p, hp⟩) ⟨0, hpos⟩ (N.equivFin j) ≠ ⟨0, hpos⟩ := by
      intro e
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e
      exact hjk e
    exact lt_of_le_of_ne (Fin.le_iff_val_le_val.2 (Nat.zero_le _)) (Ne.symm hne)

/-- `p` is first in `R` iff `R` puts `p` in position `0`. -/
theorem mem_firstOrderings_iff {N : Finset U} {p : U} (hp : p ∈ N) (R : Ordering N) :
    R ∈ firstOrderings N p ↔ (R ⟨p, hp⟩ : ℕ) = 0 := by
  rw [firstOrderings, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hne
    obtain ⟨j, hj⟩ := R.surjective ⟨0, Finset.card_pos.2 ⟨p, hp⟩⟩
    rcases h j with e | hpj
    · apply hne
      have : j = ⟨p, hp⟩ := Subtype.ext e
      rw [← this, hj]
    · rw [mem_predecessors] at hpj
      obtain ⟨_, hlt⟩ := hpj
      rw [hj, Fin.lt_def] at hlt
      exact Nat.not_lt_zero _ hlt
  · intro h j
    by_cases e : (j : U) = p
    · exact Or.inl e
    · right
      rw [mem_predecessors]
      refine ⟨hp, ?_⟩
      have hne : R j ≠ R ⟨p, hp⟩ := fun h' => e (congrArg Subtype.val (R.injective h'))
      rw [Fin.lt_def, h]
      exact Nat.pos_of_ne_zero fun h0 => hne (Fin.ext (h0.trans h.symm))

/-- **Exercise 294.2(a)** (O&R, p. 294). There are `(|N| − 1)!` orderings of `N` with `p ∈ N`
first: the positions of `p` split the `|N|!` orderings into `|N|` classes of equal size. -/
theorem card_firstOrderings {N : Finset U} {p : U} (hp : p ∈ N) :
    (firstOrderings N p).card = (N.card - 1).factorial := by
  have hpos : 0 < N.card := Finset.card_pos.2 ⟨p, hp⟩
  set z : Fin N.card := ⟨0, hpos⟩
  have hfib : ∀ a : Fin N.card,
      (Finset.univ.filter fun R : Ordering N => R ⟨p, hp⟩ = a).card =
        (firstOrderings N p).card := by
    intro a
    refine Finset.card_bij (fun R _ => R.trans (Equiv.swap a z)) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR
      rw [mem_firstOrderings_iff hp]
      simp [hR.2, z]
    · intro R₁ _ R₂ _ h
      ext x
      have := congrArg (fun e => e x) h
      simp only [Equiv.trans_apply] at this
      rw [(Equiv.swap a z).injective this]
    · intro R hR
      refine ⟨R.trans (Equiv.swap a z), ?_, ?_⟩
      · rw [mem_firstOrderings_iff hp] at hR
        have hR' : R ⟨p, hp⟩ = z := Fin.ext hR
        simp [hR']
      · ext x
        simp
  have htot := Finset.card_eq_sum_card_fiberwise
    (f := fun R : Ordering N => R ⟨p, hp⟩) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, card_ordering, Finset.sum_congr rfl fun a _ => hfib a,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm, Nat.factorial_succ] at htot
  rw [hm, Nat.succ_sub_one]
  exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) htot).symm

/-- If `p` is first in `R` then `q ≠ p` is not a predecessor of `p`. -/
theorem notMem_predecessors_first {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) {R : Ordering N} (hR : R ∈ firstOrderings N p) :
    q ∉ predecessors R ⟨p, hp⟩ := by
  intro hqp
  rcases (Finset.mem_filter.1 hR).2 ⟨q, hq⟩ with e | hpq'
  · exact hpq e.symm
  · rw [coe_mem_predecessors R ⟨q, hq⟩ ⟨p, hp⟩] at hqp
    rw [mem_predecessors] at hpq'
    obtain ⟨_, h⟩ := hpq'
    exact lt_asymm h hqp

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψᵢ(v)` is the average marginal contribution of `i`
over the orderings of `N` in which the designated player `p` ("player 1") is first. -/
noncomputable def exerciseA (p : U) (G : TUGame U) (i : U) : ℝ :=
  if hi : i ∈ G.N then
    (1 / ((firstOrderings G.N p).card : ℝ)) *
      ∑ R ∈ firstOrderings G.N p, margContrib G (predecessors R ⟨i, hi⟩) i
  else 0

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` is a value on `N` (if `p ∈ N`). -/
theorem exercise_294_2_a_value {N : Finset U} {p : U} (hp : p ∈ N) :
    IsValueOn N (exerciseA p) := by
  intro G hG
  subst hG
  have hc : ((firstOrderings G.N p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (firstOrderings_nonempty hp).card_pos.ne'
  rw [← Finset.sum_coe_sort G.N]
  simp only [exerciseA, Finset.coe_mem, ↓reduceDIte, Subtype.coe_eta]
  rw [← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun R _ => sum_margContrib_ordering G R, Finset.sum_const,
    nsmul_eq_mul]
  field_simp

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` satisfies DUM (if `p ∈ N`). -/
theorem exercise_294_2_a_dum {N : Finset U} {p : U} (hp : p ∈ N) :
    SatisfiesDUM N (exerciseA p) := by
  intro G hG i hi hd
  subst hG
  have hc : ((firstOrderings G.N p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (firstOrderings_nonempty hp).card_pos.ne'
  simp only [exerciseA, hi, ↓reduceDIte]
  rw [Finset.sum_congr rfl fun R _ => hd _ (predecessors_subset_erase R ⟨i, hi⟩),
    Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` satisfies ADD. -/
theorem exercise_294_2_a_add {N : Finset U} (p : U) : SatisfiesADD N (exerciseA p) := by
  intro G H hG hH i hi
  obtain ⟨GN, Gv, Ge⟩ := G
  obtain ⟨HN, Hv, He⟩ := H
  simp only at hG hH
  subst hG hH
  simp only [exerciseA, gameAdd, hi, ↓reduceDIte]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [margContrib]
  ring

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` violates SYM when `N` has a second player `q`:
in `v_{p,q}` the players `p, q` are interchangeable, but `ψ_p = 0` and `ψ_q = 1`. -/
theorem exercise_294_2_a_not_sym {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) : ¬SatisfiesSYM N (exerciseA p) := by
  intro hS
  have hpT : p ∈ ({p, q} : Finset U) := Finset.mem_insert_self _ _
  have hqT : q ∈ ({p, q} : Finset U) := Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have h := hS (unanimityGame N {p, q} 1) rfl p hp q hq (unanimity_interchangeable hpT hqT)
  have hc : ((firstOrderings (unanimityGame N {p, q} 1).N p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (firstOrderings_nonempty (N := N) hp).card_pos.ne'
  have hp' : p ∈ (unanimityGame N {p, q} 1).N := hp
  have hq' : q ∈ (unanimityGame N {p, q} 1).N := hq
  have h0 : exerciseA p (unanimityGame N {p, q} 1) p = 0 := by
    simp only [exerciseA, hp', ↓reduceDIte]
    rw [Finset.sum_eq_zero fun R hR => ?_, mul_zero]
    refine unanimity_margContrib_eq_zero hqT ?_
    rw [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hpq, notMem_predecessors_first hp hq hpq hR⟩
  have h1 : exerciseA p (unanimityGame N {p, q} 1) q = 1 := by
    have hterm : ∀ R ∈ firstOrderings (unanimityGame N {p, q} 1).N p,
        margContrib (unanimityGame N {p, q} 1) (predecessors R ⟨q, hq'⟩) q = 1 := by
      intro R hR
      have hpR : p ∈ predecessors R ⟨q, hq'⟩ :=
        ((Finset.mem_filter.1 hR).2 ⟨q, hq'⟩).resolve_left (Ne.symm hpq)
      refine unanimity_margContrib_eq (Finset.insert_nonempty _ _) ?_ ?_
      · exact Finset.insert_subset (Finset.mem_insert_of_mem hpR)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      · exact fun hsub => notMem_predecessors R ⟨q, hq'⟩ (hsub hqT)
    simp only [exerciseA, hq', ↓reduceDIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [h0, h1] at h
  exact zero_ne_one h

omit [DecidableEq U] in
/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` is a value on `N`. -/
theorem exercise_294_2_b_value (N : Finset U) : IsValueOn N exerciseB := by
  intro G hG
  subst hG
  simp only [exerciseB, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : G.N.card = 0
  · rw [Finset.card_eq_zero.1 hc, G.v_empty]
    simp
  · have : (G.N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc
    field_simp

/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` satisfies SYM. -/
theorem exercise_294_2_b_sym (N : Finset U) : SatisfiesSYM N exerciseB :=
  fun _ _ _ _ _ _ _ => rfl

omit [DecidableEq U] in
/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` satisfies ADD. -/
theorem exercise_294_2_b_add (N : Finset U) : SatisfiesADD N exerciseB := by
  intro G H hG hH i _
  simp only [exerciseB, gameAdd, hG, hH]
  rw [add_div]

/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` violates DUM when `N` has two players:
in `v_{p}` the player `q ≠ p` is a dummy with `v({q}) = 0` but gets `1/|N|`. -/
theorem exercise_294_2_b_not_dum {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) : ¬SatisfiesDUM N exerciseB := by
  intro hD
  have hqT : q ∉ ({p} : Finset U) := by
    rw [Finset.mem_singleton]
    exact Ne.symm hpq
  obtain ⟨hd, h0⟩ := unanimity_isDummy_of_notMem (N := N) (c := 1) hqT
  have h := hD _ rfl q hq hd
  rw [h0] at h
  have hv : (unanimityGame N {p} 1).v N = 1 := by
    simp only [unanimity_v, Finset.singleton_nonempty, Finset.singleton_subset_iff, hp,
      and_self, ↓reduceIte]
  have hcard : (0 : ℝ) < N.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨p, hp⟩)
  simp only [exerciseB] at h
  change (unanimityGame N {p} 1).v N / N.card = 0 at h
  rw [hv, div_eq_zero_iff] at h
  rcases h with h | h
  · exact one_ne_zero h
  · exact hcard.ne' h

open Classical in
/-- **Exercise 294.2(c)** (O&R, p. 294). `D(v)`, the set of dummies of `v` in `N`. -/
noncomputable def dummySet (G : TUGame U) : Finset U :=
  G.N.filter fun i => IsDummy G i

open Classical in
/-- **Exercise 294.2(c)** (O&R, p. 294). `ψᵢ(v) = v({i})` for dummies and
`(v(N) − ∑_{j∈D(v)} v({j}))/|N ∖ D(v)|` for the other players. -/
noncomputable def exerciseC (G : TUGame U) (i : U) : ℝ :=
  if i ∈ dummySet G then G.v {i}
  else (G.v G.N - ∑ j ∈ dummySet G, G.v {j}) / (G.N \ dummySet G).card

/-- Membership in `D(v)`. -/
theorem mem_dummySet {G : TUGame U} {i : U} : i ∈ dummySet G ↔ i ∈ G.N ∧ IsDummy G i := by
  classical
  simp only [dummySet, Finset.mem_filter]

/-- `ψ` of Exercise 294.2(c) for a dummy. -/
theorem exerciseC_of_mem {G : TUGame U} {i : U} (h : i ∈ dummySet G) :
    exerciseC G i = G.v {i} := by
  simp only [exerciseC, h, ↓reduceIte]

/-- `ψ` of Exercise 294.2(c) for a non-dummy. -/
theorem exerciseC_of_notMem {G : TUGame U} {i : U} (h : i ∉ dummySet G) :
    exerciseC G i = (G.v G.N - ∑ j ∈ dummySet G, G.v {j}) / (G.N \ dummySet G).card := by
  simp only [exerciseC, h, ↓reduceIte]

/-- **Exercise 294.2(c)** (O&R, p. 294), the case `D(v) = N`: if every player is a dummy then
`v(S) = ∑_{j∈S} v({j})` for `S ⊆ N`, in particular `v(N) = ∑_{j∈N} v({j})`. -/
theorem sum_singletons_of_all_dummies {G : TUGame U} (h : ∀ i ∈ G.N, IsDummy G i) :
    ∀ S ⊆ G.N, G.v S = ∑ j ∈ S, G.v {j} := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [G.v_empty, Finset.sum_empty]
  | insert a s ha ih =>
    intro hS
    have hs : s ⊆ G.N := (Finset.subset_insert a s).trans hS
    have haN : a ∈ G.N := hS (Finset.mem_insert_self a s)
    have hs' : s ⊆ G.N.erase a := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => ha (e ▸ hx), hs hx⟩
    have e := h a haN s hs'
    simp only [margContrib] at e
    rw [Finset.sum_insert ha, ← ih hs]
    linarith

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` is a value on `N` (when `D(v) = N` the first
line of the formula is vacuous and efficiency uses `sum_singletons_of_all_dummies`). -/
theorem exercise_294_2_c_value (N : Finset U) : IsValueOn N exerciseC := by
  intro G hG
  subst hG
  have hDN : dummySet G ⊆ G.N := fun i hi => (mem_dummySet.1 hi).1
  rw [← Finset.sum_sdiff hDN,
    Finset.sum_congr rfl fun i hi => exerciseC_of_notMem (Finset.mem_sdiff.1 hi).2,
    Finset.sum_congr rfl fun i hi => exerciseC_of_mem hi, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : (G.N \ dummySet G).card = 0
  · have hall : ∀ i ∈ G.N, IsDummy G i := by
      intro i hi
      by_contra hd
      have : i ∈ G.N \ dummySet G :=
        Finset.mem_sdiff.2 ⟨hi, fun h => hd (mem_dummySet.1 h).2⟩
      rw [Finset.card_eq_zero.1 hc] at this
      exact Finset.notMem_empty i this
    have hDeq : dummySet G = G.N :=
      Finset.Subset.antisymm hDN fun i hi => mem_dummySet.2 ⟨hi, hall i hi⟩
    rw [hc, Nat.cast_zero, zero_mul, zero_add, hDeq]
    exact (sum_singletons_of_all_dummies hall G.N (Finset.Subset.refl _)).symm
  · have : ((G.N \ dummySet G).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc
    field_simp
    ring

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` satisfies SYM: a player interchangeable with a
dummy is a dummy with the same worth alone. -/
theorem exercise_294_2_c_sym (N : Finset U) : SatisfiesSYM N exerciseC := by
  intro G hG i hi j hj h
  subst hG
  by_cases hdi : IsDummy G i
  · have hdj : IsDummy G j := isDummy_of_interchangeable hj h.symm hdi
    rw [exerciseC_of_mem (mem_dummySet.2 ⟨hi, hdi⟩), exerciseC_of_mem (mem_dummySet.2 ⟨hj, hdj⟩),
      h.singleton]
  · have hdj : ¬IsDummy G j := fun hdj => hdi (isDummy_of_interchangeable hi h hdj)
    rw [exerciseC_of_notMem fun hm => hdi (mem_dummySet.1 hm).2,
      exerciseC_of_notMem fun hm => hdj (mem_dummySet.1 hm).2]

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` satisfies DUM. -/
theorem exercise_294_2_c_dum (N : Finset U) : SatisfiesDUM N exerciseC := by
  intro G hG i hi hd
  subst hG
  exact exerciseC_of_mem (mem_dummySet.2 ⟨hi, hd⟩)

/-- `ψ` of Exercise 294.2(c) when exactly two players `p, q` are not dummies and all other
players are dummies with worth `0` alone: `ψ_p = v(N)/2`. -/
theorem exerciseC_two {G : TUGame U} {p q : U} (hp : p ∈ G.N) (hq : q ∈ G.N) (hpq : p ≠ q)
    (hdp : ¬IsDummy G p) (hdq : ¬IsDummy G q)
    (hr : ∀ r ∈ G.N, r ≠ p → r ≠ q → IsDummy G r ∧ G.v {r} = 0) :
    exerciseC G p = G.v G.N / 2 := by
  rw [exerciseC_of_notMem fun hm => hdp (mem_dummySet.1 hm).2]
  have h0 : ∑ j ∈ dummySet G, G.v {j} = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hjN, hdj⟩ := mem_dummySet.1 hj
    exact (hr j hjN (fun e => hdp (e ▸ hdj)) fun e => hdq (e ▸ hdj)).2
  have hset : G.N \ dummySet G = {p, q} := by
    ext x
    simp only [Finset.mem_sdiff, mem_dummySet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hnd⟩
      by_contra hne
      rw [not_or] at hne
      exact hnd ⟨hx, (hr x hx hne.1 hne.2).1⟩
    · rintro (rfl | rfl)
      · exact ⟨hp, fun h => hdp h.2⟩
      · exact ⟨hq, fun h => hdq h.2⟩
  rw [h0, hset, Finset.card_pair hpq, sub_zero]
  norm_num

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` violates ADD when `N` has two players `p ≠ q`:
`ψ_p(v_{p,q}) = 1/2`, `ψ_p(v_{p}) = 1`, but `ψ_p(v_{p,q} + v_{p}) = 1`. -/
theorem exercise_294_2_c_not_add {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) : ¬SatisfiesADD N exerciseC := by
  intro hA
  set G1 := unanimityGame N {p, q} 1 with hG1
  set G2 := unanimityGame N {p} 1 with hG2
  have hnull : ∀ r, r ≠ p → r ≠ q → ∀ S, (gameAdd G1 G2).v (insert r S) =
      (gameAdd G1 G2).v S := by
    intro r hrp hrq S
    have h1 : r ∉ ({p, q} : Finset U) := by simp [hrp, hrq]
    have h2 : r ∉ ({p} : Finset U) := by simp [hrp]
    simp only [gameAdd, hG1, hG2, unanimity_null h1, unanimity_null h2]
  have hsub : {q} ⊆ N.erase p :=
    Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨Ne.symm hpq, hq⟩)
  have hsub' : {p} ⊆ N.erase q := Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨hpq, hp⟩)
  have hpqN : ({p, q} : Finset U) ⊆ N := Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  -- `ψ_p(v_{p,q}) = 1/2`
  have hG1p : exerciseC G1 p = 1 / 2 := by
    have hpq' : ({p, q} : Finset U) = {q, p} := Finset.pair_comm p q
    rw [exerciseC_two (G := G1) hp hq hpq (unanimity_pair_not_dummy hq hpq one_ne_zero)
      (by rw [hG1, hpq']; exact unanimity_pair_not_dummy hp (Ne.symm hpq) one_ne_zero)
      fun r _ hrp hrq => unanimity_isDummy_of_notMem (by simp [hrp, hrq])]
    have hpqN' : ({p, q} : Finset U) ⊆ G1.N := hpqN
    simp only [hG1, unanimity_v, Finset.insert_nonempty, true_and]
    simp only [← hG1, hpqN', ↓reduceIte]
  -- `ψ_p(v_{p}) = 1`
  have hG2p : exerciseC G2 p = 1 := by
    have hd : IsDummy G2 p := by
      intro S hS
      have hpS : p ∉ S := fun h => by simpa using hS h
      rw [unanimity_margContrib_eq (Finset.singleton_nonempty p)
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self p S))
        (fun h => hpS (Finset.singleton_subset_iff.1 h))]
      simp [hG2, unanimity_v]
    rw [exerciseC_of_mem (mem_dummySet.2 ⟨hp, hd⟩)]
    simp [hG2, unanimity_v]
  -- the worth of `v_{p,q} + v_{p}`
  have kv : ∀ S, (gameAdd G1 G2).v S =
      (if ({p, q} : Finset U) ⊆ S then 1 else 0) + (if p ∈ S then 1 else 0) := by
    intro S
    simp only [gameAdd, hG1, hG2, unanimity_v, Finset.insert_nonempty,
      Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff]
  have k1 : ({p, q} : Finset U) ⊆ insert p {q} := Finset.Subset.refl _
  have k2 : p ∈ insert p ({q} : Finset U) := Finset.mem_insert_self _ _
  have k3 : ¬({p, q} : Finset U) ⊆ {q} := fun h =>
    hpq (Finset.mem_singleton.1 (h (Finset.mem_insert_self _ _)))
  have k4 : p ∉ ({q} : Finset U) := fun h => hpq (Finset.mem_singleton.1 h)
  have k5 : ¬({p, q} : Finset U) ⊆ {p} := fun h =>
    hpq (Finset.mem_singleton.1 (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))).symm
  have k6 : p ∈ ({p} : Finset U) := Finset.mem_singleton_self p
  have k7 : ({p, q} : Finset U) ⊆ insert q {p} := Finset.insert_subset
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  have k8 : p ∈ insert q ({p} : Finset U) := Finset.mem_insert_of_mem (Finset.mem_singleton_self p)
  -- `ψ_p(v_{p,q} + v_{p}) = 1`
  have hKp : exerciseC (gameAdd G1 G2) p = 1 := by
    have hdp : ¬IsDummy (gameAdd G1 G2) p := by
      intro hd
      have e := hd {q} hsub
      simp only [margContrib, kv, k1, k2, k3, k4, k5, k6, ↓reduceIte] at e
      norm_num at e
    have hdq : ¬IsDummy (gameAdd G1 G2) q := by
      intro hd
      have e := hd {p} hsub'
      simp only [margContrib, kv, k7, k8, k3, k4, k5, k6, ↓reduceIte] at e
      norm_num at e
    rw [exerciseC_two (G := gameAdd G1 G2) hp hq hpq hdp hdq
      fun r _ hrp hrq => isDummy_of_null (hnull r hrp hrq)]
    have hN : (gameAdd G1 G2).N = N := rfl
    rw [hN, kv]
    simp only [hpqN, hp, ↓reduceIte]
    norm_num
  have h := hA G1 G2 rfl rfl p hp
  rw [hKp, hG1p, hG2p] at h
  norm_num at h

/-- **Exercise 294.2** (O&R, p. 294), the one-player case: with `N = {p}` efficiency alone
forces `ψ_p(v) = v({p}) = φ_p(v)`, so the failures in (a)–(c) need two players. -/
theorem exercise_294_2_singleton {p : U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn {p} ψ)
    (G : TUGame U) (hG : G.N = {p}) : ψ G p = shapley G p := by
  have h1 := hv G hG
  have h2 := shapley_isValueOn {p} G hG
  rw [Finset.sum_singleton] at h1 h2
  rw [h1, h2]

/-! ### §14.4.3 Cost-sharing (claims 14.4 w–x) -/

/-- **Claim** (O&R, §14.4.3, p. 296). For a cost game `⟨N, C⟩`, the Shapley payments cover the
total cost: `∑_{i∈N} φᵢ(C) = C(N)`. -/
theorem claim_14_4_w (C : TUGame U) : ∑ i ∈ C.N, shapley C i = C.v C.N :=
  shapley_efficient C

/-- **Claim** (O&R, §14.4.3, p. 296–297), DUM: a player whose marginal cost is the same
constant `c` whatever group is being served pays `c`. -/
theorem claim_14_4_x_dum (C : TUGame U) {i : U} (hi : i ∈ C.N) (c : ℝ)
    (h : ∀ S ⊆ C.N.erase i, C.v (insert i S) - C.v S = c) : shapley C i = c := by
  have hc : C.v {i} = c := by
    have e := h ∅ (Finset.empty_subset _)
    rwa [Finset.insert_empty, C.v_empty, sub_zero] at e
  rw [claim_14_4_r C hi fun S hS => (h S hS).trans hc.symm, hc]

/-- **Claim** (O&R, §14.4.3, p. 297), SYM: two players with the same marginal costs pay the
same. -/
theorem claim_14_4_x_sym (C : TUGame U) {i j : U} (hi : i ∈ C.N) (hj : j ∈ C.N)
    (h : ∀ S ⊆ (C.N.erase i).erase j, C.v (insert i S) - C.v S = C.v (insert j S) - C.v S) :
    shapley C i = shapley C j :=
  shapley_eq_of_interchangeable C ⟨i, hi⟩ ⟨j, hj⟩ h

/-- **Claim** (O&R, §14.4.3, p. 297), ADD: the payment for two services is the sum of the
payments for each. -/
theorem claim_14_4_x_add (C D : TUGame U) (hD : D.N = C.N) {i : U} (hi : i ∈ C.N) :
    shapley (gameAdd C D) i = shapley C i + shapley D i :=
  proposition_293_1_add C.N C D rfl hD i hi

/-- **Claim** (O&R, §14.4.2, p. 292), printed reading false. If "coalition" excludes `∅`, the
first form of "interchangeable" does not imply the second, and the Shapley value violates the
resulting SYM: in `v_{0}` on `N = {0, 1}` there is no nonempty `S ⊆ N ∖ {0, 1}`, but
`v({1}) = 0 ≠ 1 = v({0})` and `φ = (1, 0)`. -/
theorem claim_14_4_o_printed_false :
    ∃ G : TUGame (Fin 2), G.N = Finset.univ ∧ IsInterchangeableNonempty G 0 1 ∧
      ¬(∀ S ⊆ G.N, (0 : Fin 2) ∈ S → (1 : Fin 2) ∉ S → G.v (insert 1 (S.erase 0)) = G.v S) ∧
      shapley G 0 ≠ shapley G 1 := by
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  set G : TUGame (Fin 2) := unanimityGame Finset.univ {0} 1 with hG
  refine ⟨G, rfl, ?_, ?_, ?_⟩
  · rintro S hS ⟨x, hx⟩
    have hx' := hS hx
    simp only [Finset.mem_erase] at hx'
    fin_cases x <;> simp_all
  · intro h
    have e := h {0} (Finset.subset_univ _) (Finset.mem_singleton_self 0) (by decide)
    simp [hG, unanimity_v] at e
  · obtain ⟨hd, h0⟩ := unanimity_isDummy_of_notMem (N := Finset.univ) (c := 1) h10
    have h1 : shapley G 1 = 0 := by
      rw [claim_14_4_r G (Finset.mem_univ (1 : Fin 2)) hd, h0]
    have he := shapley_efficient G
    rw [show G.N = Finset.univ from rfl, Fin.sum_univ_two, h1, add_zero] at he
    rw [he, h1]
    simp [hG, unanimity_v]
end OR.ShapleyValue
