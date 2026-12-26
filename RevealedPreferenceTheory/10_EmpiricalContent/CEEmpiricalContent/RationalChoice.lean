/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEEmpiricalContent.RelationalStructures
import CEFoundations.UtilityRepresentation

/-!
# The empirical content of rational choice

Chambers and Echenique, *Revealed Preference Theory*, Chapter 13 (pp. 186-192): Popper's swans,
the axioms of a weak order and its strict part, the theories of rational choice and of utility
maximization, the data sets `D₁` and `D₂`, and the sense in which the generalized axiom of
revealed preference (GARP) is the empirical content of completeness and transitivity.

Display (13.1) allows only the closing comparison of a cycle to be strict. That is enough when
every observed strict comparison is also observed as a weak one, but not for general data sets:
`D₂` satisfies (13.1) and falsifies the theory (`claim_13_0_display_13_1_printed_false`). The
corrected axioms allow every link to be weak or strict (`claim_13_1_garp`).
-/

namespace CE.EmpiricalContent

open CE.Foundations Relation

universe u

/-! ### Cycles indexed by `Fin (m + 1)` -/

/-- A transitive relation holds between any two members of a cycle. -/
theorem fin_cycle_all {X : Type*} {B : X → X → Prop} (hr : ∀ x, B x x)
    (ht : ∀ x y z, B x y → B y z → B x z) {m : ℕ} {x : Fin (m + 1) → X}
    (h : ∀ i, B (x i) (x (i + 1))) (i j : Fin (m + 1)) : B (x i) (x j) := by
  have h0 : ∀ j, B (x 0) (x j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact hr _
    | succ k ih =>
      have := h k.castSucc
      rw [Fin.coeSucc_eq_succ] at this
      exact ht _ _ _ ih this
  have h1 : ∀ j, B (x j) (x (Fin.last m)) := by
    intro j
    induction j using Fin.reverseInduction with
    | last => exact hr _
    | cast k ih =>
      have := h k.castSucc
      rw [Fin.coeSucc_eq_succ] at this
      exact ht _ _ _ this ih
  have h2 := h (Fin.last m)
  rw [Fin.last_add_one] at h2
  exact ht _ _ _ (h1 i) (ht _ _ _ h2 (h0 j))

/-- Cycles in which each comparison is weak or strict and at least one is strict: the pair
`⟨R ∪ P, P⟩` is acyclic iff there are none. -/
theorem acyclic_iff_no_mixed_cycle {X : Type*} {R P : X → X → Prop} :
    AcyclicPair (fun x y => R x y ∨ P x y) P ↔
      ¬ ∃ (m : ℕ) (s : Fin (m + 1) → Bool) (x : Fin (m + 1) → X), (∃ i, s i = true) ∧
        ∀ i, if s i = true then P (x i) (x (i + 1)) else R (x i) (x (i + 1)) := by
  constructor
  · rintro h ⟨m, s, x, ⟨i, hi⟩, hx⟩
    have h1 : ∀ i, ReflTransGen (fun x y => R x y ∨ P x y) (x i) (x (i + 1)) := by
      intro i
      have := hx i
      split_ifs at this
      · exact ReflTransGen.single (Or.inr this)
      · exact ReflTransGen.single (Or.inl this)
    have h2 := hx i
    rw [hi] at h2
    exact h _ _ (fin_cycle_all (fun _ => ReflTransGen.refl) (fun _ _ _ => ReflTransGen.trans)
      h1 (i + 1) i) (by simpa using h2)
  · intro h
    rw [claim_1_3_acyclic_iff_no_cycle]
    rintro ⟨L, x, hL, hR, hP⟩
    classical
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by lia⟩
    refine h ⟨m, fun i => decide (P (x i) (x (i + 1 : Fin (m + 1)))), fun i => x i,
      ⟨Fin.last m, ?_⟩, fun i => ?_⟩
    · simpa using hP
    · split_ifs with hi
      · simpa using hi
      · have hi' : ¬ P (x i) (x (i + 1 : Fin (m + 1))) := by simpa using hi
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · rw [Fin.coeSucc_eq_succ] at hi' ⊢
          have := hR k (by lia)
          simp only [Fin.val_castSucc, Fin.val_succ] at hi' ⊢
          exact this.resolve_right hi'
        · exact absurd (by simpa using hP) hi'

/-- Cycles in which only the closing comparison is strict. -/
theorem acyclic_iff_no_closing_cycle {X : Type*} {R P : X → X → Prop} :
    AcyclicPair R P ↔ ¬ ∃ (m : ℕ) (x : Fin (m + 1) → X),
      ∀ i, if i = Fin.last m then P (x i) (x (i + 1)) else R (x i) (x (i + 1)) := by
  rw [claim_1_3_acyclic_iff_no_cycle, not_iff_not]
  constructor
  · rintro ⟨L, x, hL, hR, hP⟩
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by lia⟩
    refine ⟨m, fun i => x i, fun i => ?_⟩
    split_ifs with hi
    · subst hi
      simpa using hP
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · rw [Fin.coeSucc_eq_succ]
        simpa using hR k (by lia)
      · exact absurd rfl hi
  · rintro ⟨m, x, hx⟩
    refine ⟨m + 1, fun k => x (Fin.ofNat (m + 1) k), by lia, fun i hi => ?_, ?_⟩
    · have hne : (⟨i, by lia⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_last] at this
        lia
      have := hx ⟨i, by lia⟩
      simp only [hne, ↓reduceIte] at this
      have e1 : Fin.ofNat (m + 1) i = ⟨i, by lia⟩ := Fin.ext (Nat.mod_eq_of_lt (by lia))
      have e2 : Fin.ofNat (m + 1) (i + 1) = (⟨i, by lia⟩ : Fin (m + 1)) + 1 := by
        have : (⟨i, by lia⟩ : Fin (m + 1)) = (⟨i, by lia⟩ : Fin m).castSucc := rfl
        rw [this, Fin.coeSucc_eq_succ]
        exact Fin.ext (Nat.mod_eq_of_lt (by lia))
      beta_reduce
      rw [e1, e2]
      exact this
    · have := hx (Fin.last m)
      simp only [↓reduceIte, Fin.last_add_one] at this
      have e1 : Fin.ofNat (m + 1) (m + 1 - 1) = Fin.last m := Fin.ext (Nat.mod_eq_of_lt (by lia))
      have e2 : Fin.ofNat (m + 1) 0 = 0 := rfl
      beta_reduce
      rw [e1, e2]
      exact this

/-! ### Popper's swans (p. 186) -/

/-- The language of swans: two unary symbols, `0` for white and `1` for black. -/
def swanLang : Language := ⟨Fin 2, fun _ => 1, inferInstance, fun _ => Nat.one_pos⟩

/-- "All swans are white" (and none is black). -/
def allWhite : Theory.{u} swanLang where
  mem M := ∀ a : M.carrier, M.rel (0 : Fin 2) (fun _ => a) ∧ ¬ M.rel (1 : Fin 2) (fun _ => a)
  iso_closed M N := by
    rintro ⟨e, he⟩ hM b
    have h0 := he (0 : Fin 2) (fun _ => e.symm b)
    have h1 := he (1 : Fin 2) (fun _ => e.symm b)
    have : e ∘ (fun _ => e.symm b) = fun _ : Fin 1 => b := funext fun _ => e.apply_symm_apply b
    exact ⟨this ▸ h0.1 (hM _).1, fun h => (hM _).2 (h1.2 (this.symm ▸ h))⟩

/-- "There exists a black swan." -/
def someBlack : Theory.{u} swanLang where
  mem M := ∃ a : M.carrier, M.rel (1 : Fin 2) (fun _ => a)
  iso_closed _ _ := fun ⟨e, he⟩ ⟨a, ha⟩ => ⟨e a, (he (1 : Fin 2) (fun _ => a)).1 ha⟩

/-- The universal theory is falsified by the observation of a single black swan (p. 186). -/
theorem claim_13_0_all_white_falsifiable :
    Falsifies (⟨⟨PUnit, inferInstance, fun R _ => R = (1 : Fin 2)⟩, inferInstanceAs (Finite PUnit)⟩
      : Dataset.{u} swanLang) allWhite := by
  rintro ⟨M, hM, f, -, hr⟩
  exact (hM (f PUnit.unit)).2 (hr (1 : Fin 2) (fun _ => PUnit.unit) rfl)

/-- The existential theory cannot be falsified (p. 186): every data set is consistent with it,
and it has no empirical content at all. -/
theorem claim_13_0_some_black_not_falsifiable :
    (∀ D : Dataset.{u} swanLang, Rationalizable someBlack D) ∧
      ∀ M : RelStructure.{u} swanLang, (ec someBlack).mem M := by
  have h : ∀ D : Dataset.{u} swanLang, Rationalizable someBlack D := by
    intro D
    refine ⟨⟨Option D.obs.carrier, ⟨none⟩, fun R v => R = (1 : Fin 2) ∨
      ∃ w, D.obs.rel R w ∧ v = some ∘ w⟩, ⟨none, Or.inl rfl⟩, some, Option.some_injective _, ?_⟩
    exact fun R v hv => Or.inr ⟨v, hv, rfl⟩
  exact ⟨h, fun M D hD => absurd (h D) hD⟩

/-! ### Rational choice and utility maximization -/

/-- The language with a symbol `0` for revealed weak preference and a symbol `1` for revealed
strict preference (p. 188). -/
abbrev prefLang : Language := binLang (Fin 2)

/-- `T_wo`, the theory of rational choice (p. 189): `≽` is a preference relation and `≻` is its
strict part. -/
def weakOrderTheory : Theory.{u} prefLang where
  mem M := IsPreference (M.bin 0) ∧ ∀ a b, M.bin 1 a b ↔ StrictPart (M.bin 0) a b
  iso_closed M N h := by
    obtain ⟨e, he⟩ := bin_isomorphic_iff.1 h
    have h' : ∀ R a b, N.bin R a b ↔ M.bin R (e.symm a) (e.symm b) := fun R a b => by
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
    rintro ⟨hp, hs⟩
    refine ⟨⟨fun a b => ?_, fun a b c => ?_⟩, fun a b => ?_⟩
    · rw [h', h']
      exact hp.complete _ _
    · rw [h', h', h']
      exact hp.trans _ _ _
    · unfold StrictPart
      rw [h', h', h']
      exact hs _ _

/-- The axioms (I), (II), (III) of p. 187 axiomatize `T_wo`. -/
theorem claim_13_0_axiomatization (M : RelStructure.{u} prefLang) :
    weakOrderTheory.mem M ↔ (∀ x y, M.bin 0 x y ∨ M.bin 0 y x) ∧
      (∀ x y z, M.bin 0 x y ∧ M.bin 0 y z → M.bin 0 x z) ∧
        ∀ x y, M.bin 1 x y ↔ M.bin 0 x y ∧ ¬ M.bin 0 y x :=
  ⟨fun ⟨hp, hs⟩ => ⟨hp.complete, fun x y z h => hp.trans x y z h.1 h.2, hs⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun x y z h h' => h2 x y z ⟨h, h'⟩⟩, h3⟩⟩

/-- `T_u`, the theory of utility maximization (p. 190). -/
def utilityTheory : Theory.{u} prefLang where
  mem M := weakOrderTheory.mem M ∧ ∃ u : M.carrier → ℝ, Represents u (M.bin 0)
  iso_closed M N h := by
    rintro ⟨hM, u, hu⟩
    refine ⟨weakOrderTheory.iso_closed M N h hM, ?_⟩
    obtain ⟨e, he⟩ := bin_isomorphic_iff.1 h
    refine ⟨u ∘ e.symm, fun a b => ?_⟩
    have := (he 0 (e.symm a) (e.symm b)).symm.trans (hu _ _)
    rwa [e.apply_symm_apply, e.apply_symm_apply] at this

/-- The structure of a relation and its strict part. -/
abbrev prefStr (α : Type u) [Nonempty α] (R P : α → α → Prop) : RelStructure.{u} prefLang :=
  binStr α ![R, P]

theorem prefStr_mem {α : Type u} [Nonempty α] {R : α → α → Prop} (hR : IsPreference R) :
    weakOrderTheory.mem (prefStr α R (StrictPart R)) := ⟨hR, fun _ _ => Iff.rfl⟩

/-- `T_u` is strictly more stringent than `T_wo` (p. 190): some preference relations have no
utility representation. -/
theorem claim_13_1_utility_ssubset :
    utilityTheory.{u}.Sub weakOrderTheory ∧
      ∃ M : RelStructure.{u} prefLang, weakOrderTheory.mem M ∧ ¬ utilityTheory.mem M := by
  refine ⟨fun M hM => hM.1, ?_⟩
  obtain ⟨B, hB, -⟩ := theorem_1_4 (X := ULift.{u} (Set ℝ)) (R := fun x y => x = y)
    ⟨fun _ => rfl, fun _ _ _ h h' => h.trans h', fun _ _ hne h => absurd h hne⟩
  refine ⟨prefStr _ B (StrictPart B), prefStr_mem ⟨hB.complete, hB.trans⟩, ?_⟩
  rintro ⟨-, u, hu⟩
  have hu' : Represents u B := hu
  refine Function.cantor_injective (fun s => u ⟨s⟩) fun s t hst => ?_
  have hst' : u ⟨s⟩ = u ⟨t⟩ := hst
  by_contra hne
  exact hB.antisymm ⟨s⟩ ⟨t⟩ (fun h => hne (congrArg ULift.down h))
    ((hu' _ _).2 hst'.ge) ((hu' _ _).2 hst'.le)

/-- Every `T_wo`-rationalizable data set is `T_u`-rationalizable (p. 190). -/
theorem claim_13_1_utility_same_data (D : Dataset.{u} prefLang) :
    Rationalizable utilityTheory D ↔ Rationalizable weakOrderTheory D := by
  refine ⟨fun ⟨M, hM, h⟩ => ⟨M, hM.1, h⟩, ?_⟩
  rintro ⟨M, ⟨hp, hs⟩, h⟩
  obtain ⟨f, hf, hr⟩ := bin_embeds_iff.1 h
  have := D.finite
  have := D.obs.nonempty
  have hB : IsPreference (fun a b => M.bin 0 (f a) (f b)) :=
    ⟨fun _ _ => hp.complete _ _, fun _ _ _ => hp.trans _ _ _⟩
  have hC : Countable D.obs.carrier := Finite.to_countable
  have hu := theorem_1_1_countable hB
  refine ⟨prefStr _ _ (StrictPart fun a b => M.bin 0 (f a) (f b)), ⟨prefStr_mem hB, hu⟩,
    bin_embeds_iff.2 ⟨id, Function.injective_id, ?_⟩⟩
  intro R a b hab
  fin_cases R
  · exact hr 0 a b hab
  · exact (hs _ _).1 (hr 1 a b hab)

/-- `T_u` and `T_wo` have the same empirical content (p. 190). In particular the existence of a
countable order-dense set adds nothing falsifiable to rational choice (p. 186). -/
theorem claim_13_1_utility_same_content : ec utilityTheory.{u} = ec weakOrderTheory :=
  (claim_13_1_same_ec_iff _ _).2 claim_13_1_utility_same_data

/-- Completeness cannot be falsified (p. 188): every data set is consistent with it. -/
def completeTheory : Theory.{u} prefLang where
  mem M := CompleteRel (M.bin 0)
  iso_closed M N h := by
    obtain ⟨e, he⟩ := bin_isomorphic_iff.1 h
    intro hc a b
    have := hc (e.symm a) (e.symm b)
    rwa [he, he, e.apply_symm_apply, e.apply_symm_apply] at this

theorem claim_13_0_completeness_not_falsifiable (D : Dataset.{u} prefLang) :
    Rationalizable completeTheory D := by
  have := D.obs.nonempty
  refine ⟨binStr D.obs.carrier fun _ _ _ => True, fun _ _ => Or.inl trivial,
    bin_embeds_iff.2 ⟨id, Function.injective_id, fun _ _ _ _ => trivial⟩⟩

/-- A violation of transitivity falsifies the theory (p. 188): `x ≽ y`, `y ≽ z` and `z ≻ x`. -/
theorem claim_13_0_transitivity_falsifiable (D : Dataset.{u} prefLang) {x y z : D.obs.carrier}
    (h1 : D.obs.bin 0 x y) (h2 : D.obs.bin 0 y z) (h3 : D.obs.bin 1 z x) :
    Falsifies D weakOrderTheory := by
  rintro ⟨M, ⟨hp, hs⟩, h⟩
  obtain ⟨f, -, hr⟩ := bin_embeds_iff.1 h
  exact ((hs _ _).1 (hr 1 _ _ h3)).2 (hp.trans _ _ _ (hr 0 _ _ h1) (hr 0 _ _ h2))

/-! ### The data sets `D₁` and `D₂` -/

/-- The data set `D₁` (p. 188): `a ≽ b` and `b ≽ c` are observed, no strict comparison is. -/
def dataOne : Dataset.{0} prefLang :=
  ⟨prefStr (Fin 3) (fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)) fun _ _ => False,
    inferInstanceAs (Finite (Fin 3))⟩

/-- The data set `D₂` (p. 190): `a ≻ b ≻ c ≻ a` is observed, no weak comparison is. -/
def dataTwo : Dataset.{0} prefLang :=
  ⟨prefStr (Fin 3) (fun _ _ => False) fun x y => y = x + 1, inferInstanceAs (Finite (Fin 3))⟩

/-- The structure of the letters of the English alphabet in lexicographic order (p. 189): the
letter `a` is the best one. -/
def letterStr : RelStructure.{0} prefLang := prefStr (Fin 26) (fun x y => x ≤ y) fun x y => x < y

theorem claim_13_1_letters :
    utilityTheory.mem letterStr ∧ Rationalizes letterStr dataOne := by
  have hp : IsPreference fun x y : Fin 26 => x ≤ y := ⟨le_total, fun _ _ _ => le_trans⟩
  have hu := theorem_1_1_countable hp
  refine ⟨⟨⟨hp, fun a b => ?_⟩, hu⟩,
    bin_embeds_iff.2 ⟨Fin.castLE (by norm_num), Fin.castLE_injective _, fun R a b hab => ?_⟩⟩
  · exact lt_iff_le_not_ge
  · fin_cases R
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Fin.castLE (by decide : 3 ≤ 26) (0 : Fin 3) ≤
          Fin.castLE (by decide : 3 ≤ 26) (1 : Fin 3)
        decide
      · change Fin.castLE (by decide : 3 ≤ 26) (1 : Fin 3) ≤
          Fin.castLE (by decide : 3 ≤ 26) (2 : Fin 3)
        decide
    · exact hab.elim

/-- `T_wo` and `T_u` rationalize `D₁` (pp. 189-190). -/
theorem claim_13_1_data_one :
    Rationalizable weakOrderTheory dataOne ∧ Rationalizable utilityTheory dataOne :=
  ⟨⟨_, claim_13_1_letters.1.1, claim_13_1_letters.2⟩, _, claim_13_1_letters⟩

/-- In the structure of the letters `a` is strictly preferred to `c`, which is not observed in
`D₁` (p. 190). -/
theorem claim_13_1_letters_strict :
    letterStr.bin 1 (0 : Fin 26) (2 : Fin 26) ∧
      ¬ dataOne.obs.bin 0 (0 : Fin 3) (2 : Fin 3) ∧
        ¬ dataOne.obs.bin 1 (0 : Fin 3) (2 : Fin 3) := by
  refine ⟨?_, ?_, fun h => h⟩
  · change (0 : Fin 26) < 2
    decide
  · change ¬ (((0 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) ∨ ((0 : Fin 3) = 1 ∧ (2 : Fin 3) = 2))
    decide

/-- `D₂` falsifies `T_wo` and `T_u` (p. 190). -/
theorem claim_13_1_data_two :
    Falsifies dataTwo weakOrderTheory ∧ Falsifies dataTwo utilityTheory := by
  have h : Falsifies dataTwo weakOrderTheory := by
    rintro ⟨M, ⟨hp, hs⟩, h⟩
    obtain ⟨f, -, hr⟩ := bin_embeds_iff.1 h
    have h1 := (hs _ _).1 (hr 1 (0 : Fin 3) (1 : Fin 3) rfl)
    have h2 := (hs _ _).1 (hr 1 (1 : Fin 3) (2 : Fin 3) rfl)
    have h3 := (hs _ _).1 (hr 1 (2 : Fin 3) (0 : Fin 3) rfl)
    exact h3.2 (hp.trans _ _ _ h1.1 h2.1)
  exact ⟨h, fun h' => h ((claim_13_1_utility_same_data _).1 h')⟩

/-! ### GARP as an UNCAF axiomatization -/

/-- The axiom `∀ x₀ … ∀ xₘ ¬ ⋀ᵢ (xᵢ Rᵢ xᵢ₊₁)`, indices modulo `m + 1`, where `Rᵢ` is `≻` if `s i`
is true and `≽` otherwise. -/
noncomputable def cycleAxiom (m : ℕ) (s : Fin (m + 1) → Bool) : UncafAxiom prefLang :=
  mkAxiom (V := Fin (m + 1))
    ((List.finRange (m + 1)).map fun i => binAtom (if s i = true then 1 else 0) i (i + 1))
    (by simp [List.finRange_succ])

theorem cycleAxiom_trueIn (m : ℕ) (s : Fin (m + 1) → Bool) (M : RelStructure.{u} prefLang) :
    (cycleAxiom m s).TrueIn M ↔ ¬ ∃ x : Fin (m + 1) → M.carrier,
      ∀ i, if s i = true then M.bin 1 (x i) (x (i + 1)) else M.bin 0 (x i) (x (i + 1)) := by
  unfold cycleAxiom
  rw [mkAxiom_trueIn, not_exists]
  refine forall_congr' fun v => not_congr ?_
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  rw [binAtom_holds]
  split_ifs <;> exact Iff.rfl

/-- GARP for data in which a strict comparison need not be recorded as a weak one: all cycles
with weak and strict links, at least one of them strict, are ruled out. -/
def garpAxioms : Set (UncafAxiom prefLang) :=
  {φ | ∃ (m : ℕ) (s : Fin (m + 1) → Bool), (∃ i, s i = true) ∧ φ = cycleAxiom m s}

/-- Display (13.1) as printed (p. 187): for every length, the cycles in which the closing
comparison is strict and all others are weak. -/
def printedAxioms : Set (UncafAxiom prefLang) :=
  {φ | ∃ m : ℕ, φ = cycleAxiom m fun i => decide (i = Fin.last m)}

theorem garpAxioms_iff (M : RelStructure.{u} prefLang) : (theoryOf garpAxioms).mem M ↔
    AcyclicPair (fun x y => M.bin 0 x y ∨ M.bin 1 x y) (M.bin 1) := by
  rw [acyclic_iff_no_mixed_cycle]
  constructor
  · rintro h ⟨m, s, x, hs, hx⟩
    exact (cycleAxiom_trueIn m s M).1 (h _ ⟨m, s, hs, rfl⟩) ⟨x, hx⟩
  · rintro h φ ⟨m, s, hs, rfl⟩
    exact (cycleAxiom_trueIn m s M).2 fun ⟨x, hx⟩ => h ⟨m, s, x, hs, hx⟩

/-- Display (13.1) expresses acyclicity of the pair `⟨≽, ≻⟩` (p. 187). -/
theorem claim_13_0_display_13_1 (M : RelStructure.{u} prefLang) :
    (theoryOf printedAxioms).mem M ↔ AcyclicPair (M.bin 0) (M.bin 1) := by
  rw [acyclic_iff_no_closing_cycle]
  constructor
  · rintro h ⟨m, x, hx⟩
    refine (cycleAxiom_trueIn m _ M).1 (h _ ⟨m, rfl⟩) ⟨x, fun i => ?_⟩
    simpa using hx i
  · rintro h φ ⟨m, rfl⟩
    exact (cycleAxiom_trueIn m _ M).2 fun ⟨x, hx⟩ => h ⟨m, x, fun i => by simpa using hx i⟩

/-- **GARP is the empirical content of completeness and transitivity** (pp. 188, 192), corrected:
the empirical content of rational choice is axiomatized by the exclusion of all cycles whose
links are weak or strict, with at least one strict link. -/
theorem claim_13_1_garp : ec weakOrderTheory.{u} = theoryOf garpAxioms := by
  refine theory_ext fun M => ?_
  rw [garpAxioms_iff]
  constructor
  · intro hM
    rw [theorem_13_1] at hM
    refine (garpAxioms_iff M).1 fun φ hφ => hM φ fun N hN => ?_
    refine (garpAxioms_iff N).2 ?_ φ hφ
    obtain ⟨hp, hs⟩ := hN
    refine ((theorem_1_5 fun x y h => ((hs x y).1 h).1).1 ⟨_, hp, fun _ _ h => h,
      fun x y h => (hs x y).1 h⟩ : AcyclicPair (N.bin 0) (N.bin 1)).of_extends
      ⟨fun x y h => h.elim id fun h' => ((hs x y).1 h').1, fun _ _ h => h⟩
  · intro h
    obtain ⟨B, hB, he⟩ := (theorem_1_5 fun _ _ h' => Or.inr h').2 h
    have := M.nonempty
    refine mem_ec_of_embeds (N := prefStr M.carrier B (StrictPart B))
      (bin_embeds_iff.2 ⟨id, Function.injective_id, fun R a b hab => ?_⟩) (prefStr_mem hB)
    fin_cases R
    · exact he.1 a b (Or.inl hab)
    · exact he.2 a b hab

/-- The empirical content of rational choice in terms of the revealed pair. -/
theorem claim_13_1_garp_iff (M : RelStructure.{u} prefLang) : (ec weakOrderTheory).mem M ↔
    AcyclicPair (fun x y => M.bin 0 x y ∨ M.bin 1 x y) (M.bin 1) := by
  rw [claim_13_1_garp, garpAxioms_iff]

/-- When every strict comparison is also recorded as a weak one, as for the revealed preference
pairs of the earlier chapters, (13.1) as printed is the empirical content. -/
theorem claim_13_1_garp_order_pair (M : RelStructure.{u} prefLang)
    (h : IsOrderPair (M.bin 0) (M.bin 1)) :
    (ec weakOrderTheory).mem M ↔ (theoryOf printedAxioms).mem M := by
  rw [claim_13_1_garp_iff, claim_13_0_display_13_1]
  have : (fun x y => M.bin 0 x y ∨ M.bin 1 x y) = M.bin 0 := by
    funext x y
    exact propext ⟨fun h' => h'.elim id (h x y), Or.inl⟩
  rw [this]

/-- For general data sets (13.1) as printed (p. 187) is not the empirical content of
completeness and transitivity: `D₂` satisfies it and falsifies the theory. -/
theorem claim_13_0_display_13_1_printed_false :
    (theoryOf printedAxioms).mem dataTwo.obs ∧ Falsifies dataTwo weakOrderTheory ∧
      ec weakOrderTheory.{0} ≠ theoryOf printedAxioms := by
  have h1 : (theoryOf printedAxioms).mem dataTwo.obs := by
    rw [claim_13_0_display_13_1]
    intro x y hxy hyx
    rcases ReflTransGen.cases_head hxy with rfl | ⟨_, h, _⟩
    · have h3 : ∀ z : Fin 3, ¬ z = z + 1 := by decide
      exact h3 x hyx
    · exact h
  refine ⟨h1, claim_13_1_data_two.1, fun h => ?_⟩
  rw [← h] at h1
  exact h1 dataTwo claim_13_1_data_two.1 (Embeds.refl _)

/-- The hypothesis that `≽` is a weak order and `≻` its strict part has no UNCAF axiomatization
(p. 187), and it differs from its empirical content. -/
theorem claim_13_0_not_uncaf :
    ec weakOrderTheory.{u} ≠ weakOrderTheory ∧
      ¬ ∃ Φ : Set (UncafAxiom prefLang), weakOrderTheory.{u} = theoryOf Φ := by
  have h : ec weakOrderTheory.{u} ≠ weakOrderTheory := by
    intro h
    have h1 : (ec weakOrderTheory.{u}).mem (binStr PUnit fun _ _ _ => False) := by
      rw [claim_13_1_garp_iff]
      exact fun _ _ _ h => h
    rw [h] at h1
    exact (h1.1.complete PUnit.unit PUnit.unit).elim id id
  exact ⟨h, fun h' => h ((claim_13_1_eq_ec_iff _).2 h')⟩

/-- The example of an UNCAF axiom on p. 191, "which we might call the weak axiom of revealed
preference": `∀ x ∀ y ¬ (x ≽ y ∧ y ≻ x)`. -/
theorem claim_13_1_warp_axiom : ∃ φ : UncafAxiom prefLang, ∀ M : RelStructure.{u} prefLang,
    φ.TrueIn M ↔ ∀ x y, ¬ (M.bin 0 x y ∧ M.bin 1 y x) := by
  refine ⟨mkAxiom (V := Fin 2) [binAtom 0 0 1, binAtom 1 1 0] (by simp), fun M => ?_⟩
  rw [mkAxiom_trueIn]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    binAtom_holds]
  exact ⟨fun h x y hxy => h ![x, y] hxy, fun h v => h _ _⟩

/-- An UNCAF axiomatization of "all swans are white" up to partial observability (p. 186): its
empirical content is the axiom `∀ x ¬ black(x)`. -/
theorem claim_13_0_all_white_content (M : RelStructure.{u} swanLang) :
    (ec allWhite).mem M ↔ ∀ a : M.carrier, ¬ M.rel (1 : Fin 2) (fun _ => a) := by
  constructor
  · intro hM a ha
    refine hM _ claim_13_0_all_white_falsifiable ⟨fun _ => a, fun _ _ _ => rfl, ?_⟩
    intro R v hR
    have hR' : R = (1 : Fin 2) := hR
    subst hR'
    exact ha
  · intro h
    refine mem_ec_of_embeds (N := ⟨M.carrier, M.nonempty, fun R _ => R = (0 : Fin 2)⟩)
      ⟨id, Function.injective_id, fun R v hv => ?_⟩ fun a =>
        ⟨rfl, fun h' => absurd h' (by decide : ¬ (1 : Fin 2) = 0)⟩
    change R = (0 : Fin 2)
    rcases (by decide : ∀ R : Fin 2, R = 0 ∨ R = 1) R with hR | hR
    · exact hR
    · subst hR
      have h2 : v = fun _ => v (0 : Fin 1) :=
        funext fun i => congrArg v (Subsingleton.elim (α := Fin 1) i 0)
      rw [h2] at hv
      exact absurd hv (h _)

end CE.EmpiricalContent
