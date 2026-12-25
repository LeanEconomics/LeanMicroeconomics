/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiFechnerTransitivity.StochasticTransitivity
import StrzaleckiLogitMixtures.OrdinalIIA

/-!
# Simple scalability

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (p. 40): Definition 3.26, Axioms 3.27-3.29 and
Proposition 3.30 (Tversky and Russo).

* Proposition 3.30 is proved for every set `X` and without Positivity, which is not used. The
  utility function is `v(x) = ρ(x, z₀)` with an arbitrary fixed `z₀`.
* A Fechnerian representation is a simple scalability representation with `H(s, t) = F(s - t)`; so
  Fechnerian models satisfy SST⁺ and SST. The converse fails, already for four alternatives.
* Substitutability and Tversky's IIA use the convention `ρ(x, x) = 1/2`: their variables may
  coincide.
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST)

variable {X : Type*}

/-! ### Definitions -/

/-- **Definition 3.26** (Strzalecki, p. 40): `(v, H)` is a **simple scalability representation** of
`ρ`: `ρ(x, y) = H(v(x), v(y))`, where on `D × D` with `D = v(X)` the function `H` is strictly
increasing in the first argument, strictly decreasing in the second one, and symmetric,
`H(s, t) = 1 - H(t, s)`. -/
structure SimpleScalabilityRep (v : X → ℝ) (H : ℝ → ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, ρ.binary x y = H (v x) (v y)
  strictMono_left : ∀ t ∈ Set.range v, StrictMonoOn (fun s => H s t) (Set.range v)
  strictAnti_right : ∀ s ∈ Set.range v, StrictAntiOn (H s) (Set.range v)
  symm : ∀ s ∈ Set.range v, ∀ t ∈ Set.range v, H s t = 1 - H t s

/-- **Definition 3.26** (Strzalecki, p. 40): `ρ` has a simple scalability representation. -/
def HasSimpleScalability (ρ : SCF X) : Prop :=
  ∃ (v : X → ℝ) (H : ℝ → ℝ → ℝ), SimpleScalabilityRep v H ρ

/-- **Axiom 3.28, Substitutability** (Strzalecki, p. 40): `ρ(x, z) ≥ ρ(y, z)` iff
`ρ(x, y) ≥ 1/2`. -/
def Substitutability (ρ : SCF X) : Prop :=
  ∀ x y z, ρ.binary y z ≤ ρ.binary x z ↔ 1 / 2 ≤ ρ.binary x y

/-- **Axiom 3.29, Tversky's IIA** (Strzalecki, p. 40): `ρ(x, z) ≥ ρ(y, z)` iff
`ρ(x, w) ≥ ρ(y, w)`. -/
def TverskyIIA (ρ : SCF X) : Prop :=
  ∀ x y z w, ρ.binary y z ≤ ρ.binary x z ↔ ρ.binary y w ≤ ρ.binary x w

/-! ### Proposition 3.30 -/

/-- SST⁺ implies Substitutability. -/
theorem SSTPlus.substitutability {ρ : SCF X} (h : SSTPlus ρ) : Substitutability ρ := by
  have hs := ρ.binary_add
  have h1 : ∀ x y z, 1 / 2 ≤ ρ.binary x y → ρ.binary y z ≤ ρ.binary x z := by
    intro x y z hxy
    by_cases hyz : 1 / 2 ≤ ρ.binary y z
    · exact (le_max_right _ _).trans (h.1 x y z hxy hyz)
    · by_cases hzx : 1 / 2 ≤ ρ.binary z x
      · linarith [(le_max_left _ _).trans (h.1 z x y hzx hxy), hs y z, hs x z]
      · linarith [hs x z]
  refine fun x y z => ⟨fun hle => ?_, h1 x y z⟩
  by_contra! hlt
  have hyx : 1 / 2 < ρ.binary y x := by linarith [hs x y]
  have hle2 := h1 y x z hyx.le
  rcases lt_trichotomy (1 / 2) (ρ.binary x z) with hxz | hxz | hxz
  · linarith [(le_max_right _ _).trans_lt (h.2 y x z hyx hxz)]
  · linarith [(le_max_left _ _).trans (h.1 y x z hyx.le hxz.le)]
  · linarith [(le_max_left _ _).trans_lt
      (h.2 z y x (by linarith [hs y z] : 1 / 2 < ρ.binary z y) hyx), hs y z, hs x z]

/-- Substitutability implies Tversky's IIA. -/
theorem Substitutability.tverskyIIA {ρ : SCF X} (h : Substitutability ρ) : TverskyIIA ρ :=
  fun x y z w => (h x y z).trans (h x y w).symm

/-- Tversky's IIA implies simple scalability, with `v(x) = ρ(x, z₀)`. -/
theorem TverskyIIA.simpleScalability {ρ : SCF X} (h : TverskyIIA ρ) (z₀ : X) :
    ∃ H : ℝ → ℝ → ℝ, SimpleScalabilityRep (fun x => ρ.binary x z₀) H ρ := by
  have : Nonempty X := ⟨z₀⟩
  let v : X → ℝ := fun x => ρ.binary x z₀
  let g : ℝ → X := Function.invFun v
  have hg : ∀ x, v (g (v x)) = v x := fun x => Function.invFun_eq ⟨x, rfl⟩
  have hle : ∀ x y z, v y ≤ v x ↔ ρ.binary y z ≤ ρ.binary x z := fun x y z => h x y z₀ z
  have heq : ∀ x y z, v x = v y → ρ.binary x z = ρ.binary y z := fun x y z he =>
    le_antisymm ((hle y x z).1 he.le) ((hle x y z).1 he.ge)
  have heq2 : ∀ x y z, v x = v y → ρ.binary z x = ρ.binary z y := fun x y z he => by
    linarith [heq x y z he, ρ.binary_add z x, ρ.binary_add z y]
  have hH : ∀ x y, ρ.binary (g (v x)) (g (v y)) = ρ.binary x y := fun x y =>
    (heq _ _ _ (hg x)).trans (heq2 _ _ _ (hg y))
  refine ⟨fun s t => ρ.binary (g s) (g t), fun x y => (hH x y).symm, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    change ρ.binary (g (v x)) (g (v z)) < ρ.binary (g (v y)) (g (v z))
    rw [hH, hH, ← not_le, ← hle x y z, not_le]
    exact hlt
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    change ρ.binary (g (v z)) (g (v y)) < ρ.binary (g (v z)) (g (v x))
    have h1 : ρ.binary x z < ρ.binary y z := by
      rw [← not_le, ← hle x y z, not_le]
      exact hlt
    rw [hH, hH]
    linarith [ρ.binary_add x z, ρ.binary_add y z]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact binary_swap ρ _ _

/-- In a simple scalability representation `ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem SimpleScalabilityRep.half_le_iff {v : X → ℝ} {H : ℝ → ℝ → ℝ} {ρ : SCF X}
    (h : SimpleScalabilityRep v H ρ) {x y : X} : 1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := by
  rw [← ρ.binary_self y, h.binary_eq, h.binary_eq]
  exact (h.strictMono_left (v y) ⟨y, rfl⟩).le_iff_le ⟨y, rfl⟩ ⟨x, rfl⟩

/-- Simple scalability implies SST⁺. -/
theorem SimpleScalabilityRep.sstPlus {v : X → ℝ} {H : ℝ → ℝ → ℝ} {ρ : SCF X}
    (h : SimpleScalabilityRep v H ρ) : SSTPlus ρ := by
  have h1 : ∀ x y, 1 / 2 < ρ.binary x y ↔ v y < v x := fun x y => by
    have h2 := h.half_le_iff (x := y) (y := x)
    have h3 := ρ.binary_add x y
    constructor <;> intro h4 <;> by_contra h5
    · linarith [h2.2 (not_lt.1 h5)]
    · linarith [h2.1 (by linarith)]
  constructor
  · intro x y z hxy hyz
    have a := h.half_le_iff.1 hxy
    have b := h.half_le_iff.1 hyz
    rw [h.binary_eq, h.binary_eq, h.binary_eq]
    exact max_le ((h.strictAnti_right (v x) ⟨x, rfl⟩).antitoneOn ⟨z, rfl⟩ ⟨y, rfl⟩ b)
      ((h.strictMono_left (v z) ⟨z, rfl⟩).monotoneOn ⟨y, rfl⟩ ⟨x, rfl⟩ a)
  · intro x y z hxy hyz
    have a := (h1 x y).1 hxy
    have b := (h1 y z).1 hyz
    rw [h.binary_eq, h.binary_eq, h.binary_eq]
    exact max_lt (h.strictAnti_right (v x) ⟨x, rfl⟩ ⟨z, rfl⟩ ⟨y, rfl⟩ b)
      (h.strictMono_left (v z) ⟨z, rfl⟩ ⟨y, rfl⟩ ⟨x, rfl⟩ a)

/-- **Proposition 3.30** (Strzalecki, p. 40; Tversky and Russo): the following are equivalent:
(i) SST⁺, (ii) Substitutability, (iii) Tversky's IIA, (iv) `ρ` has a simple scalability
representation. The set `X` is arbitrary, and the assumption of Positivity in the book is not
needed. -/
theorem proposition_3_30 (ρ : SCF X) :
    List.TFAE [SSTPlus ρ, Substitutability ρ, TverskyIIA ρ, HasSimpleScalability ρ] := by
  tfae_have 1 → 2 := SSTPlus.substitutability
  tfae_have 2 → 3 := Substitutability.tverskyIIA
  tfae_have 3 → 4 := fun h => by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨z₀⟩⟩
    · refine ⟨fun _ => 0, fun _ _ => 0, fun x => (hX.false x).elim, ?_, ?_, ?_⟩ <;>
        rintro _ ⟨x, -⟩ <;> exact (hX.false x).elim
    · exact ⟨_, h.simpleScalability z₀⟩
  tfae_have 4 → 1 := fun ⟨_, _, h⟩ => h.sstPlus
  tfae_finish

/-! ### Fechnerian models -/

/-- **Fechnerian representations are a special case of simple scalability** (Strzalecki, p. 40),
with `H(s, t) = F(s - t)`. -/
theorem claim_3_7_fechner_scalable {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ) :
    SimpleScalabilityRep v (fun s t => F (s - t)) ρ := by
  refine ⟨h.binary_eq, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    exact h.strictMonoOn ⟨x, z, rfl⟩ ⟨y, z, rfl⟩ (sub_lt_sub_right hlt _)
  · rintro _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    exact h.strictMonoOn ⟨z, y, rfl⟩ ⟨z, x, rfl⟩ (sub_lt_sub_left hlt _)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← neg_sub (v y) (v x), h.symm _ ⟨y, x, rfl⟩]

/-- **Fechnerian models satisfy weak stochastic transitivity** (Strzalecki, p. 40), because
`ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem claim_3_7_fechner_wst {ρ : SCF X} (h : HasFechnerRep ρ) : WST ρ := by
  obtain ⟨v, F, h⟩ := h
  exact fun x y z h1 h2 => h.half_le_iff.2 ((h.half_le_iff.1 h2).trans (h.half_le_iff.1 h1))

/-- **Fechnerian models satisfy strong stochastic transitivity** (Strzalecki, p. 40, "why?"), and
even SST⁺. -/
theorem claim_3_7_fechner_sst {ρ : SCF X} (h : HasFechnerRep ρ) : SSTPlus ρ ∧ SST ρ := by
  obtain ⟨v, F, h⟩ := h
  exact ⟨(claim_3_7_fechner_scalable h).sstPlus, (claim_3_7_fechner_scalable h).sstPlus.1⟩

/-- The binary choice probabilities of a simply scalable model that is not Fechnerian. -/
noncomputable def scalableTable : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 2, 14 / 20, 15 / 20, 18 / 20], ![6 / 20, 1 / 2, 12 / 20, 16 / 20],
    ![5 / 20, 8 / 20, 1 / 2, 12 / 20], ![2 / 20, 4 / 20, 8 / 20, 1 / 2]]

/-- **Simple scalability, and hence strong transitivity, is satisfied by a wider class than the
Fechnerian models** (Strzalecki, p. 40): on four alternatives there is a simply scalable `ρ`, with
all probabilities strictly between zero and one, that violates the Quadruple condition. -/
theorem claim_3_7_wider_class :
    ∃ ρ : SCF (Fin 4), HasSimpleScalability ρ ∧ SST ρ ∧ ¬ HasFechnerRep ρ := by
  obtain ⟨ρ, h⟩ := exists_scf_of_binary scalableTable
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [scalableTable])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [scalableTable])
  have h1 : Substitutability ρ := fun x y z => by
    rw [h, h, h]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [scalableTable]
  have h0 : SSTPlus ρ := ((proposition_3_30 ρ).out 2 1).1 h1
  refine ⟨ρ, ((proposition_3_30 ρ).out 2 4).1 h1, h0.1, fun h2 => ?_⟩
  have h3 := claim_3_6_quadruple_necessary h2 0 1 3 2
  rw [h, h, h, h] at h3
  norm_num [scalableTable] at h3

/-! ### The connection with the axiom of Gul, Natenzon and Pesendorfer -/

/-- **Tversky's IIA is the singleton version of Axiom 3.7** (Strzalecki, p. 40): the axiom of Gul,
Natenzon and Pesendorfer for the menus `{x}, {y}, {z}, {w}` says that `ρ(x, z) ≥ ρ(y, z)` iff
`ρ(x, w) ≥ ρ(y, w)`, for `x, y ∉ {z, w}`. -/
theorem claim_3_7_gnp_singleton [DecidableEq X] {ρ : SCF X} (h : LogitMixtures.GNPIIA ρ)
    {x y z w : X} (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    ρ.binary y z ≤ ρ.binary x z ↔ ρ.binary y w ≤ ρ.binary x w := by
  have h1 : ∀ a b, a ≠ b → LogitMixtures.share ρ {a} {b} = ρ.binary a b := fun a b hab => by
    rw [ρ.binary_of_ne hab]
    rw [LogitMixtures.share, LogitMixtures.chosenFrom, Finset.sum_singleton, ← Finset.insert_eq]
  have h2 : Disjoint ({x} ∪ {y} : Finset X) ({z} ∪ {w}) := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton]
    rintro a (rfl | rfl) (rfl | rfl) <;> contradiction
  rw [← h1 y z hyz, ← h1 x z hxz, ← h1 y w hyw, ← h1 x w hxw]
  refine ⟨h {x} {y} {z} {w} ?_ ?_ ?_ ?_ h2, h {x} {y} {w} {z} ?_ ?_ ?_ ?_ ?_⟩
  case refine_9 => rwa [Finset.union_comm {w} {z}]
  all_goals exact Finset.singleton_nonempty _

end Strzalecki.FechnerTransitivity
