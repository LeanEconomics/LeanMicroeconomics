/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Tactic.Linarith
import StrzaleckiRandomUtility.StochasticChoice

/-!
# Fechnerian representations

Strzalecki, *Stochastic Choice Theory*, Section 3.6 (pp. 36-38): Definition 3.16 and Axioms 3.19,
3.20 and 3.22.

* `SCF.binary` from the first project is `ρ(x, y)`, with the convention `ρ(x, x) = 1/2`. Every
  function `p` with `0 ≤ p` and `p(x, y) + p(y, x) = 1` is the binary part of a stochastic choice
  function (`exists_scf_of_binary`).
* `FechnerRep v F ρ`: `ρ(x, y) = F(v(x) - v(y))` with `F` strictly increasing and symmetric on the
  set `utilityDifferences v` of all differences. The function `F` is defined on all of `ℝ`, but only
  its values on that set matter.
* `DifferenceRep v ρ` is the ordinal form (A.1) of the appendix: `ρ(x, y) ≥ ρ(z, w)` iff
  `v(x) - v(y) ≥ v(z) - v(w)`. It is equivalent to a Fechnerian representation with the same `v`
  (`differenceRep_iff`).
* The axioms: `QuadrupleCondition`, `Richness`, `Acyclicity`.
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility

variable {X : Type*}

/-! ### Binary choice probabilities -/

/-- `ρ(y, x) = 1 - ρ(x, y)`. -/
theorem binary_swap (ρ : SCF X) (x y : X) : ρ.binary y x = 1 - ρ.binary x y := by
  linarith [ρ.binary_add x y]

theorem binary_nonneg (ρ : SCF X) (x y : X) : 0 ≤ ρ.binary x y := by
  classical
  by_cases h : x = y
  · rw [h, ρ.binary_self]
    norm_num
  · rw [ρ.binary_of_ne h]
    exact ρ.nonneg _ _

theorem binary_le_one (ρ : SCF X) (x y : X) : ρ.binary x y ≤ 1 := by
  linarith [ρ.binary_add x y, binary_nonneg ρ y x]

/-- **Every system of binary choice probabilities extends to all menus**: if `0 ≤ p` and
`p(x, y) + p(y, x) = 1`, then some stochastic choice function has `ρ(x, y) = p(x, y)`. (Menus with
one or with more than two elements are given uniform choice.) -/
theorem exists_scf_of_binary (p : X → X → ℝ) (h0 : ∀ x y, 0 ≤ p x y)
    (h1 : ∀ x y, p x y + p y x = 1) : ∃ ρ : SCF X, ∀ x y, ρ.binary x y = p x y := by
  classical
  let q : Finset X → X → ℝ := fun A x =>
    if A.card = 2 then ∏ y ∈ A.erase x, p x y else 1 / A.card
  have hq0 : ∀ A : Finset X, ∀ x ∈ A, 0 ≤ q A x := fun A x _ => by
    dsimp only [q]
    split_ifs
    · exact Finset.prod_nonneg fun y _ => h0 x y
    · positivity
  have hpair : ∀ x y, x ≠ y → q {x, y} x = p x y := fun x y hxy => by
    have h2 : ({x, y} : Finset X).erase x = {y} := by
      rw [Finset.erase_insert (by simpa using hxy)]
    simp only [q, Finset.card_pair hxy, ↓reduceIte, h2, Finset.prod_singleton]
  have hq1 : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, q A x = 1 := fun A hA => by
    by_cases hc : A.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
      rw [Finset.sum_pair hxy, hpair x y hxy, Finset.pair_comm x y, hpair y x hxy.symm, h1]
    · have h3 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hA)
      simp only [q, hc, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      field_simp
  refine ⟨SCF.mk' q hq0 hq1, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [SCF.binary_self]
    linarith [h1 x x]
  · rw [SCF.binary_of_ne _ hxy, SCF.mk'_apply (Finset.mem_insert_self x {y}), hpair x y hxy]

/-! ### Definition 3.16 -/

/-- The set `D = {v(x) - v(y) : x, y ∈ X}` of utility differences (Strzalecki, p. 37). -/
def utilityDifferences (v : X → ℝ) : Set ℝ := {t | ∃ x y, v x - v y = t}

theorem sub_mem_utilityDifferences (v : X → ℝ) (x y : X) : v x - v y ∈ utilityDifferences v :=
  ⟨x, y, rfl⟩

theorem neg_mem_utilityDifferences {v : X → ℝ} {t : ℝ} (h : t ∈ utilityDifferences v) :
    -t ∈ utilityDifferences v := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨y, x, by ring⟩

/-- **Definition 3.16** (Strzalecki, p. 37): `(v, F)` is a Fechnerian representation of `ρ`:
`ρ(x, y) = F(v(x) - v(y))`, where `F` is strictly increasing on the set `D` of utility differences
and `F(-k) = 1 - F(k)` for all `k ∈ D`. -/
structure FechnerRep (v : X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, ρ.binary x y = F (v x - v y)
  strictMonoOn : StrictMonoOn F (utilityDifferences v)
  symm : ∀ k ∈ utilityDifferences v, F (-k) = 1 - F k

/-- **Definition 3.16** (Strzalecki, p. 37): `ρ` has a Fechnerian representation. -/
def HasFechnerRep (ρ : SCF X) : Prop := ∃ (v : X → ℝ) (F : ℝ → ℝ), FechnerRep v F ρ

/-- `ρ` has a **continuous Fechnerian representation** (Strzalecki, Theorem 3.21): one in which `F`
is continuous on its domain `D`. -/
def HasContinuousFechnerRep (ρ : SCF X) : Prop :=
  ∃ (v : X → ℝ) (F : ℝ → ℝ), FechnerRep v F ρ ∧ ContinuousOn F (utilityDifferences v)

/-- **Equation (A.1)** (Strzalecki, p. 169): the ordinal form of a Fechnerian representation,
`ρ(x, y) ≥ ρ(z, w)` iff `v(x) - v(y) ≥ v(z) - v(w)`. -/
def DifferenceRep (v : X → ℝ) (ρ : SCF X) : Prop :=
  ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ v z - v w ≤ v x - v y

theorem HasContinuousFechnerRep.hasFechnerRep {ρ : SCF X} (h : HasContinuousFechnerRep ρ) :
    HasFechnerRep ρ := by
  obtain ⟨v, F, h, -⟩ := h
  exact ⟨v, F, h⟩

/-- A Fechnerian representation gives (A.1). -/
theorem FechnerRep.differenceRep {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ) :
    DifferenceRep v ρ := fun x y z w => by
  rw [h.binary_eq, h.binary_eq]
  exact h.strictMonoOn.le_iff_le (sub_mem_utilityDifferences v z w)
    (sub_mem_utilityDifferences v x y)

theorem DifferenceRep.lt_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y z w : X} :
    ρ.binary z w < ρ.binary x y ↔ v z - v w < v x - v y := by
  rw [← not_le, ← not_le, h]

theorem DifferenceRep.eq_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y z w : X} :
    ρ.binary z w = ρ.binary x y ↔ v z - v w = v x - v y := by
  rw [le_antisymm_iff, le_antisymm_iff, h, h]

/-- `ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem DifferenceRep.half_le_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y : X} :
    1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := by
  rw [← ρ.binary_self y, h, sub_self, sub_nonneg]

/-- `ρ(x, y) > 1/2` iff `v(x) > v(y)`. -/
theorem DifferenceRep.half_lt_iff {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) {x y : X} :
    1 / 2 < ρ.binary x y ↔ v y < v x := by
  rw [← ρ.binary_self y, h.lt_iff, sub_self, sub_pos]

/-- **"It remains to conjure up the `F` function"** (Strzalecki, p. 169): from (A.1) one gets `F`
with `ρ(x, y) = F(v(x) - v(y))`. -/
theorem DifferenceRep.exists_fechnerRep {v : X → ℝ} {ρ : SCF X} (h : DifferenceRep v ρ) :
    ∃ F : ℝ → ℝ, FechnerRep v F ρ := by
  classical
  let F : ℝ → ℝ := fun t =>
    if ht : t ∈ utilityDifferences v then ρ.binary ht.choose ht.choose_spec.choose else 0
  have hF : ∀ x y, F (v x - v y) = ρ.binary x y := fun x y => by
    have ht := sub_mem_utilityDifferences v x y
    have h1 : F (v x - v y) = ρ.binary ht.choose ht.choose_spec.choose := by
      simp only [F, ht, ↓reduceDIte]
    rw [h1, h.eq_iff]
    exact ht.choose_spec.choose_spec
  refine ⟨F, fun x y => (hF x y).symm, ?_, ?_⟩
  · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
    rw [hF, hF, h.lt_iff]
    exact hlt
  · rintro _ ⟨x, y, rfl⟩
    rw [neg_sub, hF, hF, binary_swap]

/-- `v` is part of a Fechnerian representation of `ρ` iff (A.1) holds. -/
theorem differenceRep_iff {v : X → ℝ} {ρ : SCF X} :
    DifferenceRep v ρ ↔ ∃ F : ℝ → ℝ, FechnerRep v F ρ :=
  ⟨DifferenceRep.exists_fechnerRep, fun ⟨_, h⟩ => h.differenceRep⟩

theorem hasFechnerRep_iff {ρ : SCF X} : HasFechnerRep ρ ↔ ∃ v : X → ℝ, DifferenceRep v ρ :=
  exists_congr fun _ => differenceRep_iff.symm

/-- **Whether `ρ` is Fechnerian depends only on its restriction to binary menus** (Strzalecki,
p. 36). -/
theorem claim_3_6_binary {ρ τ : SCF X} (h : ∀ x y, ρ.binary x y = τ.binary x y) :
    HasFechnerRep ρ ↔ HasFechnerRep τ := by
  simp only [hasFechnerRep_iff, DifferenceRep, h]

/-- **Fechnerian representations exist**: every strictly increasing `F` with `F(-t) = 1 - F(t)` and
values in `[0, 1]` defines a Fechnerian model for every utility `v`. -/
theorem exists_fechnerian (v : X → ℝ) {F : ℝ → ℝ} (hF : StrictMonoOn F (utilityDifferences v))
    (h0 : ∀ t ∈ utilityDifferences v, 0 ≤ F t)
    (h1 : ∀ t ∈ utilityDifferences v, F (-t) = 1 - F t) : ∃ ρ : SCF X, FechnerRep v F ρ := by
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary (fun x y => F (v x - v y))
    (fun x y => h0 _ (sub_mem_utilityDifferences v x y)) fun x y => by
      rw [← neg_sub (v x) (v y), h1 _ (sub_mem_utilityDifferences v x y)]
      ring
  exact ⟨ρ, hρ, hF, h1⟩

/-! ### The axioms -/

/-- **Axiom 3.19, the Quadruple condition** (Strzalecki, p. 38): `ρ(x, y) ≥ ρ(w, z)` if and only if
`ρ(x, w) ≥ ρ(y, z)`. -/
def QuadrupleCondition (ρ : SCF X) : Prop :=
  ∀ x y z w, ρ.binary w z ≤ ρ.binary x y ↔ ρ.binary y z ≤ ρ.binary x w

/-- **Axiom 3.20, Richness** (Strzalecki, p. 38): if `ρ(x, y) ≤ α ≤ ρ(z, y)`, then `ρ(w, y) = α`
for some `w`. -/
def Richness (ρ : SCF X) : Prop :=
  ∀ (x y z : X) (α : ℝ), ρ.binary x y ≤ α → α ≤ ρ.binary z y → ∃ w, ρ.binary w y = α

/-- **Axiom 3.22, Acyclicity** (Strzalecki, p. 38), for sequences of length `n + 1` with the indices
`0, …, n`: if `ρ(x_k, y_k) ≥ ρ(x_{f(k)}, y_{g(k)})` for all `k` except the last one, then
`ρ(x_n, y_n) ≤ ρ(x_{f(n)}, y_{g(n)})` for the last one. -/
def Acyclicity (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x y : Fin (n + 1) → X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, k ≠ Fin.last n → ρ.binary (x (f k)) (y (g k)) ≤ ρ.binary (x k) (y k)) →
      ρ.binary (x (Fin.last n)) (y (Fin.last n)) ≤
        ρ.binary (x (f (Fin.last n))) (y (g (Fin.last n)))

/-- **The Quadruple condition is necessary** (Strzalecki, p. 38), for every set `X`. -/
theorem claim_3_6_quadruple_necessary {ρ : SCF X} (h : HasFechnerRep ρ) :
    QuadrupleCondition ρ := by
  obtain ⟨v, h⟩ := hasFechnerRep_iff.1 h
  intro x y z w
  rw [h, h]
  constructor <;> intro h1 <;> linarith

/-- **Stochastic preference in a Fechnerian model** (Strzalecki, p. 40): `ρ(x, y) ≥ 1/2` iff
`v(x) ≥ v(y)`. -/
theorem FechnerRep.half_le_iff {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ)
    {x y : X} : 1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := h.differenceRep.half_le_iff

/-- A strictly increasing function from the real line to `(0, 1)` with `F(-t) = 1 - F(t)`, used for
examples: `F(t) = (1 + t/(1 + |t|))/2`. -/
noncomputable def squash (t : ℝ) : ℝ := (1 + t / (1 + |t|)) / 2

theorem squash_strictMono : StrictMono squash := by
  have hpos : ∀ t : ℝ, 0 < 1 + |t| := fun t => by positivity
  intro s t hst
  have h1 : s / (1 + |s|) < t / (1 + |t|) := by
    rw [div_lt_div_iff₀ (hpos s) (hpos t)]
    rcases abs_cases s with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
      rcases abs_cases t with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;> rw [hs, ht] <;> nlinarith
  unfold squash
  linarith

theorem squash_neg (t : ℝ) : squash (-t) = 1 - squash t := by
  unfold squash
  rw [abs_neg]
  ring

theorem squash_pos (t : ℝ) : 0 < squash t := by
  have hpos : 0 < 1 + |t| := by positivity
  have h1 : -1 < t / (1 + |t|) := by
    rw [lt_div_iff₀ hpos]
    linarith [neg_abs_le t]
  unfold squash
  linarith

theorem squash_lt_one (t : ℝ) : squash t < 1 := by
  linarith [squash_pos (-t), squash_neg t]

/-- **Every utility `v` on every set `X` has a Fechnerian model**, and all its binary choice
probabilities can be taken strictly between zero and one. -/
theorem fechnerRep_instance (v : X → ℝ) : ∃ ρ : SCF X, FechnerRep v squash ρ ∧
    ∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1 := by
  obtain ⟨ρ, h⟩ := exists_fechnerian v (squash_strictMono.strictMonoOn _)
    (fun t _ => (squash_pos t).le) fun t _ => squash_neg t
  exact ⟨ρ, h, fun x y => by rw [h.binary_eq]; exact ⟨squash_pos _, squash_lt_one _⟩⟩

/-- A Fechnerian representation stays one after a positive affine transformation of `v` and the
corresponding change of scale in `F`. -/
theorem FechnerRep.affine {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ) {α : ℝ}
    (hα : 0 < α) (β : ℝ) : FechnerRep (fun x => α * v x + β) (fun t => F (α⁻¹ * t)) ρ := by
  have h1 : ∀ x y, α⁻¹ * (α * v x + β - (α * v y + β)) = v x - v y := fun x y => by
    field_simp
    ring
  refine ⟨fun x y => by rw [h1, h.binary_eq], ?_, ?_⟩
  · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
    dsimp only at hlt ⊢
    rw [h1, h1]
    refine h.strictMonoOn (sub_mem_utilityDifferences v x y) (sub_mem_utilityDifferences v z w) ?_
    rw [← h1 x y, ← h1 z w]
    exact mul_lt_mul_of_pos_left hlt (inv_pos.2 hα)
  · rintro _ ⟨x, y, rfl⟩
    dsimp only
    rw [mul_neg, h1, h.symm _ (sub_mem_utilityDifferences v x y)]

end Strzalecki.FechnerTransitivity
