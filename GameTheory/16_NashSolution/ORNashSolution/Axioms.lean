/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.Characterization
import Mathlib.Topology.Order.IntermediateValue

/-!
# The axioms PAR, SYM, IIA and the axiomatic characterization (O&R, §15.3.1–15.3.2, pp. 305–308)

* **PAR** (`SatisfiesPAR`, in the book's preference language; utility form
  `satisfiesPAR_iff`). The Nash solution satisfies PAR (`claim_15_3_a`).
* **Definition 305.1**: symmetry functions and symmetric problems (`IsSymmetryFunction`,
  `IsSymmetric`, `definition_305_1`); lotteries are mapped prize by prize (`Lottery2.map`).
  The pie example (`claim_15_3_b`): the triangle pie is symmetric under `(x₁, x₂) ↦ (x₂, x₁)`.
* **SYM** (`SatisfiesSYM`) and **Lemma 306.1** (`lemma_306_1`): the Nash solution satisfies
  SYM. Book error E1 is corrected: the proof shows that `φ(x*)` satisfies (301.3) for the
  original problem `⟨X, D, ≿₁, ≿₂⟩` (not `⟨X, D, ≿₂, ≿₁⟩`), and concludes `φ(x*) = x*` from the
  uniqueness half of Proposition 302.1(b), which the book uses without citing it.
* **IIA** in O&R's preference-modification form (`IsIIAModification`, `SatisfiesIIA`). Book
  gap E10: a bargaining solution is defined only on bargaining problems, so the modified tuple
  `⟨X, D, ≿'ᵢ, ≿ⱼ⟩` is required to be a bargaining problem (it is a `BargainingProblem`).
  The two remarks of p. 306 (`claim_15_3_c`: fewer objections of `i`; `claim_15_3_d`: `i`'s
  ability to counterobject is unchanged) and **Lemma 307.1** (`lemma_307_1`), with the index
  slip E2 of its proof corrected (the proof is for a general player `i`).
* **Proposition 307.2** (`proposition_307_2`): the Nash solution is the only bargaining solution
  satisfying PAR, SYM and IIA. Step 1: `proposition_307_2_step1_sum`,
  `proposition_307_2_step1`. Step 2 (`proposition_307_2_step2`) uses the auxiliary
  preferences `≿'₁, ≿'₂` of p. 308, built explicitly from the efficient frontier
  (`BargainingProblem.frontier`, `BargainingProblem.step2Problem`): they are completely
  determined by the book's conditions (`claim_15_3_e`), form a bargaining problem whose utility
  set is the triangle `{v ≥ 0, v₁ + v₂ ≤ 2}` (`claim_15_3_f`), which is symmetric
  (`claim_15_3_g`), and the two pairs of problems to which IIA is applied satisfy its
  hypotheses (`claim_15_3_h`). Book gap E3 is filled: the intermediate tuple
  `⟨X, D, ≿₁, ≿'₂⟩` is proved to be a bargaining problem (`step2Mid`, convexity through the
  concavity of the frontier, `BargainingProblem.midBound_concave`).
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

/-! ### PAR -/

/-- **PAR** (O&R, p. 305). There is no agreement `x` with `x ≿ᵢ F(X, D, ≿₁, ≿₂)` for both
players, strictly for at least one. -/
def SatisfiesPAR (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
    ¬ ∃ x, (∀ i, P.Pref i (sure x) (sure (F X P))) ∧ ∃ i, P.Strict i (sure x) (sure (F X P))

/-- PAR in utility form: the solution is strongly Pareto efficient on every problem. -/
theorem satisfiesPAR_iff (F : BargainingSolution.{u}) :
    SatisfiesPAR F ↔ ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
      P.IsStronglyEfficient (F X P) := by
  simp only [SatisfiesPAR, BargainingProblem.IsStronglyEfficient, BargainingProblem.pref_iff,
    BargainingProblem.strict_iff, eu_sure]

/-- The Nash solution is strongly Pareto efficient. -/
theorem BargainingProblem.nashSolution_isStronglyEfficient [TopologicalSpace X]
    (P : BargainingProblem X) : P.IsStronglyEfficient P.nashSolution := by
  rintro ⟨y, hle, k, hk⟩
  have hpos := P.nashSolution_spec.gain_pos
  obtain ⟨l, hlk⟩ : ∃ l : Fin 2, l ≠ k := by
    fin_cases k
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  have h1 : P.gain k P.nashSolution < P.gain k y := by
    simp only [BargainingProblem.gain]; linarith
  have h2 : P.gain l P.nashSolution ≤ P.gain l y := by
    simp only [BargainingProblem.gain]; linarith [hle l]
  have hmax := P.nashProduct_le_nashSolution y
  rw [P.nashProduct_eq hlk, P.nashProduct_eq hlk] at hmax
  nlinarith [hpos k, hpos l]

/-- **Claim** (O&R, §15.3.1, p. 305). The Nash solution satisfies PAR ("immediate from
Proposition 302.1a"). -/
theorem claim_15_3_a : SatisfiesPAR nashBargainingSolution.{u} :=
  (satisfiesPAR_iff _).2 fun _ _ P => P.nashSolution_isStronglyEfficient

/-! ### Definition 305.1: symmetric bargaining problems -/

/-- The lottery `φ(L)`: each prize `x` of `L` replaced by `φ(x)` (O&R, p. 305). -/
def Lottery2.map (φ : X → X) (L : Lottery2 X) : Lottery2 X :=
  ⟨L.prob, φ L.first, φ L.second⟩

theorem Lottery2.eu_map (v : X → ℝ) (φ : X → X) (L : Lottery2 X) :
    (L.map φ).eu v = L.eu (v ∘ φ) :=
  rfl

theorem Lottery2.map_sure (φ : X → X) (x : X) : (sure x).map φ = sure (φ x) :=
  rfl

theorem BargainingProblem.map_pD [TopologicalSpace X] (P : BargainingProblem X) (φ : X → X)
    (hD : φ P.D = P.D) (p : unitInterval) (x : X) : (P.pD p x).map φ = P.pD p (φ x) := by
  simp only [BargainingProblem.pD, mix, Lottery2.map, hD]

/-- **Definition 305.1** (O&R, p. 305). `φ : X → X` is a symmetry function of `P`: `φ(D) = D`,
`φ(x) = y` iff `φ(y) = x`, and `L₁ ≿ᵢ L₂` iff `φ(L₁) ≿ⱼ φ(L₂)` for `i ≠ j` and all (two-point)
lotteries `L₁, L₂`. -/
def IsSymmetryFunction [TopologicalSpace X] (P : BargainingProblem X) (φ : X → X) : Prop :=
  φ P.D = P.D ∧ (∀ x y, φ x = y ↔ φ y = x) ∧
    ∀ i j : Fin 2, j ≠ i → ∀ L M : Lottery2 X, P.Pref i L M ↔ P.Pref j (L.map φ) (M.map φ)

/-- **Definition 305.1** (O&R, p. 305). A bargaining problem is symmetric if it has a symmetry
function. -/
def IsSymmetric [TopologicalSpace X] (P : BargainingProblem X) : Prop :=
  ∃ φ, IsSymmetryFunction P φ

/-- **Definition 305.1** (O&R, p. 305), name of the book item. -/
theorem definition_305_1 [TopologicalSpace X] (P : BargainingProblem X) :
    IsSymmetric P ↔ ∃ φ : X → X, φ P.D = P.D ∧ (∀ x y, φ x = y ↔ φ y = x) ∧
      ∀ i j : Fin 2, j ≠ i → ∀ L M : Lottery2 X, P.Pref i L M ↔ P.Pref j (L.map φ) (M.map φ) :=
  Iff.rfl

theorem IsSymmetryFunction.involutive [TopologicalSpace X] {P : BargainingProblem X}
    {φ : X → X} (h : IsSymmetryFunction P φ) (x : X) : φ (φ x) = x :=
  (h.2.1 x (φ x)).1 rfl

/-- The swap `(v₀, v₁) ↦ (v₁, v₀)` of the triangle pie. -/
def triangleSwap (v : triangle) : triangle :=
  ⟨fun k => v.1 k.rev, by
    obtain ⟨h0, h1, h2⟩ := v.2
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith⟩

/-- **Claim** (O&R, §15.3.1, p. 305). Splitting a pie between two risk-neutral players who get
nothing on disagreement is a symmetric problem, with symmetry function
`φ(x₁, x₂) = (x₂, x₁)`. (The agreement set is the triangle `{x ≥ 0, x₁ + x₂ ≤ 1}`, so that
Definition 300.1 holds.) -/
theorem claim_15_3_b : IsSymmetryFunction trianglePie triangleSwap := by
  have hu : ∀ i j : Fin 2, j ≠ i → ∀ v, trianglePie.u j (triangleSwap v) = trianglePie.u i v := by
    intro i j hji v
    fin_cases i <;> fin_cases j <;> simp at hji <;> rfl
  refine ⟨Subtype.ext (funext fun k => rfl), fun x y => ?_, fun i j hji L M => ?_⟩
  · have hinv : ∀ v, triangleSwap (triangleSwap v) = v := fun v =>
      Subtype.ext (funext fun k => by simp [triangleSwap])
    constructor
    · rintro rfl; exact hinv x
    · rintro rfl; exact hinv y
  · simp only [BargainingProblem.pref_iff, Lottery2.eu, Lottery2.map, hu i j hji]

/-- The triangle pie is a symmetric bargaining problem. -/
theorem trianglePie_isSymmetric : IsSymmetric trianglePie :=
  ⟨triangleSwap, claim_15_3_b⟩

/-! ### SYM and Lemma 306.1 -/

/-- **SYM** (O&R, p. 305). If `⟨X, D, ≿₁, ≿₂⟩` is symmetric with symmetry function `φ` then
`φ(F(X, D, ≿₁, ≿₂)) = F(X, D, ≿₁, ≿₂)`. -/
def SatisfiesSYM (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X) (φ : X → X),
    IsSymmetryFunction P φ → φ (F X P) = F X P

/-- The image under a symmetry function of the Nash solution satisfies (301.3) for the same
problem `⟨X, D, ≿₁, ≿₂⟩` (book error E1: the book writes `⟨X, D, ≿₂, ≿₁⟩`). -/
theorem IsSymmetryFunction.isNashSolution [TopologicalSpace X] {P : BargainingProblem X}
    {φ : X → X} (h : IsSymmetryFunction P φ) {xs : X} (hxs : IsNashSolution P xs) :
    IsNashSolution P (φ xs) := by
  intro i j hji p x hobj
  have hsym := h.2.2
  by_contra hno
  -- `(φ x, p)` is an objection of `j` to `x*` without counterobjection by `i`
  have hobj' : P.Strict j (P.pD p (φ x)) (sure xs) := by
    refine ⟨?_, ?_⟩
    · have := (hsym i j hji _ _).1 hobj.1
      rwa [P.map_pD φ h.1, Lottery2.map_sure, h.involutive] at this
    · intro hc
      apply hobj.2
      rw [hsym i j hji, P.map_pD φ h.1, Lottery2.map_sure, h.involutive]
      exact hc
  have hc := hxs j i (Ne.symm hji) p (φ x) hobj'
  apply hno
  have := (hsym i j hji _ _).1 hc
  rwa [P.map_pD φ h.1, Lottery2.map_sure, h.involutive] at this

/-- **Lemma 306.1** (O&R, p. 306). The Nash solution satisfies SYM: for a symmetric problem
with symmetry function `φ`, `φ(x*) = x*`. (The last step uses the uniqueness half of
Proposition 302.1(b), which the book does not cite.) -/
theorem lemma_306_1 : SatisfiesSYM nashBargainingSolution.{u} := by
  intro X _ P φ h
  exact (P.eq_nashSolution (h.isNashSolution P.nashSolution_spec))

/-- The Nash solution of the triangle pie is fixed by the swap (SYM on `claim_15_3_b`). -/
theorem trianglePie_nashSolution_swap :
    triangleSwap trianglePie.nashSolution = trianglePie.nashSolution :=
  lemma_306_1 _ trianglePie triangleSwap claim_15_3_b

/-! ### IIA and Lemma 307.1 -/

/-- The hypotheses of **IIA** (O&R, p. 306): `Q = ⟨X, D, ≿'ᵢ, ≿ⱼ⟩` is a bargaining problem
(book gap E10) with the same `D` and the same `≿ⱼ` as `P = ⟨X, D, ≿ᵢ, ≿ⱼ⟩`, `≿'ᵢ` agrees with
`≿ᵢ` on `X`, and (with `x*` given)
* if `x ≿ᵢ x*` and `p · x ∼ᵢ x*` then `p · x ≾'ᵢ x*`;
* if `x ≾ᵢ x*` and `x ∼ᵢ p · x*` then `x ∼'ᵢ p · x*`.
(`P.pD p x = Q.pD p x`, as `D` is the same.) -/
def IsIIAModification [TopologicalSpace X] (P Q : BargainingProblem X) (i : Fin 2) (xs : X) :
    Prop :=
  Q.D = P.D ∧ (∀ j : Fin 2, j ≠ i → ∀ L M, Q.Pref j L M ↔ P.Pref j L M) ∧
    (∀ x y : X, Q.Pref i (sure x) (sure y) ↔ P.Pref i (sure x) (sure y)) ∧
    (∀ (x : X) (p : unitInterval), P.Pref i (sure x) (sure xs) →
      P.Indiff i (P.pD p x) (sure xs) → Q.Pref i (sure xs) (P.pD p x)) ∧
    ∀ (x : X) (p : unitInterval), P.Pref i (sure xs) (sure x) →
      P.Indiff i (sure x) (P.pD p xs) → Q.Indiff i (sure x) (P.pD p xs)

/-- **IIA** (O&R, p. 306). If `x* = F(X, D, ≿ᵢ, ≿ⱼ)` and `≿'ᵢ` satisfies the hypotheses of
`IsIIAModification` then `F(X, D, ≿ᵢ, ≿ⱼ) = F(X, D, ≿'ᵢ, ≿ⱼ)`. -/
def SatisfiesIIA (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P Q : BargainingProblem X) (i : Fin 2),
    IsIIAModification P Q i (F X P) → F X P = F X Q

theorem BargainingProblem.pD_eq [TopologicalSpace X] {P Q : BargainingProblem X}
    (hD : Q.D = P.D) (p : unitInterval) (x : X) : Q.pD p x = P.pD p x := by
  simp only [BargainingProblem.pD, hD]

/-- **Claim** (O&R, §15.3.1, p. 306). Under the IIA modification fewer pairs `(x, p)` are
objections of player `i`: every objection of `i` to `x*` in `⟨X, D, ≿'ᵢ, ≿ⱼ⟩` is one in
`⟨X, D, ≿ᵢ, ≿ⱼ⟩`. -/
theorem claim_15_3_c [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2} {xs : X}
    (h : IsIIAModification P Q i xs) (x : X) (p : unitInterval) :
    IsObjection Q i xs x p → IsObjection P i xs x p := by
  obtain ⟨hD, -, hX, h1, -⟩ := h
  intro hQ
  unfold IsObjection at hQ ⊢
  rw [BargainingProblem.pD_eq hD] at hQ
  simp only [BargainingProblem.strict_iff, BargainingProblem.pD, eu_mix, eu_sure] at hQ ⊢
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hQD : Q.u i P.D ≤ Q.u i xs := hD ▸ Q.disagree_le i xs
  have hQx : Q.u i xs < Q.u i x := by
    by_contra hn
    have := mul_le_mul_of_nonneg_left (not_lt.1 hn) hp0
    have := mul_le_mul_of_nonneg_left hQD (sub_nonneg.2 hp1)
    linarith
  have hPx : P.u i xs < P.u i x := by
    have h' := hX xs x
    simp only [BargainingProblem.pref_iff, eu_sure] at h'
    by_contra hn
    exact absurd (h'.2 (not_lt.1 hn)) (not_le.2 hQx)
  by_contra hle
  have hle' := not_lt.1 hle
  have hPD := P.disagree_le i xs
  have hg : 0 < P.u i x - P.u i P.D := by linarith
  set q : ℝ := (P.u i xs - P.u i P.D) / (P.u i x - P.u i P.D) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hg.le
  have hq1 : q ≤ 1 := (div_le_one hg).2 (by linarith)
  have hqm : q * (P.u i x - P.u i P.D) = P.u i xs - P.u i P.D := div_mul_cancel₀ _ hg.ne'
  have hb := h1 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hPx.le))
    ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
  simp only [BargainingProblem.pref_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
  -- `q ≥ p` and `q · x ≾'ᵢ x*` contradict `p · x ≻'ᵢ x*`
  have hqp : (p : ℝ) ≤ q := by
    by_contra hn
    have := mul_lt_mul_of_pos_right (not_le.1 hn) hg
    linarith
  have := mul_le_mul_of_nonneg_right hqp (by linarith : (0 : ℝ) ≤ Q.u i x - Q.u i P.D)
  linarith

/-- **Claim** (O&R, §15.3.1, p. 306). Player `i`'s ability to counterobject is unchanged by the
IIA modification: if `x* ≻ᵢ D` (true for the Nash solution) then for every `x ≾ᵢ x*` and every
`p`, `p · x* ≿ᵢ x` iff `p · x* ≿'ᵢ x`. -/
theorem claim_15_3_d [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2} {xs : X}
    (h : IsIIAModification P Q i xs) (hpos : P.u i P.D < P.u i xs) (x : X)
    (hx : P.Pref i (sure xs) (sure x)) (p : unitInterval) :
    IsCounterobjection P i xs x p ↔ IsCounterobjection Q i xs x p := by
  obtain ⟨hD, -, hX, -, h2⟩ := h
  unfold IsCounterobjection
  rw [BargainingProblem.pD_eq hD]
  rw [BargainingProblem.pref_iff, eu_sure, eu_sure] at hx
  have hPD := P.disagree_le i x
  have hg : 0 < P.u i xs - P.u i P.D := by linarith
  set q : ℝ := (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hg.le
  have hq1 : q ≤ 1 := (div_le_one hg).2 (by linarith)
  have hqm : q * (P.u i xs - P.u i P.D) = P.u i x - P.u i P.D := div_mul_cancel₀ _ hg.ne'
  have hb := h2 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hx))
    ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
  simp only [BargainingProblem.indiff_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
  have hQpos : Q.u i P.D < Q.u i xs := by
    have h' := hX P.D xs
    simp only [BargainingProblem.pref_iff, eu_sure] at h'
    by_contra hn
    exact absurd (h'.1 (not_lt.1 hn)) (not_le.2 hpos)
  have hQg : 0 < Q.u i xs - Q.u i P.D := by linarith
  simp only [BargainingProblem.pref_iff, BargainingProblem.pD, eu_mix, eu_sure]
  constructor
  · intro hc
    have hqp : q ≤ p := by
      by_contra hn
      have := mul_lt_mul_of_pos_right (not_le.1 hn) hg
      linarith
    have := mul_le_mul_of_nonneg_right hqp hQg.le
    linarith
  · intro hc
    have hqp : q ≤ p := by
      by_contra hn
      have := mul_lt_mul_of_pos_right (not_le.1 hn) hQg
      linarith
    have := mul_le_mul_of_nonneg_right hqp hg.le
    linarith

/-- In `Fin 2`, two indices different from a third coincide. -/
theorem fin2_eq_of_ne {i j k : Fin 2} (hj : j ≠ i) (hk : k ≠ i) : j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- **Lemma 307.1** (O&R, p. 307), for one problem: if `≿'ᵢ` satisfies the hypotheses of IIA
for the Nash solution `x*` of `⟨X, D, ≿ᵢ, ≿ⱼ⟩`, then `x*` is the Nash solution of
`⟨X, D, ≿'ᵢ, ≿ⱼ⟩`. (Book error E2: the proof's `⟨X, D, ≿'₁, ≿₂⟩` is `⟨X, D, ≿'ᵢ, ≿ⱼ⟩`.) -/
theorem nashSolution_eq_of_isIIAModification [TopologicalSpace X] {P Q : BargainingProblem X}
    {i : Fin 2} (h : IsIIAModification P Q i P.nashSolution) :
    P.nashSolution = Q.nashSolution := by
  set xs := P.nashSolution
  have hN := (claim_15_2_a P xs).1 P.nashSolution_spec
  refine Q.eq_nashSolution ((claim_15_2_a Q xs).2 fun k l hlk x p hobj => ?_)
  by_cases hki : k = i
  · subst hki
    -- an objection of `i` in `Q` is one in `P`; `l`'s counterobjection is unchanged
    have hc := hN k l hlk x p (claim_15_3_c h x p hobj)
    unfold IsCounterobjection at hc ⊢
    rw [BargainingProblem.pD_eq h.1]
    exact (h.2.1 l hlk _ _).2 hc
  · have hli : l = i := by
      by_contra hli
      exact hlk (fin2_eq_of_ne hli hki)
    subst hli
    -- an objection of `k ≠ i` is unchanged; `i`'s counterobjection survives (`claim_15_3_d`)
    have hobjP : IsObjection P k xs x p := by
      unfold IsObjection at hobj ⊢
      rw [BargainingProblem.pD_eq h.1] at hobj
      exact ⟨(h.2.1 k hki _ _).1 hobj.1, fun hc => hobj.2 ((h.2.1 k hki _ _).2 hc)⟩
    have hc := hN k l hlk x p hobjP
    have hpos : P.u l P.D < P.u l xs := sub_pos.1 (P.nashSolution_spec.gain_pos l)
    have hx : P.Pref l (sure xs) (sure x) := by
      have hc' := hc
      unfold IsCounterobjection at hc'
      rw [BargainingProblem.pref_iff, BargainingProblem.eu_pD, eu_sure] at hc'
      rw [BargainingProblem.pref_iff, eu_sure, eu_sure]
      have hp0 := unitInterval.nonneg p
      have hp1 := unitInterval.le_one p
      have := mul_le_mul_of_nonneg_left hpos.le (sub_nonneg.2 hp1)
      linarith
    exact (claim_15_3_d h hpos x hx p).1 hc

/-- **Lemma 307.1** (O&R, p. 307). The Nash solution satisfies IIA. -/
theorem lemma_307_1 : SatisfiesIIA nashBargainingSolution.{u} :=
  fun _ _ _ _ _ h => nashSolution_eq_of_isIIAModification h

/-! ### Proposition 307.2, Step 1 -/

/-- The probability `1 / (2 − p)` of Step 1 (O&R, p. 307). -/
noncomputable def stepOneProb (p : unitInterval) : unitInterval :=
  ⟨1 / (2 - p), div_nonneg zero_le_one (by linarith [unitInterval.le_one p]),
    (div_le_one (by linarith [unitInterval.le_one p])).2 (by linarith [unitInterval.le_one p])⟩

theorem stepOneProb_val (p : unitInterval) : (stepOneProb p : ℝ) = 1 / (2 - p) :=
  rfl

/-- **Proposition 307.2, Step 1** (O&R, p. 307), first part: with vNM utilities normalised by
`uᵢ(x*) = 1` and `uᵢ(D) = 0` (any representation `Q` of the problem), `u₁(y) + u₂(y) ≤ 2` for
every agreement `y`. -/
theorem proposition_307_2_step1_sum [TopologicalSpace X] (P Q : BargainingProblem X)
    (hPQ : SamePrefs P Q) (h1 : ∀ i, Q.u i P.nashSolution = 1) (h0 : ∀ i, Q.u i Q.D = 0)
    (y : X) : Q.u 0 y + Q.u 1 y ≤ 2 := by
  rw [nashSolution_congr hPQ] at h1
  have h := (claim_15_2_b Q Q.nashSolution Q.nashSolution_spec).2.2.2 _ ⟨y, rfl⟩
  simp only [BargainingProblem.uvec, BargainingProblem.d, h1, h0, sub_zero, div_one] at h
  exact h

/-- **Proposition 307.2, Step 1** (O&R, p. 307). If `x*` is the Nash solution and
`x ∼ᵢ p · x*` then `[1/(2 − p)] · x ≾ⱼ x*`. -/
theorem proposition_307_2_step1 [TopologicalSpace X] (P : BargainingProblem X) {i j : Fin 2}
    (hji : j ≠ i) (x : X) (p : unitInterval) (h : P.Indiff i (sure x) (P.pD p P.nashSolution)) :
    P.Pref j (sure P.nashSolution) (P.pD (stepOneProb p) x) := by
  set xs := P.nashSolution
  have hb := (claim_15_2_b P xs P.nashSolution_spec).2.2.2 _ ⟨x, rfl⟩
  have hpos := P.nashSolution_spec.gain_pos
  rw [BargainingProblem.indiff_iff, eu_sure, BargainingProblem.eu_pD] at h
  rw [BargainingProblem.pref_iff, eu_sure, BargainingProblem.eu_pD, stepOneProb_val]
  simp only [BargainingProblem.uvec, BargainingProblem.d] at hb
  have hp1 := unitInterval.le_one p
  have h2p : 0 < 2 - (p : ℝ) := by linarith
  -- the normalised utilities: `vᵢ(x) = p`, so `vⱼ(x) ≤ 2 − p`
  have hvi : (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) = p := by
    have hg : P.u i xs - P.u i P.D ≠ 0 := (hpos i).ne'
    rw [div_eq_iff hg]
    linear_combination h
  have hsum : (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) +
      (P.u j x - P.u j P.D) / (P.u j xs - P.u j P.D) ≤ 2 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · exact hb
    · simpa [add_comm] using hb
    · exact absurd rfl hji
  rw [hvi] at hsum
  have hvj : (P.u j x - P.u j P.D) ≤ (2 - p) * (P.u j xs - P.u j P.D) := by
    have := (div_le_iff₀ (hpos j)).1 (by linarith : (P.u j x - P.u j P.D) /
      (P.u j xs - P.u j P.D) ≤ 2 - p)
    exact this
  have key : 1 / (2 - (p : ℝ)) * (P.u j x - P.u j P.D) ≤ P.u j xs - P.u j P.D := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2p]
    linarith
  linarith

/-! ### Proposition 307.2, Step 2: normalised utilities and the efficient frontier -/

theorem fin2_rev_ne (i : Fin 2) : i.rev ≠ i := by
  fin_cases i <;> decide

theorem fin2_rev_eq {i j : Fin 2} (h : j ≠ i) : i.rev = j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem fin2_cases {i j : Fin 2} (h : j ≠ i) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- A bargaining problem with the same disagreement outcome as `P` and utilities `w` that
order the agreements as `P` does (each `≿'ᵢ` agrees with `≿ᵢ` on `X`); only continuity and
convexity have to be checked. -/
def ofOrderEquiv (w : Fin 2 → X → ℝ) (hcont : ∀ i, Continuous (w i))
    (hord : ∀ i x y, w i x ≤ w i y ↔ P.u i x ≤ P.u i y)
    (hconv : ∀ x y : X, ∀ p : unitInterval, ∃ z, ∀ i, w i z = p * w i x + (1 - p) * w i y) :
    BargainingProblem X where
  D := P.D
  u := w
  compact := P.compact
  continuous := hcont
  disagree_le i x := (hord i _ _).2 (P.disagree_le i x)
  exists_gt := by
    obtain ⟨x, hx⟩ := P.exists_gt
    exact ⟨x, fun i => not_le.1 fun h => absurd ((hord i _ _).1 h) (not_le.2 (hx i))⟩
  convex := hconv
  nonredundant x x' h := P.nonredundant x x' fun i =>
    le_antisymm ((hord i _ _).1 (h i).le) ((hord i _ _).1 (h i).ge)
  best i := by
    obtain ⟨b, hb, hu⟩ := P.best i
    exact ⟨b, fun x => (hord i _ _).2 (hb x), fun b' hb' => hu b' fun x => (hord i _ _).1 (hb' x)⟩
  best_other i j hji b hb := by
    have := P.best_other i j hji b fun x => (hord i _ _).1 (hb x)
    exact le_antisymm ((hord j _ _).2 this.le) ((hord j _ _).2 this.ge)

theorem gain_nash_pos (i : Fin 2) : 0 < P.gain i P.nashSolution :=
  P.nashSolution_spec.gain_pos i

/-- The normalised utilities `vᵢ(x) = (uᵢ(x) − uᵢ(D)) / (uᵢ(x*) − uᵢ(D))` of p. 307:
`vᵢ(D) = 0` and `vᵢ(x*) = 1`. -/
noncomputable def normU (i : Fin 2) (x : X) : ℝ :=
  P.gain i x / P.gain i P.nashSolution

theorem normU_D (i : Fin 2) : P.normU i P.D = 0 := by
  simp [normU, gain]

theorem normU_nash (i : Fin 2) : P.normU i P.nashSolution = 1 :=
  div_self (P.gain_nash_pos i).ne'

theorem normU_nonneg (i : Fin 2) (x : X) : 0 ≤ P.normU i x :=
  div_nonneg (P.gain_nonneg i x) (P.gain_nash_pos i).le

theorem normU_le_iff (i : Fin 2) (x y : X) :
    P.normU i x ≤ P.normU i y ↔ P.u i x ≤ P.u i y := by
  rw [normU, normU, div_le_div_iff_of_pos_right (P.gain_nash_pos i)]
  simp only [gain, sub_le_sub_iff_right]

theorem normU_eq_iff (i : Fin 2) (x y : X) : P.normU i x = P.normU i y ↔ P.u i x = P.u i y := by
  rw [le_antisymm_iff, le_antisymm_iff, P.normU_le_iff, P.normU_le_iff]

theorem continuous_normU (i : Fin 2) : Continuous (P.normU i) := by
  have := P.continuous i
  unfold normU gain
  fun_prop

theorem normU_convex (x y : X) (p : unitInterval) :
    ∃ z, ∀ i, P.normU i z = p * P.normU i x + (1 - p) * P.normU i y := by
  obtain ⟨z, hz⟩ := P.convex x y p
  refine ⟨z, fun i => ?_⟩
  have hg := (P.gain_nash_pos i).ne'
  simp only [normU, gain, hz i] at hg ⊢
  field_simp
  ring

/-- Step 1 in normalised utilities: `vᵢ(x) + vⱼ(x) ≤ 2`. -/
theorem normU_sum_le {i j : Fin 2} (hji : j ≠ i) (x : X) : P.normU i x + P.normU j x ≤ 2 := by
  have hb := (claim_15_2_b P _ P.nashSolution_spec).2.2.2 _ ⟨x, rfl⟩
  simp only [uvec, d] at hb
  have h : P.normU 0 x + P.normU 1 x ≤ 2 := hb
  fin_cases i <;> fin_cases j
  · exact absurd rfl hji
  · exact h
  · rw [add_comm]
    exact h
  · exact absurd rfl hji

theorem eu_normU (i : Fin 2) (L : Lottery2 X) :
    L.eu (P.normU i) = (L.eu (P.u i) - P.u i P.D) / P.gain i P.nashSolution := by
  have hg := (P.gain_nash_pos i).ne'
  simp only [Lottery2.eu, normU, gain] at hg ⊢
  field_simp
  ring

/-- The normalised utilities represent the same preferences. -/
theorem pref_iff_normU (i : Fin 2) (L M : Lottery2 X) :
    P.Pref i L M ↔ EUPref (P.normU i) L M := by
  rw [pref_iff, EUPref, eu_normU, eu_normU, div_le_div_iff_of_pos_right (P.gain_nash_pos i),
    sub_le_sub_iff_right]

theorem indiff_iff_normU (i : Fin 2) (L M : Lottery2 X) :
    P.Indiff i L M ↔ L.eu (P.normU i) = M.eu (P.normU i) := by
  rw [Indiff, pref_iff_normU, pref_iff_normU, EUPref, EUPref, le_antisymm_iff, and_comm]

theorem strict_sure_iff_normU (i : Fin 2) (x y : X) :
    P.Strict i (sure x) (sure y) ↔ P.normU i y < P.normU i x := by
  rw [strict_iff, eu_sure, eu_sure, ← not_le, ← not_le, P.normU_le_iff]

/-- `vᵢ(Bᵢ)`, the largest normalised utility of player `i`. -/
noncomputable def normB (i : Fin 2) : ℝ :=
  P.normU i (P.B i)

theorem normU_le_normB (i : Fin 2) (x : X) : P.normU i x ≤ P.normB i :=
  (P.normU_le_iff i x (P.B i)).2 (P.u_le_B i x)

theorem one_le_normB (i : Fin 2) : 1 ≤ P.normB i := by
  have := P.normU_le_normB i P.nashSolution
  rwa [P.normU_nash] at this

theorem normU_B_other {i j : Fin 2} (hji : j ≠ i) : P.normU j (P.B i) = 0 := by
  rw [← P.normU_D j]
  exact (P.normU_eq_iff j _ _).2 (P.u_B_other hji)

theorem eq_B_of_normB_le {i : Fin 2} {y : X} (h : P.normB i ≤ P.normU i y) : y = P.B i :=
  P.eq_B_of_best fun x => (P.normU_le_iff i x y).1 ((P.normU_le_normB i x).trans h)

/-- Strong efficiency in normalised utilities. -/
theorem isStronglyEfficient_iff_normU {i j : Fin 2} (hji : j ≠ i) (x : X) :
    P.IsStronglyEfficient x ↔ ¬ ∃ y, P.normU i x ≤ P.normU i y ∧ P.normU j x ≤ P.normU j y ∧
      (P.normU i x < P.normU i y ∨ P.normU j x < P.normU j y) := by
  unfold IsStronglyEfficient
  have hlt : ∀ k a b, P.normU k a < P.normU k b ↔ P.u k a < P.u k b := fun k a b => by
    rw [← not_le, ← not_le, P.normU_le_iff]
  constructor
  · rintro hne ⟨y, h1, h2, h3⟩
    refine hne ⟨y, fun k => ?_, ?_⟩
    · rcases fin2_cases hji k with rfl | rfl
      · exact (P.normU_le_iff _ _ _).1 h1
      · exact (P.normU_le_iff _ _ _).1 h2
    · rcases h3 with h3 | h3
      · exact ⟨i, (hlt _ _ _).1 h3⟩
      · exact ⟨j, (hlt _ _ _).1 h3⟩
  · rintro hne ⟨y, h1, k, hk⟩
    refine hne ⟨y, (P.normU_le_iff _ _ _).2 (h1 i), (P.normU_le_iff _ _ _).2 (h1 j), ?_⟩
    rcases fin2_cases hji k with rfl | rfl
    · exact Or.inl ((hlt _ _ _).2 hk)
    · exact Or.inr ((hlt _ _ _).2 hk)

/-- The efficient frontier (O&R, p. 308): the largest normalised utility `vⱼ` among agreements
with `vᵢ ≥ s`. -/
noncomputable def paretoFrontier (i j : Fin 2) (s : ℝ) : ℝ :=
  sSup (P.normU j '' {y | s ≤ P.normU i y})

theorem paretoFrontier_spec (i j : Fin 2) {s : ℝ} (hs : s ≤ P.normB i) :
    (∃ y, s ≤ P.normU i y ∧ P.normU j y = P.paretoFrontier i j s) ∧
      ∀ y, s ≤ P.normU i y → P.normU j y ≤ P.paretoFrontier i j s := by
  have := P.compact
  have hK : IsCompact {y | s ≤ P.normU i y} :=
    (isClosed_le continuous_const (P.continuous_normU i)).isCompact
  have hKc := hK.image (P.continuous_normU j)
  have hne : (P.normU j '' {y | s ≤ P.normU i y}).Nonempty := ⟨_, P.B i, hs, rfl⟩
  refine ⟨?_, fun y hy => le_csSup hKc.bddAbove ⟨y, hy, rfl⟩⟩
  obtain ⟨y, hy, hyv⟩ := hKc.sSup_mem hne
  exact ⟨y, hy, hyv⟩

theorem paretoFrontier_le_two_sub {i j : Fin 2} (hji : j ≠ i) {s : ℝ} (hs : s ≤ P.normB i) :
    P.paretoFrontier i j s ≤ 2 - s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  have := P.normU_sum_le hji y
  linarith

theorem paretoFrontier_nonneg (i j : Fin 2) {s : ℝ} (hs : s ≤ P.normB i) :
    0 ≤ P.paretoFrontier i j s := by
  obtain ⟨⟨y, -, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  rw [← hyv]
  exact P.normU_nonneg j y

theorem paretoFrontier_one {i j : Fin 2} (hji : j ≠ i) : P.paretoFrontier i j 1 = 1 := by
  have h1 := P.one_le_normB i
  refine le_antisymm ?_ ?_
  · have := P.paretoFrontier_le_two_sub hji h1
    linarith
  · have := (P.paretoFrontier_spec i j h1).2 P.nashSolution (by rw [P.normU_nash])
    rwa [P.normU_nash] at this

theorem paretoFrontier_normB {i j : Fin 2} (hji : j ≠ i) :
    P.paretoFrontier i j (P.normB i) = 0 := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j (le_refl (P.normB i))
  rw [← hyv, P.eq_B_of_normB_le hy, P.normU_B_other hji]

theorem paretoFrontier_anti (i j : Fin 2) {s s' : ℝ} (hss : s ≤ s') (hs' : s' ≤ P.normB i) :
    P.paretoFrontier i j s' ≤ P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs'
  rw [← hyv]
  exact (P.paretoFrontier_spec i j (hss.trans hs')).2 y (hss.trans hy)

/-- The frontier is concave (convexity of the problem). -/
theorem paretoFrontier_concave (i j : Fin 2) {s s' : ℝ} (hs : s ≤ P.normB i)
    (hs' : s' ≤ P.normB i) (t : unitInterval) :
    t * P.paretoFrontier i j s + (1 - t) * P.paretoFrontier i j s' ≤
      P.paretoFrontier i j (t * s + (1 - t) * s') := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  obtain ⟨⟨y', hy', hyv'⟩, -⟩ := P.paretoFrontier_spec i j hs'
  obtain ⟨z, hz⟩ := P.normU_convex y y' t
  have ht0 := unitInterval.nonneg t
  have ht1 := sub_nonneg.2 (unitInterval.le_one t)
  have hmid : t * s + (1 - t) * s' ≤ P.normB i := by
    nlinarith [mul_le_mul_of_nonneg_left hs ht0, mul_le_mul_of_nonneg_left hs' ht1]
  have hzi : t * s + (1 - t) * s' ≤ P.normU i z := by
    rw [hz i]
    nlinarith [mul_le_mul_of_nonneg_left hy ht0, mul_le_mul_of_nonneg_left hy' ht1]
  have := (P.paretoFrontier_spec i j hmid).2 z hzi
  rwa [hz j, hyv, hyv'] at this

/-- The frontier is strictly decreasing on `[0, vᵢ(Bᵢ)]`. -/
theorem paretoFrontier_strictAnti {i j : Fin 2} (hji : j ≠ i) {s s' : ℝ} (hs0 : 0 ≤ s)
    (hss : s < s') (hs' : s' ≤ P.normB i) :
    P.paretoFrontier i j s' < P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs'
  have hpos : 0 < P.normU i y := by linarith
  by_cases hc : P.normU j y < P.normB j
  · have ht0 : 0 < 1 - s / P.normU i y := by
      rw [sub_pos, div_lt_one hpos]
      linarith
    have ht1 : 1 - s / P.normU i y ≤ 1 := by
      have := div_nonneg hs0 hpos.le
      linarith
    obtain ⟨z, hz⟩ := P.normU_convex (P.B j) y ⟨_, ht0.le, ht1⟩
    have hzi : P.normU i z = s := by
      rw [hz i, P.normU_B_other (Ne.symm hji)]
      simp only
      field_simp
      ring
    have hzj : P.normU j z = (1 - s / P.normU i y) * P.normB j +
        (1 - (1 - s / P.normU i y)) * P.normU j y := hz j
    have hle := (P.paretoFrontier_spec i j (hss.le.trans hs')).2 z hzi.ge
    rw [← hyv]
    nlinarith [mul_pos ht0 (sub_pos.2 hc)]
  · have hyB := P.eq_B_of_normB_le (not_lt.1 hc)
    rw [hyB, P.normU_B_other (Ne.symm hji)] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- The frontier value at `s` is attained by an agreement with `vᵢ = s` exactly. -/
theorem paretoFrontier_attained {i j : Fin 2} (hji : j ≠ i) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ P.normB i) : ∃ y, P.normU i y = s ∧ P.normU j y = P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  refine ⟨y, ?_, hyv⟩
  by_contra hne
  have hlt : s < P.normU i y := lt_of_le_of_ne hy (Ne.symm hne)
  have h1 := P.paretoFrontier_strictAnti hji hs0 hlt (P.normU_le_normB i y)
  have h2 := (P.paretoFrontier_spec i j (P.normU_le_normB i y)).2 y le_rfl
  linarith

/-- An efficient agreement lies on the frontier. -/
theorem paretoFrontier_of_efficient {i j : Fin 2} (hji : j ≠ i) {x : X}
    (hx : P.IsStronglyEfficient x) : P.paretoFrontier i j (P.normU i x) = P.normU j x := by
  obtain ⟨⟨y, hy, hyv⟩, h2⟩ := P.paretoFrontier_spec i j (P.normU_le_normB i x)
  refine le_antisymm ?_ (h2 x le_rfl)
  by_contra hlt
  exact (P.isStronglyEfficient_iff_normU hji x).1 hx ⟨y, hy, by linarith, Or.inr (by linarith)⟩

/-- A point of the frontier is efficient. -/
theorem efficient_of_paretoFrontier {i j : Fin 2} (hji : j ≠ i) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ P.normB i) {y : X} (hyi : P.normU i y = s)
    (hyj : P.normU j y = P.paretoFrontier i j s) : P.IsStronglyEfficient y := by
  rw [P.isStronglyEfficient_iff_normU hji]
  rintro ⟨y', h1, h2, h3⟩
  rw [hyi] at h1 h3
  have hb := (P.paretoFrontier_spec i j hs).2 y' h1
  rcases h3 with h3 | h3
  · have hlt := P.paretoFrontier_strictAnti hji hs0 h3 (P.normU_le_normB i y')
    have := (P.paretoFrontier_spec i j (P.normU_le_normB i y')).2 y' le_rfl
    linarith
  · linarith

/-- Every agreement is indifferent for player `i` to an efficient agreement (O&R, p. 308). -/
theorem exists_efficient_indiff (i : Fin 2) (x : X) :
    ∃ x', P.IsStronglyEfficient x' ∧ P.Indiff i (sure x) (sure x') := by
  have hji := fin2_rev_ne i
  obtain ⟨y, hyi, hyj⟩ :=
    P.paretoFrontier_attained hji (P.normU_nonneg i x) (P.normU_le_normB i x)
  refine ⟨y, P.efficient_of_paretoFrontier hji (P.normU_nonneg i x) (P.normU_le_normB i x)
    hyi hyj, ?_⟩
  rw [indiff_iff, eu_sure, eu_sure]
  exact ((P.normU_eq_iff i y x).1 hyi).symm

/-- Right continuity estimate for the frontier (mixing with `Bᵢ`). -/
theorem paretoFrontier_right {i j : Fin 2} (hji : j ≠ i) {s₀ s : ℝ} (hs₀ : s₀ ≤ s)
    (hs : s ≤ P.normB i) (hlt : s₀ < P.normB i) :
    (P.normB i - s) * P.paretoFrontier i j s₀ ≤ (P.normB i - s₀) * P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j (hs₀.trans hs)
  have hd : 0 < P.normB i - s₀ := sub_pos.2 hlt
  have ht0 : 0 ≤ (s - s₀) / (P.normB i - s₀) := div_nonneg (by linarith) hd.le
  have ht1 : (s - s₀) / (P.normB i - s₀) ≤ 1 := (div_le_one hd).2 (by linarith)
  obtain ⟨z, hz⟩ := P.normU_convex (P.B i) y ⟨_, ht0, ht1⟩
  have htm : (s - s₀) / (P.normB i - s₀) * (P.normB i - s₀) = s - s₀ :=
    div_mul_cancel₀ _ hd.ne'
  set t := (s - s₀) / (P.normB i - s₀)
  have hzi : s ≤ P.normU i z := by
    rw [hz i]
    change s ≤ t * P.normB i + (1 - t) * P.normU i y
    nlinarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ht1)]
  have hzj := (P.paretoFrontier_spec i j hs).2 z hzi
  rw [hz j, P.normU_B_other hji, hyv] at hzj
  change t * 0 + (1 - t) * P.paretoFrontier i j s₀ ≤ P.paretoFrontier i j s at hzj
  have he : P.normB i - s = (1 - t) * (P.normB i - s₀) := by linarith
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hzj hd.le]

/-- Left continuity of the frontier (compactness). -/
theorem paretoFrontier_left (i j : Fin 2) {s₀ : ℝ} (hs₀ : s₀ ≤ P.normB i) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ s, s₀ - δ < s → s ≤ s₀ →
      P.paretoFrontier i j s < P.paretoFrontier i j s₀ + ε := by
  have := P.compact
  by_cases hK : ∃ y, P.paretoFrontier i j s₀ + ε ≤ P.normU j y
  · have hKc : IsCompact {y | P.paretoFrontier i j s₀ + ε ≤ P.normU j y} :=
      (isClosed_le continuous_const (P.continuous_normU j)).isCompact
    obtain ⟨y0, hy0⟩ := hK
    obtain ⟨ys, hys, hmax⟩ := hKc.exists_isMaxOn ⟨y0, hy0⟩ (P.continuous_normU i).continuousOn
    have hys' : P.paretoFrontier i j s₀ + ε ≤ P.normU j ys := hys
    have hm : P.normU i ys < s₀ := by
      by_contra hn
      have := (P.paretoFrontier_spec i j hs₀).2 ys (not_lt.1 hn)
      linarith
    refine ⟨s₀ - P.normU i ys, by linarith, fun s hs hss => ?_⟩
    obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j (hss.trans hs₀)
    rw [← hyv]
    by_contra hn
    have hle : P.normU i y ≤ P.normU i ys := hmax (not_lt.1 hn)
    linarith
  · refine ⟨1, one_pos, fun s _ hss => ?_⟩
    obtain ⟨⟨y, -, hyv⟩, -⟩ := P.paretoFrontier_spec i j (hss.trans hs₀)
    rw [← hyv]
    exact not_le.1 fun h => hK ⟨y, h⟩

/-- The frontier is continuous on `[0, vᵢ(Bᵢ)]`. -/
theorem continuousOn_paretoFrontier {i j : Fin 2} (hji : j ≠ i) :
    ContinuousOn (P.paretoFrontier i j) (Set.Icc 0 (P.normB i)) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ₁, hδ₁, hleft⟩ := P.paretoFrontier_left i j hs₀.2 (half_pos hε)
  obtain ⟨δ₂, hδ₂, hright⟩ : ∃ δ₂ > 0, ∀ s, s₀ ≤ s → s ≤ P.normB i → s < s₀ + δ₂ →
      P.paretoFrontier i j s₀ - ε < P.paretoFrontier i j s := by
    rcases hs₀.2.lt_or_eq with hlt | heq
    · have hd : 0 < P.normB i - s₀ := sub_pos.2 hlt
      refine ⟨ε * (P.normB i - s₀) / 4, by positivity, fun s h1 h2 h3 => ?_⟩
      have hR := P.paretoFrontier_right hji h1 h2 hlt
      have hf2 : P.paretoFrontier i j s₀ ≤ 2 := by
        have := P.paretoFrontier_le_two_sub hji hs₀.2
        linarith [hs₀.1]
      by_contra hn
      have hn' : P.paretoFrontier i j s ≤ P.paretoFrontier i j s₀ - ε := not_lt.1 hn
      nlinarith [mul_le_mul_of_nonneg_left hn' hd.le,
        mul_le_mul_of_nonneg_left hf2 (sub_nonneg.2 h1), mul_pos hε hd]
    · refine ⟨1, one_pos, fun s h1 h2 _ => ?_⟩
      have : s = s₀ := le_antisymm (by linarith) h1
      rw [this]
      linarith
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  rcases le_or_gt s s₀ with hle | hgt
  · have h1 := hleft s (by linarith [min_le_left δ₁ δ₂]) hle
    have h2 := P.paretoFrontier_anti i j hle hs₀.2
    constructor <;> linarith
  · have h1 := hright s hgt.le hs.2 (by linarith [min_le_right δ₁ δ₂])
    have h2 := P.paretoFrontier_anti i j hgt.le hs.2
    constructor <;> linarith

/-! ### Proposition 307.2, Step 2: the preferences `≿'₁, ≿'₂` -/

/-- The utility transformation of Step 2 (O&R, p. 308): `ψᵢ(s) = s` for `s ≤ 1` and
`ψᵢ(s) = 2 − (frontier value of the other player at s)` for `s ≥ 1`. -/
noncomputable def step2Util (i : Fin 2) (s : ℝ) : ℝ :=
  min s 1 + 1 - P.paretoFrontier i i.rev (max s 1)

/-- The vNM utility `u'ᵢ = ψᵢ ∘ vᵢ` of `≿'ᵢ` (normalised by `u'ᵢ(D) = 0`, `u'ᵢ(x*) = 1`). -/
noncomputable def step2U (i : Fin 2) (x : X) : ℝ :=
  P.step2Util i (P.normU i x)

theorem step2Util_of_le_one (i : Fin 2) {s : ℝ} (hs : s ≤ 1) : P.step2Util i s = s := by
  rw [step2Util, min_eq_left hs, max_eq_right hs, P.paretoFrontier_one (fin2_rev_ne i)]
  ring

theorem step2Util_of_one_le (i : Fin 2) {s : ℝ} (hs : 1 ≤ s) :
    P.step2Util i s = 2 - P.paretoFrontier i i.rev s := by
  rw [step2Util, min_eq_right hs, max_eq_left hs]
  ring

theorem le_step2Util (i : Fin 2) {s : ℝ} (hs : s ≤ P.normB i) : s ≤ P.step2Util i s := by
  rcases le_total s 1 with h | h
  · rw [P.step2Util_of_le_one i h]
  · rw [P.step2Util_of_one_le i h]
    have := P.paretoFrontier_le_two_sub (fin2_rev_ne i) hs
    linarith

theorem step2Util_strictMonoOn (i : Fin 2) :
    StrictMonoOn (P.step2Util i) (Set.Icc 0 (P.normB i)) := by
  intro s hs s' hs' hlt
  have hji := fin2_rev_ne i
  rcases le_total s' 1 with h' | h'
  · rw [P.step2Util_of_le_one i h', P.step2Util_of_le_one i (hlt.le.trans h')]
    exact hlt
  · rw [P.step2Util_of_one_le i h']
    rcases le_total s 1 with h | h
    · rw [P.step2Util_of_le_one i h]
      have := P.paretoFrontier_le_two_sub hji hs'.2
      linarith
    · rw [P.step2Util_of_one_le i h]
      have := P.paretoFrontier_strictAnti hji hs.1 hlt hs'.2
      linarith

theorem step2U_le_iff (i : Fin 2) (x y : X) : P.step2U i x ≤ P.step2U i y ↔ P.u i x ≤ P.u i y := by
  rw [step2U, step2U, (P.step2Util_strictMonoOn i).le_iff_le
    ⟨P.normU_nonneg i x, P.normU_le_normB i x⟩ ⟨P.normU_nonneg i y, P.normU_le_normB i y⟩,
    P.normU_le_iff]

theorem step2U_D (i : Fin 2) : P.step2U i P.D = 0 := by
  rw [step2U, P.normU_D, P.step2Util_of_le_one i zero_le_one]

theorem step2U_nash (i : Fin 2) : P.step2U i P.nashSolution = 1 := by
  rw [step2U, P.normU_nash, P.step2Util_of_le_one i le_rfl]

theorem normU_le_step2U (i : Fin 2) (x : X) : P.normU i x ≤ P.step2U i x :=
  P.le_step2Util i (P.normU_le_normB i x)

theorem step2U_eq_normU (i : Fin 2) (x : X) (h : P.normU i x ≤ 1) :
    P.step2U i x = P.normU i x :=
  P.step2Util_of_le_one i h

theorem normU_le_one_of_step2U (i : Fin 2) (x : X) (h : P.step2U i x ≤ 1) : P.normU i x ≤ 1 :=
  (P.normU_le_step2U i x).trans h

theorem step2U_nonneg (i : Fin 2) (x : X) : 0 ≤ P.step2U i x :=
  (P.normU_nonneg i x).trans (P.normU_le_step2U i x)

theorem continuous_step2U (i : Fin 2) : Continuous (P.step2U i) := by
  have hc := P.continuous_normU i
  have hf := P.continuousOn_paretoFrontier (fin2_rev_ne i)
  have h2 : Continuous fun x => P.paretoFrontier i i.rev (max (P.normU i x) 1) :=
    hf.comp_continuous (hc.max continuous_const) fun x =>
      ⟨zero_le_one.trans (le_max_right _ _), max_le (P.normU_le_normB i x) (P.one_le_normB i)⟩
  exact ((hc.min continuous_const).add continuous_const).sub h2

/-- Lowering one normalised utility while keeping the other (mixing with `Bᵢ` and `D`). -/
theorem normU_lower {i j : Fin 2} (hji : j ≠ i) (y : X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ P.normU j y) : ∃ x, P.normU i x = P.normU i y ∧ P.normU j x = t := by
  have hβpos : 0 < P.normB i := by linarith [P.one_le_normB i]
  have hp0 : 0 ≤ P.normU i y / P.normB i := div_nonneg (P.normU_nonneg i y) hβpos.le
  have hp1 : P.normU i y / P.normB i ≤ 1 := (div_le_one hβpos).2 (P.normU_le_normB i y)
  obtain ⟨z, hz⟩ := P.normU_convex (P.B i) P.D ⟨_, hp0, hp1⟩
  have hzi : P.normU i z = P.normU i y := by
    rw [hz i, P.normU_D, mul_zero, add_zero]
    exact div_mul_cancel₀ _ hβpos.ne'
  have hzj : P.normU j z = 0 := by
    rw [hz j, P.normU_B_other hji, P.normU_D]
    ring
  rcases (P.normU_nonneg j y).lt_or_eq with hpos | hzero
  · have hq0 : 0 ≤ t / P.normU j y := div_nonneg ht0 hpos.le
    have hq1 : t / P.normU j y ≤ 1 := (div_le_one hpos).2 ht
    obtain ⟨x, hx⟩ := P.normU_convex y z ⟨_, hq0, hq1⟩
    refine ⟨x, ?_, ?_⟩
    · rw [hx i, hzi]
      ring
    · rw [hx j, hzj, mul_zero, add_zero]
      exact div_mul_cancel₀ _ hpos.ne'
  · refine ⟨z, hzi, ?_⟩
    rw [hzj]
    linarith

/-- The utility set is comprehensive in the positive quadrant. -/
theorem normU_comprehensive {i j : Fin 2} (hji : j ≠ i) (y : X) {wi wj : ℝ} (hi0 : 0 ≤ wi)
    (hi : wi ≤ P.normU i y) (hj0 : 0 ≤ wj) (hj : wj ≤ P.normU j y) :
    ∃ x, P.normU i x = wi ∧ P.normU j x = wj := by
  obtain ⟨x₁, h1i, h1j⟩ := P.normU_lower hji y hj0 hj
  obtain ⟨x, hxj, hxi⟩ := P.normU_lower (Ne.symm hji) x₁ hi0 (by rw [h1i]; exact hi)
  exact ⟨x, hxi, hxj.trans h1j⟩

/-- Every `(a, b)` with `a ≥ 1`, `b ≥ 0`, `a + b ≤ 2` is a pair of `≿'`-utilities (IVT on the
frontier). -/
theorem step2U_surj_of_one_le {i j : Fin 2} (hji : j ≠ i) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 2) : ∃ x, P.step2U i x = a ∧ P.step2U j x = b := by
  have hrev := fin2_rev_eq hji
  have hβ := P.one_le_normB i
  have hcont := (P.continuousOn_paretoFrontier hji).mono (Set.Icc_subset_Icc_left zero_le_one)
  have hmem : 2 - a ∈ Set.Icc (P.paretoFrontier i j (P.normB i)) (P.paretoFrontier i j 1) := by
    rw [P.paretoFrontier_normB hji, P.paretoFrontier_one hji]
    constructor <;> linarith
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hβ hcont hmem
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs.2
  obtain ⟨x, hxi, hxj⟩ := P.normU_comprehensive hji y (by linarith [hs.1]) hy hb
    (by rw [hyv, hfs]; linarith)
  refine ⟨x, ?_, ?_⟩
  · rw [step2U, hxi, P.step2Util_of_one_le i hs.1, hrev, hfs]
    ring
  · rw [step2U, hxj, P.step2Util_of_le_one j (by linarith)]

/-- The `≿'`-utility pairs fill the triangle `{w ≥ 0, w₁ + w₂ ≤ 2}`. -/
theorem step2U_surj {w₀ w₁ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : w₀ + w₁ ≤ 2) :
    ∃ x, P.step2U 0 x = w₀ ∧ P.step2U 1 x = w₁ := by
  rcases le_or_gt 1 w₀ with ha | ha
  · exact P.step2U_surj_of_one_le (by decide) ha h1 h2
  rcases le_or_gt 1 w₁ with hb | hb
  · obtain ⟨x, hx1, hx0⟩ :=
      P.step2U_surj_of_one_le (i := 1) (j := 0) (by decide) hb h0 (by linarith)
    exact ⟨x, hx0, hx1⟩
  obtain ⟨x, hx0, hx1⟩ := P.normU_comprehensive (i := 0) (j := 1) (by decide) P.nashSolution
    h0 (by rw [P.normU_nash]; exact ha.le) h1 (by rw [P.normU_nash]; exact hb.le)
  refine ⟨x, ?_, ?_⟩
  · rw [P.step2U_eq_normU 0 x (by rw [hx0]; exact ha.le), hx0]
  · rw [P.step2U_eq_normU 1 x (by rw [hx1]; exact hb.le), hx1]

theorem step2U_sum_le_aux {i j : Fin 2} (hji : j ≠ i) (x : X) (h : 1 ≤ P.normU i x) :
    P.step2U i x + P.step2U j x ≤ 2 := by
  have hrev := fin2_rev_eq hji
  have hs := P.normU_sum_le hji x
  have hfr := (P.paretoFrontier_spec i j (P.normU_le_normB i x)).2 x le_rfl
  rw [step2U, step2U, P.step2Util_of_one_le i h, hrev, P.step2Util_of_le_one j (by linarith)]
  linarith

theorem step2U_sum_le (x : X) : P.step2U 0 x + P.step2U 1 x ≤ 2 := by
  rcases le_total 1 (P.normU 0 x) with h | h
  · exact P.step2U_sum_le_aux (by decide) x h
  rcases le_total 1 (P.normU 1 x) with h' | h'
  · have := P.step2U_sum_le_aux (i := 1) (j := 0) (by decide) x h'
    linarith
  · rw [P.step2U_eq_normU 0 x h, P.step2U_eq_normU 1 x h']
    exact P.normU_sum_le (by decide) x

theorem step2U_convex (x y : X) (p : unitInterval) :
    ∃ z, ∀ i, P.step2U i z = p * P.step2U i x + (1 - p) * P.step2U i y := by
  have hp0 := unitInterval.nonneg p
  have hp1 := sub_nonneg.2 (unitInterval.le_one p)
  have hx := P.step2U_sum_le x
  have hy := P.step2U_sum_le y
  obtain ⟨z, h0, h1⟩ := P.step2U_surj
    (add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 0 x)) (mul_nonneg hp1 (P.step2U_nonneg 0 y)))
    (add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 1 x)) (mul_nonneg hp1 (P.step2U_nonneg 1 y)))
    (by nlinarith [mul_le_mul_of_nonneg_left hx hp0, mul_le_mul_of_nonneg_left hy hp1])
  refine ⟨z, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1

/-- The bargaining problem `⟨X, D, ≿'₁, ≿'₂⟩` of Step 2 (O&R, p. 308). -/
noncomputable def step2Problem : BargainingProblem X :=
  P.ofOrderEquiv P.step2U P.continuous_step2U P.step2U_le_iff P.step2U_convex

theorem step2Problem_u (i : Fin 2) (x : X) : P.step2Problem.u i x = P.step2U i x :=
  rfl

/-! #### The intermediate problem `⟨X, D, ≿₁, ≿'₂⟩` (book gap E3) -/

/-- The upper boundary of the utility set of `⟨X, D, ≿₁, ≿'₂⟩` (in `v₁`, `u'₂`): `2 − a` for
`a ≤ 1`, the frontier for `a ≥ 1`. -/
noncomputable def midBound (a : ℝ) : ℝ :=
  if a ≤ 1 then 2 - a else P.paretoFrontier 0 1 a

theorem midBound_of_le_one {a : ℝ} (h : a ≤ 1) : P.midBound a = 2 - a := by
  simp only [midBound, h, ↓reduceIte]

theorem midBound_of_one_le {a : ℝ} (h : 1 ≤ a) : P.midBound a = P.paretoFrontier 0 1 a := by
  rcases h.lt_or_eq with h | h
  · simp only [midBound, not_le.2 h, ↓reduceIte]
  · subst h
    rw [P.midBound_of_le_one le_rfl, P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
    norm_num

theorem midBound_le {a : ℝ} (h : a ≤ P.normB 0) : P.midBound a ≤ 2 - a := by
  rcases le_total a 1 with h1 | h1
  · rw [P.midBound_of_le_one h1]
  · rw [P.midBound_of_one_le h1]
    exact P.paretoFrontier_le_two_sub (by decide) h

theorem midBound_concave_aux {a c t : ℝ} (ha1 : a < 1) (hc : c ≤ P.normB 0) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hb : 1 < t * a + (1 - t) * c) :
    t * P.midBound a + (1 - t) * P.midBound c ≤ P.midBound (t * a + (1 - t) * c) := by
  set b := t * a + (1 - t) * c with hbdef
  have hc1 : 1 < c := by
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_left ha1.le ht0,
      mul_le_mul_of_nonneg_left (not_lt.1 hn) (sub_nonneg.2 ht1)]
  have hbc : b ≤ c := by nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ c - a)]
  rw [P.midBound_of_le_one ha1.le, P.midBound_of_one_le hc1.le, P.midBound_of_one_le hb.le]
  have hg : P.paretoFrontier 0 1 c ≤ 2 - c := P.paretoFrontier_le_two_sub (by decide) hc
  set g := P.paretoFrontier 0 1 c
  have hd : 0 < c - 1 := by linarith
  have hμ0 : 0 ≤ (c - b) / (c - 1) := div_nonneg (by linarith) hd.le
  have hμ1 : (c - b) / (c - 1) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hμm : (c - b) / (c - 1) * (c - 1) = c - b := div_mul_cancel₀ _ hd.ne'
  have hconc := P.paretoFrontier_concave 0 1 (P.one_le_normB 0) hc ⟨_, hμ0, hμ1⟩
  set μ := (c - b) / (c - 1)
  have hpt : μ * 1 + (1 - μ) * c = b := by linarith
  change μ * P.paretoFrontier 0 1 1 + (1 - μ) * g ≤ P.paretoFrontier 0 1 (μ * 1 + (1 - μ) * c)
    at hconc
  rw [hpt, P.paretoFrontier_one (i := 0) (j := 1) (by decide)] at hconc
  have key2 : (c - 1) * (μ * 1 + (1 - μ) * g) - (c - 1) * (t * (2 - a) + (1 - t) * g) =
      t * (1 - a) * (2 - c - g) := by
    linear_combination (1 - g) * hμm + (g - 1) * hbdef
  have hnn : 0 ≤ t * (1 - a) * (2 - c - g) :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (by linarith)
  have key : (c - 1) * (t * (2 - a) + (1 - t) * g) ≤ (c - 1) * (μ * 1 + (1 - μ) * g) := by
    linarith
  have := le_of_mul_le_mul_left key hd
  linarith

/-- The boundary `midBound` is concave on `[0, v₁(B₁)]`. -/
theorem midBound_concave {a c t : ℝ} (ha : a ≤ P.normB 0) (hc : c ≤ P.normB 0) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    t * P.midBound a + (1 - t) * P.midBound c ≤ P.midBound (t * a + (1 - t) * c) := by
  rcases le_or_gt (t * a + (1 - t) * c) 1 with hb | hb
  · rw [P.midBound_of_le_one hb]
    nlinarith [mul_le_mul_of_nonneg_left (P.midBound_le ha) ht0,
      mul_le_mul_of_nonneg_left (P.midBound_le hc) (sub_nonneg.2 ht1)]
  rcases lt_or_ge a 1 with ha1 | ha1
  · exact P.midBound_concave_aux ha1 hc ht0 ht1 hb
  rcases lt_or_ge c 1 with hc1 | hc1
  · have h := P.midBound_concave_aux (t := 1 - t) hc1 ha (by linarith) (by linarith)
      (by linarith)
    have e1 : (1 - t) * c + (1 - (1 - t)) * a = t * a + (1 - t) * c := by ring
    rw [e1] at h
    linarith
  · rw [P.midBound_of_one_le ha1, P.midBound_of_one_le hc1, P.midBound_of_one_le hb.le]
    exact P.paretoFrontier_concave 0 1 ha hc ⟨t, ht0, ht1⟩

theorem step2U_one_le_midBound (x : X) : P.step2U 1 x ≤ P.midBound (P.normU 0 x) := by
  rcases le_total (P.normU 0 x) 1 with h | h
  · rw [P.midBound_of_le_one h]
    have := P.step2U_sum_le x
    rw [P.step2U_eq_normU 0 x h] at this
    linarith
  · rw [P.midBound_of_one_le h]
    have hs := P.normU_sum_le (i := 0) (j := 1) (by decide) x
    rw [P.step2U_eq_normU 1 x (by linarith)]
    exact (P.paretoFrontier_spec 0 1 (P.normU_le_normB 0 x)).2 x le_rfl

theorem mid_surj {w₀ w₁ : ℝ} (h0 : 0 ≤ w₀) (hβ : w₀ ≤ P.normB 0) (h1 : 0 ≤ w₁)
    (h2 : w₁ ≤ P.midBound w₀) : ∃ x, P.normU 0 x = w₀ ∧ P.step2U 1 x = w₁ := by
  rcases le_or_gt w₀ 1 with ha | ha
  · rw [P.midBound_of_le_one ha] at h2
    rcases le_or_gt w₁ 1 with hb | hb
    · obtain ⟨x, hx0, hx1⟩ := P.normU_comprehensive (i := 0) (j := 1) (by decide)
        P.nashSolution h0 (by rw [P.normU_nash]; exact ha) h1 (by rw [P.normU_nash]; exact hb)
      exact ⟨x, hx0, by rw [P.step2U_eq_normU 1 x (by rw [hx1]; exact hb), hx1]⟩
    · obtain ⟨x, hx1, hx0⟩ :=
        P.step2U_surj_of_one_le (i := 1) (j := 0) (by decide) hb.le h0 (by linarith)
      refine ⟨x, ?_, hx1⟩
      have hle := P.normU_le_one_of_step2U 0 x (by rw [hx0]; exact ha)
      rw [← hx0, P.step2U_eq_normU 0 x hle]
  · rw [P.midBound_of_one_le ha.le] at h2
    obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec 0 1 hβ
    obtain ⟨x, hx0, hx1⟩ := P.normU_comprehensive (i := 0) (j := 1) (by decide) y h0 hy h1
      (by rw [hyv]; exact h2)
    have hfr := P.paretoFrontier_le_two_sub (i := 0) (j := 1) (by decide) hβ
    exact ⟨x, hx0, by rw [P.step2U_eq_normU 1 x (by rw [hx1]; linarith), hx1]⟩

/-- **Book gap E3** (O&R, p. 308): the intermediate tuple `⟨X, D, ≿₁, ≿'₂⟩` is convex. -/
theorem mid_convex (x y : X) (p : unitInterval) :
    ∃ z, P.normU 0 z = p * P.normU 0 x + (1 - p) * P.normU 0 y ∧
      P.step2U 1 z = p * P.step2U 1 x + (1 - p) * P.step2U 1 y := by
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hp1' := sub_nonneg.2 hp1
  have hbx := P.normU_le_normB 0 x
  have hby := P.normU_le_normB 0 y
  apply P.mid_surj
  · exact add_nonneg (mul_nonneg hp0 (P.normU_nonneg 0 x)) (mul_nonneg hp1' (P.normU_nonneg 0 y))
  · nlinarith [mul_le_mul_of_nonneg_left hbx hp0, mul_le_mul_of_nonneg_left hby hp1']
  · exact add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 1 x)) (mul_nonneg hp1' (P.step2U_nonneg 1 y))
  · calc (p : ℝ) * P.step2U 1 x + (1 - p) * P.step2U 1 y
        ≤ p * P.midBound (P.normU 0 x) + (1 - p) * P.midBound (P.normU 0 y) := by
          nlinarith [mul_le_mul_of_nonneg_left (P.step2U_one_le_midBound x) hp0,
            mul_le_mul_of_nonneg_left (P.step2U_one_le_midBound y) hp1']
      _ ≤ _ := P.midBound_concave hbx hby hp0 hp1

/-- The intermediate bargaining problem `⟨X, D, ≿₁, ≿'₂⟩` of Step 2 (O&R, p. 308). -/
noncomputable def step2Mid : BargainingProblem X :=
  P.ofOrderEquiv ![P.normU 0, P.step2U 1]
    (fun i => by
      fin_cases i
      · exact P.continuous_normU 0
      · exact P.continuous_step2U 1)
    (fun i x y => by
      fin_cases i
      · exact P.normU_le_iff 0 x y
      · exact P.step2U_le_iff 1 x y)
    (fun x y p => by
      obtain ⟨z, h0, h1⟩ := P.mid_convex x y p
      refine ⟨z, fun i => ?_⟩
      fin_cases i
      · exact h0
      · exact h1)

theorem step2Mid_u0 : P.step2Mid.u 0 = P.normU 0 :=
  rfl

theorem step2Mid_u1 : P.step2Mid.u 1 = P.step2U 1 :=
  rfl

/-- The IIA hypotheses for a base problem `R` whose `≿ᵢ` is represented by `u'ᵢ` and a modified
problem `R'` whose `≿ᵢ` is the original one (O&R, p. 308, "by Step 1"). -/
theorem isIIAModification_step2 {R R' : BargainingProblem X} {i : Fin 2} (hD : R.D = P.D)
    (hD' : R'.D = P.D) (hR : ∀ L M, R.Pref i L M ↔ EUPref (P.step2U i) L M)
    (hR' : ∀ L M, R'.Pref i L M ↔ EUPref (P.normU i) L M)
    (hj : ∀ j : Fin 2, j ≠ i → ∀ L M, R'.Pref j L M ↔ R.Pref j L M) :
    IsIIAModification R R' i P.nashSolution := by
  refine ⟨hD'.trans hD.symm, hj, fun x y => ?_, fun x p h1 h2 => ?_, fun x p h1 h2 => ?_⟩
  · rw [hR', hR]
    simp only [EUPref, eu_sure]
    rw [P.step2U_le_iff, P.normU_le_iff]
  · rw [hR] at h1
    simp only [Indiff, hR] at h2
    rw [hR']
    simp only [EUPref, eu_sure, pD, eu_mix, hD, P.step2U_D, P.step2U_nash, P.normU_D,
      P.normU_nash] at h1 h2 ⊢
    have hp0 := unitInterval.nonneg p
    nlinarith [mul_le_mul_of_nonneg_left (P.normU_le_step2U i x) hp0]
  · rw [hR] at h1
    simp only [Indiff, hR] at h2
    simp only [Indiff, hR']
    simp only [EUPref, eu_sure, pD, eu_mix, hD, P.step2U_D, P.step2U_nash, P.normU_D,
      P.normU_nash] at h1 h2 ⊢
    have hle := P.normU_le_one_of_step2U i x h1
    rw [P.step2U_eq_normU i x hle] at h2
    exact ⟨h2.1, h2.2⟩

end BargainingProblem

/-! ### Claims of Step 2 (O&R, p. 308) -/

/-- The conditions of Step 2 (O&R, p. 308) on `≿'₁, ≿'₂` (the problem `R`): `R` has the same `D`,
`≿'ᵢ` agrees with `≿ᵢ` on `X`, and for every Pareto efficient `x` and `p ∈ [0, 1]`
* if `x ≻₁ x*` and `x ∼₂ p · x*` then `x ∼'₂ p · x*` and `x* ∼'₁ [1/(2 − p)] · x`;
* if `x ≺₁ x*` and `x ∼₁ p · x*` then `x ∼'₁ p · x*` and `x* ∼'₂ [1/(2 − p)] · x`. -/
def IsStep2Modification [TopologicalSpace X] (P R : BargainingProblem X) : Prop :=
  R.D = P.D ∧ (∀ (i : Fin 2) (x y : X), R.Pref i (sure x) (sure y) ↔ P.Pref i (sure x) (sure y)) ∧
    ∀ x, P.IsStronglyEfficient x → ∀ p : unitInterval,
      (P.Strict 0 (sure x) (sure P.nashSolution) → P.Indiff 1 (sure x) (P.pD p P.nashSolution) →
        R.Indiff 1 (sure x) (P.pD p P.nashSolution) ∧
          R.Indiff 0 (sure P.nashSolution) (P.pD (stepOneProb p) x)) ∧
      (P.Strict 0 (sure P.nashSolution) (sure x) → P.Indiff 0 (sure x) (P.pD p P.nashSolution) →
        R.Indiff 0 (sure x) (P.pD p P.nashSolution) ∧
          R.Indiff 1 (sure P.nashSolution) (P.pD (stepOneProb p) x))

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

theorem indiff_pD_nash_iff (i : Fin 2) (x : X) (p : unitInterval) :
    P.Indiff i (sure x) (P.pD p P.nashSolution) ↔ P.normU i x = p := by
  rw [P.indiff_iff_normU]
  simp only [eu_sure, pD, eu_mix, P.normU_D, P.normU_nash]
  ring_nf

/-- The constructed `≿'₁, ≿'₂` satisfy the conditions of Step 2. -/
theorem step2Problem_isStep2Modification : IsStep2Modification P P.step2Problem := by
  have h01 : (0 : Fin 2).rev = 1 := fin2_rev_eq (by decide)
  have h10 : (1 : Fin 2).rev = 0 := fin2_rev_eq (by decide)
  refine ⟨rfl, fun i x y => ?_, fun x hx p => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · simp only [pref_iff, eu_sure, step2Problem_u]
    exact P.step2U_le_iff i y x
  · rw [P.strict_sure_iff_normU, P.normU_nash] at h1
    rw [P.indiff_pD_nash_iff] at h2
    have hs := P.normU_sum_le (i := 0) (j := 1) (by decide) x
    have hfr := P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx
    have hp1 := unitInterval.le_one p
    simp only [indiff_iff, eu_sure, pD, eu_mix, step2Problem, ofOrderEquiv,
      P.step2U_D, P.step2U_nash, stepOneProb_val]
    refine ⟨?_, ?_⟩
    · rw [P.step2U_eq_normU 1 x (by linarith), h2]
      ring
    · rw [step2U, P.step2Util_of_one_le 0 h1.le, h01, hfr, h2]
      have : (2 : ℝ) - p ≠ 0 := by linarith
      field_simp
      ring
  · rw [P.strict_sure_iff_normU, P.normU_nash] at h1
    rw [P.indiff_pD_nash_iff] at h2
    have hfr := P.paretoFrontier_of_efficient (i := 1) (j := 0) (by decide) hx
    have hfr0 := P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx
    have hge : 1 ≤ P.normU 1 x := by
      rw [← hfr0, ← P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
      exact P.paretoFrontier_anti 0 1 h1.le (P.one_le_normB 0)
    have hp1 := unitInterval.le_one p
    simp only [indiff_iff, eu_sure, pD, eu_mix, step2Problem, ofOrderEquiv,
      P.step2U_D, P.step2U_nash, stepOneProb_val]
    refine ⟨?_, ?_⟩
    · rw [P.step2U_eq_normU 0 x h1.le, h2]
      ring
    · rw [step2U, P.step2Util_of_one_le 1 hge, h10, hfr, h2]
      have : (2 : ℝ) - p ≠ 0 := by linarith
      field_simp
      ring

/-- Any problem satisfying the conditions of Step 2 represents the constructed preferences. -/
theorem samePrefs_step2Problem {R : BargainingProblem X} (hR : IsStep2Modification P R) :
    SamePrefs P.step2Problem R := by
  obtain ⟨hD, hX, hb⟩ := hR
  set xs := P.nashSolution
  have hXu : ∀ i x y, R.u i x ≤ R.u i y ↔ P.u i x ≤ P.u i y := fun i x y => by
    have := hX i y x
    simp only [pref_iff, eu_sure] at this
    exact this
  have hgain : ∀ i, R.u i P.D < R.u i xs := fun i =>
    not_le.1 fun h => absurd ((hXu i _ _).1 h) (not_le.2 (sub_pos.1 (P.gain_nash_pos i)))
  -- `R.u i x = R.u i D + (R.u i x* − R.u i D) u'ᵢ(x)`, first on efficient agreements
  have heff : ∀ x, P.IsStronglyEfficient x → ∀ i,
      R.u i x = R.u i P.D + (R.u i xs - R.u i P.D) * P.step2U i x := by
    intro x hx
    have hs := P.normU_sum_le (i := 0) (j := 1) (by decide) x
    have hfr0 := P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx
    have hfr1 := P.paretoFrontier_of_efficient (i := 1) (j := 0) (by decide) hx
    have h01 : (0 : Fin 2).rev = 1 := fin2_rev_eq (by decide)
    have h10 : (1 : Fin 2).rev = 0 := fin2_rev_eq (by decide)
    rcases lt_trichotomy 1 (P.normU 0 x) with hgt | heq | hlt
    · -- `x ≻₁ x*`
      have hq1 : P.normU 1 x ≤ 1 := by linarith
      obtain ⟨hA, hB⟩ := (hb x hx ⟨_, P.normU_nonneg 1 x, hq1⟩).1
        ((P.strict_sure_iff_normU 0 x xs).2 (by rw [P.normU_nash]; exact hgt))
        ((P.indiff_pD_nash_iff 1 x _).2 rfl)
      simp only [indiff_iff, eu_sure, pD, eu_mix, stepOneProb_val] at hA hB
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [step2U, P.step2Util_of_one_le 0 hgt.le, h01, hfr0]
        have h2 : (2 : ℝ) - P.normU 1 x ≠ 0 := by linarith
        field_simp at hB
        linear_combination (-1 : ℝ) * hB
      · rw [P.step2U_eq_normU 1 x hq1]
        linear_combination hA
    · -- `x ∼₁ x*`: `x = x*`
      have h1 : P.normU 1 x = 1 := by rw [← hfr0, ← heq, P.paretoFrontier_one (by decide)]
      have hxs : x = xs := P.nonredundant xs x fun k => by
        refine (P.normU_eq_iff k xs x).1 ?_
        rw [P.normU_nash]
        fin_cases k
        · exact heq
        · exact h1.symm
      subst hxs
      intro i
      rw [P.step2U_nash]
      ring
    · -- `x ≺₁ x*`
      have hge : 1 ≤ P.normU 1 x := by
        rw [← hfr0, ← P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
        exact P.paretoFrontier_anti 0 1 hlt.le (P.one_le_normB 0)
      obtain ⟨hA, hB⟩ := (hb x hx ⟨_, P.normU_nonneg 0 x, hlt.le⟩).2
        ((P.strict_sure_iff_normU 0 xs x).2 (by rw [P.normU_nash]; exact hlt))
        ((P.indiff_pD_nash_iff 0 x _).2 rfl)
      simp only [indiff_iff, eu_sure, pD, eu_mix, stepOneProb_val] at hA hB
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [P.step2U_eq_normU 0 x hlt.le]
        linear_combination hA
      · rw [step2U, P.step2Util_of_one_le 1 hge, h10, hfr1]
        have h2 : (2 : ℝ) - P.normU 0 x ≠ 0 := by linarith
        field_simp at hB
        linear_combination (-1 : ℝ) * hB
  -- then on all agreements, through an efficient indifferent agreement
  have hall : ∀ i x, R.u i x = R.u i P.D + (R.u i xs - R.u i P.D) * P.step2U i x := by
    intro i x
    obtain ⟨x', hx', hind⟩ := P.exists_efficient_indiff i x
    rw [indiff_iff, eu_sure, eu_sure] at hind
    have hR : R.u i x = R.u i x' :=
      le_antisymm ((hXu i _ _).2 hind.le) ((hXu i _ _).2 hind.ge)
    have hQ : P.step2U i x = P.step2U i x' :=
      le_antisymm ((P.step2U_le_iff i _ _).2 hind.le) ((P.step2U_le_iff i _ _).2 hind.ge)
    rw [hR, hQ]
    exact heff x' hx' i
  refine (samePrefs_iff_affine _ _).2 ⟨hD.symm, fun i => ⟨R.u i xs - R.u i P.D,
    sub_pos.2 (hgain i), R.u i P.D, fun x => ?_⟩⟩
  rw [hall i x, step2Problem_u]
  ring

end BargainingProblem

/-- **Claim** (O&R, §15.3.2, p. 308). The conditions of Step 2 completely describe a pair of
vNM preference relations: every agreement is indifferent for each player to some Pareto
efficient agreement; the constructed `⟨X, D, ≿'₁, ≿'₂⟩` satisfies the conditions; and any two
problems satisfying them have the same preferences. -/
theorem claim_15_3_e [TopologicalSpace X] (P : BargainingProblem X) :
    (∀ (i : Fin 2) (x : X), ∃ x', P.IsStronglyEfficient x' ∧ P.Indiff i (sure x) (sure x')) ∧
      IsStep2Modification P P.step2Problem ∧
      ∀ R R' : BargainingProblem X, IsStep2Modification P R → IsStep2Modification P R' →
        SamePrefs R R' := by
  refine ⟨P.exists_efficient_indiff, P.step2Problem_isStep2Modification, fun R R' hR hR' => ?_⟩
  have h := P.samePrefs_step2Problem hR
  have h' := P.samePrefs_step2Problem hR'
  exact ⟨h.1.symm.trans h'.1, fun i L M => (h.2 i L M).symm.trans (h'.2 i L M)⟩

/-- **Claim** (O&R, §15.3.2, p. 308). `⟨X, D, ≿'₁, ≿'₂⟩` is a bargaining problem (it is a
`BargainingProblem`; in particular it is convex): with `u'ᵢ(D) = 0`, `u'ᵢ(x*) = 1` its utility
set is the triangle `{v : vᵢ ≥ 0, v₁ + v₂ ≤ 2}`, `u'ⱼ(Bᵢ) = 0`, `u'ᵢ(Bᵢ) = 2`, and
`u'₁(x) + u'₂(x) = 2` for every Pareto efficient `x`. -/
theorem claim_15_3_f [TopologicalSpace X] (P : BargainingProblem X) :
    P.step2Problem.D = P.D ∧
      P.step2Problem.U = {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 2} ∧
      (∀ i, P.step2Problem.u i P.D = 0 ∧ P.step2Problem.u i P.nashSolution = 1) ∧
      (∀ i j : Fin 2, j ≠ i → P.step2Problem.u j (P.B i) = 0 ∧ P.step2Problem.u i (P.B i) = 2) ∧
      ∀ x, P.IsStronglyEfficient x → P.step2Problem.u 0 x + P.step2Problem.u 1 x = 2 := by
  refine ⟨rfl, Set.ext fun v => ⟨?_, ?_⟩, fun i => ⟨P.step2U_D i, P.step2U_nash i⟩,
    fun i j hji => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨P.step2U_nonneg 0 x, P.step2U_nonneg 1 x, P.step2U_sum_le x⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨x, hx0, hx1⟩ := P.step2U_surj h0 h1 h2
    refine ⟨x, funext fun k => ?_⟩
    fin_cases k
    · exact hx0
    · exact hx1
  · rw [BargainingProblem.step2Problem_u, BargainingProblem.step2U, P.normU_B_other hji,
      P.step2Util_of_le_one j zero_le_one]
  · rw [BargainingProblem.step2Problem_u, BargainingProblem.step2U]
    change P.step2Util i (P.normB i) = 2
    rw [P.step2Util_of_one_le i (P.one_le_normB i), fin2_rev_eq hji, P.paretoFrontier_normB hji]
    ring
  · have aux : ∀ i j : Fin 2, j ≠ i → 1 ≤ P.normU i x → P.step2U i x + P.step2U j x = 2 := by
      intro i j hji h
      have hs := P.normU_sum_le hji x
      rw [BargainingProblem.step2U, P.step2Util_of_one_le i h, fin2_rev_eq hji,
        P.paretoFrontier_of_efficient hji hx, P.step2U_eq_normU j x (by linarith)]
      ring
    rcases le_total 1 (P.normU 0 x) with h | h
    · exact aux 0 1 (by decide) h
    · have hge : 1 ≤ P.normU 1 x := by
        rw [← P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx,
          ← P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
        exact P.paretoFrontier_anti 0 1 h (P.one_le_normB 0)
      have := aux 1 0 (by decide) hge
      change P.step2U 0 x + P.step2U 1 x = 2
      linarith

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

theorem step2U_swap_exists (x : X) :
    ∃ y, P.step2U 0 y = P.step2U 1 x ∧ P.step2U 1 y = P.step2U 0 x :=
  P.step2U_surj (P.step2U_nonneg 1 x) (P.step2U_nonneg 0 x) (by linarith [P.step2U_sum_le x])

/-- The symmetry function of `⟨X, D, ≿'₁, ≿'₂⟩` (O&R, p. 308): an agreement with utilities
`(v₁, v₂)` is sent to one with utilities `(v₂, v₁)`. -/
noncomputable def step2Swap (x : X) : X :=
  (P.step2U_swap_exists x).choose

theorem step2Swap_spec (x : X) :
    P.step2U 0 (P.step2Swap x) = P.step2U 1 x ∧ P.step2U 1 (P.step2Swap x) = P.step2U 0 x :=
  (P.step2U_swap_exists x).choose_spec

theorem step2Swap_u {i j : Fin 2} (hji : j ≠ i) (x : X) :
    P.step2U j (P.step2Swap x) = P.step2U i x := by
  have h := P.step2Swap_spec x
  fin_cases i <;> fin_cases j
  · exact absurd rfl hji
  · exact h.2
  · exact h.1
  · exact absurd rfl hji

end BargainingProblem

/-- **Claim** (O&R, §15.3.2, p. 308). The map sending an agreement with `≿'`-utilities
`(v₁, v₂)` to one with utilities `(v₂, v₁)` is a symmetry function of `⟨X, D, ≿'₁, ≿'₂⟩`, it is
the book's `φ` (`[p · B₁ ∼'₁ x and q · B₂ ∼'₂ x]` iff `[p · B₂ ∼'₂ φ(x) and q · B₁ ∼'₁ φ(x)]`),
and an efficient fixed point of it is `x*` (it has utilities `(1, 1)`; non-redundancy). -/
theorem claim_15_3_g [TopologicalSpace X] (P : BargainingProblem X) :
    IsSymmetryFunction P.step2Problem P.step2Swap ∧
      (∀ (x : X) (p q : unitInterval),
        (P.step2Problem.Indiff 0 (P.pD p (P.B 0)) (sure x) ∧
          P.step2Problem.Indiff 1 (P.pD q (P.B 1)) (sure x)) ↔
        (P.step2Problem.Indiff 1 (P.pD p (P.B 1)) (sure (P.step2Swap x)) ∧
          P.step2Problem.Indiff 0 (P.pD q (P.B 0)) (sure (P.step2Swap x)))) ∧
      ∀ x, P.step2Problem.IsStronglyEfficient x → P.step2Swap x = x → x = P.nashSolution := by
  set Q := P.step2Problem
  have hnr : ∀ x y, (∀ k, P.step2U k x = P.step2U k y) → y = x := Q.nonredundant
  have hinv : ∀ x, P.step2Swap (P.step2Swap x) = x := fun x =>
    hnr _ _ (Fin.forall_fin_two.2 ⟨by rw [(P.step2Swap_spec _).1, (P.step2Swap_spec x).2],
      by rw [(P.step2Swap_spec _).2, (P.step2Swap_spec x).1]⟩)
  have hB := (claim_15_3_f P).2.2.2.1
  have hB00 : P.step2U 0 (P.B 0) = 2 := (hB 0 1 (by decide)).2
  have hB11 : P.step2U 1 (P.B 1) = 2 := (hB 1 0 (by decide)).2
  refine ⟨⟨?_, fun x y => ?_, fun i j hji L M => ?_⟩, fun x p q => ?_, fun x hx hfix => ?_⟩
  · refine hnr _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · change P.step2U 0 P.D = P.step2U 0 (P.step2Swap P.D)
      rw [(P.step2Swap_spec _).1, P.step2U_D, P.step2U_D]
    · change P.step2U 1 P.D = P.step2U 1 (P.step2Swap P.D)
      rw [(P.step2Swap_spec _).2, P.step2U_D, P.step2U_D]
  · constructor
    · rintro rfl
      exact hinv x
    · rintro rfl
      exact hinv y
  · have hc : Q.u j ∘ P.step2Swap = Q.u i := funext fun x => P.step2Swap_u hji x
    simp only [BargainingProblem.pref_iff, Lottery2.eu_map, hc]
  · have hQ : ∀ k y, Q.u k y = P.step2U k y := fun _ _ => rfl
    simp only [BargainingProblem.indiff_iff, BargainingProblem.pD, eu_mix, eu_sure, hQ,
      P.step2U_D, hB00, hB11, (P.step2Swap_spec x).1, (P.step2Swap_spec x).2]
  · have h0 := (P.step2Swap_spec x).1
    rw [hfix] at h0
    have hs := P.step2U_sum_le x
    have hle : P.step2U 1 x ≤ 1 := by linarith
    have heq1 : P.step2U 1 x = 1 := by
      by_contra hne
      have hlt : P.step2U 1 x < 1 := lt_of_le_of_ne hle hne
      obtain ⟨y, hy0, hy1⟩ := P.step2U_surj (w₀ := 2 - P.step2U 1 x) (by linarith)
        (P.step2U_nonneg 1 x) (by linarith)
      refine hx ⟨y, Fin.forall_fin_two.2 ⟨?_, ?_⟩, 0, ?_⟩
      · change P.step2U 0 x ≤ P.step2U 0 y
        linarith
      · change P.step2U 1 x ≤ P.step2U 1 y
        linarith
      · change P.step2U 0 x < P.step2U 0 y
        linarith
    refine (hnr _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · rw [P.step2U_nash, h0, heq1]
    · rw [P.step2U_nash, heq1]

/-- **Claim** (O&R, §15.3.2, p. 308). The intermediate tuple `⟨X, D, ≿₁, ≿'₂⟩` is a bargaining
problem (book gap E3: the book only checks `⟨X, D, ≿'₁, ≿'₂⟩`), with the stated preferences,
and the two pairs to which IIA is applied satisfy its hypotheses: base `⟨X, D, ≿'₁, ≿'₂⟩`
with `≿₁` as the modified relation of player 1, and base `⟨X, D, ≿₁, ≿'₂⟩` with `≿₂` as the
modified relation of player 2 (both by Step 1). -/
theorem claim_15_3_h [TopologicalSpace X] (P : BargainingProblem X) :
    (P.step2Mid.D = P.D ∧ (∀ L M, P.step2Mid.Pref 0 L M ↔ P.Pref 0 L M) ∧
        ∀ L M, P.step2Mid.Pref 1 L M ↔ P.step2Problem.Pref 1 L M) ∧
      IsIIAModification P.step2Problem P.step2Mid 0 P.nashSolution ∧
      IsIIAModification P.step2Mid P 1 P.nashSolution := by
  have h1 : ∀ j : Fin 2, j ≠ 0 → j = 1 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  have h0 : ∀ j : Fin 2, j ≠ 1 → j = 0 := fun j hj => by
    fin_cases j
    · rfl
    · exact absurd rfl hj
  refine ⟨⟨rfl, fun L M => (P.pref_iff_normU 0 L M).symm, fun L M => Iff.rfl⟩, ?_, ?_⟩
  · refine P.isIIAModification_step2 rfl rfl (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      fun j hj L M => ?_
    obtain rfl := h1 j hj
    exact Iff.rfl
  · refine P.isIIAModification_step2 rfl rfl (fun _ _ => Iff.rfl) (P.pref_iff_normU 1)
      fun j hj L M => ?_
    obtain rfl := h0 j hj
    exact P.pref_iff_normU 0 L M

/-! ### Proposition 307.2 -/

/-- **Proposition 307.2, Step 2** (O&R, p. 308). Any bargaining solution satisfying PAR, SYM
and IIA is the Nash solution. -/
theorem proposition_307_2_step2 (F : BargainingSolution.{u}) (hPAR : SatisfiesPAR F)
    (hSYM : SatisfiesSYM F) (hIIA : SatisfiesIIA F) (X : Type u) [TopologicalSpace X]
    (P : BargainingProblem X) : F X P = P.nashSolution := by
  have hg := claim_15_3_g P
  have hFQ : F X P.step2Problem = P.nashSolution :=
    hg.2.2 _ ((satisfiesPAR_iff F).1 hPAR X _) (hSYM X _ _ hg.1)
  have hh := claim_15_3_h P
  have e1 : F X P.step2Problem = F X P.step2Mid :=
    hIIA X _ _ 0 (by rw [hFQ]; exact hh.2.1)
  have e2 : F X P.step2Mid = F X P := hIIA X _ _ 1 (by rw [← e1, hFQ]; exact hh.2.2)
  rw [← e2, ← e1, hFQ]

/-- **Proposition 307.2** (O&R, p. 307). The Nash solution is the only bargaining solution that
satisfies PAR, SYM and IIA: a bargaining solution satisfies the three axioms iff it is the Nash
solution. -/
theorem proposition_307_2 (F : BargainingSolution.{u}) :
    (IsBargainingSolution F ∧ SatisfiesPAR F ∧ SatisfiesSYM F ∧ SatisfiesIIA F) ↔
      ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
        F X P = nashBargainingSolution X P := by
  constructor
  · rintro ⟨-, hPAR, hSYM, hIIA⟩ X _ P
    exact proposition_307_2_step2 F hPAR hSYM hIIA X P
  · intro h
    have hF : F = nashBargainingSolution :=
      funext fun X => funext fun _ => funext fun P => h X P
    subst hF
    exact ⟨nashBargainingSolution_isNash.1, claim_15_3_a, lemma_306_1, lemma_307_1⟩

/-- The Nash solution satisfies the three axioms (the axiom bundle holds for it). -/
theorem nashBargainingSolution_axioms :
    IsBargainingSolution nashBargainingSolution.{u} ∧ SatisfiesPAR nashBargainingSolution.{u} ∧
      SatisfiesSYM nashBargainingSolution.{u} ∧ SatisfiesIIA nashBargainingSolution.{u} :=
  (proposition_307_2 _).2 fun _ _ _ => rfl

end OR.NashSolution
