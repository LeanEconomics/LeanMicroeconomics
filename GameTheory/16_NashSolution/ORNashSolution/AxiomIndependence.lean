/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.IndividualRationality
import ORNashSolution.NashModel
import MWGWelfareBargaining.KSCharacterization

/-!
# Is any axiom superfluous? SYM and IIA (O&R, §15.3.3, pp. 309–310, and the Notes, p. 312)

* Utility representations: equivalent utilities have proportional gains
  (`gain_cross_of_euPref`); symmetry functions rescale gains (`IsSymmetryFunction.gain_map`);
  an IIA modification lowers the normalised gains of the modified player
  (`IsIIAModification.gain_le`) and rescales the other's (`IsIIAModification.gain_other`).
* **SYM**: the asymmetric Nash solutions (`asymNashSolution`, `0 < α < 1`). **Exercise 310.1**:
  well defined (`exercise_310_1_i`: a unique maximiser of `u₁^α u₂^{1−α}`, through MWG 22's
  weighted Nash points on the comprehensive hull of `⟨U, d⟩` (`NashModel`), and independent of
  the utilities), PAR (`exercise_310_1_ii`), IIA in O&R's sense (`exercise_310_1_iii`, proved
  directly: MWG's IIA is set contraction), and for `α ≠ ½` it differs from the Nash solution
  (`exercise_310_1_iv`, on the triangle pie, via `log x < x − 1`). Bridge: `uvec_asymNash`
  (MWG's `nashSol (α, 1 − α)` of the hull).
* **IIA**: the Kalai–Smorodinsky solution (`ksSolution`). **Exercise 310.2**: well defined
  (`exercise_310_2_i`; existence through MWG's `ks` of the hull, `uvec_ksPoint`, MWG's ray point
  being strongly efficient here because best agreements are unique), SYM (`exercise_310_2_ii`),
  PAR (`exercise_310_2_iii`), and it differs from the Nash solution (`exercise_310_2_iv`, on the
  problem `kitePie`: `(8/7, 6/7)` against `(1, 1)`).
* `claim_15_3_k`: the asymmetric Nash solutions (`α ≠ ½`) violate SYM and the
  Kalai–Smorodinsky solution violates IIA (from Proposition 307.2).
* Notes: `claim_15_N_a` (Kalai–Smorodinsky's axiomatisation, MWG's `exercise_22_E_6`, in the
  `⟨U, d⟩` model); `claim_15_N_b` (axiomatisations of the asymmetric Nash solutions: the
  direction "they satisfy the axioms other than symmetry" in MWG's setting; the converse is in
  `ORNashSolution/AsymmetricNash.lean`).

The negative statements (a solution violates an axiom, differs from the Nash solution) are
witnessed by problems on subsets of `ℝ²`, so they are stated for solutions on `Type`.
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

/-! ### Utility representations: proportional gains -/

/-- If two utilities `v, w` with the same worst point `D` represent the same preferences on
two-point lotteries, their gains over `D` are proportional:
`(w x − w D)(v y − v D) = (v x − v D)(w y − w D)`. -/
theorem gain_cross_of_euPref {v w : X → ℝ} {D : X} (hv : ∀ x, v D ≤ v x)
    (h : ∀ L M : Lottery2 X, EUPref v L M ↔ EUPref w L M) (x y : X) :
    (w x - w D) * (v y - v D) = (v x - v D) * (w y - w D) := by
  have hind : ∀ L M : Lottery2 X, L.eu v = M.eu v → L.eu w = M.eu w := fun L M e =>
    le_antisymm ((h M L).1 e.le) ((h L M).1 e.ge)
  have hx := hv x
  have hy := hv y
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · have e := hind (sure y) (sure D) (by rw [eu_sure, eu_sure, hy0])
    rw [eu_sure, eu_sure] at e
    rw [← hy0, e, sub_self, sub_self, mul_zero, mul_zero]
  rcases le_total (v x) (v y) with hxy | hxy
  · have hg : 0 < v y - v D := by linarith
    have hp0 : 0 ≤ (v x - v D) / (v y - v D) := div_nonneg (by linarith) hg.le
    have hp1 : (v x - v D) / (v y - v D) ≤ 1 := (div_le_one hg).2 (by linarith)
    have e := hind (sure x) (mix ⟨_, hp0, hp1⟩ y D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at e
    simp only at e
    rw [e]
    field_simp
    ring
  · have hg : 0 < v x - v D := by linarith
    have hp0 : 0 ≤ (v y - v D) / (v x - v D) := div_nonneg (by linarith) hg.le
    have hp1 : (v y - v D) / (v x - v D) ≤ 1 := (div_le_one hg).2 (by linarith)
    have e := hind (sure y) (mix ⟨_, hp0, hp1⟩ x D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at e
    simp only at e
    rw [e]
    field_simp
    ring

/-- A symmetry function rescales gains: `uⱼ(φ(x)) − uⱼ(D) = c (uᵢ(x) − uᵢ(D))` with `c > 0`. -/
theorem IsSymmetryFunction.gain_map [TopologicalSpace X] {P : BargainingProblem X} {φ : X → X}
    (h : IsSymmetryFunction P φ) {i j : Fin 2} (hji : j ≠ i) :
    ∃ c > 0, ∀ x, P.gain j (φ x) = c * P.gain i x := by
  have hD : φ P.D = P.D := h.1
  have hpref : ∀ L M : Lottery2 X, EUPref (P.u i) L M ↔ EUPref (P.u j ∘ φ) L M := fun L M => by
    have := h.2.2 i j hji L M
    simp only [BargainingProblem.Pref, EUPref, Lottery2.eu_map] at this
    exact this
  obtain ⟨x0, hx0⟩ := P.exists_gt
  have hg0 : 0 < P.gain i x0 := sub_pos.2 (hx0 i)
  have hw0 : 0 < P.gain j (φ x0) := by
    have hn : ¬ EUPref (P.u i) (sure P.D) (sure x0) := by
      simp only [EUPref, eu_sure, not_le]
      exact hx0 i
    rw [hpref] at hn
    simp only [EUPref, eu_sure, not_le, Function.comp, hD] at hn
    exact sub_pos.2 hn
  refine ⟨P.gain j (φ x0) / P.gain i x0, div_pos hw0 hg0, fun x => ?_⟩
  have e := gain_cross_of_euPref (P.disagree_le i) hpref x x0
  simp only [Function.comp, hD] at e
  simp only [BargainingProblem.gain] at hg0 hw0 ⊢
  field_simp
  linarith

/-- Under an IIA modification (O&R, p. 306) of player `i` at `x*` with `x* ≻ᵢ D`, the new gains
of `i` are at most the old ones, after normalising at `x*`:
`(u'ᵢ(y) − u'ᵢ(D)) (uᵢ(x*) − uᵢ(D)) ≤ (uᵢ(y) − uᵢ(D)) (u'ᵢ(x*) − u'ᵢ(D))`. -/
theorem IsIIAModification.gain_le [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2}
    {xs : X} (h : IsIIAModification P Q i xs) (hpos : 0 < P.gain i xs) (y : X) :
    Q.gain i y * P.gain i xs ≤ P.gain i y * Q.gain i xs := by
  obtain ⟨hD, -, hX, h1, h2⟩ := h
  simp only [BargainingProblem.gain] at hpos ⊢
  rw [hD]
  have hyD := P.disagree_le i y
  rcases le_or_gt (P.u i y) (P.u i xs) with hle | hlt
  · have hp0 : 0 ≤ (P.u i y - P.u i P.D) / (P.u i xs - P.u i P.D) := div_nonneg (by linarith)
      hpos.le
    have hp1 : (P.u i y - P.u i P.D) / (P.u i xs - P.u i P.D) ≤ 1 :=
      (div_le_one hpos).2 (by linarith)
    have hb := h2 y ⟨_, hp0, hp1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hle))
      ((P.indiff_iff _ _ _).2 (by
        rw [BargainingProblem.eu_pD, eu_sure]
        simp only
        field_simp
        ring))
    rw [Q.indiff_iff, BargainingProblem.pD, eu_sure, eu_mix] at hb
    simp only at hb
    rw [hb]
    field_simp
    ring_nf
    rfl
  · have hg : 0 < P.u i y - P.u i P.D := by linarith
    have hp0 : 0 ≤ (P.u i xs - P.u i P.D) / (P.u i y - P.u i P.D) := div_nonneg hpos.le hg.le
    have hp1 : (P.u i xs - P.u i P.D) / (P.u i y - P.u i P.D) ≤ 1 :=
      (div_le_one hg).2 (by linarith)
    have hb := h1 y ⟨_, hp0, hp1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hlt.le))
      ((P.indiff_iff _ _ _).2 (by
        rw [BargainingProblem.eu_pD, eu_sure]
        simp only
        field_simp
        ring))
    rw [Q.pref_iff, BargainingProblem.pD, eu_sure, eu_mix] at hb
    simp only at hb
    have hb' : (P.u i xs - P.u i P.D) * (Q.u i y - Q.u i P.D) ≤
        (P.u i y - P.u i P.D) * (Q.u i xs - Q.u i P.D) := by
      have := mul_le_mul_of_nonneg_left hb hg.le
      field_simp at this
      linarith
    linarith

/-- Under an IIA modification of player `i`, the other player's gains are rescaled. -/
theorem IsIIAModification.gain_other [TopologicalSpace X] {P Q : BargainingProblem X}
    {i j : Fin 2} {xs : X} (h : IsIIAModification P Q i xs) (hji : j ≠ i) (y : X) :
    Q.gain j y * P.gain j xs = P.gain j y * Q.gain j xs := by
  obtain ⟨hD, hj, -, -, -⟩ := h
  have e := gain_cross_of_euPref (P.disagree_le j) (fun L M => (hj j hji L M).symm) y xs
  simp only [BargainingProblem.gain, hD]
  exact e

/-! ### SYM: asymmetric Nash solutions (Exercise 310.1) -/

/-- The weights `(α, 1 − α)`. -/
def asymW (α : ℝ) : Fin 2 → ℝ :=
  ![α, 1 - α]

theorem asymW_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin 2) : 0 < asymW α i := by
  fin_cases i
  · simpa [asymW] using hα0
  · simpa [asymW] using hα1

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The asymmetric Nash product `(u₁(x) − u₁(D))^α (u₂(x) − u₂(D))^{1−α}` (O&R, p. 309). -/
noncomputable def asymProduct (α : ℝ) (x : X) : ℝ :=
  P.gain 0 x ^ α * P.gain 1 x ^ (1 - α)

theorem asymProduct_eq_wprod (α : ℝ) (x : X) :
    P.asymProduct α x = wprod (asymW α) P.d (P.uvec x) := by
  simp [asymProduct, wprod, asymW, gain, uvec, d]

/-- `x*` is an asymmetric Nash solution (O&R, p. 309): it maximises the asymmetric Nash
product. -/
def IsAsymNash (α : ℝ) (xs : X) : Prop :=
  ∀ x, P.asymProduct α x ≤ P.asymProduct α xs

theorem isAsymNash_iff_isWPoint (α : ℝ) (xs : X) :
    P.IsAsymNash α xs ↔ IsWPoint (asymW α) P.toNashProblem (P.uvec xs) := by
  constructor
  · intro h
    refine ⟨⟨xs, rfl⟩, fun i => P.disagree_le i xs, fun w hw _ => ?_⟩
    obtain ⟨y, rfl⟩ : w ∈ Set.range P.uvec := hw
    have := h y
    rwa [asymProduct_eq_wprod, asymProduct_eq_wprod] at this
  · intro h y
    rw [asymProduct_eq_wprod, asymProduct_eq_wprod]
    exact h.2.2 _ ⟨y, rfl⟩ fun i => P.disagree_le i y

theorem existsUnique_isAsymNash {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! xs, P.IsAsymNash α xs := by
  have hw := asymW_pos hα0 hα1
  obtain ⟨v, hv⟩ := exists_isWPoint hw P.toNashProblem
  obtain ⟨xs, rfl⟩ : v ∈ Set.range P.uvec := hv.1
  refine ⟨xs, (P.isAsymNash_iff_isWPoint α xs).2 hv, fun y hy => ?_⟩
  have e := isWPoint_unique hw ((P.isAsymNash_iff_isWPoint α y).1 hy) hv
  exact P.nonredundant xs y fun i => (congrFun e i).symm

/-- The asymmetric Nash solution with weight `α ∈ (0, 1)` (O&R, p. 309). -/
noncomputable def asymNash {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : X :=
  (P.existsUnique_isAsymNash hα0 hα1).exists.choose

theorem asymNash_spec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.IsAsymNash α (P.asymNash hα0 hα1) :=
  (P.existsUnique_isAsymNash hα0 hα1).exists.choose_spec

theorem eq_asymNash {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {xs : X} (h : P.IsAsymNash α xs) :
    xs = P.asymNash hα0 hα1 :=
  (P.existsUnique_isAsymNash hα0 hα1).unique h (P.asymNash_spec hα0 hα1)

/-- The asymmetric Nash solution gives both players a positive gain. -/
theorem gain_asymNash_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : Fin 2) :
    0 < P.gain k (P.asymNash hα0 hα1) := by
  have hw := asymW_pos hα0 hα1
  have h := (P.isAsymNash_iff_isWPoint α _).1 (P.asymNash_spec hα0 hα1)
  have := h.d_lt hw k
  simp only [toNashProblem, uvec, d] at this
  exact sub_pos.2 this

end BargainingProblem

/-- The asymmetric Nash solution as a bargaining solution. -/
noncomputable def asymNashSolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    BargainingSolution.{u} :=
  fun _ _ P => P.asymNash hα0 hα1

/-- The asymmetric Nash product changes by a positive factor when the utilities are replaced
by positive affine transformations. -/
theorem asymProduct_samePrefs [TopologicalSpace X] {P Q : BargainingProblem X}
    (h : SamePrefs P Q) (α : ℝ) : ∃ c > 0, ∀ x, Q.asymProduct α x = c * P.asymProduct α x := by
  obtain ⟨hD, haff⟩ := (samePrefs_iff_affine P Q).1 h
  choose a ha b hb using haff
  have hg : ∀ i x, Q.gain i x = a i * P.gain i x := fun i x => by
    simp only [BargainingProblem.gain, ← hD, hb]
    ring
  refine ⟨a 0 ^ α * a 1 ^ (1 - α), mul_pos (Real.rpow_pos_of_pos (ha 0) _)
    (Real.rpow_pos_of_pos (ha 1) _), fun x => ?_⟩
  simp only [BargainingProblem.asymProduct, hg]
  rw [Real.mul_rpow (ha 0).le (P.gain_nonneg 0 x), Real.mul_rpow (ha 1).le (P.gain_nonneg 1 x)]
  ring

/-- **Exercise 310.1(i)** (O&R, p. 310). Every asymmetric Nash solution is well defined: exactly
one agreement maximises `u₁^α u₂^{1−α}`, and it does not depend on the utility functions chosen
to represent the preferences (it is a bargaining solution, Definition 301.1). (Existence and
uniqueness through MWG 22's weighted Nash points, `exists_isWPoint`, `isWPoint_unique`.) -/
theorem exercise_310_1_i {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X), ∃! xs, P.IsAsymNash α xs) ∧
      IsBargainingSolution (asymNashSolution.{u} hα0 hα1) := by
  refine ⟨fun X _ P => P.existsUnique_isAsymNash hα0 hα1, fun X _ P Q h => ?_⟩
  obtain ⟨c, hc, hcx⟩ := asymProduct_samePrefs h α
  refine Q.eq_asymNash hα0 hα1 fun x => ?_
  rw [hcx, hcx]
  exact mul_le_mul_of_nonneg_left (P.asymNash_spec hα0 hα1 x) hc.le

/-- **Exercise 310.1(ii)** (O&R, p. 310). Every asymmetric Nash solution satisfies PAR. -/
theorem exercise_310_1_ii {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    SatisfiesPAR (asymNashSolution.{u} hα0 hα1) := by
  rw [satisfiesPAR_iff]
  intro X _ P
  change P.IsStronglyEfficient (P.asymNash hα0 hα1)
  rintro ⟨y, hle, k, hk⟩
  set xs := P.asymNash hα0 hα1
  have hpos := P.gain_asymNash_pos hα0 hα1
  have hle' : ∀ i, P.gain i xs ≤ P.gain i y := fun i => by
    simp only [BargainingProblem.gain]
    linarith [hle i]
  have hk' : P.gain k xs < P.gain k y := by
    simp only [BargainingProblem.gain]
    linarith
  have hmax := P.asymNash_spec hα0 hα1 y
  simp only [BargainingProblem.asymProduct] at hmax
  have hb : (0 : ℝ) < 1 - α := by linarith
  have a0 := Real.rpow_le_rpow (hpos 0).le (hle' 0) hα0.le
  have a1 := Real.rpow_le_rpow (hpos 1).le (hle' 1) hb.le
  have p0 := Real.rpow_pos_of_pos (hpos 0) α
  have p1 := Real.rpow_pos_of_pos (hpos 1) (1 - α)
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
  · have s0 := Real.rpow_lt_rpow (hpos 0).le hk' hα0
    nlinarith [mul_lt_mul_of_pos_right s0 p1, mul_le_mul_of_nonneg_left a1 (p0.le.trans a0)]
  · have s1 := Real.rpow_lt_rpow (hpos 1).le hk' hb
    nlinarith [mul_lt_mul_of_pos_left s1 p0, mul_le_mul_of_nonneg_right a0 (p1.le.trans a1)]

/-- **Exercise 310.1(iii)** (O&R, p. 310). Every asymmetric Nash solution satisfies IIA (O&R's
preference-modification form; MWG's `nashSol_IIA` is the set-contraction form, so this is
proved directly). -/
theorem exercise_310_1_iii {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    SatisfiesIIA (asymNashSolution.{u} hα0 hα1) := by
  intro X _ P Q i h
  change IsIIAModification P Q i (P.asymNash hα0 hα1) at h
  change P.asymNash hα0 hα1 = Q.asymNash hα0 hα1
  have hpos := P.gain_asymNash_pos hα0 hα1
  set xs := P.asymNash hα0 hα1
  have hb : (0 : ℝ) < 1 - α := by linarith
  -- the new gains of each player are at most `cₖ` times the old ones, with equality at `x*`
  have hD : Q.D = P.D := h.1
  have hord : ∀ k, Q.Pref k (sure P.D) (sure xs) ↔ P.Pref k (sure P.D) (sure xs) := fun k => by
    by_cases hki : k = i
    · subst hki
      exact h.2.2.1 P.D xs
    · exact h.2.1 k hki _ _
  have hQpos : ∀ k, 0 < Q.gain k xs := fun k => by
    have hk := hord k
    simp only [BargainingProblem.pref_iff, eu_sure] at hk
    have hp := hpos k
    simp only [BargainingProblem.gain, hD] at hp ⊢
    by_contra hn
    have := hk.1 (by linarith)
    linarith
  have hbound : ∀ k y, Q.gain k y ≤ Q.gain k xs / P.gain k xs * P.gain k y := by
    intro k y
    rw [div_mul_eq_mul_div, le_div_iff₀ (hpos k)]
    by_cases hki : k = i
    · subst hki
      have := h.gain_le (hpos k) y
      linarith
    · exact (h.gain_other hki y).le.trans (by rw [mul_comm])
  refine Q.eq_asymNash hα0 hα1 fun y => ?_
  have hc0 := div_pos (hQpos 0) (hpos 0)
  have hc1 := div_pos (hQpos 1) (hpos 1)
  have e0 : Q.gain 0 xs = Q.gain 0 xs / P.gain 0 xs * P.gain 0 xs :=
    (div_mul_cancel₀ _ (hpos 0).ne').symm
  have e1 : Q.gain 1 xs = Q.gain 1 xs / P.gain 1 xs * P.gain 1 xs :=
    (div_mul_cancel₀ _ (hpos 1).ne').symm
  simp only [BargainingProblem.asymProduct]
  calc Q.gain 0 y ^ α * Q.gain 1 y ^ (1 - α)
      ≤ (Q.gain 0 xs / P.gain 0 xs * P.gain 0 y) ^ α *
          (Q.gain 1 xs / P.gain 1 xs * P.gain 1 y) ^ (1 - α) :=
        mul_le_mul (Real.rpow_le_rpow (Q.gain_nonneg 0 y) (hbound 0 y) hα0.le)
          (Real.rpow_le_rpow (Q.gain_nonneg 1 y) (hbound 1 y) hb.le)
          (Real.rpow_nonneg (Q.gain_nonneg 1 y) _)
          (Real.rpow_nonneg (mul_nonneg hc0.le (P.gain_nonneg 0 y)) _)
    _ = (Q.gain 0 xs / P.gain 0 xs) ^ α * (Q.gain 1 xs / P.gain 1 xs) ^ (1 - α) *
          (P.gain 0 y ^ α * P.gain 1 y ^ (1 - α)) := by
        rw [Real.mul_rpow hc0.le (P.gain_nonneg 0 y), Real.mul_rpow hc1.le (P.gain_nonneg 1 y)]
        ring
    _ ≤ (Q.gain 0 xs / P.gain 0 xs) ^ α * (Q.gain 1 xs / P.gain 1 xs) ^ (1 - α) *
          (P.gain 0 xs ^ α * P.gain 1 xs ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left (P.asymNash_spec hα0 hα1 y)
          (mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hc1.le _))
    _ = Q.gain 0 xs ^ α * Q.gain 1 xs ^ (1 - α) := by
        rw [mul_mul_mul_comm, ← Real.mul_rpow hc0.le (hpos 0).le,
          ← Real.mul_rpow hc1.le (hpos 1).le, ← e0, ← e1]

/-- **Bridge** to MWG 22: the utility pair of the asymmetric Nash solution is MWG's weighted
Nash solution `nashSol (α, 1 − α)` of the comprehensive hull of `⟨U, d⟩`. -/
theorem uvec_asymNash [TopologicalSpace X] (P : BargainingProblem X) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    P.uvec (P.asymNash hα0 hα1) =
      MWG.WelfareBargaining.nashSol (asymW α) P.toNashProblem.hull :=
  (MWG.WelfareBargaining.nashSol_eq (asymW_pos hα0 hα1) (isNashPoint_of_isWPoint
    (asymW_pos hα0 hα1) ((P.isAsymNash_iff_isWPoint α _).1 (P.asymNash_spec hα0 hα1)))).symm

/-- The agreement `(α, 1 − α)` of the triangle pie. -/
def triangleAsym {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : triangle :=
  ⟨![α, 1 - α], by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith⟩

theorem trianglePie_asymProduct (α : ℝ) (v : triangle) :
    trianglePie.asymProduct α v = v.1 0 ^ α * v.1 1 ^ (1 - α) := by
  have hD : ∀ k, trianglePie.u k trianglePie.D = 0 := fun _ => rfl
  simp only [BargainingProblem.asymProduct, BargainingProblem.gain, hD, sub_zero, trianglePie_u]

/-- For `α ≠ ½` the agreement `(α, 1 − α)` has a larger asymmetric Nash product than the equal
split: `α^α (1 − α)^{1−α} > ½`. -/
theorem half_lt_asym {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : α ≠ 1 / 2) :
    (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) < α ^ α * (1 - α) ^ (1 - α) := by
  have hb : 0 < 1 - α := by linarith
  have hhalf : (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
  rw [hhalf]
  have hpos : 0 < α ^ α * (1 - α) ^ (1 - α) :=
    mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos hb _)
  rw [← Real.log_lt_log_iff (by norm_num) hpos, Real.log_mul (Real.rpow_pos_of_pos hα0 _).ne'
    (Real.rpow_pos_of_pos hb _).ne', Real.log_rpow hα0, Real.log_rpow hb]
  have h1 := Real.log_lt_sub_one_of_pos (inv_pos.2 (mul_pos two_pos hα0)) (by
    intro h
    apply hα
    have := inv_eq_one.1 h
    linarith)
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos two_pos hb))
  rw [Real.log_inv, Real.log_mul two_ne_zero hα0.ne'] at h1
  rw [Real.log_inv, Real.log_mul two_ne_zero hb.ne'] at h2
  have e1 : α * (2 * α)⁻¹ = 1 / 2 := by field_simp
  have e2 : (1 - α) * (2 * (1 - α))⁻¹ = 1 / 2 := by field_simp
  have h1' := mul_lt_mul_of_pos_left h1 hα0
  have h2' := mul_le_mul_of_nonneg_left h2 hb.le
  rw [mul_sub, e1] at h1'
  rw [mul_sub, e2] at h2'
  rw [one_div, Real.log_inv]
  nlinarith

/-- For `α ≠ ½` the asymmetric Nash solution of the triangle pie is not the equal split, the
Nash solution. -/
theorem trianglePie_asymNash_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : α ≠ 1 / 2) :
    trianglePie.asymNash hα0 hα1 ≠ trianglePie.nashSolution := by
  intro h
  rw [trianglePie_nashSolution] at h
  have hmax := trianglePie.asymNash_spec hα0 hα1 (triangleAsym hα0 hα1)
  rw [h, trianglePie_asymProduct, trianglePie_asymProduct] at hmax
  have hlt := half_lt_asym hα0 hα1 hα
  change α ^ α * (1 - α) ^ (1 - α) ≤ (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) at hmax
  linarith

/-- **Exercise 310.1(iv)** (O&R, p. 310). For `α ≠ ½` the asymmetric Nash solution differs from
the Nash solution (on the triangle pie: it gives `(α, 1 − α)`'s side more than the equal split
gives). -/
theorem exercise_310_1_iv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : α ≠ 1 / 2) :
    asymNashSolution.{0} hα0 hα1 ≠ nashBargainingSolution.{0} := fun h =>
  trianglePie_asymNash_ne hα0 hα1 hα
    (congrArg (fun F : BargainingSolution.{0} => F triangle trianglePie) h)

/-- **Exercise 310.1** (O&R, p. 310), all parts. -/
theorem exercise_310_1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsBargainingSolution (asymNashSolution.{u} hα0 hα1) ∧
      SatisfiesPAR (asymNashSolution.{u} hα0 hα1) ∧
      SatisfiesIIA (asymNashSolution.{u} hα0 hα1) ∧
      (α ≠ 1 / 2 → asymNashSolution.{0} hα0 hα1 ≠ nashBargainingSolution.{0}) :=
  ⟨(exercise_310_1_i hα0 hα1).2, exercise_310_1_ii hα0 hα1, exercise_310_1_iii hα0 hα1,
    exercise_310_1_iv hα0 hα1⟩

/-! ### IIA: the Kalai–Smorodinsky solution (Exercise 310.2) -/

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

theorem gain_B_pos (i : Fin 2) : 0 < P.gain i (P.B i) := by
  obtain ⟨x, hx⟩ := P.exists_gt
  exact sub_pos.2 ((hx i).trans_le (P.u_le_B i x))

/-- `x` is the **Kalai–Smorodinsky solution** (O&R, p. 310): it is Pareto efficient and
`u₁(x)/u₂(x) = u₁(B₁)/u₂(B₂)` with `uᵢ(D) = 0`, i.e. (cross-multiplied, in gains over `D`)
`(u₁(x) − u₁(D)) (u₂(B₂) − u₂(D)) = (u₂(x) − u₂(D)) (u₁(B₁) − u₁(D))`. -/
def IsKS (x : X) : Prop :=
  P.IsStronglyEfficient x ∧ P.gain 0 x * P.gain 1 (P.B 1) = P.gain 1 x * P.gain 0 (P.B 0)

theorem isKS_unique {x y : X} (hx : P.IsKS x) (hy : P.IsKS y) : y = x := by
  have G0 := P.gain_B_pos 0
  have G1 := P.gain_B_pos 1
  have key : ∀ a b : X, P.IsKS a → P.IsKS b → ¬ P.gain 0 a < P.gain 0 b := by
    intro a b ha hb hlt
    have h1 : P.gain 1 a < P.gain 1 b := by
      have e1 := ha.2
      have e2 := hb.2
      have := mul_lt_mul_of_pos_right hlt G1
      have h3 : P.gain 1 a * P.gain 0 (P.B 0) < P.gain 1 b * P.gain 0 (P.B 0) := by linarith
      exact lt_of_mul_lt_mul_right h3 G0.le
    refine ha.1 ⟨b, fun k => ?_, 0, ?_⟩
    · fin_cases k
      · have := hlt.le
        simp only [gain] at this
        simpa using this
      · have := h1.le
        simp only [gain] at this
        simpa using this
    · simp only [gain] at hlt
      linarith
  have h0 : P.gain 0 x = P.gain 0 y :=
    le_antisymm (not_lt.1 (key y x hy hx)) (not_lt.1 (key x y hx hy))
  have h1 : P.gain 1 x = P.gain 1 y := by
    have e1 := hx.2
    have e2 := hy.2
    rw [h0] at e1
    have : P.gain 1 x * P.gain 0 (P.B 0) = P.gain 1 y * P.gain 0 (P.B 0) := by linarith
    exact mul_right_cancel₀ G0.ne' this
  refine P.nonredundant x y fun k => ?_
  fin_cases k
  · simpa [gain] using h0
  · simpa [gain] using h1

/-- The ideal point of the hull of `⟨U, d⟩` is `(u₁(B₁), u₂(B₂))`. -/
theorem ideal_hull (i : Fin 2) : P.toNashProblem.hull.ideal i = P.u i (P.B i) := by
  refine P.toNashProblem.hull.ideal_eq i ⟨P.uvec (P.B i),
    P.toNashProblem.subset_hull ⟨P.B i, rfl⟩, fun k => P.disagree_le k _, rfl⟩ ?_
  intro w hw _
  obtain ⟨v, hv, hwv⟩ := (P.toNashProblem.mem_hull_iff w).1 hw
  obtain ⟨y, rfl⟩ : v ∈ Set.range P.uvec := hv
  exact (hwv i).trans (P.u_le_B i y)

theorem idealGap_hull (i : Fin 2) : P.toNashProblem.hull.idealGap i = P.gain i (P.B i) := by
  rw [MWG.WelfareBargaining.BargainingProblem.idealGap, ideal_hull]
  rfl

/-- **Existence of the Kalai–Smorodinsky solution**, through MWG 22's `ks` on the comprehensive
hull of `⟨U, d⟩`: MWG's ray point (only weakly Pareto optimal in general) is the utility pair of
a strongly efficient agreement here, because the best agreements are unique and `Bᵢ ∼ⱼ D`. -/
theorem exists_isKS_uvec :
    ∃ x, P.IsKS x ∧ P.uvec x = MWG.WelfareBargaining.ks P.toNashProblem.hull := by
  set H := P.toNashProblem.hull
  have hgpos : ∀ i, 0 < H.idealGap i := fun i => H.idealGap_pos i
  set lam := H.rayLevel H.idealGap with hlamdef
  have hlam : 0 < lam := H.rayLevel_pos hgpos
  set r := MWG.WelfareBargaining.ks H with hrdef
  have hr : ∀ i, r i = P.u i P.D + lam * P.gain i (P.B i) := fun i => by
    rw [hrdef, MWG.WelfareBargaining.ks, MWG.WelfareBargaining.BargainingProblem.rayPoint,
      idealGap_hull]
    rfl
  have hrmem : r ∈ H.U := H.rayPoint_mem hgpos
  have hpar : ¬ ∃ v ∈ H.U, ∀ i, r i < v i := H.rayPoint_pareto hgpos
  have key : ∀ y, (∀ i, r i ≤ P.u i y) → ∀ i, P.u i y = r i := by
    intro y hy
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := hne
    have hk' : r k < P.u k y := lt_of_le_of_ne (hy k) (Ne.symm hk)
    set l := k.rev
    have hlk : l ≠ k := fin2_rev_ne k
    have hGk := P.gain_B_pos k
    have hGl := P.gain_B_pos l
    have hrk := hr k
    have hrl := hr l
    have hBlk : P.u k (P.B l) = P.u k P.D := P.u_B_other (Ne.symm hlk)
    have hlam1 : lam < 1 := by
      by_contra hge
      push Not at hge
      have hyl : P.u l (P.B l) ≤ P.u l y := by
        have h1 := hy l
        have h2 := mul_le_mul_of_nonneg_right hge hGl.le
        have hgl : P.gain l (P.B l) = P.u l (P.B l) - P.u l P.D := rfl
        linarith
      have hyB : y = P.B l := P.eq_B_of_best fun x => (P.u_le_B l x).trans hyl
      rw [hyB, hBlk] at hk'
      have := mul_pos hlam hGk
      linarith
    have hyk : 0 < P.u k y - P.u k P.D := by
      have := mul_pos hlam hGk
      linarith
    set θ := (P.u k y - r k) / (2 * (P.u k y - P.u k P.D)) with hθ
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by
      rw [hθ, div_le_one (by linarith)]
      have := mul_pos hlam hGk
      linarith
    obtain ⟨z, hz⟩ := P.convex y (P.B l) ⟨1 - θ, by linarith, by linarith⟩
    refine hpar ⟨P.uvec z, P.toNashProblem.subset_hull ⟨z, rfl⟩, fun i => ?_⟩
    have hzi := hz i
    simp only at hzi
    change r i < P.u i z
    rcases fin2_cases hlk i with hi | hi
    · rw [hi] at hzi ⊢
      rw [hzi, hBlk]
      have hm : θ * (P.u k y - P.u k P.D) = (P.u k y - r k) / 2 := by
        rw [hθ]
        field_simp
      nlinarith
    · rw [hi] at hzi ⊢
      rw [hzi]
      have h1 : r l < P.u l (P.B l) := by
        have h3 := mul_lt_mul_of_pos_right hlam1 hGl
        have hgl : P.gain l (P.B l) = P.u l (P.B l) - P.u l P.D := rfl
        linarith
      have h2 := hy l
      nlinarith
  obtain ⟨v, hv, hrv⟩ := (P.toNashProblem.mem_hull_iff r).1 hrmem
  obtain ⟨y, rfl⟩ : v ∈ Set.range P.uvec := hv
  have hyr := key y hrv
  refine ⟨y, ⟨?_, ?_⟩, funext fun i => hyr i⟩
  · rintro ⟨y', hle, k, hk⟩
    have := key y' fun i => (hrv i).trans (hle i)
    rw [this k, ← hyr k] at hk
    exact lt_irrefl _ hk
  · have e : ∀ i, P.gain i y = lam * P.gain i (P.B i) := fun i => by
      simp only [gain, hyr i, hr i]
      ring
    rw [e 0, e 1]
    ring

theorem existsUnique_isKS : ∃! x, P.IsKS x := by
  obtain ⟨x, hx, -⟩ := P.exists_isKS_uvec
  exact ⟨x, hx, fun y hy => P.isKS_unique hx hy⟩

/-- The Kalai–Smorodinsky solution of `P` (O&R, p. 310). -/
noncomputable def ksPoint : X :=
  P.existsUnique_isKS.exists.choose

theorem ksPoint_spec : P.IsKS P.ksPoint :=
  P.existsUnique_isKS.exists.choose_spec

theorem eq_ksPoint {x : X} (h : P.IsKS x) : x = P.ksPoint :=
  P.isKS_unique P.ksPoint_spec h

/-- **Bridge** to MWG 22: the utility pair of the Kalai–Smorodinsky solution is MWG's `ks` of the
comprehensive hull of `⟨U, d⟩`. -/
theorem uvec_ksPoint : P.uvec P.ksPoint = MWG.WelfareBargaining.ks P.toNashProblem.hull := by
  obtain ⟨x, hx, hxu⟩ := P.exists_isKS_uvec
  rw [← P.eq_ksPoint hx, hxu]

end BargainingProblem

/-- The Kalai–Smorodinsky solution as a bargaining solution. -/
noncomputable def ksSolution : BargainingSolution.{u} :=
  fun _ _ P => P.ksPoint

/-- Strong Pareto efficiency depends only on the preferences. -/
theorem isStronglyEfficient_congr [TopologicalSpace X] {P Q : BargainingProblem X}
    (h : SamePrefs P Q) (x : X) : P.IsStronglyEfficient x ↔ Q.IsStronglyEfficient x := by
  have hle : ∀ k a b, P.u k a ≤ P.u k b ↔ Q.u k a ≤ Q.u k b := fun k a b => by
    have := h.2 k (sure b) (sure a)
    simp only [BargainingProblem.pref_iff, eu_sure] at this
    exact this
  have hlt : ∀ k a b, P.u k a < P.u k b ↔ Q.u k a < Q.u k b := fun k a b => by
    rw [← not_le, ← not_le, hle]
  simp only [BargainingProblem.IsStronglyEfficient, hle, hlt]

/-- The Kalai–Smorodinsky conditions depend only on the preferences. -/
theorem isKS_congr [TopologicalSpace X] {P Q : BargainingProblem X} (h : SamePrefs P Q) (x : X) :
    P.IsKS x ↔ Q.IsKS x := by
  obtain ⟨hD, haff⟩ := (samePrefs_iff_affine P Q).1 h
  choose a ha b hb using haff
  have hB : ∀ i, Q.B i = P.B i := fun i => (Q.eq_B_of_best fun y => by
    rw [hb, hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (P.u_le_B i y) (ha i).le) le_rfl).symm
  have hg : ∀ i y, Q.gain i y = a i * P.gain i y := fun i y => by
    simp only [BargainingProblem.gain, ← hD, hb]
    ring
  unfold BargainingProblem.IsKS
  rw [isStronglyEfficient_congr h, hB, hB, hg, hg, hg, hg]
  have hpos : 0 < a 0 * a 1 := mul_pos (ha 0) (ha 1)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linear_combination (a 0 * a 1) * h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (a 0 * a 1) * (P.gain 0 x * P.gain 1 (P.B 1)) =
        (a 0 * a 1) * (P.gain 1 x * P.gain 0 (P.B 0)) := by linear_combination h2
    exact mul_left_cancel₀ hpos.ne' this

/-- **Exercise 310.2(i)** (O&R, p. 310). The Kalai–Smorodinsky solution is well defined: exactly
one Pareto efficient agreement has `u₁(x)/u₂(x) = u₁(B₁)/u₂(B₂)` (existence through MWG 22's
`ks`), and it does not depend on the utilities representing the preferences. -/
theorem exercise_310_2_i :
    (∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X), ∃! x, P.IsKS x) ∧
      IsBargainingSolution ksSolution.{u} :=
  ⟨fun _ _ P => P.existsUnique_isKS, fun _ _ P Q h =>
    Q.eq_ksPoint ((isKS_congr h _).1 P.ksPoint_spec)⟩

/-- **Exercise 310.2(iii)** (O&R, p. 310). The Kalai–Smorodinsky solution satisfies PAR. -/
theorem exercise_310_2_iii : SatisfiesPAR ksSolution.{u} :=
  (satisfiesPAR_iff _).2 fun _ _ P => P.ksPoint_spec.1

/-- **Exercise 310.2(ii)** (O&R, p. 310). The Kalai–Smorodinsky solution satisfies SYM. -/
theorem exercise_310_2_ii : SatisfiesSYM ksSolution.{u} := by
  intro X _ P φ h
  change φ P.ksPoint = P.ksPoint
  refine P.eq_ksPoint ?_
  have hx := P.ksPoint_spec
  set x := P.ksPoint
  obtain ⟨c01, hc01, h01⟩ := h.gain_map (i := 0) (j := 1) (by decide)
  obtain ⟨c10, hc10, h10⟩ := h.gain_map (i := 1) (j := 0) (by decide)
  have hinv := h.involutive
  have hgle : ∀ k a b, P.u k a ≤ P.u k b ↔ P.gain k a ≤ P.gain k b := fun k a b => by
    simp only [BargainingProblem.gain, sub_le_sub_iff_right]
  have hglt : ∀ k a b, P.u k a < P.u k b ↔ P.gain k a < P.gain k b := fun k a b => by
    simp only [BargainingProblem.gain, sub_lt_sub_iff_right]
  have hB1 : φ (P.B 0) = P.B 1 := P.eq_B_of_best fun y => by
    rw [hgle, ← hinv y, h01, h01]
    exact mul_le_mul_of_nonneg_left ((hgle 0 _ _).1 (P.u_le_B 0 _)) hc01.le
  have ex0 : P.gain 0 x = c10 * P.gain 1 (φ x) := by rw [← h10, hinv]
  have ex1 : P.gain 1 x = c01 * P.gain 0 (φ x) := by rw [← h01, hinv]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hle, k, hk⟩
    have hle0 := (hgle 0 _ _).1 (hle 0)
    have hle1 := (hgle 1 _ _).1 (hle 1)
    refine hx.1 ⟨φ y, fun m => ?_, ?_⟩
    · rw [hgle]
      rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl
      · rw [h10, ex0]
        exact mul_le_mul_of_nonneg_left hle1 hc10.le
      · rw [h01, ex1]
        exact mul_le_mul_of_nonneg_left hle0 hc01.le
    · rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · refine ⟨1, ?_⟩
        rw [hglt, h01, ex1]
        exact mul_lt_mul_of_pos_left ((hglt 0 _ _).1 hk) hc01
      · refine ⟨0, ?_⟩
        rw [hglt, h10, ex0]
        exact mul_lt_mul_of_pos_left ((hglt 1 _ _).1 hk) hc10
  · have hc : c10 * c01 = 1 := by
      have e := h10 (φ (P.B 0))
      rw [hinv, h01] at e
      have G0 := P.gain_B_pos 0
      have e' : (c10 * c01) * P.gain 0 (P.B 0) = 1 * P.gain 0 (P.B 0) := by linarith
      exact mul_right_cancel₀ G0.ne' e'
    have E1 := h10 x
    have E3 := h01 x
    have E2 : P.gain 1 (P.B 1) = c01 * P.gain 0 (P.B 0) := by rw [← hB1, h01]
    linear_combination P.gain 1 (P.B 1) * E1 - P.gain 0 (P.B 0) * E3 +
      (c10 * P.gain 1 x + P.gain 0 x) * E2 + P.gain 1 x * P.gain 0 (P.B 0) * hc - hx.2

/-! #### A problem on which the Kalai–Smorodinsky and Nash solutions differ -/

/-- The agreement set `{v ≥ 0 : v₀ + v₁ ≤ 2, v₀ + 2 v₁ ≤ 3}` (a quadrilateral with vertices
`(0, 0)`, `(2, 0)`, `(1, 1)`, `(0, 3/2)`), the O&R analogue of MWG's `ksSmall`. -/
def kite : Set (Fin 2 → ℝ) :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 2 ∧ v 0 + 2 * v 1 ≤ 3}

theorem isCompact_kite : IsCompact kite := by
  have hcl : IsClosed kite :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        ((isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
          (isClosed_le ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))
            continuous_const)))
  refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := fun _ => 2)).of_isClosed_subset hcl ?_
  rintro v ⟨h0, h1, h2, -⟩
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simp <;> linarith

/-- Player 1's best agreement `(2, 0)` of the kite. -/
def kiteB0 : kite :=
  ⟨![2, 0], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

/-- Player 2's best agreement `(0, 3/2)` of the kite. -/
noncomputable def kiteB1 : kite :=
  ⟨![0, 3 / 2], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

theorem kite_le (v : kite) : v.1 0 ≤ 2 ∧ v.1 1 ≤ 3 / 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := v.2
  constructor <;> linarith

theorem kite_best0 {b : kite} (hb : 2 ≤ b.1 0) : b = kiteB0 := by
  obtain ⟨h0, h1, h2, h3⟩ := b.2
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [kiteB0] <;> linarith

theorem kite_best1 {b : kite} (hb : 3 / 2 ≤ b.1 1) : b = kiteB1 := by
  obtain ⟨h0, h1, h2, h3⟩ := b.2
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [kiteB1] <;> linarith

/-- The kite problem: `X = kite`, `D = (0, 0)`, `uᵢ(v) = vᵢ` (an instance of Definition 300.1). -/
def kitePie : BargainingProblem kite where
  D := ⟨0, by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
  u i v := v.1 i
  compact := isCompact_iff_compactSpace.1 isCompact_kite
  continuous i := (continuous_apply i).comp continuous_subtype_val
  disagree_le i v := by
    obtain ⟨h0, h1, -, -⟩ := v.2
    fin_cases i <;> simpa
  exists_gt := ⟨⟨fun _ => 1 / 2, by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num⟩,
    fun i => by norm_num⟩
  convex x y p := by
    obtain ⟨x0, x1, x2, x3⟩ := x.2
    obtain ⟨y0, y1, y2, y3⟩ := y.2
    have p0 := unitInterval.nonneg p
    have p1 := unitInterval.le_one p
    have q0 : (0 : ℝ) ≤ 1 - p := by linarith
    refine ⟨⟨fun k => p * x.1 k + (1 - p) * y.1 k, ?_, ?_, ?_, ?_⟩, fun i => rfl⟩
    · simp only
      nlinarith [mul_nonneg p0 x0, mul_nonneg q0 y0]
    · simp only
      nlinarith [mul_nonneg p0 x1, mul_nonneg q0 y1]
    · simp only
      nlinarith [mul_le_mul_of_nonneg_left x2 p0, mul_le_mul_of_nonneg_left y2 q0]
    · simp only
      nlinarith [mul_le_mul_of_nonneg_left x3 p0, mul_le_mul_of_nonneg_left y3 q0]
  nonredundant x x' h := Subtype.ext (funext fun k => (h k).symm)
  best i := by
    fin_cases i
    · refine ⟨kiteB0, fun v => ?_, fun b hb => kite_best0 ?_⟩
      · simpa [kiteB0] using (kite_le v).1
      · simpa [kiteB0] using hb kiteB0
    · refine ⟨kiteB1, fun v => ?_, fun b hb => kite_best1 ?_⟩
      · simpa [kiteB1] using (kite_le v).2
      · simpa [kiteB1] using hb kiteB1
  best_other i j hji b hb := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · have := kite_best0 (by simpa [kiteB0] using hb kiteB0)
      subst this
      simp [kiteB0]
    · have := kite_best1 (by simpa [kiteB1] using hb kiteB1)
      subst this
      simp [kiteB1]
    · exact absurd rfl hji

theorem kitePie_u (i : Fin 2) (v : kite) : kitePie.u i v = v.1 i :=
  rfl

theorem kitePie_gain (i : Fin 2) (v : kite) : kitePie.gain i v = v.1 i := by
  simp only [BargainingProblem.gain, kitePie_u]
  change v.1 i - 0 = v.1 i
  rw [sub_zero]

theorem kitePie_B0 : kitePie.B 0 = kiteB0 :=
  (kitePie.eq_B_of_best fun v => by simpa [kitePie_u, kiteB0] using (kite_le v).1).symm

theorem kitePie_B1 : kitePie.B 1 = kiteB1 :=
  (kitePie.eq_B_of_best fun v => by simpa [kitePie_u, kiteB1] using (kite_le v).2).symm

/-- The agreement `(1, 1)` of the kite. -/
def kiteOne : kite :=
  ⟨![1, 1], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

/-- The agreement `(8/7, 6/7)` of the kite. -/
noncomputable def kiteKS : kite :=
  ⟨![8 / 7, 6 / 7], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

/-- The Nash solution of the kite problem is `(1, 1)`. -/
theorem kitePie_nashSolution : kitePie.nashSolution = kiteOne := by
  refine (kitePie.eq_nashSolution ((isNashSolution_iff_isMax _ _).2 fun v => ?_)).symm
  obtain ⟨h0, h1, h2, -⟩ := v.2
  simp only [BargainingProblem.nashProduct, kitePie_gain, kiteOne]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (v.1 0 - v.1 1)]

/-- The Kalai–Smorodinsky solution of the kite problem is `(8/7, 6/7)`: on the frontier, and
`(8/7)/(6/7) = 2/(3/2) = u₁(B₁)/u₂(B₂)`. -/
theorem kitePie_ksPoint : kitePie.ksPoint = kiteKS := by
  refine (kitePie.eq_ksPoint ⟨?_, ?_⟩).symm
  · rintro ⟨y, hle, k, hk⟩
    obtain ⟨-, -, h2, -⟩ := y.2
    have e0 := hle 0
    have e1 := hle 1
    simp only [kitePie_u, kiteKS, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at e0 e1
    rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
    · simp only [kitePie_u, kiteKS, Matrix.cons_val_zero] at hk
      linarith
    · simp only [kitePie_u, kiteKS, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk
      linarith
  · simp only [kitePie_gain, kitePie_B0, kitePie_B1, kiteKS, kiteB0, kiteB1, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- **Exercise 310.2(iv)** (O&R, p. 310). The Kalai–Smorodinsky solution differs from the Nash
solution: on the kite problem it is `(8/7, 6/7)`, the Nash solution is `(1, 1)` (the O&R
counterpart of MWG's `ks_not_IIA` example `ksSmall`). -/
theorem exercise_310_2_iv : ksSolution.{0} ≠ nashBargainingSolution.{0} := by
  intro h
  have h1 := congrArg (fun F : BargainingSolution.{0} => F kite kitePie) h
  change kitePie.ksPoint = kitePie.nashSolution at h1
  rw [kitePie_ksPoint, kitePie_nashSolution] at h1
  have := congrArg (fun v : kite => v.1 0) h1
  simp [kiteKS, kiteOne] at this
  norm_num at this

/-- **Exercise 310.2** (O&R, p. 310), all parts. -/
theorem exercise_310_2 :
    IsBargainingSolution ksSolution.{u} ∧ SatisfiesSYM ksSolution.{u} ∧
      SatisfiesPAR ksSolution.{u} ∧ ksSolution.{0} ≠ nashBargainingSolution.{0} :=
  ⟨exercise_310_2_i.2, exercise_310_2_ii, exercise_310_2_iii, exercise_310_2_iv⟩

/-! ### Each alternative violates the omitted axiom -/

/-- **Claim** (O&R, §15.3.3, pp. 309–310). Each alternative solution violates the omitted axiom:
the asymmetric Nash solutions with `α ≠ ½` violate SYM, and the Kalai–Smorodinsky solution
violates IIA (by Proposition 307.2, since each satisfies the other two axioms and differs from
the Nash solution). -/
theorem claim_15_3_k :
    (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1), α ≠ 1 / 2 →
      ¬ SatisfiesSYM (asymNashSolution.{0} hα0 hα1)) ∧ ¬ SatisfiesIIA ksSolution.{0} := by
  refine ⟨fun hα0 hα1 hα hSYM => ?_, fun hIIA => ?_⟩
  · have h := proposition_307_2_step2 _ (exercise_310_1_ii hα0 hα1) hSYM
      (exercise_310_1_iii hα0 hα1) triangle trianglePie
    exact trianglePie_asymNash_ne hα0 hα1 hα h
  · have h := proposition_307_2_step2 _ exercise_310_2_iii exercise_310_2_ii hIIA kite kitePie
    change kitePie.ksPoint = kitePie.nashSolution at h
    rw [kitePie_ksPoint, kitePie_nashSolution] at h
    have := congrArg (fun v : kite => v.1 0) h
    simp [kiteKS, kiteOne] at this
    norm_num at this

/-! ### Notes (p. 312) -/

/-- **Claim** (O&R, Notes, p. 312). Kalai and Smorodinsky (1975) axiomatise the
Kalai–Smorodinsky solution: in the `⟨U, d⟩` model (MWG's setting: comprehensive problems) it is
the only bargaining solution that is independent of utility origins and units, Paretian,
symmetric and partially monotone (MWG's `exercise_22_E_6` and `example_22_E_4`). -/
theorem claim_15_N_a (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ MWG.WelfareBargaining.IUO f ∧
      MWG.WelfareBargaining.IUU f ∧ MWG.WelfareBargaining.ParetoBS f ∧
      MWG.WelfareBargaining.SymmetricBS f ∧ MWG.WelfareBargaining.PartiallyMonotoneBS f) ↔
      f = MWG.WelfareBargaining.ks := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact MWG.WelfareBargaining.exercise_22_E_6 h1 h2 h3 h4 h5 h6
  · rintro rfl
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := MWG.WelfareBargaining.example_22_E_4 (ι := Fin 2)
    exact ⟨h1, h2, h3, h4, h5, MWG.WelfareBargaining.ks_partiallyMonotone⟩

/-- **Claim** (O&R, Notes, p. 312). The asymmetric Nash solutions are axiomatised (Kalai 1977;
Roth 1979): the direction proved here is that, in the `⟨U, d⟩` model (MWG's setting), the
weighted Nash solution with weights `(α, 1 − α)` is a bargaining solution, independent of
utility origins and units, Paretian, individually rational and independent of irrelevant
alternatives (all axioms but symmetry). The converse (with strong individual rationality these
axioms characterise the weighted Nash solutions) is `claim_15_N_b_roth` (module
`AsymmetricNash`). -/
theorem claim_15_N_b {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MWG.WelfareBargaining.IsBargainingSolution (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IUO (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IUU (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.ParetoBS (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IndivRational (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IIA (MWG.WelfareBargaining.nashSol (asymW α)) :=
  ⟨MWG.WelfareBargaining.nashSol_isBargainingSolution (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IUO (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IUU (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_pareto (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IR (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IIA (asymW_pos hα0 hα1)⟩

end OR.NashSolution
