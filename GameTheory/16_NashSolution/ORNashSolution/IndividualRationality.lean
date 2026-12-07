/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.Axioms

/-!
# PAR and strict individual rationality: Exercise 309.2 (O&R, §15.3.3, p. 309)

* **PAR is not superfluous** (`claim_15_3_i`): the solution `F ≡ D` (`disagreementSolution`)
  satisfies SYM and IIA, violates PAR and differs from the Nash solution.
* **Exercise 309.2** asks for a solution different from the Nash solution satisfying SYM, IIA
  and strict individual rationality (`SatisfiesStrictIR`). **The printed claim is false**: in
  O&R's model SYM, IIA and strict individual rationality already characterise the Nash solution
  (`strictIR_characterization`, Roth's (1977) theorem transposed; Roth's own statement in
  Nash's model is `claim_15_3_j` in `NashModel`), so no such
  solution exists (`exercise_309_2_printed_false`; the corrected statement `exercise_309_2`:
  with weak individual rationality `F ≡ D` is such a solution, and with strict individual
  rationality only the Nash solution qualifies).
* Proof: on the problem `⟨X, D, ≿'₁, ≿'₂⟩` of Proposition 307.2, Step 2 (utility set the
  triangle `{w ≥ 0, w₁ + w₂ ≤ 2}`), SYM puts the solution `z` on the diagonal, `u'(z) = (t, t)`,
  with `t > 0` by strict individual rationality. If `t < 1`, the IIA modification of player 2's
  preferences above `z` given by `u''₂ = κ g_κ(u'₂)` (`kapProblem`; `g_κ(b) = min (b/κ)
  (2 − κ(2 − b))` is linear up to `2κ/(1 + κ) ≥ t` and concave, `κ = (1 + t)/2`) is a symmetric
  problem whose symmetry function (`kapSwap`, `(a, b) ↦ (g_κ(b), h_κ(a))` in `u'`-utilities)
  sends `z` to an agreement with `u'₁ = t/κ ≠ t`: SYM and IIA contradict each other. So `t = 1`
  and `z = x*` (`step2Problem_eq_of_strictIR`). The two IIA steps of Proposition 307.2
  (`claim_15_3_h`) then give `F = x*` on every problem. The verbal part (ii) ("account for the
  difference" with Roth's result) has no difference to account for.
* Faithfulness checks: SYM's two-point symmetry functions are the book's
  (`isSymmetryFunction_iff_affine`, via `BargainingProblem.affine_of_pref_iff`), and an IIA
  modification lowers player `i`'s normalised utility above `x*` only
  (`isIIAModification_gain_le`), a special case of Nash's IIA, which is why Roth's argument
  transfers.
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

/-! ### PAR: the solution `F ≡ D` -/

theorem disagreementSolution_SYM : SatisfiesSYM disagreementSolution.{u} :=
  fun _ _ _ _ h => h.1

theorem disagreementSolution_IIA : SatisfiesIIA disagreementSolution.{u} :=
  fun _ _ _ _ _ h => h.1.symm

/-- The Nash solution of the triangle pie is the equal split. -/
theorem trianglePie_nashSolution : trianglePie.nashSolution = triangleHalf :=
  (trianglePie.eq_nashSolution trianglePie_isNashSolution).symm

/-- **Claim** (O&R, §15.3.3, p. 309). The solution `F(X, D, ≿₁, ≿₂) = D` satisfies SYM and IIA,
violates PAR, and differs from the Nash solution. -/
theorem claim_15_3_i :
    SatisfiesSYM disagreementSolution.{0} ∧ SatisfiesIIA disagreementSolution.{0} ∧
      ¬ SatisfiesPAR disagreementSolution.{0} ∧
      disagreementSolution.{0} ≠ nashBargainingSolution.{0} := by
  refine ⟨disagreementSolution_SYM, disagreementSolution_IIA, fun h => ?_, fun h => ?_⟩
  · have hE := (satisfiesPAR_iff _).1 h triangle trianglePie
    refine hE ⟨triangleHalf, fun k => ?_, 0, ?_⟩
    · change trianglePie.u k trianglePie.D ≤ trianglePie.u k triangleHalf
      simp only [trianglePie_u]
      change (0 : ℝ) ≤ 1 / 2
      norm_num
    · change trianglePie.u 0 trianglePie.D < trianglePie.u 0 triangleHalf
      simp only [trianglePie_u]
      change (0 : ℝ) < 1 / 2
      norm_num
  · have h1 := congrArg (fun F : BargainingSolution.{0} => F triangle trianglePie) h
    change trianglePie.D = nashBargainingSolution triangle trianglePie at h1
    have h2 := trianglePie.nashSolution_spec.gain_pos 0
    change 0 < trianglePie.u 0 trianglePie.nashSolution - trianglePie.u 0 trianglePie.D at h2
    change trianglePie.D = trianglePie.nashSolution at h1
    rw [← h1, sub_self] at h2
    exact lt_irrefl 0 h2

/-! ### The definitions behind Exercise 309.2 match the book's

Two checks that the Lean forms of SYM and IIA are the book's and not stronger. Symmetry
functions are tested on two-point lotteries only; this is equivalent to the book's condition on
all of `L(X)`, because it forces `uⱼ ∘ φ` to be a positive affine transformation of `uᵢ`
(`isSymmetryFunction_iff_affine`), which transfers expected utilities of every lottery. And an
IIA modification at `x*` is, in normalised utilities `vᵢ(D) = 0`, `vᵢ(x*) = 1`, a map
`v'ᵢ = ψ ∘ vᵢ` with `ψ(s) ≤ s` for all `s` and `ψ(s) = s` for `s ≤ 1`
(`isIIAModification_gain_le`): the utility set is pushed down in coordinate `i` above `x*`
only, so (for a comprehensive set) it shrinks to a subset still containing `u(x*)`, an instance
of Nash's IIA. -/

/-- A utility `v` inducing player `i`'s relation `≿ᵢ` on two-point lotteries is a positive affine
transformation of `uᵢ` (the uniqueness half of the vNM theorem, for an arbitrary function `v`). -/
theorem BargainingProblem.affine_of_pref_iff [TopologicalSpace X] (P : BargainingProblem X)
    (i : Fin 2) (v : X → ℝ) (h : ∀ L M, P.Pref i L M ↔ EUPref v L M) :
    ∃ a > 0, ∃ b, ∀ x, v x = a * P.u i x + b := by
  have hind : ∀ L M : Lottery2 X, L.eu (P.u i) = M.eu (P.u i) → L.eu v = M.eu v :=
    fun L M hLM => le_antisymm ((h M L).1 ((P.pref_iff i M L).2 hLM.le))
      ((h L M).1 ((P.pref_iff i L M).2 hLM.ge))
  obtain ⟨x0, hx0⟩ := P.exists_gt
  have hu0 : P.u i P.D < P.u i x0 := hx0 i
  have hv0 : v P.D < v x0 := by
    have hn : ¬ P.Pref i (sure P.D) (sure x0) := by
      rw [BargainingProblem.pref_iff, eu_sure, eu_sure, not_le]
      exact hu0
    rw [h] at hn
    simp only [EUPref, eu_sure, not_le] at hn
    exact hn
  set c := P.u i x0 - P.u i P.D with hc
  have hcpos : 0 < c := by linarith
  refine ⟨(v x0 - v P.D) / c, div_pos (by linarith) hcpos,
    v P.D - (v x0 - v P.D) / c * P.u i P.D, fun x => ?_⟩
  have hxD := P.disagree_le i x
  rcases le_or_gt (P.u i x) (P.u i x0) with hle | hlt
  · have hp0 : 0 ≤ (P.u i x - P.u i P.D) / c := div_nonneg (by linarith) hcpos.le
    have hp1 : (P.u i x - P.u i P.D) / c ≤ 1 := by rw [div_le_one hcpos]; linarith
    have he := hind (sure x) (mix ⟨_, hp0, hp1⟩ x0 P.D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at he
    simp only at he
    rw [he]
    field_simp
    ring
  · have hc2 : 0 < P.u i x - P.u i P.D := by linarith
    have hp0 : 0 ≤ c / (P.u i x - P.u i P.D) := div_nonneg hcpos.le hc2.le
    have hp1 : c / (P.u i x - P.u i P.D) ≤ 1 := by rw [div_le_one hc2]; linarith
    have he := hind (sure x0) (mix ⟨_, hp0, hp1⟩ x P.D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at he
    simp only at he
    field_simp at he ⊢
    linear_combination (-1 : ℝ) * he

/-- **Definition 305.1** (O&R, p. 305), faithfulness of the two-point form: `φ` is a symmetry
function iff `φ(D) = D`, `φ` is an involution in the book's form, and for `i ≠ j` the utility
`uⱼ ∘ φ` is a positive affine transformation of `uᵢ`. The latter makes `L₁ ≿ᵢ L₂ ⇔
φ(L₁) ≿ⱼ φ(L₂)` hold for lotteries of any support, so `IsSymmetryFunction` (and hence SYM) is
exactly the book's notion. -/
theorem isSymmetryFunction_iff_affine [TopologicalSpace X] (P : BargainingProblem X)
    (φ : X → X) :
    IsSymmetryFunction P φ ↔ φ P.D = P.D ∧ (∀ x y, φ x = y ↔ φ y = x) ∧
      ∀ i j : Fin 2, j ≠ i → ∃ a > 0, ∃ b, ∀ x, P.u j (φ x) = a * P.u i x + b := by
  constructor
  · rintro ⟨hD, hinv, hpref⟩
    exact ⟨hD, hinv, fun i j hji =>
      P.affine_of_pref_iff i (P.u j ∘ φ) fun L M => (hpref i j hji L M).trans Iff.rfl⟩
  · rintro ⟨hD, hinv, haff⟩
    refine ⟨hD, hinv, fun i j hji L M => ?_⟩
    obtain ⟨a, ha, b, hab⟩ := haff i j hji
    have e : P.u j ∘ φ = fun x => a * P.u i x + b := funext hab
    simp only [BargainingProblem.pref_iff, Lottery2.eu_map, e, eu_affine]
    rw [add_le_add_iff_right, mul_le_mul_iff_of_pos_left ha]

/-- **IIA** (O&R, p. 306) in utility form: if `≿'ᵢ` is an IIA modification of `≿ᵢ` at `x*` with
`x* ≻ᵢ D`, then with gains `gᵢ = uᵢ − uᵢ(D)`, `g'ᵢ = u'ᵢ − u'ᵢ(D)` normalised at `x*`,
`g'ᵢ(x)/g'ᵢ(x*) ≤ gᵢ(x)/gᵢ(x*)` for every `x`, with equality when `x ≾ᵢ x*` (stated
cross-multiplied). -/
theorem isIIAModification_gain_le [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2}
    {xs : X} (h : IsIIAModification P Q i xs) (hpos : P.u i P.D < P.u i xs) (x : X) :
    (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) ≤
        (P.u i x - P.u i P.D) * (Q.u i xs - Q.u i P.D) ∧
      (P.u i x ≤ P.u i xs → (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) =
        (P.u i x - P.u i P.D) * (Q.u i xs - Q.u i P.D)) := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  have hg : 0 < P.u i xs - P.u i P.D := by linarith
  have hPD := P.disagree_le i x
  have heq : P.u i x ≤ P.u i xs → (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) =
      (P.u i x - P.u i P.D) * (Q.u i xs - Q.u i P.D) := by
    intro hx
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) :=
      ⟨_, rfl⟩
    have hq0 : 0 ≤ q := hqdef ▸ div_nonneg (by linarith) hg.le
    have hq1 : q ≤ 1 := hqdef ▸ (div_le_one hg).2 (by linarith)
    have hqm : q * (P.u i xs - P.u i P.D) = P.u i x - P.u i P.D := by
      rw [hqdef]
      exact div_mul_cancel₀ _ hg.ne'
    have hb := h2 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hx))
      ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
    simp only [BargainingProblem.indiff_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
    rw [hb]
    linear_combination (Q.u i xs - Q.u i P.D) * hqm
  rcases le_or_gt (P.u i x) (P.u i xs) with hx | hx
  · exact ⟨(heq hx).le, heq⟩
  · refine ⟨?_, fun h' => absurd h' (not_le.2 hx)⟩
    have hgx : 0 < P.u i x - P.u i P.D := by linarith
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (P.u i xs - P.u i P.D) / (P.u i x - P.u i P.D) :=
      ⟨_, rfl⟩
    have hq0 : 0 ≤ q := hqdef ▸ div_nonneg hg.le hgx.le
    have hq1 : q ≤ 1 := hqdef ▸ (div_le_one hgx).2 (by linarith)
    have hqm : q * (P.u i x - P.u i P.D) = P.u i xs - P.u i P.D := by
      rw [hqdef]
      exact div_mul_cancel₀ _ hgx.ne'
    have hb := h1 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hx.le))
      ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
    simp only [BargainingProblem.pref_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
    have hb' : q * (Q.u i x - Q.u i P.D) ≤ Q.u i xs - Q.u i P.D := by linarith
    have hm := mul_le_mul_of_nonneg_right hb' hgx.le
    have e : (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) =
        q * (Q.u i x - Q.u i P.D) * (P.u i x - P.u i P.D) := by
      rw [← hqm]
      ring
    rw [e]
    linarith

/-! ### Exercise 309.2: SYM, IIA and strict individual rationality -/

/-- **Strict individual rationality** (O&R, p. 309): `F(X, D, ≿₁, ≿₂) ≻ᵢ D` for `i = 1, 2`. -/
def SatisfiesStrictIR (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2),
    P.Strict i (sure (F X P)) (sure P.D)

/-- The Nash solution is strictly individually rational. -/
theorem nashBargainingSolution_strictIR : SatisfiesStrictIR nashBargainingSolution.{u} := by
  intro X _ P i
  rw [BargainingProblem.strict_iff, eu_sure, eu_sure]
  exact sub_pos.1 (P.nashSolution_spec.gain_pos i)

/-- The concave utility transformation `g_κ(b) = min (b/κ) (2 − κ(2 − b))` used to modify
player 2's preferences above `z` (linear with slope `1/κ` up to `2κ/(1 + κ)`). -/
noncomputable def kapG (k b : ℝ) : ℝ :=
  min (b / k) (2 - k * (2 - b))

/-- The inverse `h_κ(a) = max (κ a) (2 − (2 − a)/κ)` of `g_κ`. -/
noncomputable def kapH (k a : ℝ) : ℝ :=
  max (k * a) (2 - (2 - a) / k)

theorem kapG_kapH {k : ℝ} (hk0 : 0 < k) (a : ℝ) : kapG k (kapH k a) = a := by
  have hk := hk0.ne'
  rcases le_total (k * a) (2 - (2 - a) / k) with h | h
  · rw [kapH, max_eq_right h, kapG]
    have e : 2 - k * (2 - (2 - (2 - a) / k)) = a := by
      field_simp
      ring
    rw [e]
    apply min_eq_right
    rw [le_div_iff₀ hk0]
    linarith
  · rw [kapH, max_eq_left h, kapG]
    have e : k * a / k = a := by field_simp
    rw [e]
    apply min_eq_left
    have h' : 2 * k - (2 - a) ≤ k * (k * a) := by
      have := mul_le_mul_of_nonneg_left h hk0.le
      have e2 : k * (2 - (2 - a) / k) = 2 * k - (2 - a) := by
        field_simp
      linarith
    nlinarith

theorem kapH_kapG {k : ℝ} (hk0 : 0 < k) (b : ℝ) : kapH k (kapG k b) = b := by
  have hk := hk0.ne'
  rcases le_total (b / k) (2 - k * (2 - b)) with h | h
  · rw [kapG, min_eq_left h, kapH]
    have e : k * (b / k) = b := by field_simp
    rw [e]
    apply max_eq_left
    have h2 : (2 - b) * k ≤ 2 - b / k := by linarith
    have h3 : 2 - b ≤ (2 - b / k) / k := by
      rw [le_div_iff₀ hk0]
      exact h2
    linarith
  · rw [kapG, min_eq_right h, kapH]
    have e : 2 - (2 - (2 - k * (2 - b))) / k = b := by
      field_simp
      ring
    rw [e]
    apply max_eq_right
    have h' : k * (2 - k * (2 - b)) ≤ b := by rwa [le_div_iff₀ hk0, mul_comm] at h
    linarith

theorem kapG_strictMono {k : ℝ} (hk0 : 0 < k) : StrictMono (kapG k) := by
  intro b b' h
  exact min_lt_min (div_lt_div_of_pos_right h hk0) (by nlinarith)

theorem kapH_strictMono {k : ℝ} (hk0 : 0 < k) : StrictMono (kapH k) := by
  intro a a' h
  exact max_lt_max (by nlinarith) (by
    have := div_lt_div_of_pos_right (by linarith : 2 - a' < 2 - a) hk0
    linarith)

theorem kapG_le {k : ℝ} (hk0 : 0 < k) (b : ℝ) : k * kapG k b ≤ b := by
  have := mul_le_mul_of_nonneg_left (min_le_left (b / k) (2 - k * (2 - b))) hk0.le
  rw [mul_div_cancel₀ _ hk0.ne'] at this
  exact this

theorem kapG_of_le {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {b : ℝ} (hb : b * (1 + k) ≤ 2 * k) :
    kapG k b = b / k := by
  apply min_eq_left
  rw [div_le_iff₀ hk0]
  nlinarith

theorem kapG_nonneg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ kapG k b :=
  le_min (div_nonneg hb hk0.le) (by nlinarith)

theorem kapH_nonneg (k : ℝ) {a : ℝ} (hk0 : 0 < k) (ha : 0 ≤ a) : 0 ≤ kapH k a :=
  le_max_of_le_left (mul_nonneg hk0.le ha)

theorem kapG_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : kapG k 0 = 0 := by
  rw [kapG_of_le hk0 hk1 (by nlinarith), zero_div]

theorem kapH_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : kapH k 0 = 0 := by
  have h := kapH_kapG hk0 0
  rwa [kapG_zero hk0 hk1] at h

theorem kapG_two_sub (k a : ℝ) :
    kapG k (2 - a) = 2 - kapH k a := by
  rw [kapG, kapH]
  have e1 : 2 - k * (2 - (2 - a)) = 2 - k * a := by ring
  rw [e1]
  rcases le_total (k * a) (2 - (2 - a) / k) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith)]

/-- `g_κ` is concave. -/
theorem kapG_concave {k : ℝ} (hk0 : 0 < k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b b' : ℝ) :
    p * kapG k b + (1 - p) * kapG k b' ≤ kapG k (p * b + (1 - p) * b') := by
  have hq : 0 ≤ 1 - p := by linarith
  refine le_min ?_ ?_
  · have h1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (b / k) (2 - k * (2 - b))) hp0)
      (mul_le_mul_of_nonneg_left (min_le_left (b' / k) (2 - k * (2 - b'))) hq)
    have e : p * (b / k) + (1 - p) * (b' / k) = (p * b + (1 - p) * b') / k := by
      field_simp
    rw [kapG, kapG]
    linarith
  · have h1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_right (b / k) (2 - k * (2 - b))) hp0)
      (mul_le_mul_of_nonneg_left (min_le_right (b' / k) (2 - k * (2 - b'))) hq)
    rw [kapG, kapG]
    nlinarith

/-! #### The modified problem and its symmetry function -/

/-- `L.eu (c · v) = c · L.eu v`. -/
theorem eu_const_mul (v : X → ℝ) (c : ℝ) (L : Lottery2 X) :
    L.eu (fun x => c * v x) = c * L.eu v := by
  simp only [Lottery2.eu]
  ring

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The utilities of the modification of `⟨X, D, ≿'₁, ≿'₂⟩` (Step 2 of Proposition 307.2):
player 1 keeps `u'₁`, player 2 gets `κ g_κ(u'₂)`. -/
noncomputable def kapU (k : ℝ) (i : Fin 2) (x : X) : ℝ :=
  if i = 0 then P.step2U 0 x else k * kapG k (P.step2U 1 x)

theorem kapU_zero (k : ℝ) : P.kapU k 0 = P.step2U 0 :=
  funext fun x => by simp [kapU]

theorem kapU_one (k : ℝ) (x : X) : P.kapU k 1 x = k * kapG k (P.step2U 1 x) := by
  simp [kapU]

theorem continuous_kapU (k : ℝ) (i : Fin 2) : Continuous (P.kapU k i) := by
  have h1 := P.continuous_step2U 1
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, kapU_zero]
    exact P.continuous_step2U 0
  · have e : P.kapU k 1 = fun x => k * kapG k (P.step2U 1 x) := funext (P.kapU_one k)
    simp only [Fin.mk_one, Fin.isValue, e, kapG]
    exact continuous_const.mul ((h1.div_const k).min (continuous_const.sub
      (continuous_const.mul (continuous_const.sub h1))))

theorem kapU_le_iff {k : ℝ} (hk0 : 0 < k) (i : Fin 2) (x y : X) :
    P.kapU k i x ≤ P.kapU k i y ↔ P.step2Problem.u i x ≤ P.step2Problem.u i y := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, kapU_zero, step2Problem_u]
  · simp only [Fin.mk_one, Fin.isValue, kapU_one, step2Problem_u]
    rw [mul_le_mul_iff_of_pos_left hk0]
    exact (kapG_strictMono hk0).le_iff_le

theorem kapU_convex {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x y : X) (p : unitInterval) :
    ∃ z, ∀ i, P.kapU k i z = p * P.kapU k i x + (1 - p) * P.kapU k i y := by
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hq : (0 : ℝ) ≤ 1 - p := by linarith
  set a := (p : ℝ) * P.step2U 0 x + (1 - p) * P.step2U 0 y with ha
  set c := (p : ℝ) * kapG k (P.step2U 1 x) + (1 - p) * kapG k (P.step2U 1 y) with hc
  have hx := P.step2U_sum_le x
  have hy := P.step2U_sum_le y
  have hgx := kapG_nonneg hk0 hk1 (P.step2U_nonneg 1 x)
  have hgy := kapG_nonneg hk0 hk1 (P.step2U_nonneg 1 y)
  have ha0 : 0 ≤ a := add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 0 x))
    (mul_nonneg hq (P.step2U_nonneg 0 y))
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hp0 hgx) (mul_nonneg hq hgy)
  have hcle : c ≤ kapG k (2 - a) := by
    refine (kapG_concave hk0 hp0 hp1 _ _).trans ((kapG_strictMono hk0).monotone ?_)
    nlinarith [mul_le_mul_of_nonneg_left hx hp0, mul_le_mul_of_nonneg_left hy hq]
  have hhle : kapH k c ≤ 2 - a := by
    have := (kapH_strictMono hk0).monotone hcle
    rwa [kapH_kapG hk0] at this
  obtain ⟨z, hz0, hz1⟩ := P.step2U_surj ha0 (kapH_nonneg k hk0 hc0) (by linarith)
  refine ⟨z, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, kapU_zero, hz0, ha]
  · simp only [Fin.mk_one, Fin.isValue, kapU_one, hz1, kapG_kapH hk0, hc]
    ring

/-- The modified problem `⟨X, D, ≿'₁, ≿''₂⟩` with `u''₂ = κ g_κ(u'₂)` (`0 < κ < 1`): a
bargaining problem (convexity from the concavity of `g_κ`). -/
noncomputable def kapProblem {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : BargainingProblem X :=
  P.step2Problem.ofOrderEquiv (P.kapU k) (P.continuous_kapU k) (P.kapU_le_iff hk0)
    (P.kapU_convex hk0 hk1)

theorem kapProblem_u {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (P.kapProblem hk0 hk1).u = P.kapU k :=
  rfl

theorem kapProblem_D {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : (P.kapProblem hk0 hk1).D = P.D :=
  rfl

theorem step2U_eq_of {x y : X} (h0 : P.step2U 0 x = P.step2U 0 y)
    (h1 : P.step2U 1 x = P.step2U 1 y) : y = x :=
  P.step2Problem.nonredundant x y (Fin.forall_fin_two.2 ⟨h0, h1⟩)

theorem kapSwap_exists {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : X) :
    ∃ y, P.step2U 0 y = kapG k (P.step2U 1 x) ∧ P.step2U 1 y = kapH k (P.step2U 0 x) := by
  refine P.step2U_surj (kapG_nonneg hk0 hk1 (P.step2U_nonneg 1 x))
    (kapH_nonneg k hk0 (P.step2U_nonneg 0 x)) ?_
  have hs := P.step2U_sum_le x
  have h := (kapG_strictMono hk0).monotone (by linarith : P.step2U 1 x ≤ 2 - P.step2U 0 x)
  rw [kapG_two_sub] at h
  linarith

/-- The symmetry function of the modified problem: an agreement with `(u'₁, u'₂) = (a, b)` is
sent to one with `(u'₁, u'₂) = (g_κ(b), h_κ(a))`. -/
noncomputable def kapSwap {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : X) : X :=
  (P.kapSwap_exists hk0 hk1 x).choose

theorem kapSwap_spec {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : X) :
    P.step2U 0 (P.kapSwap hk0 hk1 x) = kapG k (P.step2U 1 x) ∧
      P.step2U 1 (P.kapSwap hk0 hk1 x) = kapH k (P.step2U 0 x) :=
  (P.kapSwap_exists hk0 hk1 x).choose_spec

/-- The modified problem is symmetric (with a symmetry function that is not the utility swap
of `⟨X, D, ≿'₁, ≿'₂⟩`). -/
theorem kapSwap_isSymmetryFunction {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsSymmetryFunction (P.kapProblem hk0 hk1) (P.kapSwap hk0 hk1) := by
  set ψ := P.kapSwap hk0 hk1
  have hinv : ∀ x, ψ (ψ x) = x := fun x => by
    refine P.step2U_eq_of ?_ ?_
    · rw [(P.kapSwap_spec hk0 hk1 _).1, (P.kapSwap_spec hk0 hk1 x).2, kapG_kapH hk0]
    · rw [(P.kapSwap_spec hk0 hk1 _).2, (P.kapSwap_spec hk0 hk1 x).1, kapH_kapG hk0]
  have hu10 : ∀ x, P.kapU k 1 (ψ x) = k * P.kapU k 0 x := fun x => by
    rw [kapU_one, (P.kapSwap_spec hk0 hk1 x).2, kapG_kapH hk0, kapU_zero]
  have hu01 : ∀ x, P.kapU k 0 (ψ x) = k⁻¹ * P.kapU k 1 x := fun x => by
    rw [kapU_one, kapU_zero, (P.kapSwap_spec hk0 hk1 x).1, ← mul_assoc,
      inv_mul_cancel₀ hk0.ne', one_mul]
  refine ⟨?_, fun x y => ⟨fun h => h ▸ hinv x, fun h => h ▸ hinv y⟩, fun i j hji L M => ?_⟩
  · refine P.step2U_eq_of ?_ ?_
    · change P.step2U 0 P.D = P.step2U 0 (ψ P.D)
      rw [(P.kapSwap_spec hk0 hk1 _).1, P.step2U_D, P.step2U_D, kapG_zero hk0 hk1]
    · change P.step2U 1 P.D = P.step2U 1 (ψ P.D)
      rw [(P.kapSwap_spec hk0 hk1 _).2, P.step2U_D, P.step2U_D, kapH_zero hk0 hk1]
  · simp only [pref_iff, Lottery2.eu_map, kapProblem_u]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · have e : P.kapU k 1 ∘ ψ = fun x => k * P.kapU k 0 x := funext hu10
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e, eu_const_mul]
      exact (mul_le_mul_iff_of_pos_left hk0).symm
    · have e : P.kapU k 0 ∘ ψ = fun x => k⁻¹ * P.kapU k 1 x := funext hu01
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e, eu_const_mul]
      exact (mul_le_mul_iff_of_pos_left (inv_pos.2 hk0)).symm
    · exact absurd rfl hji

/-- The modified problem is an IIA modification of `⟨X, D, ≿'₁, ≿'₂⟩` for player 2 at any `z`
whose utility `u'₂(z) = t` lies in the linear range of `g_κ` (`t (1 + κ) ≤ 2κ`). -/
theorem kap_isIIAModification {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : X)
    (hz : P.step2U 1 z * (1 + k) ≤ 2 * k) :
    IsIIAModification P.step2Problem (P.kapProblem hk0 hk1) 1 z := by
  have hz0 := P.step2U_nonneg 1 z
  have hgz : k * kapG k (P.step2U 1 z) = P.step2U 1 z := by
    rw [kapG_of_le hk0 hk1 hz]
    field_simp
  have hD1 : P.kapU k 1 P.D = 0 := by
    rw [kapU_one, P.step2U_D, kapG_zero hk0 hk1, mul_zero]
  have hRD : P.step2Problem.D = P.D := rfl
  refine ⟨rfl, fun j hj L M => ?_, fun x y => ?_, fun x p hx hind => ?_, fun x p hx hind => ?_⟩
  · have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    subst hj0
    simp only [pref_iff, kapProblem_u, kapU_zero]
    rfl
  · simp only [pref_iff, eu_sure, kapProblem_u]
    exact P.kapU_le_iff hk0 1 y x
  · rw [indiff_iff, eu_pD, eu_sure] at hind
    simp only [step2Problem_u, hRD, P.step2U_D, mul_zero, add_zero] at hind
    simp only [pref_iff, eu_sure, kapProblem_u]
    rw [show P.step2Problem.pD p x = mix p x P.D from rfl, eu_mix, hD1, kapU_one, kapU_one, hgz,
      mul_zero, add_zero, ← hind]
    exact mul_le_mul_of_nonneg_left (kapG_le hk0 _) (unitInterval.nonneg p)
  · rw [indiff_iff, eu_pD, eu_sure] at hind
    simp only [step2Problem_u, hRD, P.step2U_D, mul_zero, add_zero] at hind
    have hp0 := unitInterval.nonneg p
    have hp1 := unitInterval.le_one p
    simp only [indiff_iff, eu_sure, kapProblem_u]
    rw [show P.step2Problem.pD p z = mix p z P.D from rfl, eu_mix, hD1, kapU_one, kapU_one, hgz,
      mul_zero, add_zero, hind, kapG_of_le hk0 hk1 (by nlinarith)]
    field_simp

end BargainingProblem

/-- With SYM, IIA and strict individual rationality, the solution of the problem
`⟨X, D, ≿'₁, ≿'₂⟩` of Proposition 307.2, Step 2 is `x*` (PAR is not used). -/
theorem step2Problem_eq_of_strictIR {F : BargainingSolution.{u}} (hSYM : SatisfiesSYM F)
    (hIIA : SatisfiesIIA F) (hIR : SatisfiesStrictIR F) (X : Type u) [TopologicalSpace X]
    (P : BargainingProblem X) : F X P.step2Problem = P.nashSolution := by
  set R := P.step2Problem
  set z := F X R with hzdef
  have hfix : P.step2Swap z = z := hSYM X R _ (claim_15_3_g P).1
  have ht : P.step2U 0 z = P.step2U 1 z := by
    have := (P.step2Swap_spec z).1
    rwa [hfix] at this
  have htpos : 0 < P.step2U 1 z := by
    have h := hIR X R 1
    rw [BargainingProblem.strict_iff, eu_sure, eu_sure] at h
    change P.step2U 1 P.D < P.step2U 1 z at h
    rwa [P.step2U_D] at h
  have hsum := P.step2U_sum_le z
  set t := P.step2U 1 z with htdef
  have hle : t ≤ 1 := by linarith
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    set k := (1 + t) / 2 with hkdef
    have hk0 : 0 < k := by linarith
    have hk1 : k < 1 := by linarith
    have hz : P.step2U 1 z * (1 + k) ≤ 2 * k := by
      rw [← htdef, hkdef]
      nlinarith
    set S := P.kapProblem hk0 hk1
    have hFS : F X R = F X S := hIIA X R S 1 (P.kap_isIIAModification hk0 hk1 z hz)
    have hψ := hSYM X S _ (P.kapSwap_isSymmetryFunction hk0 hk1)
    rw [← hFS] at hψ
    have h0 := (P.kapSwap_spec hk0 hk1 z).1
    rw [hψ, ht, kapG_of_le hk0 hk1 hz] at h0
    have h1 : t < t / k := by
      rw [lt_div_iff₀ hk0]
      nlinarith
    rw [← htdef] at h0
    linarith
  · refine (P.step2U_eq_of ?_ ?_).symm
    · rw [P.step2U_nash, ht, heq]
    · rw [P.step2U_nash, ← htdef, heq]

/-- **Roth's theorem in O&R's model** (O&R, §15.3.3, p. 309; Roth 1977 is `claim_15_3_j` in
Nash's model). The Nash solution is the only bargaining solution satisfying SYM, IIA and strict
individual rationality (covariance is built into Definition 301.1; PAR is not needed). -/
theorem strictIR_characterization (F : BargainingSolution.{u}) :
    (SatisfiesSYM F ∧ SatisfiesIIA F ∧ SatisfiesStrictIR F) ↔
      ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
        F X P = nashBargainingSolution X P := by
  constructor
  · rintro ⟨hSYM, hIIA, hIR⟩ X _ P
    have hFQ := step2Problem_eq_of_strictIR hSYM hIIA hIR X P
    have hh := claim_15_3_h P
    have e1 : F X P.step2Problem = F X P.step2Mid :=
      hIIA X _ _ 0 (by rw [hFQ]; exact hh.2.1)
    have e2 : F X P.step2Mid = F X P := hIIA X _ _ 1 (by rw [← e1, hFQ]; exact hh.2.2)
    rw [← e2, ← e1, hFQ]
    rfl
  · intro h
    have hF : F = nashBargainingSolution :=
      funext fun X => funext fun _ => funext fun P => h X P
    subst hF
    exact ⟨lemma_306_1, lemma_307_1, nashBargainingSolution_strictIR⟩

/-- **Exercise 309.2(i), printed claim refuted** (O&R, p. 309). The book asks to show that some
solution different from the Nash solution satisfies SYM, IIA and strict individual
rationality. There is none: these three axioms characterise the Nash solution
(`strictIR_characterization`). -/
theorem exercise_309_2_printed_false :
    ¬ ∃ F : BargainingSolution.{u}, SatisfiesSYM F ∧ SatisfiesIIA F ∧ SatisfiesStrictIR F ∧
      F ≠ nashBargainingSolution.{u} := by
  rintro ⟨F, hSYM, hIIA, hIR, hne⟩
  have h := (strictIR_characterization F).1 ⟨hSYM, hIIA, hIR⟩
  exact hne (funext fun X => funext fun _ => funext fun P => h X P)

/-- **Exercise 309.2(i), corrected** (O&R, p. 309). Dropping strictness, there is a solution
different from the Nash solution satisfying SYM, IIA and (weak) individual rationality
`F(X, D, ≿₁, ≿₂) ≿ᵢ D`: the solution `F ≡ D` of `claim_15_3_i`; and every solution satisfying
SYM, IIA and strict individual rationality is the Nash solution. -/
theorem exercise_309_2 :
    (SatisfiesSYM disagreementSolution.{0} ∧ SatisfiesIIA disagreementSolution.{0} ∧
      (∀ (X : Type) [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2),
        P.Pref i (sure (disagreementSolution X P)) (sure P.D)) ∧
      disagreementSolution.{0} ≠ nashBargainingSolution.{0}) ∧
    ∀ F : BargainingSolution.{u}, SatisfiesSYM F → SatisfiesIIA F → SatisfiesStrictIR F →
      F = nashBargainingSolution.{u} := by
  refine ⟨⟨claim_15_3_i.1, claim_15_3_i.2.1, fun X _ P i => le_rfl, claim_15_3_i.2.2.2⟩,
    fun F hSYM hIIA hIR => ?_⟩
  have h := (strictIR_characterization F).1 ⟨hSYM, hIIA, hIR⟩
  exact funext fun X => funext fun _ => funext fun P => h X P

end OR.NashSolution
