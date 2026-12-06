/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.Axioms
import MWGWelfareBargaining.NashSolution
import Mathlib.Analysis.Convex.Topology

/-!
# Nash's `⟨U, d⟩` model and Exercise 309.1 (O&R, §15.3.2, pp. 308–309)

Nash's model (p. 308): a bargaining problem is a pair `⟨U, d⟩` with `U ⊆ ℝ²` compact and convex
and `d ∈ U`; a bargaining solution assigns a point of `U` to every problem.

* `NashProblem`: the pair `⟨U, d⟩`. **Book gap E11**: the book omits non-degeneracy; without a
  point `v ∈ U` with `v ≫ d` the maximiser of the product is not unique
  (`nashModel_degenerate`), so it is added (it holds for every problem coming from Definition
  300.1, `claim_15_1_f`; `BargainingProblem.toNashProblem`).
* Weighted Nash points `IsWPoint w P v` (`v` maximises `∏ (vᵢ − dᵢ)^{wᵢ}` over `U ∩ {v ≥ d}`)
  exist and are unique (`exists_isWPoint`, `isWPoint_unique`). Both are obtained from MWG 22
  (`MWG.WelfareBargaining.exists_nashPoint`, `nashPoint_unique`) through the comprehensive hull
  `P.hull = U + ℝ²₋` (a problem in MWG's sense: closed, convex, comprehensive, `d` interior);
  the bridges are `isWPoint_of_isNashPoint` and `isNashPoint_of_isWPoint`.
* The Nash solution of the model `nashPt` and the analogs of the axioms: `NMPareto` (PAR, strong
  Pareto), `NMSymmetric` (SYM), `NMCovariant` (covariance with positive affine transformations),
  `NMIIA` (IIA). **Exercise 309.1**: the Nash solution satisfies them
  (`exercise_309_1_a`) and is the only bargaining solution that does (`exercise_309_1_b`,
  proved here "following the line of the proof of Proposition 307.2": normalise to `d = 0`,
  `nashPt = (1, 1)`, compare with the symmetric compact problem
  `{w₀ + w₁ ≤ 2, wᵢ ≥ −M}`, use PAR and SYM there, covariance and IIA back; the common core is
  `nm_eq_nashPt_of_symBox`); `exercise_309_1`.
* Roth's (1977) theorem cited on p. 309 (`claim_15_3_j`): in Nash's model SYM, covariance, IIA
  and strict individual rationality already characterise the Nash solution (the same proof,
  with `f(symBox) = (s, s)`, `s > 0`, rescaled to `(1, 1)` by covariance).
* **Correction**: the book describes the solution as "the pair in `U` for which
  `(v₁ − d₁)(v₂ − d₂)` is highest"; in Nash's model `U` may contain points below `d` in both
  coordinates, where this product is large. The solution maximises the product over
  `U ∩ {v ≥ d}`; `exercise_309_1_printed_false` gives a problem where the unrestricted
  maximiser is not the solution.
* The bridge from O&R's model: the utility pair of the Nash solution of `⟨X, D, ≿₁, ≿₂⟩` is the
  Nash solution of `⟨U, d⟩` (`uvec_nashSolution`).
-/

namespace OR.NashSolution

universe u

/-! ### Nash's model -/

/-- **Nash's model** (O&R, p. 308). A bargaining problem `⟨U, d⟩`: `U ⊆ ℝ²` compact and convex,
`d ∈ U`, and (book gap E11) some `v ∈ U` with `v ≫ d`. -/
structure NashProblem where
  /-- The set of pairs of payoffs to agreements. -/
  U : Set (Fin 2 → ℝ)
  /-- The pair of payoffs in the event of disagreement. -/
  d : Fin 2 → ℝ
  /-- `U` is compact. -/
  compact : IsCompact U
  /-- `U` is convex. -/
  convex : Convex ℝ U
  /-- `d ∈ U`. -/
  d_mem : d ∈ U
  /-- Non-degeneracy (added, book gap E11). -/
  nondeg : ∃ v ∈ U, ∀ i, d i < v i

/-- The weighted product `(v₀ − d₀)^{w₀} (v₁ − d₁)^{w₁}` (real powers). -/
noncomputable def wprod (w d v : Fin 2 → ℝ) : ℝ :=
  (v 0 - d 0) ^ w 0 * (v 1 - d 1) ^ w 1

theorem wprod_one (d v : Fin 2 → ℝ) : wprod (fun _ => 1) d v = (v 0 - d 0) * (v 1 - d 1) := by
  simp [wprod]

theorem wprod_pos {w d v : Fin 2 → ℝ} (h : ∀ i, d i < v i) : 0 < wprod w d v :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.2 (h 0)) _) (Real.rpow_pos_of_pos (sub_pos.2 (h 1)) _)

theorem wprod_nonneg (w : Fin 2 → ℝ) {d v : Fin 2 → ℝ} (h : d ≤ v) : 0 ≤ wprod w d v :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 (h 0)) _) (Real.rpow_nonneg (sub_nonneg.2 (h 1)) _)

/-- At a point `v ≥ d` with `vᵢ = dᵢ` for some `i` the weighted product vanishes. -/
theorem wprod_eq_zero {w d v : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {i : Fin 2} (hi : v i = d i) :
    wprod w d v = 0 := by
  unfold wprod
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hi
    rw [hi, sub_self, Real.zero_rpow (hw 0).ne', zero_mul]
  · simp only [Fin.mk_one, Fin.isValue] at hi
    rw [hi, sub_self, Real.zero_rpow (hw 1).ne', mul_zero]

/-- The weighted product is monotone above `d`. -/
theorem wprod_le_wprod {w d v v' : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (hd : d ≤ v) (h : v ≤ v') :
    wprod w d v ≤ wprod w d v' :=
  mul_le_mul (Real.rpow_le_rpow (sub_nonneg.2 (hd 0)) (by linarith [h 0]) (hw 0).le)
    (Real.rpow_le_rpow (sub_nonneg.2 (hd 1)) (by linarith [h 1]) (hw 1).le)
    (Real.rpow_nonneg (sub_nonneg.2 (hd 1)) _)
    (Real.rpow_nonneg (by linarith [hd 0, h 0]) _)

/-- The logarithm of the weighted product is MWG's weighted Nash objective. -/
theorem log_wprod {w d v : Fin 2 → ℝ} (h : ∀ i, d i < v i) :
    Real.log (wprod w d v) = MWG.WelfareBargaining.nashObj w d v := by
  have h0 := sub_pos.2 (h 0)
  have h1 := sub_pos.2 (h 1)
  rw [wprod, Real.log_mul (Real.rpow_pos_of_pos h0 _).ne' (Real.rpow_pos_of_pos h1 _).ne',
    Real.log_rpow h0, Real.log_rpow h1, MWG.WelfareBargaining.nashObj, Fin.sum_univ_two]

/-- `v` is a weighted Nash point of `⟨U, d⟩` with weights `w`: it lies in `U ∩ {v ≥ d}` and
maximises the weighted product `∏ (vᵢ − dᵢ)^{wᵢ}` there. -/
def IsWPoint (w : Fin 2 → ℝ) (P : NashProblem) (v : Fin 2 → ℝ) : Prop :=
  v ∈ P.U ∧ P.d ≤ v ∧ ∀ u ∈ P.U, P.d ≤ u → wprod w P.d u ≤ wprod w P.d v

namespace NashProblem

variable (P : NashProblem)

open scoped Pointwise in
/-- The comprehensive hull `U + ℝ²₋ = {w : w ≤ v for some v ∈ U}` of `U`, with threat point
`d`: a bargaining problem in the sense of MWG 22 (closed, convex, comprehensive, `d` interior,
bounded above `d`). -/
noncomputable def hull : MWG.WelfareBargaining.BargainingProblem (Fin 2) where
  U := P.U + Set.Iic 0
  d := P.d
  convex := P.convex.add (convex_Iic 0)
  closed := isClosed_Iic.add_left_of_isCompact P.compact
  comprehensive := by
    rintro _ ⟨v, hv, n, hn, rfl⟩ w hw
    refine ⟨v, hv, w - v, fun i => ?_, by simp⟩
    have h1 := hw i
    have h2 : n i ≤ 0 := hn i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 ⊢
    linarith
  interior_d := by
    obtain ⟨y, hy, hdy⟩ := P.nondeg
    refine mem_interior.2 ⟨Set.univ.pi fun i => Set.Iio (y i), fun w hw => ?_,
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio, fun i _ => hdy i⟩
    refine ⟨y, hy, w - y, fun i => ?_, by simp⟩
    have := hw i (Set.mem_univ i)
    simp only [Set.mem_Iio] at this
    simp only [Pi.sub_apply, Pi.zero_apply]
    linarith
  bdd := by
    obtain ⟨m, hm, hmax⟩ := P.compact.exists_isMaxOn ⟨P.d, P.d_mem⟩
      (((continuous_apply 0).max (continuous_apply 1)).continuousOn
        (f := fun v : Fin 2 → ℝ => max (v 0) (v 1)))
    refine ⟨max (m 0) (m 1), ?_⟩
    rintro _ ⟨v, hv, n, hn, rfl⟩ - i
    have h1 : max (v 0) (v 1) ≤ max (m 0) (m 1) := hmax hv
    have h2 : n i ≤ 0 := hn i
    have h3 : v i ≤ max (v 0) (v 1) := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [Pi.add_apply]
    linarith

theorem hull_d : P.hull.d = P.d :=
  rfl

open scoped Pointwise in
theorem mem_hull_iff (w : Fin 2 → ℝ) : w ∈ P.hull.U ↔ ∃ v ∈ P.U, w ≤ v := by
  constructor
  · rintro ⟨v, hv, n, hn, rfl⟩
    refine ⟨v, hv, fun i => ?_⟩
    have h2 : n i ≤ 0 := hn i
    simp only [Pi.add_apply]
    linarith
  · rintro ⟨v, hv, hwv⟩
    refine ⟨v, hv, w - v, fun i => ?_, by simp⟩
    have := hwv i
    simp only [Pi.sub_apply, Pi.zero_apply]
    linarith

theorem subset_hull : P.U ⊆ P.hull.U := fun v hv => (P.mem_hull_iff v).2 ⟨v, hv, le_rfl⟩

end NashProblem

/-- **Bridge** (MWG 22 → Nash's model). A weighted Nash point of the hull (MWG's `IsNashPoint`)
lies in `U` and is a weighted Nash point of `⟨U, d⟩`. -/
theorem isWPoint_of_isNashPoint {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v : Fin 2 → ℝ} (h : MWG.WelfareBargaining.IsNashPoint w P.hull v) : IsWPoint w P v := by
  obtain ⟨u, hu, hvu⟩ := (P.mem_hull_iff v).1 h.1
  have heq : u = v := MWG.WelfareBargaining.nashPoint_strong_pareto hw h (P.subset_hull hu) hvu
  have hdv : ∀ i, P.d i < v i := h.2.1
  refine ⟨heq ▸ hu, fun i => (hdv i).le, fun y hy hdy => ?_⟩
  by_cases hstrict : ∀ i, P.d i < y i
  · have hle := h.2.2 y (P.subset_hull hy) hstrict
    change MWG.WelfareBargaining.nashObj w P.d y ≤ MWG.WelfareBargaining.nashObj w P.d v at hle
    rw [← log_wprod hstrict, ← log_wprod hdv] at hle
    exact (Real.log_le_log_iff (wprod_pos hstrict) (wprod_pos hdv)).1 hle
  · push Not at hstrict
    obtain ⟨i, hi⟩ := hstrict
    rw [wprod_eq_zero hw (le_antisymm hi (hdy i))]
    exact (wprod_pos hdv).le

/-- **Bridge** (Nash's model → MWG 22). A weighted Nash point of `⟨U, d⟩` is MWG's weighted Nash
point of the hull. -/
theorem isNashPoint_of_isWPoint {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v : Fin 2 → ℝ} (h : IsWPoint w P v) : MWG.WelfareBargaining.IsNashPoint w P.hull v := by
  obtain ⟨y, hy, hdy⟩ := P.nondeg
  have hpos : 0 < wprod w P.d v := lt_of_lt_of_le (wprod_pos hdy) (h.2.2 y hy fun i => (hdy i).le)
  have hdv : ∀ i, P.d i < v i := by
    intro i
    by_contra hn
    rw [wprod_eq_zero hw (le_antisymm (not_lt.1 hn) (h.2.1 i))] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨P.subset_hull h.1, hdv, fun u hu hdu' => ?_⟩
  have hdu : ∀ i, P.d i < u i := hdu'
  obtain ⟨u', hu', huu'⟩ := (P.mem_hull_iff u).1 hu
  change MWG.WelfareBargaining.nashObj w P.d u ≤ MWG.WelfareBargaining.nashObj w P.d v
  rw [← log_wprod hdu, ← log_wprod hdv]
  refine Real.log_le_log (wprod_pos hdu) ?_
  exact (wprod_le_wprod hw (fun i => (hdu i).le) huu').trans
    (h.2.2 u' hu' fun i => (hdu i).le.trans (huu' i))

/-- Existence of weighted Nash points (through MWG's `exists_nashPoint` on the hull). -/
theorem exists_isWPoint {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (P : NashProblem) :
    ∃ v, IsWPoint w P v := by
  obtain ⟨v, hv⟩ := MWG.WelfareBargaining.exists_nashPoint hw P.hull
  exact ⟨v, isWPoint_of_isNashPoint hw hv⟩

/-- Uniqueness of weighted Nash points (through MWG's `nashPoint_unique` on the hull). -/
theorem isWPoint_unique {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v v' : Fin 2 → ℝ} (h : IsWPoint w P v) (h' : IsWPoint w P v') : v = v' :=
  MWG.WelfareBargaining.nashPoint_unique hw (isNashPoint_of_isWPoint hw h)
    (isNashPoint_of_isWPoint hw h')

/-- A weighted Nash point is strictly above `d`. -/
theorem IsWPoint.d_lt {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v : Fin 2 → ℝ} (h : IsWPoint w P v) (i : Fin 2) : P.d i < v i :=
  (isNashPoint_of_isWPoint hw h).2.1 i

/-- The weighted Nash point of `⟨U, d⟩` (weights `w`). -/
noncomputable def wPoint (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (P : NashProblem) : Fin 2 → ℝ :=
  (exists_isWPoint hw P).choose

theorem wPoint_spec {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (P : NashProblem) :
    IsWPoint w P (wPoint w hw P) :=
  (exists_isWPoint hw P).choose_spec

theorem wPoint_eq {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem} {v : Fin 2 → ℝ}
    (h : IsWPoint w P v) : wPoint w hw P = v :=
  isWPoint_unique hw (wPoint_spec hw P) h

/-! ### The Nash solution of the model -/

/-- `v` is the Nash solution of `⟨U, d⟩`: it maximises `(v₁ − d₁)(v₂ − d₂)` over `U ∩ {v ≥ d}`. -/
def IsNashPt (P : NashProblem) (v : Fin 2 → ℝ) : Prop :=
  IsWPoint (fun _ => 1) P v

theorem isNashPt_iff (P : NashProblem) (v : Fin 2 → ℝ) :
    IsNashPt P v ↔ v ∈ P.U ∧ P.d ≤ v ∧ ∀ u ∈ P.U, P.d ≤ u →
      (u 0 - P.d 0) * (u 1 - P.d 1) ≤ (v 0 - P.d 0) * (v 1 - P.d 1) := by
  simp only [IsNashPt, IsWPoint, wprod_one]

/-- **Nash's solution** of `⟨U, d⟩` (O&R, p. 309). -/
noncomputable def nashPt (P : NashProblem) : Fin 2 → ℝ :=
  wPoint (fun _ => 1) (fun _ => one_pos) P

theorem nashPt_spec (P : NashProblem) : IsNashPt P (nashPt P) :=
  wPoint_spec _ P

theorem nashPt_eq {P : NashProblem} {v : Fin 2 → ℝ} (h : IsNashPt P v) : nashPt P = v :=
  wPoint_eq _ h

theorem nashPt_d_lt (P : NashProblem) (i : Fin 2) : P.d i < nashPt P i :=
  (nashPt_spec P).d_lt (fun _ => one_pos) i

/-- The problem `⟨U', d'⟩` with `U' = {(aᵢ vᵢ + bᵢ)ᵢ : v ∈ U}`, `d'ᵢ = aᵢ dᵢ + bᵢ` (`aᵢ > 0`). -/
def NashProblem.affine (P : NashProblem) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
    NashProblem where
  U := (fun v i => a i * v i + b i) '' P.U
  d := fun i => a i * P.d i + b i
  compact := P.compact.image (continuous_pi fun i =>
    (continuous_const.mul (continuous_apply i)).add continuous_const)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    refine ⟨s • x + t • y, P.convex hx hy hs ht hst, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-b i) * hst
  d_mem := ⟨P.d, P.d_mem, rfl⟩
  nondeg := by
    obtain ⟨v, hv, hdv⟩ := P.nondeg
    refine ⟨_, ⟨v, hv, rfl⟩, fun i => ?_⟩
    have := mul_lt_mul_of_pos_left (hdv i) (ha i)
    simp only
    linarith

/-- The Nash solution is covariant with positive affine transformations (as a point). -/
theorem isNashPt_affine {P : NashProblem} {v : Fin 2 → ℝ} (h : IsNashPt P v) (a b : Fin 2 → ℝ)
    (ha : ∀ i, 0 < a i) : IsNashPt (P.affine a b ha) (fun i => a i * v i + b i) := by
  rw [isNashPt_iff] at h ⊢
  obtain ⟨hv, hdv, hmax⟩ := h
  refine ⟨⟨v, hv, rfl⟩, fun i => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hdv i) (ha i).le
    change a i * P.d i + b i ≤ a i * v i + b i
    linarith
  · rintro _ ⟨u, hu, rfl⟩ hdu
    have hdu' : P.d ≤ u := fun i => by
      have h1 : a i * P.d i + b i ≤ a i * u i + b i := hdu i
      exact le_of_mul_le_mul_left (by linarith) (ha i)
    have hm := hmax u hu hdu'
    change (a 0 * u 0 + b 0 - (a 0 * P.d 0 + b 0)) * (a 1 * u 1 + b 1 - (a 1 * P.d 1 + b 1)) ≤
      (a 0 * v 0 + b 0 - (a 0 * P.d 0 + b 0)) * (a 1 * v 1 + b 1 - (a 1 * P.d 1 + b 1))
    have e1 : ∀ w : Fin 2 → ℝ, (a 0 * w 0 + b 0 - (a 0 * P.d 0 + b 0)) *
        (a 1 * w 1 + b 1 - (a 1 * P.d 1 + b 1)) =
        (a 0 * a 1) * ((w 0 - P.d 0) * (w 1 - P.d 1)) := fun w => by ring
    rw [e1, e1]
    exact mul_le_mul_of_nonneg_left hm (mul_pos (ha 0) (ha 1)).le

/-! ### The axioms of Exercise 309.1 -/

/-- A bargaining solution in Nash's model assigns to every problem a point of `U` (O&R,
p. 308). -/
def IsNMSolution (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P, f P ∈ P.U

/-- The analog of **PAR**: no `v ∈ U` with `v ≥ f(U, d)` and `v ≠ f(U, d)`. -/
def NMPareto (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P, ¬ ∃ v ∈ P.U, (∀ i, f P i ≤ v i) ∧ ∃ i, f P i < v i

/-- The analog of **SYM**: if `U` is symmetric (`(v₁, v₂) ∈ U ⇒ (v₂, v₁) ∈ U`) and `d₁ = d₂`
then `f₁(U, d) = f₂(U, d)`. -/
def NMSymmetric (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P : NashProblem, (∀ v ∈ P.U, ![v 1, v 0] ∈ P.U) → P.d 0 = P.d 1 → f P 0 = f P 1

/-- **Covariance with positive affine transformations** (O&R, p. 309):
`fᵢ(U', d') = αᵢ fᵢ(U, d) + βᵢ`. -/
def NMCovariant (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ (P : NashProblem) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i),
    f (P.affine a b ha) = fun i => a i * f P i + b i

/-- **Independence of irrelevant alternatives** in Nash's model (O&R, p. 309): if `U ⊆ U'` and
`f(U', d) ∈ U` then `f(U', d) = f(U, d)`. -/
def NMIIA (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P P' : NashProblem, P.U ⊆ P'.U → P.d = P'.d → f P' ∈ P.U → f P' = f P

theorem nashPt_isNMSolution : IsNMSolution nashPt :=
  fun P => (nashPt_spec P).1

theorem nashPt_pareto : NMPareto nashPt := by
  rintro P ⟨v, hv, hle, i, hi⟩
  have hn := (isNashPt_iff P _).1 (nashPt_spec P)
  have h0 := nashPt_d_lt P 0
  have h1 := nashPt_d_lt P 1
  have hm := hn.2.2 v hv fun k => (nashPt_d_lt P k).le.trans (hle k)
  have hl0 := hle 0
  have hl1 := hle 1
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hi
    nlinarith [mul_lt_mul_of_pos_right (sub_lt_sub_right hi (P.d 0)) (sub_pos.2 h1)]
  · simp only [Fin.mk_one, Fin.isValue] at hi
    nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hi (P.d 1)) (sub_pos.2 h0)]

theorem nashPt_symmetric : NMSymmetric nashPt := by
  intro P hsym hd
  have hn := (isNashPt_iff P _).1 (nashPt_spec P)
  set n := nashPt P
  have hn' : IsNashPt P ![n 1, n 0] := by
    rw [isNashPt_iff]
    refine ⟨hsym n hn.1, fun i => ?_, fun u hu hdu => ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [hd]
        exact hn.2.1 1
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← hd]
        exact hn.2.1 0
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have := hn.2.2 u hu hdu
      rw [hd] at this ⊢
      linarith
  have := congrFun (nashPt_eq hn') 0
  simpa using this

theorem nashPt_covariant : NMCovariant nashPt :=
  fun _ a b ha => nashPt_eq (isNashPt_affine (nashPt_spec _) a b ha)

theorem nashPt_IIA : NMIIA nashPt := by
  intro P P' hsub hd hmem
  have hn := (isNashPt_iff P' _).1 (nashPt_spec P')
  refine (nashPt_eq ((isNashPt_iff P _).2 ⟨hmem, hd ▸ hn.2.1, fun u hu hdu => ?_⟩)).symm
  rw [hd] at hdu ⊢
  exact hn.2.2 u (hsub hu) hdu

/-- **Exercise 309.1** (O&R, p. 309), existence half: the Nash solution of Nash's model is a
bargaining solution satisfying the analogs of PAR and SYM, covariance with positive affine
transformations, and IIA. -/
theorem exercise_309_1_a :
    IsNMSolution nashPt ∧ NMPareto nashPt ∧ NMSymmetric nashPt ∧ NMCovariant nashPt ∧
      NMIIA nashPt :=
  ⟨nashPt_isNMSolution, nashPt_pareto, nashPt_symmetric, nashPt_covariant, nashPt_IIA⟩

/-! ### Uniqueness (Exercise 309.1, following Proposition 307.2) -/

/-- The symmetric compact problem `{w : w₀ + w₁ ≤ 2, w₀ ≥ c, w₁ ≥ c}` with `d = 0` (`c ≤ 0`),
which replaces the triangle of Proposition 307.2 (in Nash's model `U` may contain points below
`d`). -/
def symBox (c : ℝ) (hc : c ≤ 0) : NashProblem where
  U := {w | w 0 + w 1 ≤ 2 ∧ c ≤ w 0 ∧ c ≤ w 1}
  d := 0
  compact := by
    have hcl : IsClosed {w : Fin 2 → ℝ | w 0 + w 1 ≤ 2 ∧ c ≤ w 0 ∧ c ≤ w 1} :=
      (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
        ((isClosed_le continuous_const (continuous_apply 0)).inter
          (isClosed_le continuous_const (continuous_apply 1)))
    refine (isCompact_Icc (a := fun _ => c) (b := fun _ => 2 - c)).of_isClosed_subset hcl ?_
    rintro w ⟨h2, h0, h1⟩
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simp <;> linarith
  convex := by
    rintro x ⟨x2, x0, x1⟩ y ⟨y2, y0, y1⟩ s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left x2 hs, mul_le_mul_of_nonneg_left y2 ht]
    · nlinarith [mul_le_mul_of_nonneg_left x0 hs, mul_le_mul_of_nonneg_left y0 ht]
    · nlinarith [mul_le_mul_of_nonneg_left x1 hs, mul_le_mul_of_nonneg_left y1 ht]
  d_mem := ⟨by simp, by simpa using hc, by simpa using hc⟩
  nondeg := ⟨fun _ => 1 / 2, ⟨by norm_num, by linarith, by linarith⟩, fun i => by simp⟩

/-- The uniqueness argument of Exercise 309.1 (following Proposition 307.2): a bargaining solution
of Nash's model satisfying SYM, covariance and IIA, whose value on the symmetric problems
`symBox c` is above `d = 0`, is the Nash solution. Normalise `d = 0`, `nashPt = (1, 1)`; then
`U ⊆ symBox c`; SYM gives `f(symBox c) = (s, s)`, `0 < s ≤ 1`; covariance gives
`f((1/s) · symBox c) = (1, 1)`, and `U ⊆ (1/s) · symBox c`; IIA gives `f(U) = (1, 1)`. -/
theorem nm_eq_nashPt_of_symBox (f : NashProblem → Fin 2 → ℝ) (hS : IsNMSolution f)
    (hV : ∀ (c : ℝ) (hc : c ≤ 0), 0 < f (symBox c hc) 0)
    (hSym : NMSymmetric f) (hCov : NMCovariant f) (hIIA : NMIIA f) (P : NashProblem) :
    f P = nashPt P := by
  set n := nashPt P with hndef
  have hdn : ∀ i, 0 < n i - P.d i := fun i => sub_pos.2 (nashPt_d_lt P i)
  set a : Fin 2 → ℝ := fun i => 1 / (n i - P.d i) with hadef
  set b : Fin 2 → ℝ := fun i => -P.d i / (n i - P.d i) with hbdef
  have ha : ∀ i, 0 < a i := fun i => one_div_pos.2 (hdn i)
  set P' := P.affine a b ha with hP'
  have hP'd : P'.d = 0 := funext fun i => by
    change a i * P.d i + b i = 0
    simp only [hadef, hbdef]
    field_simp
    ring
  have hn' : nashPt P' = fun _ => 1 := by
    rw [nashPt_eq (isNashPt_affine (nashPt_spec P) a b ha)]
    funext i
    simp only [hadef, hbdef]
    field_simp [(hdn i).ne']
    ring
  -- `U' ⊆ {w₀ + w₁ ≤ 2}`: the supporting line at `(1, 1)` (MWG's `nash_foc`)
  have hfoc : ∀ w ∈ P'.U, w 0 + w 1 ≤ 2 := by
    intro w hw
    have hN := isNashPoint_of_isWPoint (fun _ => one_pos) (nashPt_spec P')
    rw [hn'] at hN
    have := MWG.WelfareBargaining.nash_foc hN (P'.subset_hull hw)
    simp only [NashProblem.hull_d, hP'd, Pi.zero_apply, sub_zero, div_one, one_mul,
      Fin.sum_univ_two] at this
    linarith
  -- a lower bound `c ≤ 0` for the coordinates of `U'`
  obtain ⟨m, hm, hmin⟩ := P'.compact.exists_isMinOn ⟨P'.d, P'.d_mem⟩
    (((continuous_apply 0).min (continuous_apply 1)).continuousOn
      (f := fun v : Fin 2 → ℝ => min (v 0) (v 1)))
  set c := min (m 0) (m 1) with hc
  have hcw : ∀ w ∈ P'.U, ∀ i, c ≤ w i := by
    intro w hw i
    have h1 : c ≤ min (w 0) (w 1) := hmin hw
    fin_cases i
    · exact h1.trans (min_le_left _ _)
    · exact h1.trans (min_le_right _ _)
  have hc0 : c ≤ 0 := by
    have := hcw P'.d P'.d_mem 0
    rwa [hP'd] at this
  set V := symBox c hc0
  have hsub : P'.U ⊆ V.U := fun w hw => ⟨hfoc w hw, hcw w hw 0, hcw w hw 1⟩
  -- SYM on `V`: `f(V) = (s, s)` with `0 < s ≤ 1`
  set s := f V 0 with hsdef
  have hs1 : f V 1 = s := (hSym V (fun v ⟨h2, h0, h1⟩ => ⟨by simp; linarith, by simpa using h1,
    by simpa using h0⟩) rfl).symm
  have hspos : 0 < s := hV c hc0
  have hsle : s ≤ 1 := by
    obtain ⟨h2, -, -⟩ := hS V
    rw [← hsdef, hs1] at h2
    linarith
  -- covariance: `f((1/s) · V) = (1, 1)`
  set W := V.affine (fun _ => s⁻¹) (fun _ => 0) (fun _ => inv_pos.2 hspos)
  have hW : f W = fun _ => 1 := by
    rw [hCov V]
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, add_zero]
      exact inv_mul_cancel₀ hspos.ne'
    · simp only [Fin.mk_one, Fin.isValue, add_zero, hs1]
      exact inv_mul_cancel₀ hspos.ne'
  have hsubW : P'.U ⊆ W.U := by
    intro w hw
    have hmem := V.convex (hsub hw) V.d_mem hspos.le (by linarith : (0 : ℝ) ≤ 1 - s)
      (by ring)
    refine ⟨_, hmem, funext fun i => ?_⟩
    have hVd : V.d = 0 := rfl
    simp only [hVd, smul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hWd : P'.d = W.d := by
    rw [hP'd]
    funext i
    change (0 : ℝ) = s⁻¹ * 0 + 0
    ring
  -- IIA: `f(U') = f(W) = (1, 1)`
  have hfP' : f P' = fun _ => 1 := by
    have hmem : f W ∈ P'.U := by
      rw [hW, ← hn']
      exact (nashPt_spec P').1
    rw [← hW]
    exact (hIIA P' W hsubW hWd hmem).symm
  -- covariance
  have hcov := hCov P a b ha
  rw [← hP', hfP'] at hcov
  funext i
  have h1 := (congrFun hcov i).symm
  simp only [hadef, hbdef] at h1
  field_simp [(hdn i).ne'] at h1
  linarith

/-- **Exercise 309.1** (O&R, p. 309), uniqueness half: a bargaining solution of Nash's model
satisfying PAR, SYM, covariance and IIA is the Nash solution. -/
theorem exercise_309_1_b (f : NashProblem → Fin 2 → ℝ) (hS : IsNMSolution f) (hPar : NMPareto f)
    (hSym : NMSymmetric f) (hCov : NMCovariant f) (hIIA : NMIIA f) (P : NashProblem) :
    f P = nashPt P := by
  refine nm_eq_nashPt_of_symBox f hS (fun c hc => ?_) hSym hCov hIIA P
  -- PAR and SYM on `symBox c` give `f = (1, 1)`
  set V := symBox c hc
  have hs := hSym V (fun v ⟨h2, h0, h1⟩ => ⟨by simp; linarith, by simpa using h1,
    by simpa using h0⟩) rfl
  obtain ⟨h2, -, -⟩ := hS V
  have hle : f V 0 ≤ 1 := by linarith
  by_contra hn
  refine hPar V ⟨fun _ => 1, ⟨by norm_num, by linarith, by linarith⟩, fun i => ?_, 0, by
    linarith⟩
  fin_cases i
  · exact hle
  · simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- **Claim** (O&R, §15.3.3, p. 309, citing Roth 1977). In Nash's `⟨U, d⟩` model, SYM, IIA,
covariance and strict individual rationality (`f(U, d) ≫ d`) characterise the Nash solution
(PAR is not needed). -/
theorem claim_15_3_j (f : NashProblem → Fin 2 → ℝ) :
    (IsNMSolution f ∧ (∀ P i, P.d i < f P i) ∧ NMSymmetric f ∧ NMCovariant f ∧ NMIIA f) ↔
      f = nashPt := by
  constructor
  · rintro ⟨hS, hIR, hSym, hCov, hIIA⟩
    exact funext (nm_eq_nashPt_of_symBox f hS (fun c hc => hIR (symBox c hc) 0)
      hSym hCov hIIA)
  · rintro rfl
    exact ⟨nashPt_isNMSolution, nashPt_d_lt, nashPt_symmetric, nashPt_covariant, nashPt_IIA⟩

/-- **Exercise 309.1** (O&R, p. 309). In Nash's model (with non-degeneracy, book gap E11) there
is a unique bargaining solution satisfying the analogs of PAR and SYM, covariance with positive
affine transformations and IIA: the Nash solution, which assigns to `⟨U, d⟩` the point of
`U ∩ {v ≥ d}` maximising `(v₁ − d₁)(v₂ − d₂)`. -/
theorem exercise_309_1 (f : NashProblem → Fin 2 → ℝ) :
    (IsNMSolution f ∧ NMPareto f ∧ NMSymmetric f ∧ NMCovariant f ∧ NMIIA f) ↔ f = nashPt := by
  constructor
  · rintro ⟨hS, hPar, hSym, hCov, hIIA⟩
    exact funext (exercise_309_1_b f hS hPar hSym hCov hIIA)
  · rintro rfl
    exact exercise_309_1_a

/-! ### The book's description of the solution; degenerate problems -/

/-- The three vertices `(−2, −2)`, `(1, 0)`, `(0, 1)` of the example below. -/
def belowVertices : Set (Fin 2 → ℝ) :=
  {![-2, -2], ![1, 0], ![0, 1]}

theorem half_mem_belowHull : (fun _ => (1 / 2 : ℝ)) ∈ convexHull ℝ belowVertices := by
  have h := convex_convexHull ℝ belowVertices
    (subset_convexHull ℝ belowVertices (show ![(1 : ℝ), 0] ∈ belowVertices by
      simp [belowVertices]))
    (subset_convexHull ℝ belowVertices (show ![(0 : ℝ), 1] ∈ belowVertices by
      simp [belowVertices]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  funext k
  fin_cases k <;> simp

theorem zero_mem_belowHull : (0 : Fin 2 → ℝ) ∈ convexHull ℝ belowVertices := by
  have h := convex_convexHull ℝ belowVertices
    (subset_convexHull ℝ belowVertices (show ![(-2 : ℝ), -2] ∈ belowVertices by
      simp [belowVertices]))
    half_mem_belowHull (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (by norm_num)
  convert h using 1
  funext k
  fin_cases k <;> simp <;> norm_num

/-- The example `U = conv{(−2, −2), (1, 0), (0, 1)}`, `d = (0, 0)` (correction to p. 309). -/
noncomputable def belowExample : NashProblem where
  U := convexHull ℝ belowVertices
  d := 0
  compact := Set.Finite.isCompact_convexHull ℝ
    (show Set.Finite ({![-2, -2], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) from
      ((Set.finite_singleton _).insert _).insert _)
  convex := convex_convexHull ℝ _
  d_mem := zero_mem_belowHull
  nondeg := ⟨_, half_mem_belowHull, fun i => by simp⟩

theorem belowExample_sum_le (w : Fin 2 → ℝ) (hw : w ∈ belowExample.U) : w 0 + w 1 ≤ 1 := by
  have hconv : Convex ℝ {w : Fin 2 → ℝ | w 0 + w 1 ≤ 1} := by
    rintro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
  have hsub : belowVertices ⊆ {w : Fin 2 → ℝ | w 0 + w 1 ≤ 1} := by
    intro v hv
    simp only [belowVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num
  exact convexHull_min hsub hconv (show w ∈ convexHull ℝ belowVertices from hw)

/-- **Exercise 309.1, printed description refuted** (O&R, pp. 308–309). The book says Nash's
solution assigns "the pair `(v₁, v₂)` of payoffs in `U` for which the product
`(v₁ − d₁)(v₂ − d₂)` is highest". In Nash's model `U` may contain points below `d` in both
coordinates: for `U = conv{(−2, −2), (1, 0), (0, 1)}`, `d = 0`, the point `(−2, −2) ∈ U` has
product `4`, more than the product at the solution characterised by the axioms
(`exercise_309_1`), which maximises the product over `U ∩ {v ≥ d}` only. -/
theorem exercise_309_1_printed_false :
    ∃ P : NashProblem, ∃ v ∈ P.U, (nashPt P 0 - P.d 0) * (nashPt P 1 - P.d 1) <
      (v 0 - P.d 0) * (v 1 - P.d 1) := by
  refine ⟨belowExample, ![-2, -2], subset_convexHull ℝ belowVertices
    (show ![(-2 : ℝ), -2] ∈ belowVertices by simp [belowVertices]), ?_⟩
  have hn := (isNashPt_iff _ _).1 (nashPt_spec belowExample)
  have hd : belowExample.d = 0 := rfl
  have h0 : (0 : ℝ) ≤ nashPt belowExample 0 := by simpa [hd] using hn.2.1 0
  have h1 : (0 : ℝ) ≤ nashPt belowExample 1 := by simpa [hd] using hn.2.1 1
  have hs := belowExample_sum_le _ hn.1
  simp only [hd, Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (nashPt belowExample 0 - nashPt belowExample 1)]

/-- **Book gap E11** (O&R, p. 308). Without non-degeneracy the product maximiser need not be
unique: for the compact convex `U = {(t, 0) : t ∈ [0, 1]}` with `d = (0, 0) ∈ U` every point of
`U` has product `0`, so the two distinct points `(0, 0)` and `(1, 0)` both maximise it. -/
theorem nashModel_degenerate :
    ∃ U : Set (Fin 2 → ℝ), IsCompact U ∧ Convex ℝ U ∧ (0 : Fin 2 → ℝ) ∈ U ∧
      ∃ v ∈ U, ∃ v' ∈ U, v ≠ v' ∧ ∀ w ∈ U, 0 ≤ w → w 0 * w 1 ≤ v 0 * v 1 ∧
        w 0 * w 1 ≤ v' 0 * v' 1 := by
  refine ⟨Set.Icc 0 ![1, 0], isCompact_Icc, convex_Icc _ _, ⟨le_rfl, fun k => ?_⟩, 0,
    ⟨le_rfl, fun k => ?_⟩, ![1, 0], ⟨fun k => ?_, le_rfl⟩, fun h => ?_, fun w hw _ => ?_⟩
  · fin_cases k <;> simp
  · fin_cases k <;> simp
  · fin_cases k <;> simp
  · have := congrFun h 0
    simp at this
  · have h1 : w 1 = 0 := le_antisymm (by simpa using hw.2 1) (by simpa using hw.1 1)
    simp [h1]

/-! ### The bridge from O&R's model -/

/-- The pair `⟨U, d⟩` of a bargaining problem `⟨X, D, ≿₁, ≿₂⟩` (O&R, p. 301) is a problem of
Nash's model (non-degenerate by Definition 300.1, `claim_15_1_f`). -/
def BargainingProblem.toNashProblem {X : Type u} [TopologicalSpace X]
    (P : BargainingProblem X) : NashProblem where
  U := P.U
  d := P.d
  compact := P.isCompact_U
  convex := P.convex_U
  d_mem := ⟨P.D, rfl⟩
  nondeg := P.claim_15_1_f.2.2

/-- **Bridge** (O&R, pp. 308–309: "Nash showed …"). The utility pair of the Nash solution of
`⟨X, D, ≿₁, ≿₂⟩` (Definition 301.2) is the Nash solution of its pair `⟨U, d⟩`. -/
theorem uvec_nashSolution {X : Type u} [TopologicalSpace X] (P : BargainingProblem X) :
    P.uvec P.nashSolution = nashPt P.toNashProblem := by
  refine (nashPt_eq ((isNashPt_iff _ _).2 ⟨show P.uvec P.nashSolution ∈ Set.range P.uvec
    from ⟨_, rfl⟩, fun i => P.disagree_le i _, ?_⟩)).symm
  intro w hw _
  obtain ⟨y, rfl⟩ : w ∈ Set.range P.uvec := hw
  exact P.nashProduct_le_nashSolution y

end OR.NashSolution
