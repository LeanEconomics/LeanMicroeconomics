/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.BargainingProblem
import MWGChoiceUnderUncertainty.MoreRiskAverse
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Characterization of the Nash solution; risk aversion (O&R, §15.2.2–15.2.3, pp. 302–304)

* The gains `P.gain i x = uᵢ(x) − uᵢ(D)` and the Nash product `P.nashProduct x`
  (`= u₁(x) u₂(x)` once `uᵢ(D) = 0`).
* **Proposition 302.1(a)**: `x*` satisfies (301.3) iff it maximises the Nash product
  (`isNashSolution_iff_isMax`, in the book's normalised form `proposition_302_1_a`, for every
  representation with `uᵢ(D) = 0`). Book gap E7 is filled: a Nash solution gives both players a
  positive gain (`IsNashSolution.gain_pos`), proved before dividing by it, and the limit
  `p ↓ uᵢ(x*)/uᵢ(x)` is replaced by an explicit choice of `p`.
* **Proposition 302.1(b)**: exactly one agreement satisfies (301.3)
  (`existsUnique_isNashSolution`), and it does not depend on the utilities representing the
  preferences (`nashSolution_congr`); together `proposition_302_1_b`. The Nash solution as a
  function: `BargainingProblem.nashSolution`, and as a bargaining solution
  `nashBargainingSolution`, with the instance `nashBargainingSolution_isNash` of
  `IsNashBargainingSolution` and its uniqueness `isNashBargainingSolution_iff`.
* **Figure 304.1** (`claim_15_2_b`): `U` lies below the hyperbola through `u(x*)`, touches it only
  at `u(x*)`, and is supported there by the tangent line `v₁/u₁(x*) + v₂/u₂(x*) = 2`.
* "At least as risk-averse" (p. 303–304): `AtLeastAsRiskAverse`; its equivalence with the
  standard utility definition (`claim_15_2_c`: `u'₁ = ψ ∘ u₁` with `ψ` strictly increasing and
  concave on `u₁(X)`), and the bridge to MWG's Proposition 6.C.2(ii) condition
  `MWG.ChoiceUnderUncertainty.MoreRiskAverseII` (`atLeastAsRiskAverse_iff_moreRiskAverseII`).
  Lotteries are the two-point lotteries of the representation (see `BargainingProblem.lean`).
* **Proposition 304.1** (`proposition_304_1`): risk aversion hurts a player in the Nash solution.
  Book gap E5 is filled: the transfer of `z* ≻₁ p · x'` to `≿'₁` goes through the indifference
  `z ∼₁ q · x'` with `q > p` and the positive gain of `x'` under `≿'₁`. The proof uses the
  midpoint agreement directly (the efficient `z*` of the book is not needed).
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Player `i`'s gain `uᵢ(x) − uᵢ(D)` from the agreement `x` over disagreement. -/
def gain (i : Fin 2) (x : X) : ℝ :=
  P.u i x - P.u i P.D

theorem gain_nonneg (i : Fin 2) (x : X) : 0 ≤ P.gain i x :=
  sub_nonneg.2 (P.disagree_le i x)

/-- The Nash product `(u₁(x) − u₁(D)) (u₂(x) − u₂(D))`. -/
def nashProduct (x : X) : ℝ :=
  P.gain 0 x * P.gain 1 x

theorem nashProduct_eq {i j : Fin 2} (hji : j ≠ i) (x : X) :
    P.nashProduct x = P.gain i x * P.gain j x := by
  unfold nashProduct
  fin_cases i <;> fin_cases j
  · exact absurd rfl hji
  · rfl
  · exact mul_comm _ _
  · exact absurd rfl hji

theorem continuous_nashProduct : Continuous P.nashProduct := by
  have h0 := P.continuous 0
  have h1 := P.continuous 1
  unfold nashProduct gain
  fun_prop

/-- The range of each utility is convex (from the convexity of the problem). -/
theorem convex_range_u (i : Fin 2) : Convex ℝ (Set.range (P.u i)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  obtain ⟨z, hz⟩ := P.convex x y ⟨a, ha, by linarith⟩
  refine ⟨z, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  rw [hz i, smul_eq_mul, smul_eq_mul]

/-- If the Nash product of `x` is positive, both gains of `x` are positive. -/
theorem gain_pos_of_nashProduct_pos {x : X} (h : 0 < P.nashProduct x) (k : Fin 2) :
    0 < P.gain k x := by
  rcases (P.gain_nonneg k x).lt_or_eq with hk | hk
  · exact hk
  · obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ k := by
      fin_cases k
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
    rw [P.nashProduct_eq hj, ← hk, zero_mul] at h
    exact absurd h (lt_irrefl 0)

/-- Some agreement has positive Nash product. -/
theorem exists_nashProduct_pos : ∃ y, 0 < P.nashProduct y := by
  obtain ⟨y, hy⟩ := P.exists_gt
  exact ⟨y, mul_pos (sub_pos.2 (hy 0)) (sub_pos.2 (hy 1))⟩

end BargainingProblem

/-- (301.3) in terms of the gains: `uᵢ(x*) − uᵢ(D) < p (uᵢ(x) − uᵢ(D))` implies
`uⱼ(x) − uⱼ(D) ≤ p (uⱼ(x*) − uⱼ(D))`. -/
theorem isNashSolution_iff_gain [TopologicalSpace X] (P : BargainingProblem X) (xs : X) :
    IsNashSolution P xs ↔ ∀ i j : Fin 2, j ≠ i → ∀ (p : unitInterval) (x : X),
      P.gain i xs < p * P.gain i x → P.gain j x ≤ p * P.gain j xs := by
  rw [definition_301_2]
  simp only [BargainingProblem.gain]
  constructor
  · intro h i j hji p x hx
    have h1 := h i j hji p x (by linarith)
    linarith
  · intro h i j hji p x hx
    have h1 := h i j hji p x (by linarith)
    linarith

/-- **Book gap E7** (O&R, p. 303). A Nash solution gives each player a positive gain over
disagreement: `uⱼ(x*) > uⱼ(D)`. (The book divides by `uⱼ(x*)` without proving this.) -/
theorem IsNashSolution.gain_pos [TopologicalSpace X] {P : BargainingProblem X} {xs : X}
    (h : IsNashSolution P xs) (j : Fin 2) : 0 < P.gain j xs := by
  rw [isNashSolution_iff_gain] at h
  by_contra hle
  have h0 : P.gain j xs = 0 := le_antisymm (not_lt.1 hle) (P.gain_nonneg j xs)
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := by
    fin_cases j
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  obtain ⟨y, hy⟩ := P.exists_nashProduct_pos
  have hyk := P.gain_pos_of_nashProduct_pos hy
  have hb : 0 < P.gain i y := hyk i
  have ha := P.gain_nonneg i xs
  have hs : 0 < P.gain i y + P.gain i xs := by linarith
  obtain ⟨p, hp⟩ : ∃ p : unitInterval, (p : ℝ) = P.gain i y / (P.gain i y + P.gain i xs) :=
    ⟨⟨_, div_nonneg hb.le hs.le, (div_le_one hs).2 (by linarith)⟩, rfl⟩
  have hp0 : 0 < (p : ℝ) := by rw [hp]; exact div_pos hb hs
  have hpm : (p : ℝ) * (P.gain i y + P.gain i xs) = P.gain i y := by
    rw [hp]; exact div_mul_cancel₀ _ hs.ne'
  have h1 := h j i hij p y (by rw [h0]; exact mul_pos hp0 (hyk j))
  nlinarith [mul_pos hp0 hb]

/-- **Proposition 302.1(a)** (O&R, p. 302), for arbitrary representing utilities: `x*` satisfies
(301.3) iff it maximises the Nash product `(u₁(x) − u₁(D)) (u₂(x) − u₂(D))` over `X`. -/
theorem isNashSolution_iff_isMax [TopologicalSpace X] (P : BargainingProblem X) (xs : X) :
    IsNashSolution P xs ↔ ∀ x, P.nashProduct x ≤ P.nashProduct xs := by
  constructor
  · intro h x
    have hpos := h.gain_pos
    rw [isNashSolution_iff_gain] at h
    by_contra hlt
    have hlt' : P.nashProduct xs < P.nashProduct x := not_le.1 hlt
    have hxpos : 0 < P.nashProduct x := lt_of_le_of_lt (mul_pos (hpos 0) (hpos 1)).le hlt'
    have hxk := P.gain_pos_of_nashProduct_pos hxpos
    -- some player gains more at `x` than at `x*`
    obtain ⟨i, hi⟩ : ∃ i, P.gain i xs < P.gain i x := by
      by_contra hno
      have h0 : P.gain 0 x ≤ P.gain 0 xs := not_lt.1 fun h' => hno ⟨0, h'⟩
      have h1 : P.gain 1 x ≤ P.gain 1 xs := not_lt.1 fun h' => hno ⟨1, h'⟩
      have : P.nashProduct x ≤ P.nashProduct xs :=
        mul_le_mul h0 h1 (P.gain_nonneg 1 x) (hpos 0).le
      linarith
    obtain ⟨j, hji⟩ : ∃ j : Fin 2, j ≠ i := by
      fin_cases i
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
    rw [P.nashProduct_eq hji, P.nashProduct_eq hji] at hlt'
    have hai := hxk i
    have haj := hxk j
    have hbi := hpos i
    have hbj := hpos j
    -- `r = uᵢ(x*)/uᵢ(x) < s = min 1 (uⱼ(x)/uⱼ(x*))`; take `p` between them
    set r := P.gain i xs / P.gain i x with hr
    set s := min 1 (P.gain j x / P.gain j xs) with hs
    have hr0 : 0 ≤ r := div_nonneg hbi.le hai.le
    have hr1 : r < 1 := (div_lt_one hai).2 hi
    have hr2 : r < P.gain j x / P.gain j xs := by
      rw [hr, div_lt_div_iff₀ hai hbj]
      linarith [mul_comm (P.gain j x) (P.gain i x)]
    have hrs : r < s := lt_min hr1 hr2
    have hs1 : s ≤ 1 := min_le_left _ _
    obtain ⟨p, hp⟩ : ∃ p : unitInterval, (p : ℝ) = (r + s) / 2 :=
      ⟨⟨(r + s) / 2, by linarith, by linarith⟩, rfl⟩
    have hpr : r < p := by rw [hp]; linarith
    have hps : (p : ℝ) < P.gain j x / P.gain j xs :=
      lt_of_lt_of_le (by rw [hp]; linarith : (p : ℝ) < s) (min_le_right _ _)
    have hobj : P.gain i xs < p * P.gain i x := by
      rw [hr, div_lt_iff₀ hai] at hpr
      linarith
    have hc := h i j hji p x hobj
    rw [lt_div_iff₀ hbj] at hps
    linarith
  · intro hmax
    obtain ⟨y, hy⟩ := P.exists_nashProduct_pos
    have hpos := P.gain_pos_of_nashProduct_pos (lt_of_lt_of_le hy (hmax y))
    rw [isNashSolution_iff_gain]
    intro i j hji p x hx
    have hprod := hmax x
    rw [P.nashProduct_eq hji, P.nashProduct_eq hji] at hprod
    have hbi := hpos i
    have hbj := hpos j
    have hp0 := unitInterval.nonneg p
    have hp1 := unitInterval.le_one p
    have hai : 0 < P.gain i x := by
      by_contra hn
      have h0 : P.gain i x = 0 := le_antisymm (not_lt.1 hn) (P.gain_nonneg i x)
      rw [h0, mul_zero] at hx
      linarith
    by_contra hc
    have hc' : (p : ℝ) * P.gain j xs < P.gain j x := not_le.1 hc
    nlinarith [mul_lt_mul_of_pos_right hx hbj, mul_lt_mul_of_pos_left hc' hai]

/-- **Proposition 302.1(a)** (O&R, p. 302). If `Q` represents the same problem as `P` with
utilities normalised so that `uᵢ(D) = 0`, then `x*` is a Nash solution of the problem iff
`u₁(x*) u₂(x*) ≥ u₁(x) u₂(x)` for all `x ∈ X`. (Such a `Q` exists: `claim_15_1_e`.) -/
theorem proposition_302_1_a [TopologicalSpace X] (P Q : BargainingProblem X)
    (hPQ : SamePrefs P Q) (hQ : ∀ i, Q.u i Q.D = 0) (xs : X) :
    IsNashSolution P xs ↔ ∀ x, Q.u 0 x * Q.u 1 x ≤ Q.u 0 xs * Q.u 1 xs := by
  rw [isNashSolution_congr hPQ, isNashSolution_iff_isMax]
  simp only [BargainingProblem.nashProduct, BargainingProblem.gain, hQ, sub_zero]

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Two maximisers of the Nash product coincide (strict quasi-concavity of `v₁ v₂` on the
positive quadrant, convexity of `U` and non-redundancy). -/
theorem eq_of_isMax {x y : X} (hx : ∀ z, P.nashProduct z ≤ P.nashProduct x)
    (hy : ∀ z, P.nashProduct z ≤ P.nashProduct y) : y = x := by
  obtain ⟨w, hw⟩ := P.exists_nashProduct_pos
  have hxy : P.nashProduct x = P.nashProduct y := le_antisymm (hy x) (hx y)
  have hxp := P.gain_pos_of_nashProduct_pos (lt_of_lt_of_le hw (hx w))
  have hyp := P.gain_pos_of_nashProduct_pos (lt_of_lt_of_le hw (hy w))
  obtain ⟨z, hz⟩ := P.convex x y ⟨1 / 2, by norm_num, by norm_num⟩
  have hzk : ∀ k, P.gain k z = (P.gain k x + P.gain k y) / 2 := fun k => by
    simp only [gain, hz k]
    ring
  have hzle := hx z
  simp only [nashProduct, hzk] at hzle hxy
  have ha := hxp 0
  have hb := hxp 1
  have ha' := hyp 0
  have hb' := hyp 1
  set a := P.gain 0 x
  set b := P.gain 1 x
  set a' := P.gain 0 y
  set b' := P.gain 1 y
  -- `a b' + a' b ≤ 2 a b`, hence `(a b' − a' b)² ≤ 0`
  have hcross : a * b' = a' * b := by
    have h1 : a * b' + a' * b ≤ 2 * (a * b) := by nlinarith
    have h2 : (a * b' - a' * b) ^ 2 ≤ 0 := by nlinarith [mul_pos ha hb', mul_pos ha' hb]
    have h3 : a * b' - a' * b = 0 := by nlinarith [sq_nonneg (a * b' - a' * b)]
    linarith
  have hbb : b = b' := by
    have h1 : a' * (b * b) = a' * (b' * b') := by nlinarith
    have h2 : b * b = b' * b' := mul_left_cancel₀ ha'.ne' h1
    nlinarith
  have haa : a = a' := by
    rw [← hbb] at hxy
    exact mul_right_cancel₀ hb.ne' hxy
  refine P.nonredundant x y fun k => ?_
  have hk : P.gain k x = P.gain k y := by
    fin_cases k
    · exact haa
    · exact hbb
  simpa [gain] using hk

/-- **Proposition 302.1(b)** (O&R, p. 302), existence and uniqueness: exactly one agreement
satisfies (301.3). -/
theorem existsUnique_isNashSolution : ∃! xs, IsNashSolution P xs := by
  have := P.compact
  obtain ⟨xs, -, hxs⟩ := isCompact_univ.exists_isMaxOn ⟨P.D, Set.mem_univ _⟩
    P.continuous_nashProduct.continuousOn
  have hmax : ∀ x, P.nashProduct x ≤ P.nashProduct xs := fun x => hxs (Set.mem_univ x)
  refine ⟨xs, (isNashSolution_iff_isMax P xs).2 hmax, fun y hy => ?_⟩
  exact P.eq_of_isMax hmax ((isNashSolution_iff_isMax P y).1 hy)

/-- **The Nash solution** of a bargaining problem (O&R, Definition 301.2, well defined by
Proposition 302.1(b)). -/
noncomputable def nashSolution : X :=
  P.existsUnique_isNashSolution.exists.choose

theorem nashSolution_spec : IsNashSolution P P.nashSolution :=
  P.existsUnique_isNashSolution.exists.choose_spec

theorem eq_nashSolution {xs : X} (h : IsNashSolution P xs) : xs = P.nashSolution :=
  P.existsUnique_isNashSolution.unique h P.nashSolution_spec

theorem isNashSolution_iff_eq (xs : X) : IsNashSolution P xs ↔ xs = P.nashSolution :=
  ⟨P.eq_nashSolution, fun h => h ▸ P.nashSolution_spec⟩

/-- The Nash solution maximises the Nash product. -/
theorem nashProduct_le_nashSolution (x : X) : P.nashProduct x ≤ P.nashProduct P.nashSolution :=
  (isNashSolution_iff_isMax P _).1 P.nashSolution_spec x

end BargainingProblem

/-- The Nash solution does not depend on the utilities chosen to represent the preferences. -/
theorem nashSolution_congr [TopologicalSpace X] {P Q : BargainingProblem X} (h : SamePrefs P Q) :
    P.nashSolution = Q.nashSolution :=
  Q.eq_nashSolution ((isNashSolution_congr h _).1 P.nashSolution_spec)

/-- **Proposition 302.1(b)** (O&R, p. 302). The Nash solution is well defined: exactly one
agreement satisfies (301.3), and the agreement does not depend on the vNM utilities chosen to
represent the preferences. -/
theorem proposition_302_1_b [TopologicalSpace X] (P : BargainingProblem X) :
    (∃! xs, IsNashSolution P xs) ∧ ∀ Q : BargainingProblem X, SamePrefs P Q →
      Q.nashSolution = P.nashSolution :=
  ⟨P.existsUnique_isNashSolution, fun _ h => (nashSolution_congr h).symm⟩

/-- The Nash solution as a bargaining solution (Definition 301.1). -/
noncomputable def nashBargainingSolution : BargainingSolution.{u} :=
  fun _ _ P => P.nashSolution

/-- The Nash solution is a bargaining solution satisfying (301.3) on every problem: the
instance of `IsNashBargainingSolution` (Definition 301.2). -/
theorem nashBargainingSolution_isNash : IsNashBargainingSolution nashBargainingSolution.{u} :=
  ⟨fun _ _ _ _ h => nashSolution_congr h, fun _ _ P => P.nashSolution_spec⟩

/-- `nashBargainingSolution` is the only Nash bargaining solution. -/
theorem isNashBargainingSolution_iff (F : BargainingSolution.{u}) :
    IsNashBargainingSolution F ↔ IsBargainingSolution F ∧
      ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
        F X P = nashBargainingSolution X P := by
  constructor
  · rintro ⟨hF, hN⟩
    exact ⟨hF, fun X _ P => P.eq_nashSolution (hN X P)⟩
  · rintro ⟨hF, hN⟩
    refine ⟨hF, fun X _ P => ?_⟩
    rw [hN X P]
    exact P.nashSolution_spec

/-! ### Figure 304.1 -/

/-- **Claim** (O&R, §15.2.2, Figure 304.1, pp. 303–304). For the Nash solution `x*`, with
`d = (u₁(D), u₂(D))`: every `v ∈ U` has `(v₁ − d₁)(v₂ − d₂) ≤ (u₁(x*) − d₁)(u₂(x*) − d₂)` (`U` lies
below the hyperbola through `u(x*)`), the hyperbola touches `U` only at `u(x*)`, `u(x*) − d` lies
in the open positive quadrant, and the tangent line
`(v₁ − d₁)/(u₁(x*) − d₁) + (v₂ − d₂)/(u₂(x*) − d₂) = 2` supports `U`. -/
theorem claim_15_2_b [TopologicalSpace X] (P : BargainingProblem X) (xs : X)
    (h : IsNashSolution P xs) :
    (∀ v ∈ P.U, (v 0 - P.d 0) * (v 1 - P.d 1) ≤
        (P.uvec xs 0 - P.d 0) * (P.uvec xs 1 - P.d 1)) ∧
      (∀ v ∈ P.U, (v 0 - P.d 0) * (v 1 - P.d 1) =
        (P.uvec xs 0 - P.d 0) * (P.uvec xs 1 - P.d 1) → v = P.uvec xs) ∧
      (∀ k, P.d k < P.uvec xs k) ∧
      ∀ v ∈ P.U, (v 0 - P.d 0) / (P.uvec xs 0 - P.d 0) +
        (v 1 - P.d 1) / (P.uvec xs 1 - P.d 1) ≤ 2 := by
  have hmax := (isNashSolution_iff_isMax P xs).1 h
  have hpos := h.gain_pos
  refine ⟨?_, ?_, fun k => sub_pos.1 (hpos k), ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hmax y
  · rintro _ ⟨y, rfl⟩ hy
    have hymax : ∀ x, P.nashProduct x ≤ P.nashProduct y := fun x => (hmax x).trans hy.ge
    rw [P.eq_of_isMax hmax hymax]
  · rintro _ ⟨y, rfl⟩
    change P.gain 0 y / P.gain 0 xs + P.gain 1 y / P.gain 1 xs ≤ 2
    have ha := hpos 0
    have hb := hpos 1
    rw [div_add_div _ _ ha.ne' hb.ne', div_le_iff₀ (mul_pos ha hb)]
    by_contra hgt
    have hK : 0 < P.gain 0 y * P.gain 1 xs + P.gain 0 xs * P.gain 1 y -
        2 * (P.gain 0 xs * P.gain 1 xs) := by linarith [not_le.1 hgt]
    set a := P.gain 0 xs
    set b := P.gain 1 xs
    set K := P.gain 0 y * b + a * P.gain 1 y - 2 * (a * b) with hKdef
    set E := (P.gain 0 y - a) * (P.gain 1 y - b) with hE
    have hden : 0 < K + |E| := by positivity
    obtain ⟨t, ht⟩ : ∃ t : unitInterval, (t : ℝ) = K / (K + |E|) :=
      ⟨⟨_, div_nonneg hK.le hden.le, (div_le_one hden).2 (by linarith [abs_nonneg E])⟩, rfl⟩
    have ht0 : 0 < (t : ℝ) := by rw [ht]; exact div_pos hK hden
    have htm : (t : ℝ) * K + t * |E| = K := by
      rw [← mul_add, ht]; exact div_mul_cancel₀ _ hden.ne'
    obtain ⟨z, hz⟩ := P.convex y xs t
    have hzk : ∀ k, P.gain k z = t * P.gain k y + (1 - t) * P.gain k xs := fun k => by
      simp only [BargainingProblem.gain, hz k]
      ring
    have hzle := hmax z
    simp only [BargainingProblem.nashProduct, hzk] at hzle
    have hE2 : -((t : ℝ) * (t * |E|)) ≤ t * (t * E) := by
      nlinarith [neg_abs_le E, mul_pos ht0 ht0]
    have hexp : (t * P.gain 0 y + (1 - t) * a) * (t * P.gain 1 y + (1 - t) * b) =
        a * b + t * K + t * (t * E) := by
      rw [hKdef, hE]
      ring
    rw [hexp] at hzle
    nlinarith [mul_pos (mul_pos ht0 ht0) hK]

/-! ### Comparative statics of risk aversion (O&R, §15.2.3, pp. 303–304) -/

/-- **Definition** (O&R, pp. 303–304). The preference relation represented by `v'` is *at least
as risk-averse* as the one represented by `v` if they agree on `X` and whenever `x ∼ L` (for
`v`) for an agreement `x` and a lottery `L`, then `x ≿' L`. (Lotteries are two-point
lotteries, as everywhere in this formalisation.) -/
def AtLeastAsRiskAverse (v' v : X → ℝ) : Prop :=
  (∀ x y : X, EUPref v (sure x) (sure y) ↔ EUPref v' (sure x) (sure y)) ∧
    ∀ (x : X) (L : Lottery2 X), EUIndiff v (sure x) L → EUPref v' (sure x) L

/-- Every preference relation is at least as risk-averse as itself. -/
theorem atLeastAsRiskAverse_refl (v : X → ℝ) : AtLeastAsRiskAverse v v :=
  ⟨fun _ _ => Iff.rfl, fun _ _ h => h.1⟩

/-- **Claim** (O&R, §15.2.3, p. 304). "At least as risk-averse" is equivalent to the standard
definition in terms of utility representations: when `v(X)` is convex (as for the utilities of
a bargaining problem, `BargainingProblem.convex_range_u`), `v'` is at least as risk-averse as
`v` iff `v' = ψ ∘ v` for some `ψ` strictly increasing and concave on `v(X)`. -/
theorem claim_15_2_c (v v' : X → ℝ) (hconv : Convex ℝ (Set.range v)) :
    AtLeastAsRiskAverse v' v ↔ ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Set.range v) ∧
      ConcaveOn ℝ (Set.range v) ψ ∧ ∀ x, v' x = ψ (v x) := by
  constructor
  · rintro ⟨hagree, hra⟩
    classical
    have hle : ∀ x y, v y ≤ v x ↔ v' y ≤ v' x := fun x y => by
      have := hagree x y
      simp only [EUPref, eu_sure] at this
      exact this
    have hwd : ∀ x y, v x = v y → v' x = v' y := fun x y h =>
      le_antisymm ((hle y x).1 h.le) ((hle x y).1 h.ge)
    let ψ : ℝ → ℝ := fun t => if h : ∃ x, v x = t then v' h.choose else 0
    have hψ : ∀ x, ψ (v x) = v' x := fun x => by
      simp only [ψ]
      split_ifs with h
      · exact hwd _ _ h.choose_spec
      · exact absurd ⟨x, rfl⟩ h
    refine ⟨ψ, ?_, ⟨hconv, ?_⟩, fun x => (hψ x).symm⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      rw [hψ, hψ]
      by_contra hn
      exact absurd ((hle x y).2 (not_lt.1 hn)) (not_le.2 hxy)
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
      obtain ⟨z, hz⟩ := hconv ⟨x, rfl⟩ ⟨y, rfl⟩ ha hb hab
      obtain rfl : b = 1 - a := by linarith
      rw [← hz, hψ, hψ, hψ, smul_eq_mul, smul_eq_mul]
      have hind : EUIndiff v (sure z) (mix ⟨a, ha, by linarith⟩ x y) := by
        rw [euIndiff_iff, eu_sure, eu_mix, hz, smul_eq_mul, smul_eq_mul]
      have h1 := hra z _ hind
      simp only [EUPref, eu_sure, eu_mix] at h1
      exact h1
  · rintro ⟨ψ, hmono, hconc, he⟩
    refine ⟨fun x y => ?_, fun x L hL => ?_⟩
    · simp only [EUPref, eu_sure, he]
      exact (hmono.le_iff_le ⟨y, rfl⟩ ⟨x, rfl⟩).symm
    · obtain ⟨p, y, z⟩ := L
      rw [euIndiff_iff, eu_sure] at hL
      simp only [EUPref, eu_sure]
      simp only [Lottery2.eu, he] at hL ⊢
      have hp0 := unitInterval.nonneg p
      have hp1 := unitInterval.le_one p
      have h1 := hconc.2 ⟨y, rfl⟩ ⟨z, rfl⟩ hp0 (sub_nonneg.2 hp1) (by ring)
      simp only [smul_eq_mul] at h1
      rw [hL]
      exact h1

/-- **Bridge to MWG, Proposition 6.C.2(ii).** With `S = v(X) ⊆ ℝ` the set of utility levels,
`v'` is at least as risk-averse as `v` iff `v' = ψ ∘ v` where `ψ` (as a utility for money on
`S`) is more risk-averse than the identity in MWG's sense `MoreRiskAverseII S id ψ`. -/
theorem atLeastAsRiskAverse_iff_moreRiskAverseII (v v' : X → ℝ)
    (hconv : Convex ℝ (Set.range v)) :
    AtLeastAsRiskAverse v' v ↔ ∃ ψ : ℝ → ℝ,
      MWG.ChoiceUnderUncertainty.MoreRiskAverseII (Set.range v) id ψ ∧ ∀ x, v' x = ψ (v x) := by
  rw [claim_15_2_c v v' hconv]
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    exact ⟨ψ, ⟨ψ, by rwa [Set.image_id], by rwa [Set.image_id], fun _ _ => rfl⟩, h3⟩
  · rintro ⟨ψ, ⟨φ, h1, h2, h3⟩, h4⟩
    rw [Set.image_id] at h1 h2
    exact ⟨φ, h1, h2, fun x => (h4 x).trans (h3 _ ⟨x, rfl⟩)⟩

/-- A concrete strictly more risk-averse relation: in the pie-splitting problem `trianglePie`,
the utility `√v₁` is at least as risk-averse as the risk-neutral `v₁`. -/
theorem trianglePie_sqrt_atLeastAsRiskAverse :
    AtLeastAsRiskAverse (fun v => √(trianglePie.u 0 v)) (trianglePie.u 0) := by
  have hconv := trianglePie.convex_range_u 0
  have hsub : Set.range (trianglePie.u 0) ⊆ Set.Ici 0 := by
    rintro _ ⟨v, rfl⟩
    exact v.2.1
  refine (claim_15_2_c _ _ hconv).2 ⟨Real.sqrt, ?_, ?_, fun _ => rfl⟩
  · intro s hs t _ hst
    exact Real.sqrt_lt_sqrt (hsub hs) hst
  · exact Real.strictConcaveOn_sqrt.concaveOn.subset hsub hconv

/-- ... and not conversely: `v₁` is not at least as risk-averse as `√v₁`. -/
theorem trianglePie_not_atLeastAsRiskAverse :
    ¬ AtLeastAsRiskAverse (trianglePie.u 0) (fun v => √(trianglePie.u 0 v)) := by
  rintro ⟨-, hra⟩
  -- `(1/4, 0) ∼ ½ · (1, 0) ⊕ ½ · (0, 0)` under `√v₁`, but `1/4 < 1/2` under `v₁`
  let q : triangle := ⟨fun k => if k = 0 then 1 / 4 else 0, by simp [triangle]; norm_num⟩
  have h := hra q (mix ⟨1 / 2, by norm_num, by norm_num⟩ (triangleVertex 0) trianglePie.D) (by
    rw [euIndiff_iff, eu_sure, eu_mix]
    simp only [q, triangleVertex, trianglePie]
    norm_num)
  simp only [EUPref, eu_sure, eu_mix, q, triangleVertex, trianglePie] at h
  norm_num at h

/-- **Proposition 304.1** (O&R, p. 304). Let `x` and `x'` be the Nash solutions of
`⟨X, D, ≿₁, ≿₂⟩` (`P`) and `⟨X, D, ≿'₁, ≿₂⟩` (`Q`: same disagreement outcome, same `≿₂`), where
`≿'₁` is at least as risk-averse as `≿₁`. Then `x ≿₁ x'`. (Players `0, 1` are O&R's `1, 2`.)
Book gap E5: the step from `z ≻₁ p · x'` to `z ≻'₁ p · x'` is made through `z ∼₁ q · x'` with
`q > p`. -/
theorem proposition_304_1 [TopologicalSpace X] (P Q : BargainingProblem X) (hD : Q.D = P.D)
    (h2 : ∀ L M, P.Pref 1 L M ↔ Q.Pref 1 L M) (hra : AtLeastAsRiskAverse (Q.u 0) (P.u 0))
    {x x' : X} (hx : IsNashSolution P x) (hx' : IsNashSolution Q x') :
    P.Pref 0 (sure x) (sure x') := by
  rw [BargainingProblem.pref_iff, eu_sure, eu_sure]
  by_contra hlt'
  have hlt : P.u 0 x < P.u 0 x' := not_le.1 hlt'
  have hxpos := hx.gain_pos
  have hQpos := hx'.gain_pos
  -- `x' ≻₂ D` transfers from `Q` to `P`
  have hb' : 0 < P.gain 1 x' := by
    have hQs : Q.Strict 1 (sure x') (sure Q.D) := by
      rw [BargainingProblem.strict_iff, eu_sure, eu_sure]
      exact sub_pos.1 (hQpos 1)
    rw [hD] at hQs
    have hPs : P.Strict 1 (sure x') (sure P.D) :=
      ⟨(h2 _ _).2 hQs.1, fun h => hQs.2 ((h2 _ _).1 h)⟩
    rw [BargainingProblem.strict_iff, eu_sure, eu_sure] at hPs
    exact sub_pos.2 hPs
  have ha := hxpos 0
  have hb := hxpos 1
  have hga : P.gain 0 x < P.gain 0 x' := by
    simp only [BargainingProblem.gain]
    linarith
  have ha' : 0 < P.gain 0 x' := ha.trans hga
  -- the Nash product of `x` is strictly larger than that of `x'`
  have hmax := (isNashSolution_iff_isMax P x).1 hx
  have hprod : P.nashProduct x' < P.nashProduct x := by
    refine lt_of_le_of_ne (hmax x') fun heq => ?_
    have hx'max : ∀ z, P.nashProduct z ≤ P.nashProduct x' := fun z => heq ▸ hmax z
    rw [P.eq_of_isMax hx'max hmax] at hga
    exact lt_irrefl _ hga
  simp only [BargainingProblem.nashProduct] at hprod
  -- the midpoint agreement `z ∼ᵢ ½ · x' ⊕ ½ · x`
  obtain ⟨z, hz⟩ := P.convex x x' ⟨1 / 2, by norm_num, by norm_num⟩
  have hzk : ∀ k, P.gain k z = (P.gain k x + P.gain k x') / 2 := fun k => by
    simp only [BargainingProblem.gain, hz k]
    ring
  set a := P.gain 0 x
  set b := P.gain 1 x
  set a' := P.gain 0 x'
  set b' := P.gain 1 x'
  have hz0 : P.gain 0 z < a' := by rw [hzk]; linarith
  have hz0p : 0 < P.gain 0 z := by rw [hzk]; linarith
  have hz1p : 0 < P.gain 1 z := by rw [hzk]; linarith
  -- quasi-concavity of `v₁ v₂`: `u(z)` has a larger product than `u(x')`
  have hzprod : a' * b' < P.gain 0 z * P.gain 1 z := by
    rw [hzk, hzk]
    have hsq : (2 * (a' * b')) ^ 2 < (a * b' + a' * b) ^ 2 := by
      nlinarith [sq_nonneg (a * b' - a' * b), mul_lt_mul_of_pos_right hprod (mul_pos ha' hb')]
    have hcross : 2 * (a' * b') < a * b' + a' * b :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    nlinarith
  -- `r = u₂(x')/u₂(z) < q = u₁(z)/u₁(x') < 1`, and `p` between them
  set q := P.gain 0 z / a' with hq
  set r := b' / P.gain 1 z with hr
  have hq1 : q < 1 := (div_lt_one ha').2 hz0
  have hr0 : 0 ≤ r := div_nonneg hb'.le hz1p.le
  have hrq : r < q := by
    rw [hq, hr, div_lt_div_iff₀ hz1p ha']
    linarith
  obtain ⟨p, hp⟩ : ∃ p : unitInterval, (p : ℝ) = (r + q) / 2 :=
    ⟨⟨(r + q) / 2, by linarith, by linarith⟩, rfl⟩
  have hpr : r < p := by rw [hp]; linarith
  have hpq : (p : ℝ) < q := by rw [hp]; linarith
  -- `(z, p)` is an objection of player 2 to `x'` in `⟨X, D, ≿'₁, ≿₂⟩`
  have hobjP : P.Strict 1 (P.pD p z) (sure x') := by
    rw [BargainingProblem.strict_iff, eu_sure, BargainingProblem.eu_pD]
    rw [hr, div_lt_iff₀ hz1p] at hpr
    simp only [b', BargainingProblem.gain] at hpr
    nlinarith
  have hobjQ : Q.Strict 1 (Q.pD p z) (sure x') := by
    unfold BargainingProblem.pD
    rw [hD]
    exact ⟨(h2 _ _).1 hobjP.1, fun h => hobjP.2 ((h2 _ _).2 h)⟩
  have hcounter := hx' 1 0 (by decide) p z hobjQ
  rw [BargainingProblem.pref_iff, eu_sure, BargainingProblem.eu_pD, hD] at hcounter
  -- but `z ∼₁ q · x'`, so `z ≿'₁ q · x' ≻'₁ p · x'`
  have hq0 : 0 ≤ q := div_nonneg hz0p.le ha'.le
  have hind : EUIndiff (P.u 0) (sure z) (mix ⟨q, hq0, hq1.le⟩ x' P.D) := by
    rw [euIndiff_iff, eu_sure, eu_mix]
    have hqa : q * a' = P.gain 0 z := by rw [hq]; exact div_mul_cancel₀ _ ha'.ne'
    simp only [a', BargainingProblem.gain] at hqa
    simp only
    linarith
  have hQra := hra.2 z _ hind
  simp only [EUPref, eu_sure, eu_mix] at hQra
  have hw : 0 < Q.u 0 x' - Q.u 0 P.D := by
    have := hQpos 0
    simp only [BargainingProblem.gain, hD] at this
    exact this
  nlinarith [mul_lt_mul_of_pos_right hpq hw]

/-- The hypotheses of Proposition 304.1 have an instance (any problem compared with itself). -/
theorem proposition_304_1_instance :
    trianglePie.D = trianglePie.D ∧ (∀ L M, trianglePie.Pref 1 L M ↔ trianglePie.Pref 1 L M) ∧
      AtLeastAsRiskAverse (trianglePie.u 0) (trianglePie.u 0) ∧
      IsNashSolution trianglePie triangleHalf :=
  ⟨rfl, fun _ _ => Iff.rfl, atLeastAsRiskAverse_refl _, trianglePie_isNashSolution⟩

end OR.NashSolution
