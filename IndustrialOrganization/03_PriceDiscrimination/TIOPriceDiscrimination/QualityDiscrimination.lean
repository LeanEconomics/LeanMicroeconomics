/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.NonlinearTwoType
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quality discrimination

Tirole, §3.3.3 (pp. 149-150), §3.3.3.1 (pp. 150-151), §3.3.3.2 (pp. 151-152) and §3.4
(p. 152).

Consumers with unit demands get `U = θs − p` from quality `s` at price `p` (`qdUtil`); a unit of
quality `s` costs `c(s)`, increasing and convex. A `QualityCost` bundles `c` with its inverse
`V = c⁻¹` on `[0, ∞)` (with `c(0) = 0`); `qdSquareCost` (`c(s) = s²`, `V = √`) is an instance.
Two-type quality menus: `QDFeasible`, `qdProfit`, `IsQDOptimal`, reduced problem `qdReduced`.

Proved:
* `claim_3_3_3_a`: `V = c⁻¹` is increasing and concave.
* `claim_3_3_3_b`, `claim_3_3_3_c`, `qd_isQDOptimal_iff`: with `q = c(s)` the quality model is the
  quantity model of `TIOPriceDiscrimination.NonlinearTwoType` with `V = c⁻¹` and unit cost `1`
  (utilities, feasibility, profits, welfare and optimal menus correspond).
* `claim_3_3_3_d` (Conclusion 3'): the high type buys the socially optimal quality, the low type
  a strictly lower than socially optimal quality; `footnote_3_33`: `c'(sᵢ) = θᵢ`;
  `qd_square_instance`.
* p. 152: in the quantity and quality models individual rationality of the lowest type and
  incentive compatibility imply individual rationality of every type (`claim_3_3_3_2_a`,
  `claim_3_3_3_2_b`); in the Chiang-Spatt waiting-time model of footnote 36 (`csUtil`,
  `footnote_3_36`) they do not (`claim_3_3_3_2_c`).

Departures (docs/corrections.md): the relabelling assumes `c(0) = 0` and `c` maps `[0, ∞)` onto
`[0, ∞)` (so `V` is defined on all costs); "it is not clear that the high-demand consumer derives
more net surplus" is made precise by a counterexample.
-/

namespace TIO.PriceDiscrimination

/-! ### The quality model (§3.3.3, p. 150) -/

/-- A quality cost function `c` (Tirole, §3.3.3, p. 150), increasing and convex on `s ≥ 0` with
`c(0) = 0`, together with its inverse `V = c⁻¹` on `[0, ∞)`. -/
structure QualityCost where
  /-- The unit cost `c(s)` of quality `s`. -/
  cost : ℝ → ℝ
  /-- The inverse `V(q) = c⁻¹(q)`: the quality obtained for cost `q`. -/
  inv : ℝ → ℝ
  cost_zero : cost 0 = 0
  cost_strictMonoOn : StrictMonoOn cost (Set.Ici 0)
  cost_convexOn : ConvexOn ℝ (Set.Ici 0) cost
  inv_nonneg : ∀ q, 0 ≤ q → 0 ≤ inv q
  inv_cost : ∀ s, 0 ≤ s → inv (cost s) = s
  cost_inv : ∀ q, 0 ≤ q → cost (inv q) = q

/-- The instance `c(s) = s²`, `V(q) = √q`. -/
noncomputable def qdSquareCost : QualityCost where
  cost s := s ^ 2
  inv := Real.sqrt
  cost_zero := by norm_num
  cost_strictMonoOn := fun a ha b _ hab => by
    simp only [Set.mem_Ici] at ha
    nlinarith
  cost_convexOn := convexOn_pow 2
  inv_nonneg q _ := Real.sqrt_nonneg q
  inv_cost s hs := Real.sqrt_sq hs
  cost_inv q hq := Real.sq_sqrt hq

/-- Utility `U = θs − p` of a consumer buying quality `s` at price `p` (Tirole, p. 150). -/
def qdUtil (θ s p : ℝ) : ℝ := θ * s - p

/-- Profit `lam(p₁ − c(s₁)) + (1 − lam)(p₂ − c(s₂))` from a two-type quality menu. -/
def qdProfit (C : QualityCost) (lam s₁ p₁ s₂ p₂ : ℝ) : ℝ :=
  lam * (p₁ - C.cost s₁) + (1 - lam) * (p₂ - C.cost s₂)

/-- A feasible two-type quality menu: `sᵢ ≥ 0`, individual rationality and incentive
compatibility for both types. -/
def QDFeasible (θ₁ θ₂ s₁ p₁ s₂ p₂ : ℝ) : Prop :=
  0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ qdUtil θ₁ s₁ p₁ ∧ 0 ≤ qdUtil θ₂ s₂ p₂ ∧
    qdUtil θ₂ s₁ p₁ ≤ qdUtil θ₂ s₂ p₂ ∧ qdUtil θ₁ s₂ p₂ ≤ qdUtil θ₁ s₁ p₁

/-- An optimal two-type quality menu. -/
def IsQDOptimal (C : QualityCost) (θ₁ θ₂ lam s₁ p₁ s₂ p₂ : ℝ) : Prop :=
  QDFeasible θ₁ θ₂ s₁ p₁ s₂ p₂ ∧ ∀ x₁ S₁ x₂ S₂, QDFeasible θ₁ θ₂ x₁ S₁ x₂ S₂ →
    qdProfit C lam x₁ S₁ x₂ S₂ ≤ qdProfit C lam s₁ p₁ s₂ p₂

/-- The reduced objective in quality terms,
`lam[θ₁s₁ − c(s₁)] + (1 − lam)[θ₂s₂ − c(s₂) − (θ₂ − θ₁)s₁]`. -/
def qdReduced (C : QualityCost) (θ₁ θ₂ lam s₁ s₂ : ℝ) : ℝ :=
  lam * (θ₁ * s₁ - C.cost s₁) + (1 - lam) * (θ₂ * s₂ - C.cost s₂ - (θ₂ - θ₁) * s₁)

/-- `(s₁, s₂)` solves the reduced quality problem over `s₁, s₂ ≥ 0`. -/
def IsQDReducedSolution (C : QualityCost) (θ₁ θ₂ lam s₁ s₂ : ℝ) : Prop :=
  0 ≤ s₁ ∧ 0 ≤ s₂ ∧ ∀ x y, 0 ≤ x → 0 ≤ y → qdReduced C θ₁ θ₂ lam x y ≤ qdReduced C θ₁ θ₂ lam s₁ s₂

theorem qd_cost_nonneg (C : QualityCost) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ C.cost s := by
  rw [← C.cost_zero]
  exact C.cost_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs

theorem qd_cost_pos (C : QualityCost) {s : ℝ} (hs : 0 < s) : 0 < C.cost s := by
  rw [← C.cost_zero]
  exact C.cost_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.le) hs

/-- **Claim** (Tirole, §3.3.3, p. 150). `c` increasing and convex implies that its inverse
`V = c⁻¹` is increasing and concave (and `V(0) = 0`). -/
theorem claim_3_3_3_a (C : QualityCost) :
    C.inv 0 = 0 ∧ StrictMonoOn C.inv (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) C.inv := by
  have hmono : StrictMonoOn C.inv (Set.Ici 0) := by
    intro a ha b hb hab
    by_contra hn
    rw [not_lt] at hn
    have := (C.cost_strictMonoOn.le_iff_le (Set.mem_Ici.2 (C.inv_nonneg b hb))
      (Set.mem_Ici.2 (C.inv_nonneg a ha))).2 hn
    rw [C.cost_inv b hb, C.cost_inv a ha] at this
    linarith
  refine ⟨by simpa [C.cost_zero] using C.inv_cost 0 le_rfl, hmono,
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩⟩
  simp only [smul_eq_mul, Set.mem_Ici] at hx hy ⊢
  have hs : 0 ≤ a * C.inv x + b * C.inv y :=
    add_nonneg (mul_nonneg ha (C.inv_nonneg x hx)) (mul_nonneg hb (C.inv_nonneg y hy))
  have hconv := C.cost_convexOn.2 (Set.mem_Ici.2 (C.inv_nonneg x hx))
    (Set.mem_Ici.2 (C.inv_nonneg y hy)) ha hb hab
  simp only [smul_eq_mul, C.cost_inv x hx, C.cost_inv y hy] at hconv
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have := hmono.monotoneOn (Set.mem_Ici.2 (qd_cost_nonneg C hs)) (Set.mem_Ici.2 hxy) hconv
  rwa [C.inv_cost _ hs] at this

/-- **Claim** (Tirole, §3.3.3, p. 150), the relabelling `q = c(s)`. For a price schedule `p(s)`
and `p̃(q) = p(V(q))`: `θs − p(s) = θV(q) − p̃(q)` at `q = c(s)`, the cost of quality `V(q)` is
`q` (linear in `q`, coefficient `1`), and the social surplus `θs − c(s)` is the net surplus
`θV(q) − 1·q`. -/
theorem claim_3_3_3_b (C : QualityCost) (P : ℝ → ℝ) {θ s : ℝ} (hs : 0 ≤ s) :
    qdUtil θ s (P s) = θ * C.inv (C.cost s) - (fun q => P (C.inv q)) (C.cost s) ∧
      (∀ q, 0 ≤ q → C.cost (C.inv q) = 1 * q) ∧
      θ * s - C.cost s = typeNetSurplus C.inv θ 1 (C.cost s) := by
  refine ⟨?_, fun q hq => by rw [one_mul, C.cost_inv q hq], ?_⟩
  · simp only [qdUtil, C.inv_cost s hs]
  · simp only [typeNetSurplus, C.inv_cost s hs, one_mul]

/-- **Claim** (Tirole, §3.3.3, p. 150), "at a formal level the two models are identical".
Quality menus with `sᵢ ≥ 0` correspond to quantity menus with `qᵢ = c(sᵢ)` for `V = c⁻¹` and
unit cost `1`: feasibility and profits agree, and every quantity menu with `qᵢ ≥ 0` arises from
the quality menu `sᵢ = V(qᵢ)`. -/
theorem claim_3_3_3_c (C : QualityCost) {θ₁ θ₂ lam s₁ p₁ s₂ p₂ q₁ q₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    (QDFeasible θ₁ θ₂ s₁ p₁ s₂ p₂ ↔
      NTFeasible C.inv θ₁ θ₂ (C.cost s₁) p₁ (C.cost s₂) p₂) ∧
    qdProfit C lam s₁ p₁ s₂ p₂ = ntProfit lam 1 (C.cost s₁) p₁ (C.cost s₂) p₂ ∧
    q₁ = C.cost (C.inv q₁) ∧ q₂ = C.cost (C.inv q₂) ∧ 0 ≤ C.inv q₁ ∧ 0 ≤ C.inv q₂ := by
  refine ⟨?_, by unfold qdProfit ntProfit; ring, (C.cost_inv q₁ hq₁).symm,
    (C.cost_inv q₂ hq₂).symm, C.inv_nonneg q₁ hq₁, C.inv_nonneg q₂ hq₂⟩
  unfold QDFeasible NTFeasible ntUtil qdUtil
  rw [C.inv_cost s₁ hs₁, C.inv_cost s₂ hs₂]
  exact ⟨fun h => ⟨qd_cost_nonneg C hs₁, qd_cost_nonneg C hs₂, h.2.2⟩,
    fun h => ⟨hs₁, hs₂, h.2.2⟩⟩

/-- Optimal menus correspond: a quality menu (`sᵢ ≥ 0`) is optimal iff the quantity menu
`qᵢ = c(sᵢ)` is optimal in the quantity model with `V = c⁻¹` and unit cost `1`. -/
theorem qd_isQDOptimal_iff (C : QualityCost) {θ₁ θ₂ lam s₁ p₁ s₂ p₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) :
    IsQDOptimal C θ₁ θ₂ lam s₁ p₁ s₂ p₂ ↔
      IsNTOptimal C.inv θ₁ θ₂ lam 1 (C.cost s₁) p₁ (C.cost s₂) p₂ := by
  have hc := fun {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    claim_3_3_3_c C (θ₁ := θ₁) (θ₂ := θ₂) (lam := lam) (p₁ := c) (p₂ := d) ha hb le_rfl le_rfl
  rw [IsQDOptimal, IsNTOptimal, (hc hs₁ hs₂).1, (hc hs₁ hs₂).2.1]
  refine and_congr_right fun _ => ⟨fun h x₁ S₁ x₂ S₂ hf => ?_, fun h x₁ S₁ x₂ S₂ hf => ?_⟩
  · have e₁ := C.cost_inv x₁ hf.1
    have e₂ := C.cost_inv x₂ hf.2.1
    have hi₁ := C.inv_nonneg x₁ hf.1
    have hi₂ := C.inv_nonneg x₂ hf.2.1
    rw [← e₁, ← e₂] at hf ⊢
    rw [← (hc (c := S₁) (d := S₂) hi₁ hi₂).2.1]
    exact h _ _ _ _ ((hc hi₁ hi₂).1.2 hf)
  · rw [(hc (c := S₁) (d := S₂) hf.1 hf.2.1).2.1]
    exact h _ _ _ _ ((hc hf.1 hf.2.1).1.1 hf)

/-- The reduced problems correspond: `ntReduced` at `qᵢ = c(sᵢ)` (with `V = c⁻¹`, unit cost
`1`) is `qdReduced`, so a solution of the quality reduced problem gives one of the quantity
reduced problem. -/
theorem qd_reducedSolution (C : QualityCost) {θ₁ θ₂ lam s₁ s₂ : ℝ}
    (h : IsQDReducedSolution C θ₁ θ₂ lam s₁ s₂) :
    IsNTReducedSolution C.inv θ₁ θ₂ lam 1 (C.cost s₁) (C.cost s₂) := by
  have e : ∀ x y, 0 ≤ x → 0 ≤ y →
      ntReduced C.inv θ₁ θ₂ lam 1 (C.cost x) (C.cost y) = qdReduced C θ₁ θ₂ lam x y := by
    intro x y hx hy
    unfold ntReduced qdReduced
    rw [C.inv_cost x hx, C.inv_cost y hy]
    ring
  refine ⟨qd_cost_nonneg C h.1, qd_cost_nonneg C h.2.1, fun x y hx hy => ?_⟩
  rw [← C.cost_inv x hx, ← C.cost_inv y hy, e _ _ (C.inv_nonneg x hx) (C.inv_nonneg y hy),
    e _ _ h.1 h.2.1]
  exact h.2.2 _ _ (C.inv_nonneg x hx) (C.inv_nonneg y hy)

/-- The socially optimal qualities of type `θ` (maximisers of `θs − c(s)` over `s ≥ 0`) are the
quantity-model demands at the price `1`, relabelled. -/
theorem qd_social_iff (C : QualityCost) {θ s : ℝ} (hs : 0 ≤ s) :
    (∀ x, 0 ≤ x → θ * x - C.cost x ≤ θ * s - C.cost s) ↔ IsTypeDemand C.inv θ 1 (C.cost s) := by
  constructor
  · intro h
    refine ⟨qd_cost_nonneg C hs, fun y hy => ?_⟩
    have := h (C.inv y) (C.inv_nonneg y hy)
    unfold typeNetSurplus
    rw [C.cost_inv y hy] at this
    rw [C.inv_cost s hs]
    linarith
  · intro h x hx
    have := h.2 (C.cost x) (qd_cost_nonneg C hx)
    unfold typeNetSurplus at this
    rw [C.inv_cost x hx, C.inv_cost s hs] at this
    linarith

/-- **Conclusion 3'** (Tirole, §3.3.3, p. 150). Let `(s₁, s₂)` solve the reduced quality problem
(`0 < lam < 1`, `0 < θ₁ < θ₂`). Then (i) the menu `(s₁, θ₁s₁)`, `(s₂, θ₂s₂ − (θ₂ − θ₁)s₁)` is an
optimal quality menu; (ii) the high-valuation consumers buy the socially optimal quality;
(iii) if `s₁ > 0` and `V = c⁻¹` is differentiable at `c(s₁)`, the low-valuation consumers buy a
quality strictly below every socially optimal quality for them. -/
theorem claim_3_3_3_d (C : QualityCost) {θ₁ θ₂ lam s₁ s₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (h : IsQDReducedSolution C θ₁ θ₂ lam s₁ s₂) :
    IsQDOptimal C θ₁ θ₂ lam s₁ (θ₁ * s₁) s₂ (θ₂ * s₂ - (θ₂ - θ₁) * s₁) ∧
      (∀ s, 0 ≤ s → θ₂ * s - C.cost s ≤ θ₂ * s₂ - C.cost s₂) ∧
      (0 < s₁ → DifferentiableAt ℝ C.inv (C.cost s₁) → ∀ so, 0 ≤ so →
        (∀ s, 0 ≤ s → θ₁ * s - C.cost s ≤ θ₁ * so - C.cost so) → s₁ < so) := by
  have hred := qd_reducedSolution C h
  have hV1 : 0 ≤ C.inv (C.cost s₁) := by rw [C.inv_cost s₁ h.1]; exact h.1
  have hopt := claim_3_5_1_1_d hl0.le hl1 h12.le hred hV1
  have e1 : θ₁ * C.inv (C.cost s₁) = θ₁ * s₁ := by rw [C.inv_cost s₁ h.1]
  have e2 : ntHighTariff C.inv θ₁ θ₂ (C.cost s₁) (C.cost s₂) = θ₂ * s₂ - (θ₂ - θ₁) * s₁ := by
    unfold ntHighTariff; rw [C.inv_cost s₁ h.1, C.inv_cost s₂ h.2.1]
  rw [e1, e2] at hopt
  refine ⟨(qd_isQDOptimal_iff C h.1 h.2.1).2 hopt, (qd_social_iff C h.2.1).2 (eq_3_6 hl1 hred),
    fun hs₁ hdiff so hso hsoc => ?_⟩
  have hV0 : C.inv 0 = 0 := (claim_3_3_3_a C).1
  obtain ⟨-, hlt, -, -⟩ := claim_3_5_1_1_f hl0 hl1 h1 h12 one_pos hV0 hred (qd_cost_pos C hs₁)
    hV1 hdiff
  have := hlt _ ((qd_social_iff C hso).1 hsoc)
  exact (C.cost_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 hso)).1 this

/-- **Footnote 33** (Tirole, p. 150). An interior socially optimal quality `sᵢ > 0` (maximising
`θᵢs − c(s)` over `s ≥ 0`) satisfies `c'(sᵢ) = θᵢ`. -/
theorem footnote_3_33 {c : ℝ → ℝ} {θ s d : ℝ} (hd : HasDerivAt c d s) (hs : 0 < s)
    (h : ∀ x, 0 ≤ x → θ * x - c x ≤ θ * s - c s) : d = θ := by
  have hmax : IsLocalMax (fun x => θ * x - c x) s := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact h x (le_of_lt hx)
  have hD : HasDerivAt (fun x => θ * x - c x) (θ * 1 - d) s :=
    ((hasDerivAt_id s).const_mul θ).sub hd
  have := hmax.hasDerivAt_eq_zero hD
  linarith

/-- A concrete instance of Conclusion 3' with `c(s) = s²`, `lam = 3/4`, `θ₁ = 2`, `θ₂ = 3`: the
optimal qualities are `s₁ = 5/6` (below the socially optimal `1`) and `s₂ = 3/2` (socially
optimal), at prices `5/3` and `11/3`. -/
theorem qd_square_instance :
    IsQDOptimal qdSquareCost 2 3 (3 / 4) (5 / 6) (5 / 3) (3 / 2) (11 / 3) ∧
      (∀ s, 0 ≤ s → 3 * s - qdSquareCost.cost s ≤ 3 * (3 / 2) - qdSquareCost.cost (3 / 2)) ∧
      (5 / 6 : ℝ) < 1 := by
  have hred : IsQDReducedSolution qdSquareCost 2 3 (3 / 4) (5 / 6) (3 / 2) := by
    refine ⟨by norm_num, by norm_num, fun x y _ _ => ?_⟩
    simp only [qdReduced, qdSquareCost]
    nlinarith [sq_nonneg (x - 5 / 6), sq_nonneg (y - 3 / 2)]
  obtain ⟨hopt, hsoc, hlow⟩ := claim_3_3_3_d qdSquareCost (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hred
  refine ⟨?_, hsoc, ?_⟩
  · convert hopt using 2 <;> norm_num
  · refine hlow (by norm_num) ?_ 1 (by norm_num) fun s _ => ?_
    · exact (Real.hasDerivAt_sqrt (by simp [qdSquareCost])).differentiableAt
    · simp only [qdSquareCost]
      nlinarith [sq_nonneg (s - 1)]

/-! ### Individual rationality (p. 152) -/

/-- **Claim** (Tirole, §3.3.3.2, p. 152), quantity model. With any set of types, incentive
compatibility and individual rationality of the lowest-demand type `i₀` imply individual
rationality of every type (higher types get more net surplus from `i₀`'s bundle, given
`V(q_{i₀}) ≥ 0`). -/
theorem claim_3_3_3_2_a {ι : Type*} {V : ℝ → ℝ} {θ q T : ι → ℝ} {i₀ : ι}
    (hlow : ∀ i, θ i₀ ≤ θ i) (hV : 0 ≤ V (q i₀))
    (hIC : ∀ i, ntUtil V (θ i) (q i₀) (T i₀) ≤ ntUtil V (θ i) (q i) (T i))
    (hIR : 0 ≤ ntUtil V (θ i₀) (q i₀) (T i₀)) (i : ι) : 0 ≤ ntUtil V (θ i) (q i) (T i) := by
  have h := hIC i
  unfold ntUtil at *
  nlinarith [mul_nonneg (sub_nonneg.2 (hlow i)) hV]

/-- **Claim** (Tirole, §3.3.3.2, p. 152), quality model: the same with `U = θs − p` and
qualities `s ≥ 0`. -/
theorem claim_3_3_3_2_b {ι : Type*} {θ s p : ι → ℝ} {i₀ : ι} (hlow : ∀ i, θ i₀ ≤ θ i)
    (hs : 0 ≤ s i₀) (hIC : ∀ i, qdUtil (θ i) (s i₀) (p i₀) ≤ qdUtil (θ i) (s i) (p i))
    (hIR : 0 ≤ qdUtil (θ i₀) (s i₀) (p i₀)) (i : ι) : 0 ≤ qdUtil (θ i) (s i) (p i) := by
  have h := hIC i
  unfold qdUtil at *
  nlinarith [mul_nonneg (sub_nonneg.2 (hlow i)) hs]

/-- The Chiang-Spatt utility `v(θ) − θt − p` of a consumer with unit demand, valuation `v(θ)`,
waiting time `t` and price `p` (Tirole, p. 151, fn. 36). -/
def csUtil (v : ℝ → ℝ) (θ t p : ℝ) : ℝ := v θ - θ * t - p

/-- **Footnote 36** (Tirole, p. 151), the Chiang-Spatt model `v(θ) − θt − p` (`v' > 0`): the
consumers with the highest willingness to pay are those with the highest distaste for waiting.
Precisely, type `θ₂ > θ₁` values a reduction of the waiting time more,
`[U(θ₂, t, p) − U(θ₂, t', p')] − [U(θ₁, t, p) − U(θ₁, t', p')] = (θ₂ − θ₁)(t' − t)`, and gets
more net surplus than `θ₁` from a bundle `(t, p)` iff `(θ₂ − θ₁)t ≤ v(θ₂) − v(θ₁)`. -/
theorem footnote_3_36 (v : ℝ → ℝ) (θ₁ θ₂ t p t' p' : ℝ) :
    (csUtil v θ₂ t p - csUtil v θ₂ t' p') - (csUtil v θ₁ t p - csUtil v θ₁ t' p') =
        (θ₂ - θ₁) * (t' - t) ∧
      (csUtil v θ₁ t p ≤ csUtil v θ₂ t p ↔ (θ₂ - θ₁) * t ≤ v θ₂ - v θ₁) := by
  unfold csUtil
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Claim** (Tirole, §3.3.3.2, p. 152), "it is not clear that the high-demand consumer
derives more net surplus": in the waiting-time model individual rationality of the lowest type
does not imply that of higher types. With `v(θ) = 3 + θ` (`v' = 1 > 0`), `θ₁ = 1`, `θ₂ = 2` and
the single bundle `t = 2`, `p = 2` (incentive compatibility is trivial), type `θ₁` gets `0`
and type `θ₂` gets `−1`. -/
theorem claim_3_3_3_2_c :
    StrictMono (fun θ : ℝ => 3 + θ) ∧ (∀ θ : ℝ, HasDerivAt (fun x : ℝ => 3 + x) 1 θ) ∧
      0 ≤ csUtil (fun θ => 3 + θ) 1 2 2 ∧ csUtil (fun θ => 3 + θ) 2 2 2 < 0 := by
  refine ⟨fun a b h => by simpa using h, fun θ => by simpa using (hasDerivAt_id θ).const_add 3,
    by norm_num [csUtil], by norm_num [csUtil]⟩

end TIO.PriceDiscrimination
