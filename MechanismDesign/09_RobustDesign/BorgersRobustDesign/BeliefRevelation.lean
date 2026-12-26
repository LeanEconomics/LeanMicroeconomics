/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.CommonPrior
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Belief revelation

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.6 and its discussion
(pp. 183-185), for agents with quasi-linear, possibly interdependent utilities `uᵢ(a, θ) - tᵢ`.

* `proposition_10_6`: on a finite type space in which no belief of an agent is a convex combination
  of his other beliefs, only the incentive constraints between types with *the same* belief matter:
  the payments can be changed, without changing interim expected payments, so that the mechanism
  becomes Bayesian incentive-compatible. The book only sketches the proof. `proposition_10_6_iff`
  adds that the constraints between types with the same belief are also necessary.
* `exists_scoring`: payments which reveal beliefs. The book uses Farkas's lemma; here the belief is
  separated from the convex hull of the other beliefs.
* `claim_10_7_utility_unchanged`, `claim_10_7_expected_payment`: interim utilities do not change,
  and with a common prior the expected payments do not change either (pp. 184-185).
* `claim_10_7_no_full_extraction`: types with the same belief and different values prevent full
  extraction of the surplus (p. 185).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T : ι → Type*} {A : Type*} {𝒯 : TypeSpace Θ T}

/-! ## Payments which reveal beliefs -/

theorem expect_mix {X : Type*} (μ ν : Lottery X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (f : X → ℝ) :
    expect (Convexity.StdSimplex.duple μ ν ha hb hab).join f = a * expect μ f + b * expect ν f := by
  classical
  rw [expect_join]
  unfold expect
  rw [Convexity.StdSimplex.weights_duple, Finsupp.sum_add_index' (by simp) (by intros; ring)]
  simp

/-- **Revelation of beliefs** (Börgers, p. 184). If the belief `β` is not a convex combination of
the other beliefs which agent `i` may hold, there are payments, as a function of the types of the
others, with expected value zero under `β` and positive expected value under every other belief of
`i`. -/
theorem exists_scoring [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.BeliefsConvexlyIndependent) (i : ι)
    (x : T i) : ∃ z : Others T i → ℝ, expect (𝒯.belief i x) z = 0 ∧
      ∀ y, 𝒯.belief i y ≠ 𝒯.belief i x → 0 < expect (𝒯.belief i y) z := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (T i)
  let vec : T i → Others T i → ℝ := fun y o => (𝒯.belief i y).weights o
  let K : Set (Others T i → ℝ) := {b | ∃ w : Lottery (T i),
    (∀ y ∈ w.weights.support, 𝒯.belief i y ≠ 𝒯.belief i x) ∧
      ∀ o, b o = expect w fun y => vec y o}
  have hconv : Convex ℝ K := by
    rintro b ⟨w, hw, hb⟩ b' ⟨w', hw', hb'⟩ s s' hs hs' hss
    refine ⟨(Convexity.StdSimplex.duple w w' hs hs' hss).join, fun y hy => ?_, fun o => ?_⟩
    · by_contra hne
      have h0 : ∀ v : Lottery (T i), (∀ y ∈ v.weights.support, 𝒯.belief i y ≠ 𝒯.belief i x) →
          expect v (fun y' => if y' = y then 1 else 0) = 0 := fun v hv => by
        rw [expect_single]
        by_contra h1
        exact hv y (Finsupp.mem_support_iff.2 h1) hne
      have h2 := expect_mix w w' hs hs' hss fun y' => if y' = y then 1 else 0
      rw [h0 w hw, h0 w' hw', expect_single] at h2
      exact Finsupp.mem_support_iff.1 hy (by simpa using h2)
    · rw [expect_mix, ← hb, ← hb']
      simp
  let G : Set (Others T i → ℝ) := vec '' {y | 𝒯.belief i y ≠ 𝒯.belief i x}
  have hGK : convexHull ℝ G ⊆ K := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨dirac y, fun y' hy' => ?_, fun o => by rw [expect_dirac]⟩
    rw [mem_support_dirac.1 hy']
    exact hy
  have hx : vec x ∉ convexHull ℝ G := by
    intro hmem
    obtain ⟨w, hw, hb⟩ := hGK hmem
    refine h i x ⟨w, hw, lottery_ext_expect fun f => ?_⟩
    rw [expect_bind, expect_eq_sum]
    have h1 : ∀ o, (𝒯.belief i x).weights o = expect w fun y => (𝒯.belief i y).weights o := hb
    simp only [h1, expect_eq_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hclosed : IsClosed (convexHull ℝ G) :=
    ((Set.toFinite G).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, c, hfx, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ G) hclosed hx
  have hlin : ∀ y, expect (𝒯.belief i y) (fun o => f (Pi.single o 1)) = f (vec y) := by
    intro y
    rw [expect_eq_sum, ← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext o'
    simp [Pi.single_apply, eq_comm]
  refine ⟨fun o => f (Pi.single o 1) - f (vec x), ?_, fun y hy => ?_⟩
  · rw [expect_sub, hlin, expect_const, sub_self]
  · rw [expect_sub, hlin, expect_const]
    have := hf (vec y) (subset_convexHull ℝ G ⟨y, hy, rfl⟩)
    linarith

/-! ## Proposition 10.6 -/

variable [DecidableEq ι] {u : ι → A → ((i : ι) → Θ i) → ℝ} {q : ((i : ι) → T i) → A}
  {t : ι → ((i : ι) → T i) → ℝ}

/-- Condition (ii) of Proposition 10.6 (Börgers, p. 183): no type gains by pretending to be another
type with the same belief. -/
def IsPayoffTypeIC (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) : Prop :=
  ∀ i x y, 𝒯.belief i x = 𝒯.belief i y →
    reportUtility u 𝒯 q t i x y ≤ reportUtility u 𝒯 q t i x x

/-- The interim expected payment after a report depends only on the belief of the reporting type. -/
theorem interimPayment_congr {i : ι} {x y : T i} (h : 𝒯.belief i x = 𝒯.belief i y) (r : T i) :
    interimPayment 𝒯 t i x r = interimPayment 𝒯 t i y r := by
  unfold interimPayment
  rw [h]

/-- **Proposition 10.6** (Börgers, p. 183). Consider a finite type space such that (i) for every
agent no element of the set of beliefs which he may hold is a convex combination of the other
elements, and a direct mechanism `(q, t)` such that (ii) no type gains by pretending to be another
type with the same belief. Then there are payments `t'` such that `(q, t')` is Bayesian
incentive-compatible, and such that the interim expected payments of all types are the same in the
two mechanisms. The alternative implemented is `q τ` in both. -/
theorem proposition_10_6 [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.BeliefsConvexlyIndependent)
    (hIC : IsPayoffTypeIC u 𝒯 q t) :
    ∃ t' : ι → ((i : ι) → T i) → ℝ, IsBayesianIC u 𝒯 q t' ∧
      ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x := by
  classical
  -- the payments for the revelation of beliefs depend only on the reported belief
  have hz : ∀ i, ∀ β : Set.range (𝒯.belief i), ∃ z : Others T i → ℝ, expect β.1 z = 0 ∧
      ∀ y, 𝒯.belief i y ≠ β.1 → 0 < expect (𝒯.belief i y) z := by
    rintro i ⟨_, x, rfl⟩
    exact exists_scoring h i x
  choose Z hZ0 hZ using hz
  let z : (i : ι) → T i → Others T i → ℝ := fun i x => Z i ⟨_, x, rfl⟩
  -- a multiple which outweighs all other gains
  let gain : (Σ i, T i × T i) → ℝ := fun p =>
    (reportUtility u 𝒯 q t p.1 p.2.1 p.2.2 - reportUtility u 𝒯 q t p.1 p.2.1 p.2.1) /
      expect (𝒯.belief p.1 p.2.1) (z p.1 p.2.2)
  obtain ⟨c, hc⟩ := (Set.finite_range gain).bddAbove
  let t' : ι → ((i : ι) → T i) → ℝ := fun i τ => t i τ + c * z i (τ i) (others i τ)
  have hpay : ∀ i x y, interimPayment 𝒯 t' i x y =
      interimPayment 𝒯 t i x y + c * expect (𝒯.belief i x) (z i y) := by
    intro i x y
    simp only [interimPayment, t', combine_same, others_combine]
    rw [expect_add, expect_const_mul]
  have hself : ∀ i x y, 𝒯.belief i x = 𝒯.belief i y → expect (𝒯.belief i x) (z i y) = 0 := by
    intro i x y hxy
    rw [hxy]
    exact hZ0 i ⟨_, y, rfl⟩
  refine ⟨t', fun i x y => ?_, fun i x => by rw [hpay, hself i x x rfl, mul_zero, add_zero]⟩
  have h1 : ∀ y, reportUtility u 𝒯 q t' i x y =
      reportUtility u 𝒯 q t i x y - c * expect (𝒯.belief i x) (z i y) := fun y => by
    rw [reportUtility_eq, reportUtility_eq, hpay]; ring
  rw [h1, h1, hself i x x rfl]
  by_cases hxy : 𝒯.belief i x = 𝒯.belief i y
  · rw [hself i x y hxy]
    simpa using hIC i x y hxy
  · have hpos : 0 < expect (𝒯.belief i x) (z i y) := hZ i ⟨_, y, rfl⟩ x hxy
    have h2 : gain ⟨i, x, y⟩ ≤ c := hc ⟨_, rfl⟩
    have h3 := (div_le_iff₀ hpos).1 h2
    dsimp only at h3
    linarith

/-- Condition (ii) of Proposition 10.6 is also necessary: under condition (i) the interim expected
payments of `(q, t)` are those of some Bayesian incentive-compatible mechanism with the rule `q` if
and only if no type gains by pretending to be another type with the same belief. -/
theorem proposition_10_6_iff [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.BeliefsConvexlyIndependent) :
    (∃ t' : ι → ((i : ι) → T i) → ℝ, IsBayesianIC u 𝒯 q t' ∧
      ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) ↔ IsPayoffTypeIC u 𝒯 q t := by
  refine ⟨?_, proposition_10_6 h⟩
  rintro ⟨t', hIC, hpay⟩ i x y hxy
  have h1 := hIC i x y
  rw [reportUtility_eq, reportUtility_eq, interimPayment_congr hxy, hpay, hpay] at h1
  rw [reportUtility_eq, reportUtility_eq, interimPayment_congr hxy]
  exact h1

/-- If interim expected payments do not change, interim expected utilities do not change (Börgers,
p. 184); in particular individual rationality is preserved. -/
theorem claim_10_7_utility_unchanged {t' : ι → ((i : ι) → T i) → ℝ}
    (h : ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) :
    (∀ i x, reportUtility u 𝒯 q t' i x x = reportUtility u 𝒯 q t i x x) ∧
      (IsInterimIR u 𝒯 q t' ↔ IsInterimIR u 𝒯 q t) := by
  have h1 : ∀ i x, reportUtility u 𝒯 q t' i x x = reportUtility u 𝒯 q t i x x := fun i x => by
    rw [reportUtility_eq, reportUtility_eq, h]
  exact ⟨h1, by simp only [IsInterimIR, h1]⟩

/-! ## The expected payments under a common prior -/

/-- Under a common prior the expected value of a function of the types can be computed in two steps:
first conditional on the type of agent `i`, then over the types of agent `i`. -/
theorem TypeSpace.IsCommonPrior.expect_eq [Finite ι] {μ : Lottery ((i : ι) → T i)}
    (h : 𝒯.IsCommonPrior μ) (i : ι) [Fintype (T i)] [∀ j, Finite (T j)]
    (f : ((i : ι) → T i) → ℝ) :
    expect μ f = ∑ x, TypeSpace.marginal μ i x *
      expect (𝒯.belief i x) fun η => f (combine i x η) := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (T j) := fun j => Fintype.ofFinite _
  rw [expect_eq_sum, ← (Equiv.piSplitAt i T).symm.sum_comp, Fintype.sum_prod_type]
  simp only [expect_eq_sum, Finset.mul_sum]
  have hfin : ‹∀ j, Fintype (T j)› i = ‹Fintype (T i)› := Subsingleton.elim _ _
  refine Finset.sum_congr (by rw [hfin]) fun x _ => Finset.sum_congr rfl fun η _ => ?_
  change μ.weights (combine i x η) * f (combine i x η) = _
  rw [h.weights_eq i (combine i x η), combine_same, others_combine]
  ring

/-- With a common prior which the designer shares, a change of the payments which keeps the interim
expected payments also keeps the expected payments (Börgers, p. 184). -/
theorem claim_10_7_expected_payment [Finite ι] [∀ i, Finite (T i)]
    {μ : Lottery ((i : ι) → T i)} (hμ : 𝒯.IsCommonPrior μ) {t' : ι → ((i : ι) → T i) → ℝ}
    (h : ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) (i : ι) :
    expect μ (t' i) = expect μ (t i) := by
  have := Fintype.ofFinite (T i)
  rw [hμ.expect_eq i, hμ.expect_eq i]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (h i x)

/-! ## The limits of surplus extraction -/

/-- **No full extraction** (Börgers, p. 185). Consider a single good and private values, `θᵢ` being
the value of agent `i`, where `q τ i` is the probability with which `i` gets the good. If the types
`x` and `y` of agent `i` have the same belief and `x` has the higher value, then in every Bayesian
incentive-compatible, individually rational mechanism the utility of `x` is at least the difference
of the values times the probability with which `y` expects to get the good. If this probability is
positive, the surplus of `x` is not extracted. -/
theorem claim_10_7_no_full_extraction {𝒯 : TypeSpace (fun _ : ι => ℝ) T}
    {q : ((i : ι) → T i) → ι → ℝ} {t : ι → ((i : ι) → T i) → ℝ}
    (hIC : IsBayesianIC (fun i a θ => θ i * a i) 𝒯 q t)
    (hIR : IsInterimIR (fun i a θ => θ i * a i) 𝒯 q t) {i : ι} {x y : T i}
    (hb : 𝒯.belief i x = 𝒯.belief i y) :
    (𝒯.payoffType i x - 𝒯.payoffType i y) *
        expect (𝒯.belief i y) (fun η => q (combine i y η) i) ≤
      reportUtility (fun i a θ => θ i * a i) 𝒯 q t i x x := by
  have h1 := hIC i x y
  have h2 := hIR i y
  have h3 : ∀ w, 𝒯.belief i w = 𝒯.belief i y → reportUtility (fun i a θ => θ i * a i) 𝒯 q t i w y =
      𝒯.payoffType i w * expect (𝒯.belief i y) (fun η => q (combine i y η) i) -
        interimPayment 𝒯 t i y y := by
    intro w hw
    rw [reportUtility_eq, interimPayment_congr hw, reportValue, hw, ← expect_const_mul]
    simp
  rw [h3 x hb] at h1
  rw [h3 y rfl] at h2
  linarith

end Borgers.RobustDesign
