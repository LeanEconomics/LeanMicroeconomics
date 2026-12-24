/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationBasic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability

/-!
# The four functions theorem on product spaces, and the affiliation order on measures

Krishna, *Auction Theory*, Appendix D, pp. 285-288, uses without proof that affiliation passes to
marginals and that conditional expectations of nondecreasing functions are monotone. Both follow
from the four functions theorem of Ahlswede and Daykin for product measures on `ℝⁿ` (Karlin and
Rinott, 1980), which is proved here. Mathlib has it for finite distributive lattices only.

* `AffLE μ ν` ("`ν` dominates `μ` in the affiliation order") says that the four functions
  inequality holds with `μ` under the smaller and `ν` under the larger points.
  `AffiliatedLaw μ` is `AffLE μ μ`.
* `affiliatedLaw_of_linearOrder`, `AffLE.prod`, `AffLE.pi`: any measure on a chain, and products.
* `AffLE.withDensity`, `AffLE.restrict`, `AffLE.map`: densities, sets, images.
* `AffLE.integral_mul_le`, `AffLE.integral_div_le`: means of nondecreasing functions are ordered
  (Holley's inequality). Only integrability is assumed, not boundedness.
* `AffiliatedLaw.integral_mul_integral_le`: the FKG inequality.
-/

namespace Krishna.Foundations

open MeasureTheory
open scoped ENNReal

variable {α β : Type*}

/-- The affiliation order on measures on a lattice: the four functions inequality holds with `μ`
attached to the points `x` and `x ⊓ y`, and `ν` to the points `y` and `x ⊔ y`. For measures with
densities `p` and `q` with respect to a product measure it follows from
`p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)`, see `AffLE.withDensity`; for two distributions on the line this
is likelihood ratio dominance. -/
def AffLE [Lattice α] [MeasurableSpace α] (μ ν : Measure α) : Prop :=
  ∀ f₁ f₂ f₃ f₄ : α → ℝ≥0∞, Measurable f₁ → Measurable f₂ → Measurable f₃ → Measurable f₄ →
    (∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) →
    (∫⁻ x, f₁ x ∂μ) * ∫⁻ x, f₂ x ∂ν ≤ (∫⁻ x, f₃ x ∂ν) * ∫⁻ x, f₄ x ∂μ

/-- A measure is affiliated if it satisfies the four functions inequality. This holds for the law
of affiliated random variables in the sense of (D.1), see `affiliatedLaw_withDensity`. -/
def AffiliatedLaw [Lattice α] [MeasurableSpace α] (μ : Measure α) : Prop :=
  AffLE μ μ

/-- The two-point inequality behind the one-dimensional case: `a, b ≤ c` and `a b ≤ c d` give
`a + b ≤ c + d`. -/
theorem fourFunctions_add_le {a b c d : ℝ≥0∞} (hac : a ≤ c) (hbc : b ≤ c)
    (h : a * b ≤ c * d) : a + b ≤ c + d := by
  by_cases hc : c = ∞
  · simp [hc]
  by_cases hd : d = ∞
  · simp [hd]
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hc hac
  have hb : b ≠ ∞ := ne_top_of_le_ne_top hc hbc
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  lift d to NNReal using hd
  norm_cast at *
  rcases eq_or_lt_of_le (zero_le (a := c)) with h0 | h0
  · subst h0
    have ha : a = 0 := le_antisymm hac (zero_le (a := a))
    have hb : b = 0 := le_antisymm hbc (zero_le (a := b))
    simp [ha, hb]
  · have h1 : (a : ℝ) ≤ c := by exact_mod_cast hac
    have h2 : (b : ℝ) ≤ c := by exact_mod_cast hbc
    have h3 : (a : ℝ) * b ≤ c * d := by exact_mod_cast h
    have h4 : (0 : ℝ) < c := by exact_mod_cast h0
    have : (a : ℝ) + b ≤ c + d := by
      by_contra hcon
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    exact_mod_cast this

/-- **Four functions theorem in dimension one**: every measure on a chain is affiliated. -/
theorem affiliatedLaw_of_linearOrder [LinearOrder α] [MeasurableSpace α] (μ : Measure α) :
    AffiliatedLaw μ := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h
  have expand : ∀ f g : α → ℝ≥0∞, Measurable f → Measurable g →
      ∫⁻ x, ∫⁻ y, (f x * g y + f y * g x) ∂μ ∂μ =
        2 * ((∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ) := by
    intro f g hf hg
    have inner : ∀ x, ∫⁻ y, (f x * g y + f y * g x) ∂μ =
        f x * (∫⁻ y, g y ∂μ) + (∫⁻ y, f y ∂μ) * g x := fun x => by
      rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg,
        lintegral_mul_const _ hf]
    simp only [inner]
    rw [lintegral_add_left (hf.mul_const _), lintegral_mul_const _ hf,
      lintegral_const_mul _ hg, two_mul]
  have key : ∫⁻ x, ∫⁻ y, (f₁ x * f₂ y + f₁ y * f₂ x) ∂μ ∂μ ≤
      ∫⁻ x, ∫⁻ y, (f₃ x * f₄ y + f₃ y * f₄ x) ∂μ ∂μ := by
    refine lintegral_mono fun x => lintegral_mono fun y => ?_
    have main : ∀ x y : α, x ≤ y →
        f₁ x * f₂ y + f₁ y * f₂ x ≤ f₃ y * f₄ x + f₃ x * f₄ y := by
      intro x y hxy
      have e1 := h x y
      have e2 := h y x
      rw [sup_eq_right.2 hxy, inf_eq_left.2 hxy] at e1
      rw [sup_eq_left.2 hxy, inf_eq_right.2 hxy] at e2
      refine fourFunctions_add_le e1 e2 ?_
      have e3 := h x x
      have e4 := h y y
      rw [sup_idem, inf_idem] at e3 e4
      calc f₁ x * f₂ y * (f₁ y * f₂ x) = f₁ x * f₂ x * (f₁ y * f₂ y) := by ring
        _ ≤ f₃ x * f₄ x * (f₃ y * f₄ y) := mul_le_mul' e3 e4
        _ = _ := by ring
    rcases le_total x y with hxy | hxy
    · exact (main x y hxy).trans_eq (add_comm _ _)
    · exact (add_comm _ _).trans_le (main y x hxy)
  rw [expand _ _ h₁ h₂, expand _ _ h₃ h₄] at key
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- Two measures on a lattice are ordered if almost every point of the first lies below almost
every point of the second. -/
theorem AffLE.of_forall_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, x ≤ y) : AffLE μ ν := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [← lintegral_mul_const _ h₁, mul_comm (∫⁻ x, f₃ x ∂ν), ← lintegral_mul_const _ h₄]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  rw [← lintegral_const_mul _ h₂, ← lintegral_const_mul _ h₃]
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hxy
  have := hf x y
  rwa [sup_eq_right.2 hxy, inf_eq_left.2 hxy, mul_comm (f₃ y)] at this

/-- The affiliation order is preserved by independent products. -/
theorem AffLE.prod [Lattice α] [MeasurableSpace α] [Lattice β] [MeasurableSpace β]
    {μ ν : Measure α} {μ' ν' : Measure β} [SFinite μ'] [SFinite ν'] (h : AffLE μ ν)
    (h' : AffLE μ' ν') : AffLE (μ.prod μ') (ν.prod ν') := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [lintegral_prod _ h₁.aemeasurable, lintegral_prod _ h₂.aemeasurable,
    lintegral_prod _ h₃.aemeasurable, lintegral_prod _ h₄.aemeasurable]
  refine h _ _ _ _ h₁.lintegral_prod_right' h₂.lintegral_prod_right' h₃.lintegral_prod_right'
    h₄.lintegral_prod_right' fun x x' => ?_
  exact h' _ _ _ _ (h₁.comp measurable_prodMk_left) (h₂.comp measurable_prodMk_left)
    (h₃.comp measurable_prodMk_left) (h₄.comp measurable_prodMk_left)
    fun y y' => hf (x, y) (x', y')

/-- The affiliation order is preserved by measurable maps that preserve joins and meets. In
particular marginals of affiliated laws, and coordinatewise nondecreasing transformations of
affiliated variables, are affiliated. -/
theorem AffLE.map [Lattice α] [MeasurableSpace α] [Lattice β] [MeasurableSpace β]
    {μ ν : Measure α} (h : AffLE μ ν) {φ : α → β} (hφ : Measurable φ)
    (hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) (hinf : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    AffLE (μ.map φ) (ν.map φ) := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [lintegral_map h₁ hφ, lintegral_map h₂ hφ, lintegral_map h₃ hφ, lintegral_map h₄ hφ]
  refine h _ _ _ _ (h₁.comp hφ) (h₂.comp hφ) (h₃.comp hφ) (h₄.comp hφ) fun x y => ?_
  simp only [hsup, hinf]
  exact hf _ _

/-- **Four functions theorem on `ℝⁿ`** (used in Krishna, Appendix D, without statement), for a
product of measures on chains, or on any lattices where the inequality is known. -/
theorem AffLE.pi_fin {n : ℕ} {γ : Fin n → Type*} [∀ i, Lattice (γ i)]
    [∀ i, MeasurableSpace (γ i)] {μ ν : ∀ i, Measure (γ i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, AffLE (μ i) (ν i)) :
    AffLE (Measure.pi μ) (Measure.pi ν) := by
  induction n with
  | zero =>
    refine AffLE.of_forall_le (Filter.Eventually.of_forall fun x =>
      Filter.Eventually.of_forall fun y => ?_)
    exact fun i => i.elim0
  | succ n ih =>
    have h2 := (h 0).prod (ih fun j => h (Fin.succAbove 0 j))
    have e1 := (measurePreserving_piFinSuccAbove μ 0).symm.map_eq
    have e2 := (measurePreserving_piFinSuccAbove ν 0).symm.map_eq
    rw [← e1, ← e2]
    have e3 : ∀ z, (MeasurableEquiv.piFinSuccAbove γ 0).symm z = Fin.insertNth 0 z.1 z.2 :=
      fun _ => rfl
    refine h2.map (MeasurableEquiv.measurable _) (fun x y => ?_) fun x y => ?_
    all_goals
      rw [e3, e3, e3]
      funext i
      revert i
      rw [Fin.forall_iff_succAbove 0]
      refine ⟨?_, fun j => ?_⟩
      · simp only [Pi.sup_apply, Pi.inf_apply, Fin.insertNth_apply_same]
        rfl
      · simp only [Pi.sup_apply, Pi.inf_apply, Fin.insertNth_apply_succAbove]
        rfl

/-- **Four functions theorem on `ℝ^ι`**, for a finite index type. -/
theorem AffLE.pi {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, Lattice (γ i)]
    [∀ i, MeasurableSpace (γ i)] {μ ν : ∀ i, Measure (γ i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, AffLE (μ i) (ν i)) :
    AffLE (Measure.pi μ) (Measure.pi ν) := by
  let e := (Fintype.equivFin ι).symm
  have h2 := AffLE.pi_fin (μ := fun i => μ (e i)) (ν := fun i => ν (e i)) fun i => h (e i)
  rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft ν e).map_eq]
  refine h2.map (MeasurableEquiv.measurable _) (fun x y => ?_) fun x y => ?_
  all_goals
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- A product of σ-finite measures on chains is affiliated: independent variables are
affiliated. -/
theorem affiliatedLaw_pi {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, LinearOrder (γ i)]
    [∀ i, MeasurableSpace (γ i)] (μ : ∀ i, Measure (γ i)) [∀ i, SigmaFinite (μ i)] :
    AffiliatedLaw (Measure.pi μ) :=
  AffLE.pi fun i => affiliatedLaw_of_linearOrder (μ i)

/-- **Nondecreasing transformations preserve affiliation** (Krishna, p. 285, consequence of
(D.1)): if `X` has an affiliated law then so has the vector of the `φ i (X i)`, for nondecreasing
`φ i`, which need not be continuous or strictly increasing. -/
theorem AffiliatedLaw.map_monotone {ι : Type*} {μ : Measure (ι → ℝ)} (h : AffiliatedLaw μ)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, Monotone (φ i)) :
    AffiliatedLaw (μ.map fun x i => φ i (x i)) :=
  AffLE.map h (measurable_pi_iff.2 fun i => (hφ i).measurable.comp (measurable_pi_apply i))
    (fun x y => funext fun i => (hφ i).map_sup (x i) (y i))
    fun x y => funext fun i => (hφ i).map_inf (x i) (y i)

/-- Lebesgue measure on `ℝ^ι` is affiliated. -/
theorem affiliatedLaw_volume_pi (ι : Type*) [Fintype ι] :
    AffiliatedLaw (volume : Measure (ι → ℝ)) :=
  affiliatedLaw_pi fun _ => volume

/-- The product of two affiliated laws is affiliated. -/
theorem AffiliatedLaw.prod [Lattice α] [MeasurableSpace α] [Lattice β] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] (h : AffiliatedLaw μ) (h' : AffiliatedLaw ν) :
    AffiliatedLaw (μ.prod ν) :=
  AffLE.prod h h'

/-- Lebesgue measure on the plane is affiliated. -/
theorem affiliatedLaw_volume_prod : AffiliatedLaw (volume : Measure (ℝ × ℝ)) :=
  (affiliatedLaw_of_linearOrder volume).prod (affiliatedLaw_of_linearOrder volume)

/-- Densities that satisfy the two-function form of (D.1) order the measures. -/
theorem AffLE.withDensity [Lattice α] [MeasurableSpace α] {μ ν : Measure α} (h : AffLE μ ν)
    {p q : α → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (hpq : ∀ x y, p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)) :
    AffLE (μ.withDensity p) (ν.withDensity q) := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hp h₁,
    lintegral_withDensity_eq_lintegral_mul _ hq h₂,
    lintegral_withDensity_eq_lintegral_mul _ hq h₃,
    lintegral_withDensity_eq_lintegral_mul _ hp h₄]
  refine h _ _ _ _ (hp.mul h₁) (hq.mul h₂) (hq.mul h₃) (hp.mul h₄) fun x y => ?_
  simp only [Pi.mul_apply]
  calc p x * f₁ x * (q y * f₂ y) = p x * q y * (f₁ x * f₂ y) := by ring
    _ ≤ q (x ⊔ y) * p (x ⊓ y) * (f₃ (x ⊔ y) * f₄ (x ⊓ y)) := mul_le_mul' (hpq x y) (hf x y)
    _ = _ := by ring

/-- Real densities `p`, `q ≥ 0` with `p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)` order the measures. -/
theorem AffLE.withDensity_ofReal [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hpq : ∀ x y, p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)) :
    AffLE (μ.withDensity fun x => ENNReal.ofReal (p x))
      (ν.withDensity fun x => ENNReal.ofReal (q x)) := by
  refine h.withDensity hp.ennreal_ofReal hq.ennreal_ofReal fun x y => ?_
  rw [← ENNReal.ofReal_mul (hp0 _), ← ENNReal.ofReal_mul (hq0 _)]
  exact ENNReal.ofReal_le_ofReal (hpq x y)

/-- **Affiliated variables have an affiliated law**: if the density `f` with respect to an
affiliated reference measure, such as Lebesgue measure on `ℝⁿ`, satisfies (D.1), then the law
satisfies the four functions inequality. -/
theorem affiliatedLaw_withDensity [Lattice α] [MeasurableSpace α] {μ : Measure α}
    (h : AffiliatedLaw μ) {f : α → ℝ} (hf : Affiliated f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) : AffiliatedLaw (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
  AffLE.withDensity_ofReal h hfm hfm hf0 hf0 hf

/-- The strong set order: the join of a point of `S` and a point of `T` is in `T`, and their meet
is in `S`. Intervals whose endpoints are ordered satisfy it. -/
def StrongSetLE [Lattice α] (S T : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, x ⊔ y ∈ T ∧ x ⊓ y ∈ S

/-- A set is below itself in the strong set order iff it is a sublattice. -/
theorem strongSetLE_self_iff [Lattice α] {S : Set α} : StrongSetLE S S ↔ IsSublattice S :=
  ⟨fun h => ⟨fun _ hx _ hy => (h _ hx _ hy).1, fun _ hx _ hy => (h _ hx _ hy).2⟩,
    fun h _ hx _ hy => ⟨h.supClosed hx hy, h.infClosed hx hy⟩⟩

/-- Closed boxes increase in the strong set order with both endpoints. -/
theorem strongSetLE_Icc [Lattice α] {a b a' b' : α} (ha : a ≤ a') (hb : b ≤ b') :
    StrongSetLE (Set.Icc a b) (Set.Icc a' b') := fun _ hx _ hy =>
  ⟨⟨le_sup_of_le_right hy.1, sup_le (hx.2.trans hb) hy.2⟩,
    ⟨le_inf hx.1 (ha.trans hy.1), inf_le_of_left_le hx.2⟩⟩

/-- Lower sets `{y | y ≤ b}` increase in the strong set order with `b`. -/
theorem strongSetLE_Iic [Lattice α] {b b' : α} (hb : b ≤ b') :
    StrongSetLE (Set.Iic b) (Set.Iic b') := fun _ hx _ hy =>
  ⟨sup_le (hx.trans hb) hy, inf_le_of_left_le hx⟩

/-- Upper sets `{y | a ≤ y}` increase in the strong set order with `a`. -/
theorem strongSetLE_Ici [Lattice α] {a a' : α} (ha : a ≤ a') :
    StrongSetLE (Set.Ici a) (Set.Ici a') := fun _ hx _ hy =>
  ⟨le_sup_of_le_right hy, le_inf hx (ha.trans hy)⟩

/-- Any set `{y | y ≤ b}` is below the whole space: dropping an upper bound raises the set. -/
theorem strongSetLE_Iic_univ [Lattice α] (b : α) : StrongSetLE (Set.Iic b) Set.univ :=
  fun _ hx _ _ => ⟨trivial, inf_le_of_left_le hx⟩

/-- The whole space is below any set `{y | a ≤ y}`. -/
theorem strongSetLE_univ_Ici [Lattice α] (a : α) : StrongSetLE Set.univ (Set.Ici a) :=
  fun _ _ _ hy => ⟨le_sup_of_le_right hy, trivial⟩

/-- On a chain, `{y | y < b}` increases in the strong set order with `b`. -/
theorem strongSetLE_Iio [LinearOrder α] {b b' : α} (hb : b ≤ b') :
    StrongSetLE (Set.Iio b) (Set.Iio b') := fun _ hx _ hy =>
  ⟨max_lt (lt_of_lt_of_le hx hb) hy, inf_lt_of_left_lt hx⟩

/-- On a chain, `{y | y < b}` is below the whole space. -/
theorem strongSetLE_Iio_univ [LinearOrder α] (b : α) : StrongSetLE (Set.Iio b) Set.univ :=
  fun _ hx _ _ => ⟨trivial, inf_lt_of_left_lt hx⟩

/-- On a chain, `{y | a < y}` increases in the strong set order with `a`. -/
theorem strongSetLE_Ioi [LinearOrder α] {a a' : α} (ha : a ≤ a') :
    StrongSetLE (Set.Ioi a) (Set.Ioi a') := fun _ hx _ hy =>
  ⟨lt_sup_of_lt_right hy, lt_min hx (ha.trans_lt hy)⟩

/-- Products of ordered sets are ordered: boxes with sides of any kind, some of them closed, some
open, some unbounded. -/
theorem StrongSetLE.pi {ι : Type*} {γ : ι → Type*} [∀ i, Lattice (γ i)] {S T : ∀ i, Set (γ i)}
    (h : ∀ i, StrongSetLE (S i) (T i)) : StrongSetLE (Set.univ.pi S) (Set.univ.pi T) :=
  fun _ hx _ hy => ⟨fun i _ => (h i _ (hx i trivial) _ (hy i trivial)).1,
    fun i _ => (h i _ (hx i trivial) _ (hy i trivial)).2⟩

/-- Products of two ordered sets are ordered. -/
theorem StrongSetLE.prod [Lattice α] [Lattice β] {S T : Set α} {S' T' : Set β}
    (h : StrongSetLE S T) (h' : StrongSetLE S' T') : StrongSetLE (S ×ˢ S') (T ×ˢ T') :=
  fun _ hx _ hy => ⟨⟨(h _ hx.1 _ hy.1).1, (h' _ hx.2 _ hy.2).1⟩,
    ⟨(h _ hx.1 _ hy.1).2, (h' _ hx.2 _ hy.2).2⟩⟩

/-- Conditioning on sets that are ordered in the strong set order preserves the affiliation
order. -/
theorem AffLE.restrict [Lattice α] [MeasurableSpace α] {μ ν : Measure α} (h : AffLE μ ν)
    {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : StrongSetLE S T) :
    AffLE (μ.restrict S) (ν.restrict T) := by
  have e : ∀ (ρ : Measure α) (U : Set α), MeasurableSet U →
      ρ.restrict U = ρ.withDensity (U.indicator 1) := fun ρ U hU =>
    (withDensity_indicator_one hU).symm
  rw [e μ S hS, e ν T hT]
  refine h.withDensity (measurable_one.indicator hS) (measurable_one.indicator hT) fun x y => ?_
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ T
    · simp [hx, hy, (hST x hx y hy).1, (hST x hx y hy).2]
    · simp [hy]
  · simp [hx]

/-! ### Means of nondecreasing functions -/

/-- Holley's inequality for nonnegative functions: `φ` under the lower measure `μ`, carried by `S`,
and `ψ` under the higher measure `ν`, carried by `T`, with `φ x ≤ ψ (x ⊔ y)`. -/
theorem AffLE.lintegral_mul_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {S T : Set α} (hST : StrongSetLE S T) (hSm : MeasurableSet S)
    (hTm : MeasurableSet T) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) {φ ψ : α → ℝ≥0∞}
    (hφψ : ∀ x ∈ S, ∀ y ∈ T, φ x ≤ ψ (x ⊔ y)) (hφ : Measurable φ) (hψ : Measurable ψ) :
    (∫⁻ x, φ x ∂μ) * ν Set.univ ≤ (∫⁻ x, ψ x ∂ν) * μ Set.univ := by
  have e1 : ∀ (ρ : Measure α) (U : Set α) (g : α → ℝ≥0∞), (∀ᵐ x ∂ρ, x ∈ U) →
      ∫⁻ x, U.indicator g x ∂ρ = ∫⁻ x, g x ∂ρ :=
    fun ρ U g hρ => lintegral_congr_ae (hρ.mono fun x hx => Set.indicator_of_mem hx _)
  have := h (S.indicator φ) (T.indicator 1) (T.indicator ψ) (S.indicator 1)
    (hφ.indicator hSm) (measurable_one.indicator hTm) (hψ.indicator hTm)
    (measurable_one.indicator hSm) fun x y => by
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ T
        · simpa [hx, hy, (hST x hx y hy).1, (hST x hx y hy).2] using hφψ x hx y hy
        · simp [hy]
      · simp [hx]
  rw [e1 μ S _ hμ, e1 ν T _ hν, e1 ν T _ hν, e1 μ S _ hμ] at this
  simpa using this

/-- Truncation from below does not increase the absolute value. -/
theorem affiliation_abs_max_le (t : ℝ) (n : ℕ) : ‖max t (-n)‖ ≤ |t| := by
  rw [Real.norm_eq_abs, abs_le]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨(neg_abs_le _).trans (le_max_left _ _),
    max_le (le_abs_self _) (by linarith [abs_nonneg t])⟩

/-- Truncations from below converge. -/
theorem affiliation_tendsto_max (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => max t (-n)) Filter.atTop (nhds t) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-t)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact (max_eq_left (by linarith)).symm

/-- **Ordered means of two functions** (Holley's inequality), without division: `γ` is averaged
under the lower measure, carried by `S`, and `δ` under the higher one, carried by `T`. Both need
only be integrable. -/
theorem AffLE.integral_mul_le_of_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S T : Set α}
    (hST : StrongSetLE S T) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) {γ δ : α → ℝ}
    (hγδ : ∀ x ∈ S, ∀ y ∈ T, γ x ≤ δ (x ⊔ y)) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγμ : Integrable γ μ) (hδν : Integrable δ ν) :
    (∫ x, γ x ∂μ) * ν.real Set.univ ≤ (∫ x, δ x ∂ν) * μ.real Set.univ := by
  -- bounded below: shift to nonnegative functions
  have hi : ∀ (n : ℕ) (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Integrable g ρ →
      Integrable (fun x => max (g x) (-n)) ρ :=
    fun n ρ g _ hρ => hρ.sup (integrable_const _)
  have bdd : ∀ n : ℕ, (∫ x, max (γ x) (-n) ∂μ) * ν.real Set.univ ≤
      (∫ x, max (δ x) (-n) ∂ν) * μ.real Set.univ := by
    intro n
    have hm : ∀ g : α → ℝ, Measurable g → Measurable fun x => max (g x) (-n) + n :=
      fun g hg => (hg.max measurable_const).add_const _
    have e : ∀ (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Measurable g →
        Integrable g ρ → (∫⁻ x, ENNReal.ofReal (max (g x) (-n) + n) ∂ρ).toReal =
          (∫ x, max (g x) (-n) ∂ρ) + n * ρ.real Set.univ := by
      intro ρ g _ hg hρ
      rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => ?_)
        (hm g hg).aestronglyMeasurable, integral_add (hi n ρ g hρ) (integrable_const _),
        integral_const, smul_eq_mul, mul_comm (n : ℝ)]
      simp only [Pi.zero_apply]
      linarith [le_max_right (g x) (-(n : ℝ))]
    have fin : ∀ (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Integrable g ρ →
        ∫⁻ x, ENNReal.ofReal (max (g x) (-n) + n) ∂ρ ≠ ∞ := fun ρ g _ hρ =>
      ((hi n ρ g hρ).add (integrable_const _)).lintegral_lt_top.ne
    have := h.lintegral_mul_le hST hSm hTm hμ hν
      (φ := fun x => ENNReal.ofReal (max (γ x) (-n) + n))
      (ψ := fun x => ENNReal.ofReal (max (δ x) (-n) + n))
      (fun x hx y hy => ENNReal.ofReal_le_ofReal
        (by linarith [max_le_max_right (-(n : ℝ)) (hγδ x hx y hy)]))
      (hm γ hγm).ennreal_ofReal (hm δ hδm).ennreal_ofReal
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (fin ν δ hδν) (measure_ne_top _ _)) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, e μ γ hγm hγμ, e ν δ hδm hδν] at this
    simp only [measureReal_def] at this ⊢
    nlinarith
  have lim : ∀ (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Measurable g →
      Integrable g ρ → Filter.Tendsto (fun n : ℕ => ∫ x, max (g x) (-n) ∂ρ) Filter.atTop
        (nhds (∫ x, g x ∂ρ)) := by
    intro ρ g _ hg hρ
    exact tendsto_integral_of_dominated_convergence (fun x => |g x|)
      (fun n => (hg.max measurable_const).aestronglyMeasurable) hρ.abs
      (fun n => Filter.Eventually.of_forall fun x => affiliation_abs_max_le _ _)
      (Filter.Eventually.of_forall fun x => affiliation_tendsto_max _)
  exact le_of_tendsto_of_tendsto' ((lim μ γ hγm hγμ).mul_const _)
    ((lim ν δ hδm hδν).mul_const _) bdd

/-- Ordered means of two functions, as averages over measures that are not zero. -/
theorem AffLE.integral_div_le_of_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S T : Set α}
    (hST : StrongSetLE S T) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) {γ δ : α → ℝ}
    (hγδ : ∀ x ∈ S, ∀ y ∈ T, γ x ≤ δ (x ⊔ y)) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγμ : Integrable γ μ) (hδν : Integrable δ ν) (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) :
    (∫ x, γ x ∂μ) / μ.real Set.univ ≤ (∫ x, δ x ∂ν) / ν.real Set.univ := by
  have pos : ∀ ρ : Measure α, [IsFiniteMeasure ρ] → ρ ≠ 0 → 0 < ρ.real Set.univ := fun ρ _ hρ =>
    ENNReal.toReal_pos (by simpa using hρ) (measure_ne_top _ _)
  rw [div_le_div_iff₀ (pos μ hμ0) (pos ν hν0)]
  exact h.integral_mul_le_of_le hST hSm hTm hμ hν hγδ hγm hδm hγμ hδν

/-- **Means of nondecreasing functions are ordered** (Holley's inequality), in the form without
division: `γ` need only be integrable, and nondecreasing on a sublattice `S` that carries both
measures, such as a product of intervals. -/
theorem AffLE.integral_mul_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) {γ : α → ℝ}
    (hγ : MonotoneOn γ S) (hγm : Measurable γ) (hγμ : Integrable γ μ) (hγν : Integrable γ ν) :
    (∫ x, γ x ∂μ) * ν.real Set.univ ≤ (∫ x, γ x ∂ν) * μ.real Set.univ :=
  h.integral_mul_le_of_le (strongSetLE_self_iff.2 hS) hSm hSm hμ hν
    (fun _ hx _ hy => hγ hx (hS.supClosed hx hy) le_sup_left) hγm hγm hγμ hγν

/-- **Conditional means are ordered**: the version with averages, for measures that are not
zero. -/
theorem AffLE.integral_div_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) {γ : α → ℝ}
    (hγ : MonotoneOn γ S) (hγm : Measurable γ) (hγμ : Integrable γ μ) (hγν : Integrable γ ν)
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) :
    (∫ x, γ x ∂μ) / μ.real Set.univ ≤ (∫ x, γ x ∂ν) / ν.real Set.univ :=
  h.integral_div_le_of_le (strongSetLE_self_iff.2 hS) hSm hSm hμ hν
    (fun _ hx _ hy => hγ hx (hS.supClosed hx hy) le_sup_left) hγm hγm hγμ hγν hμ0 hν0

/-- Nonincreasing functions: the means are ordered the other way. -/
theorem AffLE.integral_div_le_of_antitone [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) {γ : α → ℝ}
    (hγ : AntitoneOn γ S) (hγm : Measurable γ) (hγμ : Integrable γ μ) (hγν : Integrable γ ν)
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) :
    (∫ x, γ x ∂ν) / ν.real Set.univ ≤ (∫ x, γ x ∂μ) / μ.real Set.univ := by
  have := h.integral_div_le hS hSm hμ hν (γ := fun x => -γ x) hγ.neg hγm.neg hγμ.neg hγν.neg
    hμ0 hν0
  rw [integral_neg, integral_neg, neg_div, neg_div] at this
  linarith

/-- **FKG inequality** (Krishna, notes on Appendix D, p. 288), without normalisation: two
nondecreasing functions of affiliated variables are nonnegatively correlated. -/
theorem AffiliatedLaw.integral_mul_integral_le [Lattice α] [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (h : AffiliatedLaw μ) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) {γ δ : α → ℝ} (hγ : MonotoneOn γ S)
    (hδ : MonotoneOn δ S) (hγm : Measurable γ) (hδm : Measurable δ) (hγi : Integrable γ μ)
    (hδi : Integrable δ μ) (hγδ : Integrable (fun x => γ x * δ x) μ) :
    (∫ x, γ x ∂μ) * ∫ x, δ x ∂μ ≤ (∫ x, γ x * δ x ∂μ) * μ.real Set.univ := by
  -- a nonnegative weight `δ` gives a larger measure in the affiliation order
  have nonneg : ∀ d : α → ℝ, MonotoneOn d S → Measurable d → (∀ x, 0 ≤ d x) → Integrable d μ →
      Integrable (fun x => γ x * d x) μ →
      (∫ x, γ x ∂μ) * ∫ x, d x ∂μ ≤ (∫ x, γ x * d x ∂μ) * μ.real Set.univ := by
    intro d hd hdm hd0 hdi hγd
    have hS1 : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hμ
    have h1 : AffLE μ (μ.withDensity fun x => ENNReal.ofReal (S.indicator d x)) := by
      have h2 := (AffLE.restrict h hSm hSm (strongSetLE_self_iff.2 hS)).withDensity
        (p := S.indicator 1) (q := fun x => ENNReal.ofReal (S.indicator d x))
        (measurable_one.indicator hSm) (hdm.indicator hSm).ennreal_ofReal fun x y => by
          by_cases hx : x ∈ S
          · by_cases hy : y ∈ S
            · simpa [hx, hy, hS.supClosed hx hy, hS.infClosed hx hy] using
                ENNReal.ofReal_le_ofReal (hd hy (hS.supClosed hx hy) le_sup_right)
            · simp [hy]
          · simp [hx]
      rwa [withDensity_indicator_one hSm, hS1, hS1] at h2
    have e0 : (fun x => ENNReal.ofReal (S.indicator d x)) =ᵐ[μ] fun x => ENNReal.ofReal (d x) :=
      hμ.mono fun x hx => by simp [hx]
    rw [withDensity_congr_ae e0] at h1
    have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (d x)) :=
      isFiniteMeasure_withDensity_ofReal hdi.2
    have e1 : ∀ g : α → ℝ, ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (d x)) =
        ∫ x, g x * d x ∂μ := by
      intro g
      rw [integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hd0 x), mul_comm]
    have e2 : Integrable γ (μ.withDensity fun x => ENNReal.ofReal (d x)) := by
      rw [integrable_withDensity_iff_integrable_smul' hdm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hγd.congr (Filter.Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hd0 x), mul_comm]
    have := h1.integral_mul_le hS hSm hμ
      ((withDensity_absolutelyContinuous μ _).ae_le hμ) hγ hγm hγi e2
    have e3 := e1 fun _ => 1
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at e3
    rwa [e1, e3] at this
  have trunc : ∀ n : ℕ, (∫ x, γ x ∂μ) * ∫ x, max (δ x) (-n) ∂μ ≤
      (∫ x, γ x * max (δ x) (-n) ∂μ) * μ.real Set.univ := by
    intro n
    have i1 : Integrable (fun x => max (δ x) (-n)) μ := hδi.sup (integrable_const _)
    have i2 : Integrable (fun x => γ x * max (δ x) (-n)) μ := by
      refine (hγδ.abs.add (hγi.abs.mul_const (n : ℝ))).mono'
        (hγm.mul (hδm.max measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (δ x), le_max_left (δ x) (-(n : ℝ))],
        max_le (by linarith [le_abs_self (δ x)]) (by linarith [abs_nonneg (δ x)])⟩
    have := nonneg (fun x => max (δ x) (-n) + n)
      (fun x hx y hy hxy => by linarith [max_le_max_right (-(n : ℝ)) (hδ hx hy hxy)])
      ((hδm.max measurable_const).add_const _)
      (fun x => by linarith [le_max_right (δ x) (-(n : ℝ))]) (i1.add (integrable_const _))
      ((i2.add (hγi.mul_const (n : ℝ))).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring))
    have e1 : ∫ x, (max (δ x) (-n) + n) ∂μ = (∫ x, max (δ x) (-n) ∂μ) + n * μ.real Set.univ := by
      rw [integral_add i1 (integrable_const _), integral_const, smul_eq_mul, mul_comm (n : ℝ)]
    have e2 : ∫ x, γ x * (max (δ x) (-n) + n) ∂μ =
        (∫ x, γ x * max (δ x) (-n) ∂μ) + (∫ x, γ x ∂μ) * n := by
      rw [← integral_mul_const, ← integral_add i2 (hγi.mul_const _)]
      simp only [mul_add]
    rw [e1, e2] at this
    nlinarith
  have l1 : Filter.Tendsto (fun n : ℕ => ∫ x, max (δ x) (-n) ∂μ) Filter.atTop
      (nhds (∫ x, δ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |δ x|)
      (fun n => (hδm.max measurable_const).aestronglyMeasurable) hδi.abs
      (fun n => Filter.Eventually.of_forall fun x => affiliation_abs_max_le _ _)
      (Filter.Eventually.of_forall fun x => affiliation_tendsto_max _)
  have l2 : Filter.Tendsto (fun n : ℕ => ∫ x, γ x * max (δ x) (-n) ∂μ) Filter.atTop
      (nhds (∫ x, γ x * δ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |γ x * δ x|)
      (fun n => (hγm.mul (hδm.max measurable_const)).aestronglyMeasurable) hγδ.abs
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => (affiliation_tendsto_max _).const_mul _)
    rw [norm_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (affiliation_abs_max_le _ _) (abs_nonneg _)
  exact le_of_tendsto_of_tendsto' (l1.const_mul _) (l2.mul_const _) trunc

/-- Conditional means given sets, for an affiliated law `μ`: if `S` is below `T` in the strong set
order, for instance if `S` and `T` are boxes with ordered endpoints, and both have positive
probability, then `E[γ(X) | X ∈ S] ≤ E[γ(X) | X ∈ T]`. -/
theorem AffiliatedLaw.integral_cond_le [Lattice α] [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (h : AffiliatedLaw μ) {S T : Set α} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : StrongSetLE S T) (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) {γ : α → ℝ}
    (hγ : Monotone γ) (hγm : Measurable γ) (hγS : IntegrableOn γ S μ) (hγT : IntegrableOn γ T μ) :
    ∫ x, γ x ∂(ProbabilityTheory.cond μ S) ≤ ∫ x, γ x ∂(ProbabilityTheory.cond μ T) := by
  have := (AffLE.restrict h hS hT hST).integral_div_le (S := Set.univ)
    ⟨supClosed_univ, infClosed_univ⟩ MeasurableSet.univ (by simp) (by simp) (hγ.monotoneOn _) hγm
    hγS hγT (by simpa using hμS) (by simpa using hμT)
  simpa [ProbabilityTheory.cond, integral_smul_measure, div_eq_inv_mul, measureReal_def] using this

end Krishna.Foundations
