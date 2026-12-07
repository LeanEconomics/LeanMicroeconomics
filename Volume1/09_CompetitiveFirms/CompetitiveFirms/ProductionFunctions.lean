/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.InputCosts
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The firm specified by a production function

Kreps, Problem 9.15, p. 232. The output good occupies the first coordinate exactly
as printed. Functions are represented by ambient real extensions; their economic
domain is the nonnegative input orthant, and recovery of a nonnegative output
supremum explicitly requires nonnegative feasible output. Negative net output is
retained in the hypograph to express free disposal, while the defining output fiber
is nonnegative. Nonempty bounded fibers and closedness derive actual attainment.

Geometry is translated into monotonicity, upper semicontinuity, concavity,
homogeneity, scale inequalities and superadditivity. Profit and conditional input
demand use the existing chapter definitions; first-order sufficiency uses the
attributed calculus lemmas already available in ProfitFOC.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Problem 9.15: output is the first coordinate, followed by the negatives of input quantities. -/
def productionPlan {n : ℕ} (y : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons y (-x)

/-- Read the nonnegative input quantities from the last n signed coordinates. -/
def productionInputs {n : ℕ} (z : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => -z i.succ

/-- The production-function hypograph, with output disposal and nonnegative input quantities. -/
def productionTechnology {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Set (Fin (n + 1) → ℝ) := {z | 0 ≤ productionInputs z ∧ z 0 ≤ f (productionInputs z)}

/-- Reading the input quantities of an encoded production plan recovers the original inputs. -/
theorem productionInputs_plan {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    productionInputs (productionPlan y x) = x := by
  ext i
  simp [productionInputs, productionPlan]

/-- Every signed vector is recovered from its first output coordinate and input quantities. -/
theorem productionPlan_inputs {n : ℕ} (z : Fin (n + 1) → ℝ) :
    productionPlan (z 0) (productionInputs z) = z := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, productionInputs]

/-- A plan belongs to the technology exactly when inputs are nonnegative and output is feasible. -/
theorem productionTechnology_mem {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {y : ℝ} {x : Fin n → ℝ} :
    productionPlan y x ∈ productionTechnology f ↔ 0 ≤ x ∧ y ≤ f x := by
  change 0 ≤ productionInputs (productionPlan y x) ∧
    productionPlan y x 0 ≤ f (productionInputs (productionPlan y x)) ↔ _
  rw [productionInputs_plan]
  rfl

/-- Adding signed production plans adds their outputs and their input quantities. -/
theorem productionPlan_add {n : ℕ} (y v : ℝ) (x w : Fin n → ℝ) :
    productionPlan y x + productionPlan v w = productionPlan (y + v) (x + w) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, add_comm]

/-- Scaling a signed production plan scales its output and input quantities. -/
theorem productionPlan_smul {n : ℕ} (a y : ℝ) (x : Fin n → ℝ) :
    a • productionPlan y x = productionPlan (a * y) (a • x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, smul_eq_mul]

/-- The exact supremum in Problem 9.15 recovers a nonnegative production function. -/
theorem productionFunction_recovered {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : 0 ≤ x) (hf : 0 ≤ f x) :
    sSup {y : ℝ | 0 ≤ y ∧ productionPlan y x ∈ productionTechnology f} = f x := by
  have he : {y : ℝ | 0 ≤ y ∧ productionPlan y x ∈ productionTechnology f} =
      Set.Icc 0 (f x) := by ext y; simp [productionTechnology_mem, hx]
  rw [he, csSup_Icc hf]

/-- Free disposal is equivalent to monotonicity of the production function on nonnegative
inputs. -/
theorem productionTechnology_freeDisposal {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    FreeDisposal (productionTechnology f) ↔ MonotoneOn f (Set.Ici 0) := by
  constructor
  · intro h x hx w hw hxw
    have hmem : productionPlan (f x) w ∈ productionTechnology f := by
      apply h _ (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [productionPlan]
      · simpa [productionPlan] using neg_le_neg (hxw j)
    exact (productionTechnology_mem.mp hmem).2
  · intro h z hz w hw
    have hi : productionInputs z ≤ productionInputs w := fun i => neg_le_neg (hw i.succ)
    exact ⟨hz.1.trans hi, (hw 0).trans (hz.2.trans (h hz.1 (hz.1.trans hi) hi))⟩

/-- A production-function technology is convex exactly when its production function is concave. -/
theorem productionTechnology_convex {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Convex ℝ (productionTechnology f) ↔ ConcaveOn ℝ (Set.Ici 0) f := by
  constructor
  · intro h
    refine ⟨convex_Ici 0, fun x hx w hw a b ha hb hab => ?_⟩
    have hm := h (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
      (productionTechnology_mem.mpr ⟨hw, le_rfl⟩) ha hb hab
    rw [productionPlan_smul, productionPlan_smul, productionPlan_add,
      productionTechnology_mem] at hm
    exact hm.2
  · intro h z hz w hw a b ha hb hab
    have he : productionInputs (a • z + b • w) =
        a • productionInputs z + b • productionInputs w := by ext i; simp [productionInputs]; ring
    refine ⟨?_, ?_⟩
    · rw [he]
      exact add_nonneg (smul_nonneg ha hz.1) (smul_nonneg hb hw.1)
    · change a * z 0 + b * w 0 ≤ _
      rw [he]
      exact (add_le_add (mul_le_mul_of_nonneg_left hz.2 ha)
        (mul_le_mul_of_nonneg_left hw.2 hb)).trans (h.2 hz.1 hw.1 ha hb hab)

/-- Closedness is equivalent to upper semicontinuity on the full nonnegative input orthant. -/
theorem productionTechnology_closed {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsClosed (productionTechnology f) ↔ UpperSemicontinuousOn f (Set.Ici 0) := by
  rw [upperSemicontinuousOn_iff_isClosed_hypograph isClosed_Ici]
  constructor
  · intro h
    have hc : Continuous (fun p : (Fin n → ℝ) × ℝ => productionPlan p.2 p.1) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [productionPlan, Fin.cons_zero,
        Fin.cons_succ, Pi.neg_apply] <;> fun_prop
    have he : {p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.Ici 0 ∧ p.2 ≤ f p.1} =
        (fun p : (Fin n → ℝ) × ℝ => productionPlan p.2 p.1) ⁻¹' productionTechnology f := by
      ext p
      exact productionTechnology_mem.symm
    rw [he]
    exact h.preimage hc
  · intro h
    have hc : Continuous (fun z : Fin (n + 1) → ℝ => (productionInputs z, z 0)) := by
      unfold productionInputs
      fun_prop
    exact h.preimage hc

/-- Technology feasibility under a fixed scale is equivalent to the corresponding output
inequality. -/
theorem productionTechnology_scale {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {a : ℝ} (ha : 0 ≤ a) :
    (∀ z ∈ productionTechnology f, a • z ∈ productionTechnology f) ↔
      ∀ x, 0 ≤ x → a * f x ≤ f (a • x) := by
  constructor
  · intro h x hx
    have hm := h _ (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
    rw [productionPlan_smul, productionTechnology_mem] at hm
    exact hm.2
  · intro h z hz
    rw [← productionPlan_inputs z] at hz ⊢
    rw [productionTechnology_mem] at hz
    rw [productionPlan_smul, productionTechnology_mem]
    exact ⟨smul_nonneg ha hz.1, (mul_le_mul_of_nonneg_left hz.2 ha).trans (h _ hz.1)⟩

/-- Decreasing returns, including zero contraction, in production-function form. -/
theorem productionTechnology_decreasingReturns {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    NonincreasingReturns (productionTechnology f) ↔
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ x, 0 ≤ x → a * f x ≤ f (a • x) := by
  constructor
  · intro h a ha ha1
    exact (productionTechnology_scale ha).mp (fun z hz => h z hz a ha ha1)
  · intro h z hz a ha ha1
    exact (productionTechnology_scale ha).mpr (h a ha ha1) z hz

/-- Increasing returns in production-function form, including the unit scale. -/
theorem productionTechnology_increasingReturns {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    NondecreasingReturns (productionTechnology f) ↔
      ∀ a : ℝ, 1 ≤ a → ∀ x, 0 ≤ x → a * f x ≤ f (a • x) := by
  constructor
  · intro h a ha
    exact (productionTechnology_scale (zero_le_one.trans ha)).mp (fun z hz => h z hz a ha)
  · intro h z hz a ha
    exact (productionTechnology_scale (zero_le_one.trans ha)).mpr (h a ha) z hz

/-- Additivity of technology is equivalent to superadditivity on nonnegative inputs. -/
theorem productionTechnology_additive {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    Additive (productionTechnology f) ↔
      ∀ x, 0 ≤ x → ∀ w, 0 ≤ w → f x + f w ≤ f (x + w) := by
  constructor
  · intro h x hx w hw
    have hm := h _ (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
      _ (productionTechnology_mem.mpr ⟨hw, le_rfl⟩)
    rw [productionPlan_add, productionTechnology_mem] at hm
    exact hm.2
  · intro h z hz v hv
    rw [← productionPlan_inputs z] at hz ⊢
    rw [← productionPlan_inputs v] at hv ⊢
    rw [productionTechnology_mem] at hz hv
    rw [productionPlan_add, productionTechnology_mem]
    exact ⟨add_nonneg hz.1 hv.1, (add_le_add hz.2 hv.2).trans (h _ hz.1 _ hv.1)⟩

/-- Constant returns, including zero scale, is equivalent to positive degree-one homogeneity. -/
theorem productionTechnology_constantReturns {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ConstantReturns (productionTechnology f) ↔
      ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → f (a • x) = a * f x := by
  constructor
  · intro h
    have hscale : ∀ a : ℝ, 0 ≤ a → ∀ x, 0 ≤ x → a * f x ≤ f (a • x) :=
      fun a ha => (productionTechnology_scale ha).mp (fun z hz => h z hz a ha)
    intro x hx a ha
    apply le_antisymm
    · have h := hscale a⁻¹ (inv_nonneg.mpr ha.le) (a • x) (smul_nonneg ha.le hx)
      rw [inv_smul_smul₀ ha.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h ha.le
      simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using h'
    · exact hscale a ha.le x hx
  · intro h z hz a ha
    apply (productionTechnology_scale ha).mpr ?_ z hz
    intro x hx
    rcases ha.eq_or_lt with he | hp
    · subst a
      have h0 := h 0 le_rfl 2 (by norm_num)
      simp only [smul_zero] at h0
      simp only [zero_smul, zero_mul]
      linarith
    · exact (h x hx a hp).ge

/-- For nonnegative output at zero input, no free production is equivalent to f(0) = 0. -/
theorem productionTechnology_noFreeLunch {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : 0 ≤ f 0) : NoFreeLunch (productionTechnology f) ↔ f 0 = 0 := by
  constructor
  · intro h
    have hm : productionPlan (f 0) 0 ∈ productionTechnology f :=
      productionTechnology_mem.mpr ⟨le_rfl, le_rfl⟩
    have hn : 0 ≤ productionPlan (f 0) (0 : Fin n → ℝ) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [productionPlan, hf]
    have he := congrFun (h _ hm hn) 0
    simpa [productionPlan] using he
  · intro h z hz hn
    have hi : productionInputs z = 0 := by
      ext i
      exact le_antisymm (neg_nonpos.mpr (hn i.succ)) (hz.1 i)
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have ho := hz.2
      rw [hi, h] at ho
      exact le_antisymm ho (hn 0)
    · have he := congrFun hi j
      dsimp [productionInputs] at he
      change z j.succ = 0
      linarith

/-- Nonnegative output at zero input ensures the shutdown option. -/
theorem productionTechnology_shutdown {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : 0 ≤ f 0) : InactionPossible (productionTechnology f) := by
  change 0 ≤ productionInputs 0 ∧ 0 ≤ f (productionInputs 0)
  have he : productionInputs (0 : Fin (n + 1) → ℝ) = 0 := by
    ext i
    simp [productionInputs]
  rw [he]
  exact ⟨le_rfl, hf⟩

/-- The signed netput dot product equals output revenue minus input expenditure. -/
theorem productionPlan_profit {n : ℕ} (q y : ℝ) (r x : Fin n → ℝ) :
    Fin.cons q r ⬝ᵥ productionPlan y x = q * y - r ⬝ᵥ x := by
  simp [productionPlan, dotProduct, Fin.sum_univ_succ, Finset.sum_neg_distrib]
  ring

/-- At a positive output price, supply is exactly frontier production with profit-maximizing
inputs. -/
theorem productionTechnology_supply {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {q : ℝ} (hq : 0 < q) (r : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    z ∈ supply (productionTechnology f) (Fin.cons q r) ↔
      0 ≤ productionInputs z ∧ z 0 = f (productionInputs z) ∧
      ∀ x, 0 ≤ x → q * f x - r ⬝ᵥ x ≤
        q * f (productionInputs z) - r ⬝ᵥ productionInputs z := by
  constructor
  · intro hz
    have he : z 0 = f (productionInputs z) := by
      have hh := hz.2 (productionPlan (f (productionInputs z)) (productionInputs z))
        (productionTechnology_mem.mpr ⟨hz.1.1, le_rfl⟩)
      rw [productionPlan_profit, ← productionPlan_inputs z, productionPlan_profit] at hh
      simp only [productionInputs_plan] at hh
      exact le_antisymm hz.1.2 ((mul_le_mul_iff_right₀ hq).mp (by linarith))
    refine ⟨hz.1.1, he, ?_⟩
    intro x hx
    have hh := hz.2 (productionPlan (f x) x) (productionTechnology_mem.mpr ⟨hx, le_rfl⟩)
    rw [productionPlan_profit, ← productionPlan_inputs z, productionPlan_profit, he] at hh
    exact hh
  · rintro ⟨hx, he, hm⟩
    refine ⟨⟨hx, he.le⟩, ?_⟩
    intro w hw
    have h := hm (productionInputs w) hw.1
    rw [← productionPlan_inputs w, ← productionPlan_inputs z, productionPlan_profit,
      productionPlan_profit]
    have hl := mul_le_mul_of_nonneg_left hw.2 hq.le
    rw [he]
    linarith

/-- The extended-real profit value equals the input-only supremum, even when it is infinite. -/
theorem productionTechnology_profit {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (r : Fin n → ℝ) :
    profitFn (productionTechnology f) (Fin.cons q r) =
      ⨆ x, ⨆ (_ : 0 ≤ x), ((q * f x - r ⬝ᵥ x : ℝ) : EReal) := by
  apply le_antisymm
  · apply profitFn_le
    intro z hz
    have h := le_iSup₂ (f := fun x (_ : 0 ≤ x) =>
      ((q * f x - r ⬝ᵥ x : ℝ) : EReal)) (productionInputs z) hz.1
    apply le_trans ?_ h
    apply EReal.coe_le_coe_iff.mpr
    rw [← productionPlan_inputs z, productionPlan_profit]
    rw [productionInputs_plan]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hz.2 hq) _
  · apply iSup₂_le
    intro x hx
    have h := le_profitFn (p := Fin.cons q r)
      (productionTechnology_mem.mpr (show 0 ≤ x ∧ f x ≤ f x from ⟨hx, le_rfl⟩))
    rwa [productionPlan_profit] at h

/-- Fixed-output requirements are precisely the chapter's existing production-function input
sets. -/
theorem productionTechnology_inputs {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : ℝ) :
    {x | productionPlan y x ∈ productionTechnology f} = inputReq f y := by
  ext x
  exact productionTechnology_mem

/-- Concavity makes the marginal-product inequalities and complementary slackness necessary and
sufficient. -/
theorem productionFunction_optimal_iff_foc {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hc : ConcaveOn ℝ (Set.Ici 0) f) {q : ℝ} (hq : 0 < q)
    {r x : Fin n → ℝ} (hx : 0 ≤ x) (hd : DifferentiableAt ℝ f x) :
    productionPlan (f x) x ∈ supply (productionTechnology f) (Fin.cons q r) ↔
      (∀ i, q * partialF f x i ≤ r i) ∧
        (fun i => q * partialF f x i - r i) ⬝ᵥ x = 0 := by
  rw [productionTechnology_supply hq]
  rw [productionInputs_plan]
  simp only [productionPlan, Fin.cons_zero, hx, true_and]
  constructor
  · intro h
    have hf := foc_5_C_2 hx h hd
    exact ⟨hf.1, hf.2.2⟩
  · rintro ⟨hle, he⟩
    exact foc_5_C_2_sufficient hc hq.le hx hd hle he

/-- The nonnegative output fiber used in the literal supremum formula of Problem 9.15. -/
def productionFiber {n : ℕ} (Z : Set (Fin (n + 1) → ℝ)) (x : Fin n → ℝ) :
    Set ℝ := {y | 0 ≤ y ∧ productionPlan y x ∈ Z}

/-- The supremum of nonnegative feasible outputs at a fixed input vector (Problem 9.15). -/
noncomputable def productionFunction {n : ℕ}
    (Z : Set (Fin (n + 1) → ℝ)) (x : Fin n → ℝ) : ℝ := sSup (productionFiber Z x)

/-- Closed technology with a nonempty bounded output fiber attains the defining output supremum. -/
theorem productionFunction_attained {n : ℕ} {Z : Set (Fin (n + 1) → ℝ)}
    (hZ : IsClosed Z) {x : Fin n → ℝ} (hne : (productionFiber Z x).Nonempty)
    (hb : BddAbove (productionFiber Z x)) :
    0 ≤ productionFunction Z x ∧ productionPlan (productionFunction Z x) x ∈ Z := by
  have hc : Continuous (fun y : ℝ => productionPlan y x) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [productionPlan, Fin.cons_zero,
      Fin.cons_succ] <;> fun_prop
  have hclosed : IsClosed (productionFiber Z x) := isClosed_Ici.inter (hZ.preimage hc)
  exact hclosed.csSup_mem hne hb

/-- Output disposal recovers the original nonnegative output fiber from its production function. -/
theorem productionFunction_representation {n : ℕ} {Z : Set (Fin (n + 1) → ℝ)}
    (hZ : IsClosed Z) (hdisp : FreeDisposal Z) {x : Fin n → ℝ}
    (hne : (productionFiber Z x).Nonempty) (hb : BddAbove (productionFiber Z x))
    {y : ℝ} (hy : 0 ≤ y) :
    productionPlan y x ∈ Z ↔ y ≤ productionFunction Z x := by
  constructor
  · intro hm
    exact le_csSup hb ⟨hy, hm⟩
  · intro h
    apply hdisp _ (productionFunction_attained hZ hne hb).2
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h
    · exact le_rfl

/-- Upper semicontinuity and positive input prices give an actual cost-minimizing input vector. -/
theorem productionFunction_cost_attainment {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : UpperSemicontinuousOn f (Set.Ici 0)) {y : ℝ}
    (hne : ∃ x, 0 ≤ x ∧ y ≤ f x) {r : Fin n → ℝ} (hr : StrictlyPositive r) :
    ∃ x, x ∈ condDemand f r y ∧ r ⬝ᵥ x = costFn f r y := by
  have hcl : IsClosed (inputReq f y) := by
    rw [← productionTechnology_inputs]
    have hc : Continuous (fun x : Fin n → ℝ => productionPlan y x) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [productionPlan, Fin.cons_zero,
        Fin.cons_succ, Pi.neg_apply] <;> fun_prop
    exact ((productionTechnology_closed f).mpr hf).preimage hc
  obtain ⟨x, hx⟩ := proposition_9_24_b hcl (inputReq_subset_nonneg f y) hne hr
  exact ⟨x, hx, (supportFn_eq_of_mem_argmin hx).symm⟩

end Kreps.CompetitiveFirms
