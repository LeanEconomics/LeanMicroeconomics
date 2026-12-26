/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TopkisComparativeStatics.ParameterizedProblems

/-!
# The stochastic inventory model (Topkis, Subsection 3.10.2, pp. 170-171)

A firm produces in the periods `1, …, m`. The net inventory level is `x` before production and `z`
after production, demand `w` has the distribution `F_{t,i}`, unsatisfied demand is backlogged, and
the next period starts with `z - w`. The book has `n` products, so that levels are in `ℝⁿ`; here
they are in an ordered vector space `E`, and `ℝ` is the case of a single product.

* `InventoryModel`: the production costs `c_i(y, t)`, the combined holding and penalty costs
  `L_i(z, t)`, the distributions of demand and the discount factor `γ = 1 / (1 + β)`.
* `InventoryModel.optCost`: the recursion (3.10.1), with a set `Y i` of possible production levels
  in period `i`. The book has `Y i = {y | 0 ≤ y}`, written `freeProduction`, and
  `InventoryModel.f` is its function `f_i(x, t)`. The other sets are used for the remark on upper
  bounds on production (p. 170).
* `WellPosed`: the integrals exist and the costs to be minimized are bounded below. It follows from
  the assumption of the book that all minima are attained: `wellPosed_of_attained`.
* `equation_3_10_1`: the recursion, with attained minima.
* `claim_3_10_minimal_cost`: `f_i(x, t)` is the minimum of the expected discounted cost over all
  production plans, where a plan may depend on all past demands. This is how the book introduces
  `f_i`.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.ComparativeStatics

/-- The data of the inventory problems (Topkis, pp. 170-171): the cost `c_i(y, t)` of producing `y`,
the expected holding and penalty cost `L_i(z, t)` at the level `z` after production, the
distribution of demand in period `i` of problem `t`, and the discount factor. -/
structure InventoryModel (E τ : Type*) [MeasurableSpace E] where
  cost : ℕ → E → τ → ℝ
  hold : ℕ → E → τ → ℝ
  demand : ℕ → τ → Measure E
  γ : ℝ

/-- The production levels of the book: every nonnegative level is possible (Topkis, p. 170). -/
abbrev freeProduction {E : Type*} [Preorder E] [Zero E] : ℕ → Set E := fun _ => Set.Ici 0

variable {E τ : Type*} [MeasurableSpace E] [AddCommGroup E]

/-- The minimal expected discounted cost of the `n` periods from period `i` on, with production
levels in `Y i` (Topkis, (3.10.1), p. 171). -/
noncomputable def InventoryModel.value (M : InventoryModel E τ) (Y : ℕ → Set E) :
    ℕ → ℕ → E → τ → ℝ
  | 0, _, _, _ => 0
  | n + 1, i, x, t => sInf ((fun z => M.cost i (z - x) t + M.hold i z t +
      M.γ * ∫ w, InventoryModel.value M Y n (i + 1) (z - w) t ∂M.demand i t) '' {z | z - x ∈ Y i})

/-- The function `f_i(x, t)` for the horizon `m`, with production levels in `Y i`. -/
noncomputable def InventoryModel.optCost (M : InventoryModel E τ) (Y : ℕ → Set E) (m i : ℕ)
    (x : E) (t : τ) : ℝ := M.value Y (m + 1 - i) i x t

/-- The function `f_i(x, t)` of the book for the horizon `m` (Topkis, p. 171). -/
noncomputable abbrev InventoryModel.f [Preorder E] (M : InventoryModel E τ) (m i : ℕ) (x : E)
    (t : τ) : ℝ := M.optCost freeProduction m i x t

/-- The expression that is minimized over `z` in (3.10.1): the expected discounted cost from period
`i` on if the level is raised from `x` to `z` and the firm proceeds optimally. -/
noncomputable def InventoryModel.levelCost (M : InventoryModel E τ) (Y : ℕ → Set E) (m i : ℕ)
    (z x : E) (t : τ) : ℝ :=
  M.cost i (z - x) t + M.hold i z t + M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t

/-- The end of the recursion: `f_{m+1} = 0` (Topkis, p. 171). -/
theorem InventoryModel.optCost_last (M : InventoryModel E τ) (Y : ℕ → Set E) (m : ℕ) (x : E)
    (t : τ) : M.optCost Y m (m + 1) x t = 0 := by
  rw [InventoryModel.optCost, Nat.sub_self]
  rfl

/-- The recursion (3.10.1) with an infimum. -/
theorem InventoryModel.optCost_eq (M : InventoryModel E τ) (Y : ℕ → Set E) {m i : ℕ} (hi : i ≤ m)
    (x : E) (t : τ) : M.optCost Y m i x t =
      sInf ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}) := by
  rw [InventoryModel.optCost, show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega]
  rfl

/-- The **standing assumptions** for the problems `t ∈ T` with periods `1, …, m` (Topkis, pp. 169
and 171): demands have probability distributions, the expected future costs exist, and the costs
that are minimized are bounded below. -/
structure WellPosed (M : InventoryModel E τ) (Y : ℕ → Set E) (T : Set τ) (m : ℕ) : Prop where
  γ_nonneg : 0 ≤ M.γ
  probability : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (M.demand i t)
  integrable : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ z,
    Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t)
  bddBelow : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ x,
    BddBelow ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i})

/-- The assumption of the book that **all minima are attained** (Topkis, p. 171). -/
def MinimaAttained (M : InventoryModel E τ) (Y : ℕ → Set E) (T : Set τ) (m : ℕ) : Prop :=
  ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ x,
    (argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i}).Nonempty

/-- If all minima are attained, then the costs are bounded below. -/
theorem wellPosed_of_attained {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ}
    (hγ : 0 ≤ M.γ) (hp : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsProbabilityMeasure (M.demand i t))
    (hi : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ z,
      Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t))
    (ha : MinimaAttained M Y T m) : WellPosed M Y T m := by
  refine ⟨hγ, hp, hi, fun i h1 h2 t ht x => ?_⟩
  obtain ⟨z, hz, hmin⟩ := ha h1 h2 t ht x
  refine ⟨M.levelCost Y m i z x t, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmin y hy

/-- A minimizer attains the value of the recursion. -/
theorem InventoryModel.optCost_eq_of_mem {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ}
    (hi : i ≤ m) {x z : E} {t : τ}
    (hz : z ∈ argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i}) :
    M.optCost Y m i x t = M.levelCost Y m i z x t := by
  rw [M.optCost_eq Y hi]
  refine IsLeast.csInf_eq ⟨⟨z, hz.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hz.2 y hy

/-- The recursion with attained minima, for any sets of production levels. -/
theorem InventoryModel.optCost_isLeast {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ}
    (ha : MinimaAttained M Y T m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) (x : E) :
    IsLeast ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}) (M.optCost Y m i x t) := by
  obtain ⟨z, hz⟩ := ha h1 h2 t ht x
  rw [InventoryModel.optCost_eq_of_mem h2 hz]
  refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hz.2 y hy

omit [MeasurableSpace E] in
/-- With free production the possible levels after production are those above `x`. -/
theorem freeProduction_levels [PartialOrder E] [IsOrderedAddMonoid E] (i : ℕ) (x : E) :
    {z | z - x ∈ freeProduction (E := E) i} = Set.Ici x := by
  ext z
  simp

/-- **Equation (3.10.1)** (Topkis, p. 171): `f_i(x, t)` is the minimum over `z ≥ x` of the cost of
production, the expected holding and penalty cost, and the discounted expected cost of the later
periods; and `f_{m+1} = 0`. -/
theorem equation_3_10_1 [PartialOrder E] [IsOrderedAddMonoid E] {M : InventoryModel E τ} {T : Set τ}
    {m : ℕ} (ha : MinimaAttained M freeProduction T m) {t : τ} (ht : t ∈ T) (x : E) :
    (∀ i, 1 ≤ i → i ≤ m → IsLeast ((fun z => M.cost i (z - x) t + M.hold i z t +
      M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) '' {z | x ≤ z}) (M.f m i x t)) ∧
      M.f m (m + 1) x t = 0 := by
  refine ⟨fun i h1 h2 => ?_, M.optCost_last _ m x t⟩
  have := InventoryModel.optCost_isLeast ha h1 h2 ht x
  rwa [freeProduction_levels] at this

/-- The discount factor `γ = 1 / (1 + β)` for a discount rate `β ∈ [0, 1]` (Topkis, p. 171). -/
theorem claim_3_10_discount_factor {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    1 / (1 + β) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨one_div_le_one_div_of_le (by linarith [hβ.1]) (by linarith [hβ.2]),
    (div_le_one (by linarith [hβ.1])).2 (by linarith [hβ.1])⟩

/-- Induction from the last period back to the first one. -/
theorem inventory_backward {m : ℕ} {P : ℕ → Prop} (h0 : P (m + 1))
    (hs : ∀ i, 1 ≤ i → i ≤ m → P (i + 1) → P i) : ∀ i, 1 ≤ i → i ≤ m + 1 → P i := by
  have : ∀ n i, i + n = m + 1 → 1 ≤ i → P i := by
    intro n
    induction n with
    | zero =>
      intro i hi _
      rwa [show i = m + 1 by omega]
    | succ n ih =>
      intro i hi h1
      exact hs i h1 (by omega) (ih (i + 1) (by omega) (by omega))
  exact fun i h1 h2 => this (m + 1 - i) i (by omega) h1

/-! ### Production plans -/

/-- The expected discounted cost of `n` periods from period `i` on, when the level is raised to
`δ j h x` in period `j` if `h` lists the past demands and `x` is the level before production. -/
noncomputable def InventoryModel.planValue (M : InventoryModel E τ) (δ : ℕ → List E → E → E) :
    ℕ → ℕ → List E → E → τ → ℝ
  | 0, _, _, _, _ => 0
  | n + 1, i, h, x, t => M.cost i (δ i h x - x) t + M.hold i (δ i h x) t +
      M.γ * ∫ w, InventoryModel.planValue M δ n (i + 1) (w :: h) (δ i h x - w) t ∂M.demand i t

/-- The expected discounted cost of a plan from period `i` on, for the horizon `m`. -/
noncomputable def InventoryModel.planCost (M : InventoryModel E τ) (δ : ℕ → List E → E → E)
    (m i : ℕ) (h : List E) (x : E) (t : τ) : ℝ := M.planValue δ (m + 1 - i) i h x t

/-- The cost of a plan, period by period. -/
theorem InventoryModel.planCost_eq (M : InventoryModel E τ) (δ : ℕ → List E → E → E) {m i : ℕ}
    (hi : i ≤ m) (h : List E) (x : E) (t : τ) : M.planCost δ m i h x t =
      M.cost i (δ i h x - x) t + M.hold i (δ i h x) t +
        M.γ * ∫ w, M.planCost δ m (i + 1) (w :: h) (δ i h x - w) t ∂M.demand i t := by
  rw [InventoryModel.planCost, show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega]
  rfl

variable (M : InventoryModel E τ) (Y : ℕ → Set E) in
/-- A plan is **admissible** in problem `t` if its production levels are possible and its expected
costs exist. -/
structure IsPlan (m : ℕ) (t : τ) (δ : ℕ → List E → E → E) : Prop where
  feasible : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ h x, δ i h x - x ∈ Y i
  integrable : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ h x,
    Integrable (fun w => M.planCost δ m (i + 1) (w :: h) (δ i h x - w) t) (M.demand i t)

/-- No admissible plan costs less than `f_i(x, t)`. -/
theorem InventoryModel.optCost_le_planCost {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ}
    {m : ℕ} (hW : WellPosed M Y T m) {t : τ} (ht : t ∈ T) {δ : ℕ → List E → E → E}
    (hδ : IsPlan M Y m t δ) : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
      M.optCost Y m i x t ≤ M.planCost δ m i h x t := by
  refine inventory_backward ?_ ?_
  · intro h x
    rw [M.optCost_last, InventoryModel.planCost, Nat.sub_self]
    rfl
  · intro i h1 h2 ih h x
    rw [M.optCost_eq Y h2, M.planCost_eq δ h2]
    refine (csInf_le (hW.bddBelow h1 h2 t ht x) ⟨δ i h x, hδ.feasible h1 h2 h x, rfl⟩).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
      (hW.integrable h1 h2 t ht _) (hδ.integrable h1 h2 h x) fun w => ih _ _) hW.γ_nonneg)

/-- A plan that uses a minimizer of (3.10.1) in each period is admissible and costs `f_i(x, t)`. -/
theorem InventoryModel.planCost_of_argmin {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ}
    {m : ℕ} (hW : WellPosed M Y T m) {t : τ} (ht : t ∈ T) {δ : ℕ → List E → E → E}
    (hδ : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ h x,
      δ i h x ∈ argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i}) :
    IsPlan M Y m t δ ∧ ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
      M.planCost δ m i h x t = M.optCost Y m i x t := by
  have key : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x, M.planCost δ m i h x t = M.optCost Y m i x t := by
    refine inventory_backward ?_ ?_
    · intro h x
      rw [M.optCost_last, InventoryModel.planCost, Nat.sub_self]
      rfl
    · intro i h1 h2 ih h x
      rw [InventoryModel.optCost_eq_of_mem h2 (hδ h1 h2 h x), M.planCost_eq δ h2]
      simp only [ih, InventoryModel.levelCost]
  refine ⟨⟨fun i h1 h2 h x => (hδ h1 h2 h x).1, fun i h1 h2 h x => ?_⟩, key⟩
  simp only [key (i + 1) (by omega) (by omega)]
  exact hW.integrable h1 h2 t ht _

/-- **The meaning of `f_i(x, t)`** (Topkis, p. 171): it is the minimum over all admissible plans of
the expected discounted cost of the periods `i, …, m`, given the level `x` before production. -/
theorem claim_3_10_minimal_cost {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ}
    (hW : WellPosed M Y T m) (ha : MinimaAttained M Y T m) {t : τ} (ht : t ∈ T) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m + 1) (h : List E) (x : E) :
    IsLeast {c | ∃ δ, IsPlan M Y m t δ ∧ c = M.planCost δ m i h x t} (M.optCost Y m i x t) := by
  classical
  have hex : ∀ i x, ∃ z, 1 ≤ i → i ≤ m →
      z ∈ argminOn (fun z => M.levelCost Y m i z x t) {z | z - x ∈ Y i} := by
    intro i x
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · obtain ⟨z, hz⟩ := ha hi.1 hi.2 t ht x
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨x, fun a b => absurd ⟨a, b⟩ hi⟩
  choose σ hσ using hex
  obtain ⟨hp, he⟩ := InventoryModel.planCost_of_argmin hW ht (δ := fun i _ x => σ i x)
    fun i a b _ x => hσ i x a b
  refine ⟨⟨_, hp, (he i h1 h2 h x).symm⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  exact InventoryModel.optCost_le_planCost hW ht hδ i h1 h2 h x

end Topkis.DynamicStochastic
