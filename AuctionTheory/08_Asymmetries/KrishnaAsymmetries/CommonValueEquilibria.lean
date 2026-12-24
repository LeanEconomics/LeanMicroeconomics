/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.TwoBidderSecondPrice
import Mathlib.Order.Hom.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Example 8.3: asymmetric undominated equilibria with common values

Krishna, *Auction Theory*, pp. 118-119. The object has the same value `u(x, y)` for two bidders.
For every increasing function `φ` from `[0, ω]` onto itself, `β₁(x) = u(x, φ(x))` and
`β₂(y) = u(φ⁻¹(y), y)` form an ex post equilibrium in undominated strategies.

* `CommonValue`: the assumptions on `u`.
* `example_8_3`: the equilibrium, for every `φ` and every distribution of the signals.
* `example_8_3_asymmetric`: if `u` is symmetric, the two strategies coincide only if `φ` is the
  identity.
* `example_8_3_continuum`: different `φ` give different equilibria, and there is a continuum.
* `example_8_3_bounds`, `example_8_3_bounds_printed_false`: the inequalities
  `u(x, 0) < β₁(x) < u(x, ω)`. They are strict for `0 < x < ω` only. Weak inequalities are enough
  for undominated strategies.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- A common value `u(x, y)`: nonnegative, strictly increasing in both signals, and measurable. -/
structure CommonValue {ω : ℝ} (u : Sig ω → Sig ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ u x y
  left : ∀ y, StrictMono fun x => u x y
  right : ∀ x, StrictMono (u x)
  meas : Measurable fun p : Sig ω × Sig ω => u p.1 p.2

variable {ω : ℝ} {u : Sig ω → Sig ω → ℝ}

theorem CommonValue.mono (h : CommonValue u) {x x' y y' : Sig ω} (hx : x ≤ x') (hy : y ≤ y') :
    u x y ≤ u x' y' := ((h.left y).monotone hx).trans ((h.right x').monotone hy)

/-- The average of the signals is a common value in this sense. -/
theorem commonValue_average (ω : ℝ) :
    CommonValue fun x y : Sig ω => ((x : ℝ) + (y : ℝ)) / 2 where
  nonneg x y := by linarith [x.2.1, y.2.1]
  left y x x' h := by have : (x : ℝ) < x' := h; simp only; linarith
  right x y y' h := by have : (y : ℝ) < y' := h; simp only; linarith
  meas := ((measurable_subtype_coe.comp measurable_fst).add
    (measurable_subtype_coe.comp measurable_snd)).div_const 2

/-- The strategies of Example 8.3 (Krishna, p. 118). -/
def commonBids (u : Sig ω → Sig ω → ℝ) (φ : Sig ω ≃o Sig ω) : Fin 2 → Sig ω → ℝ :=
  ![fun x => u x (φ x), fun y => u (φ.symm y) y]

theorem commonBids_strictMono (h : CommonValue u) (φ : Sig ω ≃o Sig ω) (i : Fin 2) :
    StrictMono (commonBids u φ i) := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · exact fun x x' hx => (h.left _ hx).trans (h.right _ (φ.strictMono hx))
  · exact fun y y' hy => (h.left _ (φ.symm.strictMono hy)).trans (h.right _ hy)

/-- `β₁(φ⁻¹(y)) = β₂(y)` (Krishna, p. 119). -/
theorem commonBids_symm (u : Sig ω → Sig ω → ℝ) (φ : Sig ω ≃o Sig ω) (y : Sig ω) :
    commonBids u φ 0 (φ.symm y) = commonBids u φ 1 y := by simp [commonBids]

/-- An increasing function that is onto has an increasing inverse. -/
noncomputable def ontoIso (φ : Sig ω → Sig ω) (h1 : StrictMono φ) (h2 : Function.Surjective φ) :
    Sig ω ≃o Sig ω := h1.orderIsoOfSurjective φ h2

theorem commonBids_noRegret (h : CommonValue u) (φ : Sig ω ≃o Sig ω)
    (S : SignalStructure fun _ : Fin 2 => Sig ω) : (duel S u u).NoRegret (commonBids u φ) := by
  have hle : ∀ x y, commonBids u φ 1 y ≤ commonBids u φ 0 x ↔ φ.symm y ≤ x := fun x y => by
    rw [← commonBids_symm]; exact (commonBids_strictMono h φ 0).le_iff_le
  have hle' : ∀ x y, commonBids u φ 0 x ≤ commonBids u φ 1 y ↔ x ≤ φ.symm y := fun x y => by
    rw [← commonBids_symm]; exact (commonBids_strictMono h φ 0).le_iff_le
  refine duel_noRegret (fun x => h.nonneg _ _) (fun y => h.nonneg _ _) (fun x y hb => ?_)
    fun x y hb => ?_
  · have h1 := (hle x y).1 hb
    exact ⟨h.mono h1 le_rfl, h.mono le_rfl (φ.symm_apply_le.1 h1)⟩
  · have h1 := (hle' x y).1 hb
    exact ⟨h.mono le_rfl (φ.le_symm_apply.1 h1), h.mono h1 le_rfl⟩

/-- **The bounds of p. 119**: `u(x, 0) ≤ β₁(x) ≤ u(x, ω)` and `u(0, y) ≤ β₂(y) ≤ u(ω, y)`, with
strict inequalities if the signal is neither `0` nor `ω`. -/
theorem example_8_3_bounds (h : CommonValue u) (hω : 0 ≤ ω) (φ : Sig ω ≃o Sig ω) :
    (∀ x, u x (sigLow hω) ≤ commonBids u φ 0 x ∧ commonBids u φ 0 x ≤ u x (sigTop hω)) ∧
      (∀ y, u (sigLow hω) y ≤ commonBids u φ 1 y ∧ commonBids u φ 1 y ≤ u (sigTop hω) y) ∧
      ∀ x, sigLow hω < x → x < sigTop hω →
        (u x (sigLow hω) < commonBids u φ 0 x ∧ commonBids u φ 0 x < u x (sigTop hω)) ∧
          u (sigLow hω) x < commonBids u φ 1 x ∧ commonBids u φ 1 x < u (sigTop hω) x := by
  have hlow : ∀ ψ : Sig ω ≃o Sig ω, ∀ x, sigLow hω < x → sigLow hω < ψ x := fun ψ x hx =>
    (sigLow_le hω _).trans_lt (ψ.strictMono hx)
  have htop : ∀ ψ : Sig ω ≃o Sig ω, ∀ x, x < sigTop hω → ψ x < sigTop hω := fun ψ x hx =>
    (ψ.strictMono hx).trans_le (le_sigTop hω _)
  refine ⟨fun x => ⟨h.mono le_rfl (sigLow_le hω _), h.mono le_rfl (le_sigTop hω _)⟩,
    fun y => ⟨h.mono (sigLow_le hω _) le_rfl, h.mono (le_sigTop hω _) le_rfl⟩, fun x h0 h1 => ?_⟩
  exact ⟨⟨h.right x (hlow φ x h0), h.right x (htop φ x h1)⟩,
    h.left x (hlow φ.symm x h0), h.left x (htop φ.symm x h1)⟩

/-- **The strict bounds fail at the ends of the interval**: the text (p. 119) states
`u(x, 0) < β₁(x) < u(x, 1)` for all `x`; but `β₁(0) = u(0, 0)` and `β₁(ω) = u(ω, ω)`, whatever
`φ`. -/
theorem example_8_3_bounds_printed_false (hω : 0 ≤ ω) (u : Sig ω → Sig ω → ℝ)
    (φ : Sig ω ≃o Sig ω) :
    commonBids u φ 0 (sigLow hω) = u (sigLow hω) (sigLow hω) ∧
      commonBids u φ 0 (sigTop hω) = u (sigTop hω) (sigTop hω) := by
  have h0 : φ (sigLow hω) = sigLow hω := le_antisymm
    ((φ.monotone (sigLow_le hω (φ.symm (sigLow hω)))).trans_eq (φ.apply_symm_apply _))
    (sigLow_le hω _)
  have h1 : φ (sigTop hω) = sigTop hω := le_antisymm (le_sigTop hω _)
    ((φ.apply_symm_apply _).symm.le.trans (φ.monotone (le_sigTop hω (φ.symm (sigTop hω)))))
  simp [commonBids, h0, h1]

/-- **Example 8.3** (Krishna, pp. 118-119). With a common value `u(x, y)`, let `φ` be any increasing
function from `[0, ω]` onto itself. Then the strategies `β₁(x) = u(x, φ(x))` and
`β₂(y) = u(φ⁻¹(y), y)` form an ex post equilibrium of the second-price auction, for every
distribution of the signals, and neither is dominated. -/
theorem example_8_3 (h : CommonValue u) (hω : 0 ≤ ω) (φ : Sig ω ≃o Sig ω)
    (S : SignalStructure fun _ : Fin 2 => Sig ω) :
    (duel S u u).IsExPost (commonBids u φ) ∧
      ∀ i, (duel S u u).IsUndominated i (commonBids u φ i) := by
  have hC : ∀ x y, |u x y| ≤ u (sigTop hω) (sigTop hω) := fun x y => by
    rw [abs_of_nonneg (h.nonneg x y)]; exact h.mono (le_sigTop hω x) (le_sigTop hω y)
  have hb := example_8_3_bounds h hω φ
  refine ⟨(commonBids_noRegret h φ S).isExPost ?_, fun i => ?_⟩
  · exact duel_interimIntegrable h.meas h.meas hC hC
      (commonBids_strictMono h φ 0).monotone.measurable
      (commonBids_strictMono h φ 1).monotone.measurable (fun x => hC _ _) fun y => hC _ _
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact (duel_undominated_iff hω h.nonneg (fun x => (h.right x).monotone)
        fun x => h.nonneg _ _).2 hb.1
    · exact (duel_undominated_iff_two hω h.nonneg (fun y => (h.left y).monotone)
        fun x => h.nonneg _ _).2 hb.2.1

/-- **The equilibria are asymmetric** (Krishna, p. 118): if the common value is a symmetric
function, the two bidders use the same strategy only if `φ` is the identity, and then it is
`β^II(x) = u(x, x)`. -/
theorem example_8_3_asymmetric (h : CommonValue u) (hs : ∀ x y, u x y = u y x)
    (φ : Sig ω ≃o Sig ω) : commonBids u φ 0 = commonBids u φ 1 ↔ ∀ x, φ x = x := by
  constructor
  · intro he x
    have h1 : u x (φ x) = u x (φ.symm x) := (congrFun he x).trans (hs _ _)
    have h2 : φ x = φ.symm x := (h.right x).injective h1
    rcases lt_trichotomy (φ x) x with hx | hx | hx
    · have h3 := φ.strictMono hx
      rw [h2, φ.apply_symm_apply, ← h2] at h3
      exact absurd h3 (lt_asymm hx)
    · exact hx
    · have h3 := φ.strictMono hx
      rw [h2, φ.apply_symm_apply, ← h2] at h3
      exact absurd h3 (lt_asymm hx)
  · intro he
    have h1 : ∀ x, φ.symm x = x := fun x => by rw [φ.symm_apply_eq, he]
    funext x
    simp [commonBids, he, h1]

/-- The functions `φ_a(x) = x ^ a` on `[0, 1]`, for `a > 0`. -/
noncomputable def powerIso (a : Set.Ioi (0 : ℝ)) : Sig 1 ≃o Sig 1 :=
  ontoIso (fun x => ⟨(x : ℝ) ^ (a : ℝ), Real.rpow_nonneg x.2.1 _,
      Real.rpow_le_one x.2.1 x.2.2 (le_of_lt a.2)⟩)
    (fun x _ h => Real.rpow_lt_rpow x.2.1 h a.2)
    fun y => ⟨⟨(y : ℝ) ^ (a : ℝ)⁻¹, Real.rpow_nonneg y.2.1 _,
      Real.rpow_le_one y.2.1 y.2.2 (inv_nonneg.2 (le_of_lt a.2))⟩, Subtype.ext <| by
        change ((y : ℝ) ^ (a : ℝ)⁻¹) ^ (a : ℝ) = y
        exact Real.rpow_inv_rpow y.2.1 (ne_of_gt a.2)⟩

theorem powerIso_apply (a : Set.Ioi (0 : ℝ)) (x : Sig 1) :
    ((powerIso a x : Sig 1) : ℝ) = (x : ℝ) ^ (a : ℝ) := rfl

/-- **There is a continuum of such equilibria** (Krishna, p. 119). Different functions `φ` give
different equilibria; and for signals in `[0, 1]` the functions `φ(x) = x ^ a`, one for each real
number `a > 0`, give pairwise different undominated ex post equilibria. -/
theorem example_8_3_continuum {u : Sig 1 → Sig 1 → ℝ} (h : CommonValue u)
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    (∀ φ ψ : Sig 1 ≃o Sig 1, commonBids u φ 0 = commonBids u ψ 0 → φ = ψ) ∧
      ∃ B : Set.Ioi (0 : ℝ) → Fin 2 → Sig 1 → ℝ, Function.Injective B ∧
        ∀ a, (duel S u u).IsExPost (B a) ∧ ∀ i, (duel S u u).IsUndominated i (B a i) := by
  have hinj : ∀ φ ψ : Sig 1 ≃o Sig 1, commonBids u φ 0 = commonBids u ψ 0 → φ = ψ :=
    fun φ ψ he => OrderIso.ext (funext fun x => (h.right x).injective (congrFun he x))
  refine ⟨hinj, fun a => commonBids u (powerIso a), fun a b he => ?_,
    fun a => example_8_3 h zero_le_one _ S⟩
  have h1 := hinj _ _ (congrFun he 0)
  have h2 : ((1 / 2 : ℝ)) ^ (a : ℝ) = (1 / 2 : ℝ) ^ (b : ℝ) := by
    have h3 := congrArg (fun φ : Sig 1 ≃o Sig 1 =>
      ((φ ⟨1 / 2, by norm_num, by norm_num⟩ : Sig 1) : ℝ)) h1
    exact h3
  exact Subtype.ext ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 h2)

end Krishna.Asymmetries
