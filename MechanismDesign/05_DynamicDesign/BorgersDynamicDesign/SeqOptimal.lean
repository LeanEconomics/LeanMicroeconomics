/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqRevelation
import BorgersDynamicDesign.SeqVirtual
import BorgersScreening.SellerRevenue

/-!
# Optimal sequential screening

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 216-219).

* `SeqMechanism.IsFeasible`, `SeqMechanism.IsProfitMax`: the seller maximises expected profit over
  all incentive compatible and individually rational direct mechanisms with a measurable allocation
  rule. The cost `c` of giving up the good is zero in Section 11.2.1.
* `proposition_11_8_iff`: under Assumption 11.1 the exact characterisation. A feasible mechanism is
  optimal iff `U(τ̲) = 0` and, with probability one, `q = 1` where `ψ > c` and `q = 0` where
  `ψ < c`.
* `proposition_11_8`: the mechanism (11.10)-(11.12) is incentive compatible, individually rational
  and optimal; `proposition_11_8_exists`: it exists.
* `proposition_11_8_only_if`: the converse, corrected. If `ψ` is strictly increasing in `θ`, then
  every optimal mechanism has the form (11.10)-(11.11) for almost every `τ` and every `θ` other than
  the cut-off. The printed "only if" is refuted in the module `SeqExamples`.
* `proposition_11_8_all_mechanisms`: with Proposition 11.1 the mechanism is optimal among all
  dynamic mechanisms.
* `claim_11_2_option_menu`: the optimal mechanism as a menu of option contracts.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

/-- A direct mechanism that the seller can choose: incentive compatible, individually rational, with
probabilities as allocations and a measurable allocation rule. -/
structure SeqMechanism.IsFeasible (K : SeqMechanism) (M : SeqModel) : Prop where
  unit : K.IsUnitAlloc M
  meas : K.IsMeasurable M
  ic : K.IsIC M
  ir : K.IsIR M

/-- The mechanism maximises the seller's expected profit among all feasible direct mechanisms. -/
def SeqMechanism.IsProfitMax (K : SeqMechanism) (M : SeqModel) (c : ℝ) : Prop :=
  K.IsFeasible M ∧ ∀ K' : SeqMechanism, K'.IsFeasible M → K'.profit M c ≤ K.profit M c

/-! ### Mechanisms that agree on the rectangle of types -/

/-- The two mechanisms agree for all types. -/
def SeqMechanism.Agree (K K' : SeqMechanism) (M : SeqModel) : Prop :=
  ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.q τ θ = K'.q τ θ ∧ K.t τ θ = K'.t τ θ

theorem SeqMechanism.Agree.symm {K K' : SeqMechanism} (h : K.Agree K' M) : K'.Agree K M :=
  fun τ hτ θ hθ => ⟨(h τ hτ θ hθ).1.symm, (h τ hτ θ hθ).2.symm⟩

theorem SeqMechanism.Agree.Uhat_eq {K K' : SeqMechanism} (h : K.Agree K' M) {τ' : ℝ}
    (hτ' : τ' ∈ M.anteSet) (τ : ℝ) : K.Uhat M τ' τ = K'.Uhat M τ' τ := by
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
  simp only [SeqMechanism.u, h τ' hτ' θ hθ]

theorem SeqMechanism.Agree.isIC {K K' : SeqMechanism} (h : K.Agree K' M) (hK : K.IsIC M) :
    K'.IsIC M := by
  obtain ⟨h1, h2⟩ := proposition_11_2.1 hK
  refine proposition_11_2.2 ⟨fun τ hτ θ hθ θ' hθ' => ?_, fun τ hτ τ' hτ' => ?_⟩
  · have := h1 τ hτ θ hθ θ' hθ'
    unfold SeqMechanism.u at this ⊢
    rwa [(h τ hτ θ hθ).1, (h τ hτ θ hθ).2, (h τ hτ θ' hθ').1, (h τ hτ θ' hθ').2] at this
  · rw [SeqMechanism.U, ← h.Uhat_eq hτ' τ, ← h.Uhat_eq hτ τ]
    exact h2 τ hτ τ' hτ'

theorem SeqMechanism.Agree.isFeasible {K K' : SeqMechanism} (h : K.Agree K' M)
    (hK : K.IsFeasible M) : K'.IsFeasible M := by
  have hU : ∀ τ ∈ M.anteSet, K.U M τ = K'.U M τ := fun τ hτ => h.Uhat_eq hτ τ
  refine ⟨fun τ hτ θ hθ => ?_, ?_, h.isIC hK.ic, fun τ hτ => ?_⟩
  · rw [← (h τ hτ θ hθ).1]
    exact hK.unit τ hτ θ hθ
  · refine AEStronglyMeasurable.congr hK.meas ?_
    filter_upwards [M.ae_rect_mem] with z hz
    exact (h z.1 hz.1 z.2 hz.2).1
  · rw [← hU τ hτ]
    exact hK.ir τ hτ

theorem SeqMechanism.Agree.profit_eq {K K' : SeqMechanism} (h : K.Agree K' M) (c : ℝ) :
    K.profit M c = K'.profit M c := by
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [Set.uIcc_of_le M.ante.lo_lt_hi.le] at hτ
  have : ∫ θ in M.lo..M.hi, (K.t τ θ - c * K.q τ θ) * M.dens τ θ =
      ∫ θ in M.lo..M.hi, (K'.t τ θ - c * K'.q τ θ) * M.dens τ θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
    simp only [h τ hτ θ hθ]
  simp only [this]

theorem SeqMechanism.Agree.isProfitMax {K K' : SeqMechanism} (h : K.Agree K' M) {c : ℝ}
    (hK : K.IsProfitMax M c) : K'.IsProfitMax M c :=
  ⟨h.isFeasible hK.1, fun K'' h'' => by rw [← h.profit_eq]; exact hK.2 K'' h''⟩

/-! ### The largest value of the profit -/

/-- `∫∫ max(ψ - c, 0) f g`, an upper bound for the profit that is attained under Assumption 11.1. -/
noncomputable def SeqModel.maxProfit (M : SeqModel) (c : ℝ) : ℝ :=
  ∫ z, max (M.virt z.1 z.2 - c) 0 * (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect

/-- The allocation rule serves the types with `ψ > c` and not those with `ψ < c`, with probability
one. -/
def SeqMechanism.IsPointwiseMax (K : SeqMechanism) (M : SeqModel) (c : ℝ) : Prop :=
  ∀ᵐ z ∂M.law, (c < M.virt z.1 z.2 → K.q z.1 z.2 = 1) ∧ (M.virt z.1 z.2 < c → K.q z.1 z.2 = 0)

/-- Every feasible mechanism yields at most `maxProfit`, with equality iff `U(τ̲) = 0` and the rule
maximises (11.8) pointwise, with probability one. This needs no regularity assumption. -/
theorem SeqMechanism.IsFeasible.profit_le (hK : K.IsFeasible M) (hM : M.IsSmooth C) (c : ℝ) :
    K.profit M c ≤ M.maxProfit c ∧
      (K.profit M c = M.maxProfit c ↔ K.U M M.ante.lo = 0 ∧ K.IsPointwiseMax M c) := by
  set d : ℝ × ℝ → ℝ := fun z => M.dens z.1 z.2 * M.ante.dens z.1 with hd
  obtain ⟨i1, -⟩ := hK.unit.integrable_virt hM hK.meas c
  -- the case `q = 1` gives integrability of `(ψ - c) f g`
  have hone : (⟨fun _ _ => 1, fun _ _ => 0⟩ : SeqMechanism).IsUnitAlloc M := fun _ _ _ _ => by
    simp
  obtain ⟨i2, -⟩ := hone.integrable_virt hM aestronglyMeasurable_const c
  have i3 : Integrable (fun z : ℝ × ℝ => max (M.virt z.1 z.2 - c) 0 * d z) M.rect := by
    refine i2.pos_part.congr (Filter.Eventually.of_forall fun z => ?_)
    have h0 : 0 ≤ d z := mul_nonneg (M.dens_nonneg _ _) (M.ante.dens_nonneg _)
    change max ((M.virt z.1 z.2 - c) * 1 * d z) 0 = max (M.virt z.1 z.2 - c) 0 * d z
    rw [mul_one, max_mul_of_nonneg _ _ h0, zero_mul]
  have hrev := claim_11_2_equation_11_8 hM hK.unit hK.meas hK.ic c
  rw [M.integral_rect (h := fun τ θ => (M.virt τ θ - c) * K.q τ θ *
    (M.dens τ θ * M.ante.dens τ)) i1] at hrev
  have hgap : M.maxProfit c - K.profit M c = (∫ z, (max (M.virt z.1 z.2 - c) 0 * d z -
      (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z) ∂M.rect) + K.U M M.ante.lo := by
    rw [integral_sub i3 i1, hrev, SeqModel.maxProfit]
    ring
  have hnn : ∀ᵐ z ∂M.rect, 0 ≤ max (M.virt z.1 z.2 - c) 0 * d z -
      (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z := by
    filter_upwards [M.ae_rect_mem] with z hz
    have h0 : 0 ≤ d z := mul_nonneg (M.dens_nonneg _ _) (M.ante.dens_nonneg _)
    rw [← sub_mul]
    refine mul_nonneg ?_ h0
    have hq := hK.unit _ hz.1 _ hz.2
    rcases le_total (M.virt z.1 z.2 - c) 0 with h | h
    · rw [max_eq_right h]
      nlinarith [hq.1]
    · rw [max_eq_left h]
      nlinarith [hq.2]
  have hint := integral_nonneg_of_ae hnn
  have hU := hK.ir _ M.ante_lo_mem
  refine ⟨by linarith, ?_⟩
  have hiff : (∫ z, (max (M.virt z.1 z.2 - c) 0 * d z -
      (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z) ∂M.rect) = 0 ↔ K.IsPointwiseMax M c := by
    rw [integral_eq_zero_iff_of_nonneg_ae hnn (i3.sub i1), SeqMechanism.IsPointwiseMax,
      M.ae_law_iff]
    refine Filter.eventually_congr ?_
    filter_upwards [M.ae_rect_mem] with z hz
    have h0 : 0 < d z := mul_pos (M.dens_pos _ _ hz.2) (M.ante.dens_pos _ hz.1)
    change max (M.virt z.1 z.2 - c) 0 * d z - (M.virt z.1 z.2 - c) * K.q z.1 z.2 * d z = 0 ↔ _
    rw [← sub_mul, mul_eq_zero, or_iff_left h0.ne']
    rcases lt_trichotomy (M.virt z.1 z.2) c with h | h | h
    · rw [max_eq_right (by linarith)]
      refine ⟨fun h' => ⟨fun h2 => absurd h2 (not_lt.2 h.le), fun _ => ?_⟩, fun h' => ?_⟩
      · have : (M.virt z.1 z.2 - c) * K.q z.1 z.2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by linarith)
      · rw [h'.2 h]
        ring
    · simp [h]
    · rw [max_eq_left (by linarith)]
      refine ⟨fun h' => ⟨fun _ => ?_, fun h2 => absurd h2 (not_lt.2 h.le)⟩, fun h' => ?_⟩
      · have : (M.virt z.1 z.2 - c) * (1 - K.q z.1 z.2) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left (by linarith)
        linarith
      · rw [h'.1 h]
        ring
  rw [← hiff]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-- The transfer `t(τ̲, θ̲)` for which the lowest ex ante type gets the expected utility zero. -/
noncomputable def SeqModel.zeroRent (M : SeqModel) (q : ℝ → ℝ → ℝ) : ℝ :=
  M.lo * q M.ante.lo M.lo + M.surplus (q M.ante.lo) M.ante.lo

/-- An increasing allocation rule that maximises (11.8) pointwise is optimal, with the transfers of
Proposition 11.5 and `U(τ̲) = 0`. -/
theorem SeqModel.implement_isProfitMax (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ} {c : ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet)
    (h3 : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
      (c < M.virt τ θ → q τ θ = 1) ∧ (M.virt τ θ < c → q τ θ = 0)) :
    (M.implement q (M.zeroRent q)).IsProfitMax M c ∧
      (M.implement q (M.zeroRent q)).U M M.ante.lo = 0 ∧
      (M.implement q (M.zeroRent q)).profit M c = M.maxProfit c := by
  have hr : ∀ τ ∈ M.anteSet, M.IsRule (q τ) := fun τ hτ => ⟨h1 τ hτ, hq τ hτ⟩
  have hU : (M.implement q (M.zeroRent q)).U M M.ante.lo = 0 := by
    rw [M.implement_U_lowest hr, SeqModel.zeroRent]
    ring
  have hic := (proposition_11_6_transfer hM hq h1 h2 (M.zeroRent q)).1
  have hF : (M.implement q (M.zeroRent q)).IsFeasible M :=
    ⟨hq, M.aestronglyMeasurable_of_monotone h1 h2, hic,
      (proposition_11_7 hM (M.implement_isUnitAlloc hr _) hic).2 hU.ge⟩
  have hv := ((hF.profit_le hM c).2).2 ⟨hU, M.ae_law_iff.2 (by
    filter_upwards [M.ae_rect_mem] with z hz
    exact h3 z.1 hz.1 z.2 hz.2)⟩
  exact ⟨⟨hF, fun K' hK' => by rw [hv]; exact (hK'.profit_le hM c).1⟩, hU, hv⟩

/-- **The rule (11.9)** (Börgers, p. 217): serve the buyer iff `ψ(τ, θ) ≥ c`; and the rule that
does not serve her if `ψ(τ, θ) = c`. Under Assumption 11.1 both are optimal with the transfers of
Proposition 11.5. -/
theorem claim_11_2_equation_11_9 (hM : M.IsSmooth C) (hr : M.IsRegular) (c : ℝ) :
    (M.implement (fun τ θ => if c ≤ M.virt τ θ then 1 else 0)
      (M.zeroRent fun τ θ => if c ≤ M.virt τ θ then 1 else 0)).IsProfitMax M c ∧
    (M.implement (fun τ θ => if c < M.virt τ θ then 1 else 0)
      (M.zeroRent fun τ θ => if c < M.virt τ θ then 1 else 0)).IsProfitMax M c := by
  constructor
  · refine (M.implement_isProfitMax hM (fun τ _ θ _ => ?_) (fun τ hτ θ hθ θ' hθ' hle => ?_)
      (fun θ hθ τ hτ τ' hτ' hle => ?_) fun τ _ θ _ => ⟨fun h => ?_, fun h => ?_⟩).1
    · split_ifs <;> norm_num
    · split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans (hr.1 τ hτ hθ hθ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · beta_reduce
      split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans (hr.2 θ hθ hτ hτ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · simp only [h.le, ↓reduceIte]
    · simp only [not_le.2 h, ↓reduceIte]
  · refine (M.implement_isProfitMax hM (fun τ _ θ _ => ?_) (fun τ hτ θ hθ θ' hθ' hle => ?_)
      (fun θ hθ τ hτ τ' hτ' hle => ?_) fun τ _ θ _ => ⟨fun h => ?_, fun h => ?_⟩).1
    · split_ifs <;> norm_num
    · split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans_le (hr.1 τ hτ hθ hθ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · beta_reduce
      split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans_le (hr.2 θ hθ hτ hτ' hle)) b
      · exact zero_le_one
      · exact le_rfl
    · simp only [h, ↓reduceIte]
    · simp only [not_lt.2 h.le, ↓reduceIte]

/-- **Proposition 11.8, the exact condition** (Börgers, pp. 216-218, corrected). Under Assumption
11.1 a direct mechanism is optimal iff it is feasible, `U(τ̲) = 0`, and with probability one
`q(τ, θ) = 1` if `ψ(τ, θ) > c` and `q(τ, θ) = 0` if `ψ(τ, θ) < c`. Nothing is said about types with
`ψ(τ, θ) = c`, who can have positive probability (`proposition_11_8_ties_printed_false`). -/
theorem proposition_11_8_iff (hM : M.IsSmooth C) (hr : M.IsRegular) (c : ℝ) :
    K.IsProfitMax M c ↔
      K.IsFeasible M ∧ K.U M M.ante.lo = 0 ∧ K.IsPointwiseMax M c := by
  refine and_congr_right fun hK => ?_
  rw [← (hK.profit_le hM c).2]
  obtain ⟨h1, h2⟩ := claim_11_2_equation_11_9 hM hr c
  set K₀ := M.implement (fun τ θ => if c ≤ M.virt τ θ then 1 else 0)
    (M.zeroRent fun τ θ => if c ≤ M.virt τ θ then 1 else 0) with hK₀
  have h3 : K₀.profit M c = M.maxProfit c := by
    refine ((h1.1.profit_le hM c).2).2 ⟨?_, M.ae_law_iff.2 (Filter.Eventually.of_forall
      fun z => ⟨fun h => ?_, fun h => ?_⟩)⟩
    · rw [hK₀, M.implement_U_lowest (q := fun τ θ => if c ≤ M.virt τ θ then 1 else 0)
        fun τ hτ => h1.1.ic.1.isRule h1.1.unit hτ, SeqModel.zeroRent]
      ring
    · change (if c ≤ M.virt z.1 z.2 then (1 : ℝ) else 0) = 1
      simp only [h.le, ↓reduceIte]
    · change (if c ≤ M.virt z.1 z.2 then (1 : ℝ) else 0) = 0
      simp only [not_le.2 h, ↓reduceIte]
  constructor
  · intro h
    exact le_antisymm (hK.profit_le hM c).1 (h3 ▸ h K₀ h1.1)
  · intro h K' hK'
    rw [h]
    exact (hK'.profit_le hM c).1

/-! ### The cut-off form of the optimal mechanism -/

theorem SeqModel.IsThreshold.primitive {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hr : M.IsRule r) (hp : p ∈ M.postSet) {θ : ℝ} (hθ : θ ∈ M.postSet) :
    ∫ x in M.lo..θ, r x = θ * r θ - p * r θ := by
  have h1 := Screening.eq_postedPrice_of_threshold h
  have h2 := Screening.rent_postedPrice (lo := M.lo) (hi := M.hi) hp (hr.2 p hp) hθ
  rw [Screening.postedPrice_t, ← h1 θ hθ] at h2
  have h3 : ∫ x in M.lo..θ, r x = ∫ x in M.lo..θ, (Screening.postedPrice p (r p)).q x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hθ.1] at hx
    exact h1 x ⟨hx.1, hx.2.trans hθ.2⟩
  linarith

theorem SeqModel.isRule_cutoff (M : SeqModel) (p : ℝ) :
    M.IsRule (fun θ => if p ≤ θ then 1 else 0) ∧
      M.IsThreshold (fun θ => if p ≤ θ then 1 else 0) p := by
  refine ⟨⟨fun x _ y _ hxy => ?_, fun θ _ => ?_⟩, fun θ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · beta_reduce
    split_ifs with a b
    · exact le_rfl
    · exact absurd (a.trans hxy) b
    · exact zero_le_one
    · exact le_rfl
  · beta_reduce
    split_ifs <;> norm_num
  · simp only [not_le.2 h, ↓reduceIte]
  · simp only [h.le, ↓reduceIte]

/-- Integration by parts: `∫_p^{hi} (1 - F) = ∫_p^{hi} θ f - p (1 - F(p))`. -/
theorem SeqModel.IsThreshold.surplus_eq_mean {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hp : p ∈ M.postSet) (τ : ℝ) : M.surplus r τ =
      (∫ θ in p..M.hi, θ * M.dens τ θ) - p * (1 - M.F τ p) := by
  obtain ⟨hr', h'⟩ := M.isRule_cutoff p
  have hw : IntervalIntegrable (fun θ => (θ - p) * M.dens τ θ) volume M.lo M.hi :=
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul (by fun_prop)
  have e0 : M.surplus r τ = M.surplus (fun θ => if p ≤ θ then 1 else 0) τ := by
    rw [h.surplus_eq hp, h'.surplus_eq hp]
  have e1 : ∫ θ in p..M.hi, M.dens τ θ = 1 - M.F τ p := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (M.intervalIntegrable_dens τ M.lo p) (M.intervalIntegrable_dens τ p M.hi)
    rw [M.integral_dens] at this
    unfold SeqModel.F
    linarith
  have j1 : IntervalIntegrable (fun θ => θ * M.dens τ θ) volume p M.hi :=
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul continuousOn_id
  rw [e0, SeqModel.surplus_eq hr', ← e1, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub j1 ((M.intervalIntegrable_dens τ _ _).const_mul p)]
  have e2 := (h'.integral_eq hp hw).2
  calc _ = ∫ θ in M.lo..M.hi, (if p ≤ θ then 1 else 0) * ((θ - p) * M.dens τ θ) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
        simp only [h'.primitive hr' hp hθ]
        ring
    _ = _ := by
        rw [e2]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        ring

/-- **The mechanism of Proposition 11.8** (Börgers, pp. 217-218), equations (11.10)-(11.12), with
the cut-off `p(τ) = min {θ | ψ(τ, θ) ≥ c}` and `t₀` from Proposition 11.5. -/
structure SeqMechanism.IsCutoffMechanism (K : SeqMechanism) (M : SeqModel) (c : ℝ) : Prop where
  alloc : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.q τ θ = if M.cutoff c τ ≤ θ then 1 else 0
  pay : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.t τ θ =
    if M.cutoff c τ ≤ θ then M.fee K.q (K.t M.ante.lo M.lo) τ + M.cutoff c τ
      else M.fee K.q (K.t M.ante.lo M.lo) τ
  lowest : K.t M.ante.lo M.lo =
    (∫ θ in M.cutoff c M.ante.lo..M.hi, θ * M.dens M.ante.lo θ) -
      M.cutoff c M.ante.lo * (1 - M.F M.ante.lo (M.cutoff c M.ante.lo)) +
      M.lo * K.q M.ante.lo M.lo

/-- **Proposition 11.8, "if"** (Börgers, pp. 217-218). Under Assumption 11.1, with `ψ` continuous in
`θ`, the direct mechanism (11.10)-(11.12) is incentive compatible, individually rational and
optimal among all feasible direct mechanisms, and `U(τ̲) = 0`. -/
theorem proposition_11_8 (hM : M.IsSmooth C) (hr : M.IsRegular)
    (hcont : ∀ τ ∈ M.anteSet, ContinuousOn (M.virt τ) M.postSet) {c : ℝ} (hc : c ≤ M.hi)
    (hK : K.IsCutoffMechanism M c) : K.IsProfitMax M c ∧ K.U M M.ante.lo = 0 := by
  have hth : ∀ τ ∈ M.anteSet, M.IsThreshold (K.q τ) (M.cutoff c τ) := fun τ hτ θ hθ => by
    rw [hK.alloc τ hτ θ hθ]
    exact ⟨fun h => by simp only [not_le.2 h, ↓reduceIte], fun h => by
      simp only [h.le, ↓reduceIte]⟩
  have hu : K.IsUnitAlloc M := fun τ hτ θ hθ => by
    rw [hK.alloc τ hτ θ hθ]
    split_ifs <;> norm_num
  have h1 : ∀ τ ∈ M.anteSet, MonotoneOn (K.q τ) M.postSet := fun τ hτ x hx y hy hxy => by
    rw [hK.alloc τ hτ x hx, hK.alloc τ hτ y hy]
    exact (M.isRule_cutoff (M.cutoff c τ)).1.1 hx hy hxy
  have h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => K.q τ θ) M.anteSet := by
    intro θ hθ τ hτ τ' hτ' hle
    have hp := claim_11_2_cutoff_antitone hr hc hτ hτ' hle
    beta_reduce
    rw [hK.alloc τ hτ θ hθ, hK.alloc τ' hτ' θ hθ]
    split_ifs with a b
    · exact le_rfl
    · exact absurd (hp.trans a) b
    · exact zero_le_one
    · exact le_rfl
  have h3 : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet,
      (c < M.virt τ θ → K.q τ θ = 1) ∧ (M.virt τ θ < c → K.q τ θ = 0) := by
    intro τ hτ θ hθ
    have hiff := (claim_11_2_cutoff hc hτ (hcont τ hτ)).2 hr θ hθ
    rw [hK.alloc τ hτ θ hθ]
    refine ⟨fun h => by simp only [hiff.1 h.le, ↓reduceIte], fun h => ?_⟩
    have hn : ¬M.cutoff c τ ≤ θ := fun h' => absurd (hiff.2 h') (not_le.2 h)
    simp only [hn, ↓reduceIte]
  have hz : K.t M.ante.lo M.lo = M.zeroRent K.q := by
    rw [hK.lowest, SeqModel.zeroRent,
      (hth _ M.ante_lo_mem).surplus_eq_mean (M.cutoff_mem hc _)]
    ring
  obtain ⟨g1, g2, -⟩ := M.implement_isProfitMax hM hu h1 h2 h3
  have hag : (M.implement K.q (M.zeroRent K.q)).Agree K M := fun τ hτ θ hθ => by
    refine ⟨rfl, ?_⟩
    change M.fee K.q _ τ + θ * K.q τ θ - ∫ x in M.lo..θ, K.q τ x = _
    rw [(hth τ hτ).primitive ⟨h1 τ hτ, hu τ hτ⟩ (M.cutoff_mem hc τ) hθ, hK.pay τ hτ θ hθ, ← hz,
      hK.alloc τ hτ θ hθ]
    split_ifs <;> ring
  exact ⟨hag.isProfitMax g1, by rw [← g2]; exact (hag.Uhat_eq M.ante_lo_mem _).symm⟩

/-- The mechanism of Proposition 11.8 exists. -/
theorem proposition_11_8_exists (M : SeqModel) {c : ℝ} (hc : c ≤ M.hi) :
    ∃ K : SeqMechanism, K.IsCutoffMechanism M c := by
  set q : ℝ → ℝ → ℝ := fun τ θ => if M.cutoff c τ ≤ θ then 1 else 0 with hq
  have hlow : (M.implement q (M.zeroRent q)).t M.ante.lo M.lo = M.zeroRent q :=
    M.implement_t_lowest q _
  refine ⟨M.implement q (M.zeroRent q), fun _ _ _ _ => rfl, fun τ hτ θ hθ => ?_, ?_⟩
  · obtain ⟨r1, r2⟩ := M.isRule_cutoff (M.cutoff c τ)
    rw [hlow]
    change M.fee q _ τ + θ * q τ θ - ∫ x in M.lo..θ, q τ x = _
    rw [show ∫ x in M.lo..θ, q τ x = θ * q τ θ - M.cutoff c τ * q τ θ from
      r2.primitive r1 (M.cutoff_mem hc τ) hθ]
    change _ = if M.cutoff c τ ≤ θ then M.fee q (M.zeroRent q) τ + _ else M.fee q (M.zeroRent q) τ
    simp only [hq]
    split_ifs <;> ring
  · obtain ⟨r1, r2⟩ := M.isRule_cutoff (M.cutoff c M.ante.lo)
    rw [hlow, SeqModel.zeroRent]
    change M.lo * q M.ante.lo M.lo + M.surplus (fun θ => if M.cutoff c M.ante.lo ≤ θ then 1 else 0)
      M.ante.lo = _ + M.lo * q M.ante.lo M.lo
    rw [r2.surplus_eq_mean (M.cutoff_mem hc _)]
    ring

/-- **Proposition 11.8, "only if", corrected** (Börgers, pp. 217-218). Suppose that `ψ` is strictly
increasing in `θ`. In every optimal mechanism `U(τ̲) = 0`, and for almost every ex ante type `τ` the
buyer gets the good if `θ > p(τ)` and does not get it if `θ < p(τ)`, and pays `t₀(τ)` plus `p(τ)`
times the probability of getting the good. The type `θ = p(τ)` and a set of ex ante types of
probability zero cannot be controlled. -/
theorem proposition_11_8_only_if (hM : M.IsSmooth C) (hr : M.IsRegular) (hs : M.IsStrictRegular)
    {c : ℝ} (hc : c ≤ M.hi) (hK : K.IsProfitMax M c) : K.U M M.ante.lo = 0 ∧
      ∀ᵐ τ ∂M.ante.measure, ∀ θ ∈ M.postSet,
        (M.cutoff c τ < θ → K.q τ θ = 1) ∧ (θ < M.cutoff c τ → K.q τ θ = 0) ∧
        K.t τ θ = M.fee K.q (K.t M.ante.lo M.lo) τ + M.cutoff c τ * K.q τ θ := by
  obtain ⟨hF, hU, hmax⟩ := (proposition_11_8_iff hM hr c).1 hK
  refine ⟨hU, ?_⟩
  have h1 := Measure.ae_ae_of_ae_prod (M.ae_law_iff.1 hmax)
  have hac : M.ante.measure ≪ volume.restrict M.anteSet := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.restrict_apply hs] at h0
    have h2 : M.ante.measure (s ∩ M.anteSet) = 0 := withDensity_absolutelyContinuous _ _ h0
    refine measure_mono_null (t := (s ∩ M.anteSet) ∪ M.anteSetᶜ) (fun x hx => ?_)
      (measure_union_null h2 M.ante.measure_compl_Icc)
    by_cases hm : x ∈ M.anteSet
    · exact Or.inl ⟨hx, hm⟩
    · exact Or.inr hm
  filter_upwards [hac.ae_le h1, mem_ae_iff.2 M.ante.measure_compl_Icc] with τ hae hτ
  have hdense : ∀ a b, M.lo ≤ a → a < b → b ≤ M.hi → ∃ x ∈ Set.Ioo a b,
      (c < M.virt τ x → K.q τ x = 1) ∧ (M.virt τ x < c → K.q τ x = 0) := by
    intro a b ha hab hb
    have hsub : Set.Ioo a b ⊆ M.postSet := fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    have h3 := ae_restrict_of_ae_restrict_of_subset hsub hae
    have hne : (ae (volume.restrict (Set.Ioo a b))).NeBot := by
      rw [ae_restrict_neBot, Real.volume_Ioo]
      simpa using hab
    obtain ⟨x, hx1, hx2⟩ := (h3.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨x, hx2, hx1⟩
  have hmono := hF.ic.1.monotoneOn_q hτ
  have hth : M.IsThreshold (K.q τ) (M.cutoff c τ) := by
    intro θ hθ
    have hp := M.cutoff_mem hc τ
    constructor
    · intro h
      obtain ⟨x, hx, hx'⟩ := hdense θ _ hθ.1 h hp.2
      have hxm : x ∈ M.postSet := ⟨hθ.1.trans hx.1.le, hx.2.le.trans hp.2⟩
      have := hx'.2 (SeqModel.virt_lt_of_lt_cutoff hxm hx.2)
      exact le_antisymm (this ▸ hmono hθ hxm hx.1.le) (hF.unit τ hτ θ hθ).1
    · intro h
      obtain ⟨x, hx, hx'⟩ := hdense _ θ hp.1 h hθ.2
      have hxm : x ∈ M.postSet := ⟨hp.1.trans hx.1.le, hx.2.le.trans hθ.2⟩
      obtain ⟨y, hy1, hy2⟩ := exists_between hx.1
      have hym : y ∈ M.postSet := ⟨hp.1.trans hy1.le, hy2.le.trans hxm.2⟩
      have hlt := (hr.le_virt_of_cutoff_lt hc hτ hym hy1).trans_lt (hs τ hτ hym hxm hy2)
      exact le_antisymm (hF.unit τ hτ θ hθ).2 (hx'.1 hlt ▸ hmono hxm hθ hx.2.le)
  intro θ hθ
  refine ⟨(hth θ hθ).2, (hth θ hθ).1, ?_⟩
  rw [proposition_11_5 hM hF.unit hF.ic τ hτ θ hθ,
    hth.primitive (hF.ic.1.isRule hF.unit hτ) (M.cutoff_mem hc τ) hθ]
  ring

/-! ### All dynamic mechanisms and option contracts -/

/-- **Proposition 11.8 with Proposition 11.1.** The seller cannot do better with any dynamic
mechanism: whatever mechanism she offers, if the buyer plays an optimal strategy that gives
every ex ante type at least zero, the expected profit is at most that of an optimal direct
mechanism. (The allocation that results from the strategy has to be measurable for the profit to
make sense.) -/
theorem proposition_11_8_all_mechanisms {A : Type*} {B : A → Type*} {c : ℝ}
    (hK : K.IsProfitMax M c) (G : DynGame A B) (σ : DynStrategy A B) (hσ : G.IsOptimal M σ)
    (hpart : ∀ τ ∈ M.anteSet, 0 ≤ G.strategyValue M σ τ) (hm : (G.toDirect σ).IsMeasurable M) :
    ∫ τ in M.ante.lo..M.ante.hi, (∫ θ in M.lo..M.hi,
      (G.pay (σ.first τ) (σ.second τ θ (σ.first τ)) -
        c * G.win (σ.first τ) (σ.second τ θ (σ.first τ))) * M.dens τ θ) * M.ante.dens τ ≤
      K.profit M c :=
  hK.2 (G.toDirect σ) ⟨G.toDirect_isUnitAlloc σ M, hm, DynGame.toDirect_isIC hσ, hpart⟩

/-- **A menu of option contracts** (Börgers, p. 218): in period 1 the buyer picks a contract `a`
from the menu, indexed by the ex ante types, and pays the fee `s a`; in period 2 she may buy the
good at the exercise price `p a`. -/
def optionMenu (M : SeqModel) (s p : ℝ → ℝ) : DynGame M.anteSet fun _ => Bool where
  win _ b := if b then 1 else 0
  pay a b := if b then s a + p a else s a
  win_mem _ b := by cases b <;> norm_num

/-- The buyer picks the contract of her ex ante type and exercises the option of a contract with the
exercise price `p a` iff `θ ≥ p a`. -/
noncomputable def optionStrategy (M : SeqModel) (p : ℝ → ℝ) :
    DynStrategy M.anteSet fun _ => Bool where
  first τ := Set.projIcc _ _ M.ante.lo_lt_hi.le τ
  second _ θ a := decide (p a ≤ θ)

/-- **The optimal mechanism as a menu of option contracts** (Börgers, pp. 218-219). Let `K` be the
mechanism of Proposition 11.8. In the menu with the fees `t₀(τ)` and the exercise prices `p(τ)` it
is optimal for the buyer to pick the contract of her ex ante type and to exercise the option iff
`θ ≥ p(τ)`. The contract of `τ'` gives the ex ante type `τ` the utility `Û(τ'|τ)` of the report
`τ'` in the direct mechanism, and the outcome is that of the direct mechanism for all types. -/
theorem claim_11_2_option_menu (hM : M.IsSmooth C) (hr : M.IsRegular)
    (hcont : ∀ τ ∈ M.anteSet, ContinuousOn (M.virt τ) M.postSet) {c : ℝ} (hc : c ≤ M.hi)
    (hK : K.IsCutoffMechanism M c) :
    (optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c)).IsOptimal M
        (optionStrategy M (M.cutoff c)) ∧
      (∀ (τ' : M.anteSet) (τ : ℝ),
        (optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c)).value M τ τ'
          (fun θ => (optionStrategy M (M.cutoff c)).second τ θ τ') = K.Uhat M τ' τ) ∧
      ((optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c)).toDirect
        (optionStrategy M (M.cutoff c))).Agree K M := by
  set G := optionMenu M (M.fee K.q (K.t M.ante.lo M.lo)) (M.cutoff c) with hG
  have hbest : ∀ (θ : ℝ) (a : M.anteSet) (b : Bool),
      G.payoff θ a b ≤ G.payoff θ a (decide (M.cutoff c a ≤ θ)) := by
    intro θ a b
    by_cases h : M.cutoff c a ≤ θ
    · cases b <;> simp only [hG, DynGame.payoff, optionMenu, h, decide_true, Bool.false_eq_true,
        ↓reduceIte] <;> linarith
    · cases b <;> simp only [hG, DynGame.payoff, optionMenu, h, decide_false, Bool.false_eq_true,
        ↓reduceIte] <;> linarith [not_le.1 h]
  have hpay : ∀ (a : M.anteSet), ∀ θ ∈ M.postSet,
      G.payoff θ a (decide (M.cutoff c a ≤ θ)) = K.u a θ := by
    intro a θ hθ
    rw [SeqMechanism.u, hK.alloc a a.2 θ hθ, hK.pay a a.2 θ hθ]
    by_cases h : M.cutoff c a ≤ θ <;>
      simp only [hG, DynGame.payoff, optionMenu, h, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte]
  have hval : ∀ (τ' : M.anteSet) (τ : ℝ), G.value M τ τ'
      (fun θ => (optionStrategy M (M.cutoff c)).second τ θ τ') = K.Uhat M τ' τ := by
    intro τ' τ
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
    change G.payoff θ τ' (decide (M.cutoff c τ' ≤ θ)) * _ = _
    rw [hpay τ' θ hθ]
  have hfirst : ∀ τ (hτ : τ ∈ M.anteSet),
      (optionStrategy M (M.cutoff c)).first τ = ⟨τ, hτ⟩ := fun τ hτ =>
    Set.projIcc_of_mem M.ante.lo_lt_hi.le hτ
  have hic := (proposition_11_8 hM hr hcont hc hK).1.1.ic
  refine ⟨⟨fun τ hτ θ hθ b => hbest θ _ b, fun τ hτ a s hs => ?_⟩, hval, fun τ hτ θ hθ => ?_⟩
  · rw [DynGame.strategyValue, hval, hfirst τ hτ]
    refine le_trans ?_ ((proposition_11_2.1 hic).2 τ hτ a a.2)
    refine intervalIntegral.integral_mono_on M.lo_lt_hi.le hs
      (hic.1.intervalIntegrable_u a.2 τ) fun θ hθ => ?_
    rw [← hpay a θ hθ]
    exact mul_le_mul_of_nonneg_right (hbest θ a (s θ)) (M.dens_nonneg τ θ)
  · rw [hK.alloc τ hτ θ hθ, hK.pay τ hτ θ hθ]
    simp only [DynGame.toDirect, hfirst τ hτ]
    simp only [optionStrategy, hG, optionMenu, decide_eq_true_eq]
    constructor <;> trivial

end Borgers.DynamicDesign
