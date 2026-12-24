/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.PublicRevenue

/-!
# Public information in second-price auctions

Krishna, *Auction Theory*, §7.2 (p. 110). With the public signal `s` the bidders bid
`v̂(s, x, x)`, the equilibrium of Proposition 6.1 for the model given `s`.

* `measurable_publicValue`: `v̂(s, x, y)` is a measurable function of all three arguments.
* `IsHidden.secondPrice_step`: `v(y, y) ≤ E[v̂(S, y, y) | X₁ = t, Y₁ = y]` for `y ≤ t`, multiplied
  by the density of `(X₁, Y₁)` at `(t, y)`: a high signal of the winner is good news about `S`.
* `claim_7_public_secondPrice`: the equilibrium given every public signal, and the revenue ranking.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k}

theorem measurable_block {H : ℝ × (Fin (k + 2) → ℝ) → ℝ} (hH : Measurable H) :
    Measurable fun p : ℝ × ℝ × ℝ => ∫ z in Set.Iic (fun _ : Fin k => p.2.2),
      H (p.1, profile p.2.1 p.2.2 z) := by
  have hc : Measurable fun a : (ℝ × ℝ × ℝ) × (Fin k → ℝ) =>
      (a.1.1, profile a.1.2.1 a.1.2.2 a.2) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_profile.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hs : MeasurableSet {a : (ℝ × ℝ × ℝ) × (Fin k → ℝ) | a.2 ≤ fun _ => a.1.2.2} :=
    measurableSet_le measurable_snd
      (Measurable.of_eval fun _ => (measurable_snd.comp measurable_snd).comp measurable_fst)
  have h := (((hH.comp hc).indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  refine (congrArg Measurable (funext fun p => ?_)).mp h
  rw [← integral_indicator measurableSet_Iic]
  rfl

theorem measurable_publicMass : Measurable fun p : ℝ × ℝ × ℝ => P.publicMass p.1 p.2.1 p.2.2 :=
  measurable_block (H := fun p => P.f p.1 p.2) P.f_meas

/-- `v̂` is measurable in all three arguments jointly. -/
theorem measurable_publicValue :
    Measurable fun p : ℝ × ℝ × ℝ => P.publicValue p.1 p.2.1 p.2.2 :=
  (measurable_block (H := fun p => P.u p.1 p.2 * P.f p.1 p.2) (P.u_meas.mul P.f_meas)).div
    measurable_publicMass

theorem IsHidden.mass_off (h : P.IsHidden M) (x y : ℝ) :
    ∀ᵐ s, s ∉ P.states → P.publicMass s x y = 0 := by
  filter_upwards [h.off] with s hs hsS
  unfold publicMass
  simp only [hs hsS, integral_zero]

theorem publicValue_nonneg (s x y : ℝ) : 0 ≤ P.publicValue s x y :=
  div_nonneg (integral_nonneg fun _ => uf_nonneg _ _) (publicMass_nonneg _ _ _)

theorem measurable_publicValue_state (x y : ℝ) : Measurable fun s => P.publicValue s x y :=
  (measurable_publicValue (P := P)).comp
    (measurable_id.prodMk (measurable_const (a := ((x, y) : ℝ × ℝ))))

/-- `v̂(s, y, y)` as a function on the pairs of the public signal and the lower signals, weighted
with the density at `X₁ = t`, `Y₁ = y`, is integrable for `y ≤ t`. -/
theorem IsHidden.integrable_diag (h : P.IsHidden M) {t y : ℝ} (hy0 : 0 < y) (hyt : y ≤ t)
    (hp : (t, y) ∈ M.pairs) (hd : ∀ s ∈ P.states, 0 < P.publicMass s y y) :
    Integrable (fun p : ℝ × (Fin k → ℝ) => P.publicValue p.1 y y *
      P.states.indicator (fun s => P.f s (profile t y p.2)) p.1)
      (volume.prod (volume.restrict (Set.Iic fun _ => y))) := by
  have h0 : ¬ (t = 0 ∧ y = 0) := fun h' => hy0.ne' h'.2
  have hm : Measurable fun p : ℝ × (Fin k → ℝ) => (p.1, profile t y p.2) :=
    measurable_fst.prodMk ((measurable_profile_slice t y).comp measurable_snd)
  have hV : Measurable fun s => P.publicValue s y y :=
    measurable_publicValue_state y y
  have hfm : Measurable fun p : ℝ × (Fin k → ℝ) => P.publicValue p.1 y y *
      P.states.indicator (fun s => P.f s (profile t y p.2)) p.1 :=
    (hV.comp measurable_fst).mul
      ((P.f_meas.comp hm).indicator (measurable_fst measurableSet_states))
  have hnn : ∀ s z, 0 ≤ P.publicValue s y y *
      P.states.indicator (fun s => P.f s (profile t y z)) s := fun s z =>
    mul_nonneg (publicValue_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) _)
  obtain ⟨j1, j2⟩ := h.integrable_joint hp
  refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [j1.prod_right_ae] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [Set.indicator_of_mem hsS]; exact hs.const_mul _
    · simp only [Set.indicator_of_notMem hsS, mul_zero]; exact integrable_zero _ _ _
  · refine (j2 h0).integral_prod_left.mono'
      hfm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [h.publicValue_mul hp] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (hnn _ _)]
    rw [← hs]
    by_cases hsS : s ∈ P.states
    · simp only [Set.indicator_of_mem hsS]
      rw [integral_const_mul]
      change P.publicValue s y y * P.publicMass s t y ≤ _
      rcases (publicMass_nonneg (P := P) s t y).eq_or_lt with h1 | h1
      · rw [← h1, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right
          (claim_7_publicValue_mono (hd s hsS) h1 le_rfl hyt le_rfl) h1.le
    · simp only [Set.indicator_of_notMem hsS, mul_zero, integral_zero]
      exact mul_nonneg (publicValue_nonneg _ _ _) (publicMass_nonneg _ _ _)

/-- **`v(y, y) ≤ E[v̂(S, y, y) | X₁ = t, Y₁ = y]` for `0 < y ≤ t`**, multiplied by the density of
`(X₁, Y₁)` at `(t, y)`. At `t = y` there is equality, by (7.6); the right side is nondecreasing in
`t` because `S` and `X₁` are affiliated. -/
theorem IsHidden.secondPrice_step (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {t y : ℝ} (hy0 : 0 < y) (hyt : y ≤ t) (hp : (t, y) ∈ M.pairs) (hpy : (y, y) ∈ M.pairs)
    (hd : ∀ s ∈ P.states, 0 < P.publicMass s y y) :
    v y y * M.pairMass t y ≤ ∫ p : ℝ × (Fin k → ℝ), P.publicValue p.1 y y *
      P.states.indicator (fun s => P.f s (profile t y p.2)) p.1
      ∂(volume.prod (volume.restrict (Set.Iic fun _ => y))) := by
  have h0 : ¬ (y = 0 ∧ y = 0) := fun h' => hy0.ne' h'.1
  set c : ℝ × (ℝ × (Fin k → ℝ)) → ℝ × (Fin (k + 2) → ℝ) := fun q => (q.2.1, profile q.1 y q.2.2)
    with hcdef
  have hc : Measurable c := (measurable_fst.comp measurable_snd).prodMk
    (measurable_profile.comp ((measurable_fst.prodMk measurable_const).prodMk
      (measurable_snd.comp measurable_snd)))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  set D : Set (ℝ × (ℝ × (Fin k → ℝ))) := {q | q.2.1 ∈ P.states} with hDdef
  have hD : IsSublattice D :=
    ⟨fun p hp q hq => LinearOrder.supClosed P.states hp hq,
      fun p hp q hq => LinearOrder.infClosed P.states hp hq⟩
  have hDm : MeasurableSet D := (measurable_fst.comp measurable_snd) measurableSet_states
  set F : ℝ × (ℝ × (Fin k → ℝ)) → ℝ := D.indicator fun q => P.f (c q).1 (c q).2 with hFdef
  have hF : ∀ (t s : ℝ) (z : Fin k → ℝ), F (t, (s, z)) =
      P.states.indicator (fun s => P.f s (profile t y z)) s := fun t s z => rfl
  have hFa : Affiliated F := ((P.f_aff.comp hsup hinf).affiliatedOn D).indicator hD
    fun _ _ => P.f_nonneg _ _
  have hvol : (volume : Measure (ℝ × (Fin k → ℝ))).restrict
      (Set.univ ×ˢ Set.Iic fun _ => y) =
        volume.prod (volume.restrict (Set.Iic fun _ => y)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  -- the total mass
  have hmass : ∀ x, (x, y) ∈ M.pairs → ∫ q in Set.univ ×ˢ Set.Iic (fun _ : Fin k => y), F (x, q) =
      M.pairMass x y := fun x hx => by
    rw [hvol, h.pairMass_eq hx]
    have hj := (h.integrable_joint hx).1
    have hFi : Integrable (fun q : ℝ × (Fin k → ℝ) => F (x, q))
        (volume.prod (volume.restrict (Set.Iic fun _ => y))) := by
      exact hj.indicator (measurable_fst (P.measurableSet_states))
    rw [integral_prod _ hFi]
    refine integral_congr_ae ?_
    filter_upwards [h.mass_off x y] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [hF, Set.indicator_of_mem hsS]; rfl
    · simp only [hF, Set.indicator_of_notMem hsS, integral_zero]; exact (hs hsS).symm
  have hDmono : MonotoneOn (fun q : ℝ × (ℝ × (Fin k → ℝ)) => P.publicValue q.2.1 y y) D :=
    fun p hp q hq hpq => claim_7_publicValue_mono (hd _ hp) (hd _ hq) hpq.2.1 le_rfl le_rfl
  have hVm : Measurable fun q : ℝ × (ℝ × (Fin k → ℝ)) => P.publicValue q.2.1 y y :=
    (measurable_publicValue_state y y).comp (measurable_fst.comp measurable_snd)
  have hSl : IsSublattice ((Set.univ : Set ℝ) ×ˢ Set.Iic fun _ : Fin k => y) :=
    ⟨fun p hp q hq => ⟨trivial, show p.2 ⊔ q.2 ≤ fun _ => y from sup_le hp.2 hq.2⟩, fun p hp q hq =>
      ⟨trivial, show p.2 ⊓ q.2 ≤ fun _ => y from le_trans inf_le_left hp.2⟩⟩
  have hint : ∀ x, y ≤ x → (x, y) ∈ M.pairs →
      IntegrableOn (fun q : ℝ × (Fin k → ℝ) => P.publicValue q.1 y y * F (x, q))
        (Set.univ ×ˢ Set.Iic fun _ => y) := fun x hx hxp => by
    rw [IntegrableOn, hvol]; exact h.integrable_diag hy0 hx hxp hd
  have key := condMeanOn_mono (α := ℝ) (β := ℝ × (Fin k → ℝ)) (f := F)
    (γ := fun q => P.publicValue q.2.1 y y)
    ((affiliatedLaw_of_linearOrder volume).prod (affiliatedLaw_volume_pi (Fin k))) hFa
    ((P.f_meas.comp hc).indicator hDm) (fun q => Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) q)
    hD hDm (fun q hq => Set.indicator_of_notMem hq _) hDmono hVm hyt
    (MeasurableSet.univ.prod measurableSet_Iic) (MeasurableSet.univ.prod measurableSet_Iic)
    (strongSetLE_self_iff.2 hSl) (hint y le_rfl hpy) (hint t hyt hp)
    (by rw [hmass y hpy]; exact hpy) (by rw [hmass t hp]; exact hp)
  unfold condMeanOn at key
  rw [hmass y hpy, hmass t hp, hvol] at key
  have hpt : 0 < M.pairMass t y := hp
  have hpp : 0 < M.pairMass y y := hpy
  -- at `t = y` the mean is `v(y, y)`
  have e1 : ∫ q : ℝ × (Fin k → ℝ), P.publicValue q.1 y y * F (y, q)
      ∂(volume.prod (volume.restrict (Set.Iic fun _ => y))) = v y y * M.pairMass y y := by
    have hi := h.integrable_diag hy0 le_rfl hpy hd
    refine (integral_prod _ hi).trans ?_
    rw [h.equation_7_6 hv hpy h0,
      ← h.pairMass_eq hpy, div_mul_cancel₀ _ hpp.ne']
    refine integral_congr_ae ?_
    filter_upwards [h.mass_off y y] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [Set.indicator_of_mem hsS, integral_const_mul]; rfl
    · simp only [Set.indicator_of_notMem hsS, mul_zero, integral_zero, hs hsS]
  rw [e1, mul_div_cancel_right₀ _ hpp.ne', le_div_iff₀ hpt] at key
  exact key

/-! ### The revenue -/

/-- The payment of the first bidder in the second-price auction with the public signal `s`:
`v̂(s, Y₁, Y₁)` if he wins. -/
noncomputable def secondAmount (P : PublicModel k) (s : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  if SymmetricModel.topOther x < x 0 then
    P.publicValue s (SymmetricModel.topOther x) (SymmetricModel.topOther x) else 0

theorem measurable_secondAmount :
    Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.secondAmount p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => SymmetricModel.topOther p.2 :=
    SymmetricModel.measurable_topOther.comp measurable_snd
  refine Measurable.ite (measurableSet_lt h1 ((measurable_pi_apply 0).comp measurable_snd)) ?_
    measurable_const
  exact measurable_publicValue.comp (measurable_fst.prodMk (h1.prodMk h1))

theorem secondAmount_nonneg (s : ℝ) (x : Fin (k + 2) → ℝ) : 0 ≤ P.secondAmount s x := by
  unfold secondAmount
  split_ifs
  exacts [publicValue_nonneg _ _ _, le_rfl]

/-- The highest signal of the others is positive and below the own signal of the winner. -/
theorem top_mem_open {ω : EReal} {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω) (h1 : x 1 ≠ 0)
    (hlt : SymmetricModel.topOther x < x 0) : SymmetricModel.topOther x ∈ openSupport ω := by
  have h2 : x 1 ≤ SymmetricModel.topOther x := by
    have e : SymmetricModel.topOther x = highestRival x 0 := by
      rw [← SymmetricModel.topOther_ownFirst, ownFirst_first]
    rw [e]
    exact (highestRival_le_iff x 0 _).1 le_rfl 1 (by simp)
  have h3 := mem_cube.1 hx 1
  exact mem_open_of_lt ((lt_of_le_of_ne h3.1 h1.symm).trans_le h2) hlt (mem_cube.1 hx 0)

/-- Given `s`, the payment is the payment in the equilibrium of Proposition 6.1. -/
theorem secondAmount_eq {s : ℝ} (hs : s ∈ P.states) {V : ℝ → ℝ → ℝ}
    (hV : (P.given s hs).IsReducedValue V) (hd : (P.given s hs).HasPosDiag) :
    ∀ᵐ x, SymmetricModel.payIf ((P.given s hs).secondPay V) x * P.f s x =
      P.secondAmount s x * P.f s x := by
  filter_upwards [ae_ne_zero (k + 2) 1] with x hx
  by_cases hc : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
  swap
  · rw [P.f_zero s x hc, mul_zero, mul_zero]
  congr 1
  unfold SymmetricModel.payIf secondAmount
  split_ifs with hlt
  · have hm := top_mem_open hc.2 hx hlt
    rw [SymmetricModel.secondPay_eq hV _ (openSupport_subset_closedSupport _ hm)]
    exact equation_7_5 hs hV ((mem_pairs_given hs).1 (hd _ hm)) fun h => hm.1.ne' h.1
  · rfl

/-- Payments that are on average at most those of the second-price auction given `s` are on average
at most the value of the object to the first bidder. -/
theorem lintegral_payment_le {s : ℝ} (hs : s ∈ P.states) {V : ℝ → ℝ → ℝ}
    (hV : (P.given s hs).IsReducedValue V) (hd : (P.given s hs).HasPosDiag)
    {a : (Fin (k + 2) → ℝ) → ℝ} (ha : ∀ x, 0 ≤ a x) {q : ℝ → ℝ → ℝ}
    (hq : Integrable (SymmetricModel.payIf q) (P.given s hs).law)
    (hle : ∫ y, SymmetricModel.payIf q y ∂(P.given s hs).law ≤
      ∫ y, SymmetricModel.payIf ((P.given s hs).secondPay V) y ∂(P.given s hs).law)
    (hae : ∀ᵐ x, SymmetricModel.payIf q x * P.f s x = a x) :
    ∫⁻ x, ENNReal.ofReal (a x) ≤ ∫⁻ x, ENNReal.ofReal (P.u s x * P.f s x) := by
  have i3 := (integrable_withDensity_ofReal_iff (P.given s hs).f_meas (P.given s hs).f_nonneg
    _).1 hq
  have hgi : Integrable a := by
    refine (i3.mul_const (P.stateDensity s)).congr ?_
    filter_upwards [hae] with x hx
    rw [← hx, mul_assoc]
    change _ * (P.f s x / P.stateDensity s * P.stateDensity s) = _
    rw [div_mul_cancel₀ _ hs.1.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall ha),
    ← ofReal_integral_eq_lintegral_ofReal hs.2 (.of_forall fun x => uf_nonneg s x)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∫ x, a x = (∫ y, SymmetricModel.payIf q y ∂(P.given s hs).law) * P.stateDensity s := by
    rw [integral_law_given]
    exact integral_congr_ae (hae.mono fun x hx => hx.symm)
  rw [e1]
  have i2 := hle.trans (SymmetricModel.secondPay_le_englishPay hV hd).2
  refine (mul_le_mul_of_nonneg_right i2 hs.1.le).trans ?_
  have i4 : ∫ y, (P.given s hs).englishPay y ∂(P.given s hs).law ≤
      ∫ y, (P.given s hs).u y ∂(P.given s hs).law := by
    refine integral_mono_ae SymmetricModel.integrable_englishPay
      SymmetricModel.integrable_u_law ?_
    filter_upwards [(P.given s hs).ae_law_mem_cube] with x hx
    exact (SymmetricModel.englishPay_le hx).2
  refine (mul_le_mul_of_nonneg_right i4 hs.1.le).trans (le_of_eq ?_)
  rw [integral_law_given]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero (k + 2) 1] with x hx
  exact congrArg (· * P.f s x) (givenValue_of_ne fun h' => hx (congrFun h' 1))

/-- **Public information raises the revenue of the second-price auction** (Krishna, p. 110; the
proof is omitted in the book). Given every public signal `s`, bidding `v̂(s, x, x)` is a symmetric
equilibrium, optimal against all bids; and the expected revenue is at least that of the
second-price auction without public information. Here `V s` is the function `v̂(s, ·, ·)`. -/
theorem claim_7_public_secondPrice (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hd : M.HasPosDiag) (hst : StrictMonoOn (fun x => v x x) (closedSupport M.ω))
    {V : ℝ → ℝ → ℝ → ℝ} (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hdS : ∀ s hs, (P.given s hs).HasPosDiag)
    (hstS : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    (∀ s hs, (P.given s hs).IsSymmetricEq (secondPrice _ 0) fun x => V s x x) ∧
      M.secondPriceRevenue v ≤
        P.publicRevenue fun s hs => (P.given s hs).secondPriceRevenue (V s) := by
  refine ⟨fun s hs => SymmetricModel.proposition_6_1 (hV s hs) (hstS s hs), ?_⟩
  set g : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    P.states.indicator (fun s => P.secondAmount s x * P.f s x) s with hgdef
  have hgon : ∀ s ∈ P.states, ∀ x, g s x = P.secondAmount s x * P.f s x := fun s hs x =>
    Set.indicator_of_mem hs _
  have hgoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0 := fun s hs x => Set.indicator_of_notMem hs _
  have hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 :=
    ((measurable_secondAmount (P := P)).mul P.f_meas).indicator
      (measurable_fst (P.measurableSet_states))
  have hg0 : ∀ s x, 0 ≤ g s x := fun s x => Set.indicator_nonneg
    (fun s _ => mul_nonneg (secondAmount_nonneg s x) (P.f_nonneg s x)) s
  have hq := SymmetricModel.measurable_secondPay hv
  have hbM : ∀ x : Fin (k + 2) → ℝ, 0 ≤ SymmetricModel.payIf (M.secondPay v) x := fun x =>
    SymmetricModel.payIf_nonneg SymmetricModel.secondPay_nonneg x
  refine (revenue_le_public (gM := fun x => SymmetricModel.payIf (M.secondPay v) x * M.f x) hg hg0
    hgoff (fun s => ?_) (fun s hs => ?_)
    ((SymmetricModel.measurable_payIf hq).mul M.f_meas)
    (fun x => mul_nonneg (hbM x) (M.f_nonneg x)) ?_ ?_).2.2
  · -- the payment is at most the value on average
    by_cases hs : s ∈ P.states
    swap
    · simp only [hgoff s hs, ENNReal.ofReal_zero, lintegral_zero]; exact bot_le
    refine lintegral_payment_le hs (hV s hs) (hdS s hs) (hg0 s)
      (SymmetricModel.secondPay_le_englishPay (hV s hs) (hdS s hs)).1 le_rfl ?_
    filter_upwards [secondAmount_eq hs (hV s hs) (hdS s hs)] with x hx
    rw [hgon s hs, ← hx]
  · rw [SymmetricModel.secondPriceRevenue_eq (hV s hs) (hdS s hs) (hstS s hs), mul_assoc,
      integral_law_given]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [secondAmount_eq hs (hV s hs) (hdS s hs)] with x hx
    rw [hgon s hs, ← hx]
  · rw [SymmetricModel.secondPriceRevenue_eq hv hd hst, integral_law_model]
  · -- type by type
    have hfin : ∀ᵐ t, ∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w) ≠ ⊤ := by
      have h1 : ∫⁻ x, M.fE x ≠ ⊤ := by
        have : Integrable M.f := by
          by_contra hi
          have := M.f_one
          rw [integral_undef hi] at this
          exact zero_ne_one this
        exact this.lintegral_lt_top.ne
      rw [lintegral_fin_cons M.measurable_fE] at h1
      exact (ae_lt_top (M.measurable_fE.comp
        (measurable_fin_cons (k + 1))).lintegral_prod_right' h1).mono fun t ht => ht.ne
    filter_upwards [hfin] with t ht
    have hpt : ∀ᵐ y, M.pairE t y ≠ ⊤ := by
      rw [← M.lintegral_pairE t] at ht
      have h2 : ∫⁻ s, M.pairE t s ≠ ⊤ := fun h' => ht (by
        rw [h']; exact ENNReal.mul_top (by positivity))
      exact (ae_lt_top (M.measurable_pairE t) h2).mono fun y hy => hy.ne
    have hcons : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
      (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
    have hgE : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => ENNReal.ofReal (g p.1 p.2) :=
      hg.ennreal_ofReal
    have hord : ∀ (σ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 1) → ℝ),
        orderStat 1 (w ∘ σ) = orderStat 1 w := fun σ w => orderStat_comp_equiv σ 1 w
    rw [lintegral_fold_first (K := fun w => ENNReal.ofReal (SymmetricModel.payIf (M.secondPay v)
          (Fin.cons t w) * M.f (Fin.cons t w)))
        (((SymmetricModel.measurable_payIf hq).mul M.f_meas).comp hcons).ennreal_ofReal
        (fun σ w => by
          simp only [SymmetricModel.payIf, SymmetricModel.topOther_cons, Fin.cons_zero, hord,
            M.f_symm.fin_cons]),
      lintegral_fold_first (K := fun w => ∫⁻ s, ENNReal.ofReal (g s (Fin.cons t w)))
        ((hgE.comp measurable_swap).lintegral_prod_right'.comp hcons)
        (fun σ w => by
          simp only [hgdef, secondAmount, SymmetricModel.topOther_cons, Fin.cons_zero, hord,
            (P.f_symm _).fin_cons])]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [hpt, measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := volume) (0 : ℝ))] with y hy hy0
    have hz : ∀ z ∈ Set.Iic (fun _ : Fin k => y), SymmetricModel.topOther
        (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) = y := fun z hz => by
      rw [SymmetricModel.topOther_cons, orderStat_one_cons hz]
    by_cases hyt : y < t
    swap
    · refine (setLIntegral_eq_zero measurableSet_Iic fun z hzz => ?_).trans_le bot_le
      simp only [SymmetricModel.payIf, hz z hzz, Fin.cons_zero, hyt, ↓reduceIte, zero_mul,
        ENNReal.ofReal_zero, Pi.zero_apply]
    by_cases hp : (t, y) ∈ M.pairs
    swap
    · -- the pair is impossible
      have h0 : M.pairE t y = 0 := by
        have h1 : M.pairMass t y = 0 := le_antisymm (not_lt.1 hp) (M.pairMass_nonneg _ _)
        rw [M.pairMass_eq_toReal] at h1
        exact ((ENNReal.toReal_eq_zero_iff _).1 h1).resolve_right hy
      have hmz : Measurable fun z : Fin k → ℝ =>
          M.fE (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) :=
        M.measurable_fE.comp (measurable_profile_slice t y)
      have h1 := (lintegral_eq_zero_iff hmz).1 h0
      refine (le_of_eq ?_).trans bot_le
      refine (lintegral_congr_ae (h1.mono fun z hzz => ?_)).trans lintegral_zero
      have h2 : M.f (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.1 hzz) (M.f_nonneg _)
      simp only [h2, mul_zero, ENNReal.ofReal_zero]
    obtain ⟨htc, hyc⟩ := SymmetricModel.mem_closedSupport_of_mem_pairs hp
    have hy0' : 0 < y := lt_of_le_of_ne hyc.1 fun h' => hy0 h'.symm
    have hyo := mem_open_of_lt hy0' hyt htc
    have hyP : y ∈ openSupport P.ω := by rw [← h.ω_eq]; exact hyo
    have hmS : ∀ s ∈ P.states, 0 < P.publicMass s y y := fun s hs =>
      (mem_pairs_given hs).1 (hdS s hs y hyP)
    have step := h.secondPrice_step hv hy0' hyt.le hp (hd y hyo) hmS
    have hi := h.integrable_diag hy0' hyt.le hp hmS
    have hnn : ∀ p : ℝ × (Fin k → ℝ), 0 ≤ P.publicValue p.1 y y *
        P.states.indicator (fun s => P.f s (profile t y p.2)) p.1 := fun p =>
      mul_nonneg (publicValue_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) _)
    have eL : ∫⁻ z in Set.Iic (fun _ : Fin k => y), ENNReal.ofReal
        (SymmetricModel.payIf (M.secondPay v) (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ))) =
        ENNReal.ofReal (v y y * M.pairMass t y) := by
      rw [SymmetricModel.pairMass, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal
          ((SymmetricModel.finiteAt_of_mem_pairs hp).const_mul (v y y))
          (.of_forall fun z => mul_nonneg (hv.nonneg hyc hyc) (M.f_nonneg _))]
      refine setLIntegral_congr_fun measurableSet_Iic fun z hzz => ?_
      simp only [SymmetricModel.payIf, hz z hzz, Fin.cons_zero, hyt, ↓reduceIte,
        SymmetricModel.secondPay_eq hv t hyc]
    have eR : ∫⁻ z in Set.Iic (fun _ : Fin k => y), ∫⁻ s, ENNReal.ofReal
        (g s (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ))) =
        ENNReal.ofReal (∫ p : ℝ × (Fin k → ℝ), P.publicValue p.1 y y *
          P.states.indicator (fun s => P.f s (profile t y p.2)) p.1
          ∂(volume.prod (volume.restrict (Set.Iic fun _ => y)))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnn),
        lintegral_prod_symm _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Iic fun z hzz => ?_
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ P.states
      · simp only [hgon s hs, Set.indicator_of_mem hs, secondAmount, hz z hzz, Fin.cons_zero, hyt,
          ↓reduceIte]
        rfl
      · simp only [hgoff s hs, Set.indicator_of_notMem hs, mul_zero]
    rw [eL, eR]
    exact ENNReal.ofReal_le_ofReal step

end PublicModel

end Krishna.LinkagePrinciple
