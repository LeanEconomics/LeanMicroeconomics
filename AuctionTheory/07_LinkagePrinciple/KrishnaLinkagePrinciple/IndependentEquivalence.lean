/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.StandardAuctions

/-!
# Independent signals: revenue equivalence with interdependent values

Krishna, *Auction Theory*, §7.1 (p. 107): if the signals are independent, then in any auction the
expected payments and the expected price on winning do not depend on the true signal, so that all
auctions satisfying the hypotheses of the linkage principle have the same expected revenue. Private
values are not needed. The signals have the density `∏ᵢ p(x_i)`.

* `mimicPay_independent`, `winPrice_independent`: `M^A(z, ·)` and `W^A(z, ·)` are constant.
* `claim_7_revenue_equivalence`: any two standard auctions with symmetric and increasing equilibria
  whose expected payments vanish at the signal `0` give every type the same expected payment and
  the seller the same expected revenue. Losers may pay.
* `claim_7_revenue_equivalence_winnerPays`: if only winners pay, the condition at `0` is automatic.

No derivative is used: the incentive constraints of two types `x < z` bound the difference of the
changes of the payments by `(G(z) - G(x)) (v(z, z) - v(x, x))`, and `G` is continuous.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- If the increments of `D` are bounded by the products of the increments of `G` and `d`, both
nondecreasing and `G` continuous, then `D` is constant. -/
theorem eq_of_product_bound {D G d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hG : Continuous G)
    (hd : MonotoneOn d (Set.Icc a b))
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      |D y - D x| ≤ (G y - G x) * (d y - d x)) : D a = D b := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.2 hab
  have hd0 : 0 ≤ d b - d a := sub_nonneg.2 (hd ha hb hab)
  -- it is enough to bound the difference by any positive multiple of `d b - d a`
  have key : ∀ ε > 0, |D b - D a| ≤ ε * (d b - d a) := by
    intro ε hε
    have hu := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hG.continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hn
    set t : ℕ → ℝ := fun j => a + j * ((b - a) / n) with ht
    have hstep : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn0.le
    have htm : ∀ j ≤ n, t j ∈ Set.Icc a b := fun j hj => by
      have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      have h2 : (j : ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) :=
        mul_le_mul_of_nonneg_right h1 hstep
      rw [mul_div_cancel₀ _ hn0.ne'] at h2
      simp only [ht]; linarith
    have hts : ∀ j, t (j + 1) - t j = (b - a) / n := fun j => by simp only [ht]; push_cast; ring
    have hind : ∀ j ≤ n, |D (t j) - D a| ≤ ε * (d (t j) - d a) := by
      intro j
      induction j with
      | zero => intro _; simp [ht]
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have hm := htm j (by omega)
        have hm' := htm (j + 1) hj
        have hle : t j ≤ t (j + 1) := by linarith [hts j]
        have h2 := h _ hm _ hm' hle
        have h3 : |G (t (j + 1)) - G (t j)| < ε := by
          refine hδ' _ hm' _ hm ?_
          rw [Real.dist_eq, hts j, abs_of_nonneg hstep, div_lt_iff₀ hn0]
          rw [div_lt_iff₀ hδ] at hn
          linarith
        have h4 : 0 ≤ d (t (j + 1)) - d (t j) := sub_nonneg.2 (hd hm hm' hle)
        have h5 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3.le) h4
        have h6 : |D (t (j + 1)) - D a| ≤ |D (t (j + 1)) - D (t j)| + |D (t j) - D a| :=
          abs_sub_le _ _ _
        linarith
    have h7 := hind n le_rfl
    have h8 : t n = b := by simp only [ht]; field_simp; ring
    rwa [h8] at h7
  by_contra hne
  have hpos : 0 < |D b - D a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  have h1 := key (|D b - D a| / (2 * (d b - d a + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith

variable {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))} {β : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
  {p : ℝ → ℝ}

/-- With independent signals the belief about the others does not depend on the own signal. -/
theorem belief_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) {x x' : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) : M.belief x = M.belief x' := by
  have hm : ∀ t, M.marg t = p t * ∫ w : Fin (k + 1) → ℝ, ∏ i, p (w i) := fun t => by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change M.f (Fin.cons t w) = _
    rw [hf, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hq : ∀ t ∈ M.types, ∀ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) / M.marg t =
      (∏ i, p (w i)) / ∫ w : Fin (k + 1) → ℝ, ∏ i, p (w i) := fun t ht w => by
    have h0 : M.marg t ≠ 0 := ne_of_gt ht
    rw [hm t] at h0 ⊢
    rw [hf, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul h0)
  unfold SymmetricModel.belief
  congr 1
  funext w
  rw [hq x hx, hq x' hx']

/-- **`M^A(z, x)` does not depend on `x`** if the signals are independent. -/
theorem mimicPay_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) (A : Format (Fin (k + 2)))
    (β : ℝ → ℝ) (i : Fin (k + 2)) (z : ℝ) {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) :
    mimicPay M A β i z x = mimicPay M A β i z x' := by
  unfold mimicPay
  rw [M.integral_post' hx i, M.integral_post' hx' i, belief_independent hf hx hx']
  refine integral_congr_ae (.of_forall fun w => ?_)
  change A.payment (Function.update (fun j => β (placeOwn i x w j)) i (β z)) i =
    A.payment (Function.update (fun j => β (placeOwn i x' w j)) i (β z)) i
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj, placeOwn_ne hj x x' w]

theorem highestLaw_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) {x x' : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) : M.highestLaw x = M.highestLaw x' := by
  unfold SymmetricModel.highestLaw
  rw [belief_independent hf hx hx']

/-- **`W^A(z, x)` does not depend on `x`** (Krishna, p. 107) if the signals are independent. -/
theorem winPrice_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) (A : Format (Fin (k + 2)))
    (β : ℝ → ℝ) (i : Fin (k + 2)) (z : ℝ) {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) :
    winPrice M A β i z x = winPrice M A β i z x' := by
  unfold winPrice
  rw [winning_probability hx i z, winning_probability hx' i z, setIntegral_post hx i z,
    setIntegral_post hx' i z, belief_independent hf hx hx', SymmetricModel.highestCdf,
    SymmetricModel.highestCdf, highestLaw_independent hf hx hx']
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  change A.payWin (Function.update (fun j => β (placeOwn i x w j)) i (β z)) i =
    A.payWin (Function.update (fun j => β (placeOwn i x' w j)) i (β z)) i
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj, placeOwn_ne hj x x' w]

/-- For `x ≤ z` the value of the event `x < Y₁ ≤ z` is at least `v(x, x)` times its probability for
the type `x` (`winValue_growth`), and at most `v(z, z)` times its probability for the type `z`. -/
theorem winValue_growth_le (hv : M.IsReducedValue v) {z x : ℝ} (hz : z ∈ M.types) (hx : 0 ≤ x)
    (hxz : x ≤ z) :
    winValue M v z z - winValue M v x z ≤ v z z * (M.highestCdf z z - M.highestCdf z x) := by
  have hzc := M.types_subset hz
  have hi := (SymmetricModel.integrable_v hv hz).1
  have e1 : winValue M v z z - winValue M v x z = ∫ s in Set.Ioc x z, v z s ∂(M.highestLaw z) := by
    have h := setIntegral_union (μ := M.highestLaw z) (f := v z) (Set.Ioc_disjoint_Ioc_of_le
      (a := (0 : ℝ)) (d := z) (le_refl x)) measurableSet_Ioc hi.integrableOn hi.integrableOn
    rw [Set.Ioc_union_Ioc_eq_Ioc hx hxz] at h
    unfold winValue
    linarith
  have := M.isProbabilityMeasure_highestLaw hz
  have e2 : M.highestCdf z z - M.highestCdf z x = (M.highestLaw z).real (Set.Ioc x z) := by
    unfold SymmetricModel.highestCdf
    rw [← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 hxz) measurableSet_Iic]
  rw [e1, e2, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_ae_restrict hi.integrableOn (integrable_const _).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (M.ae_highestLaw hz)] with s hs hs'
  exact hv.mono z hzc z hzc s hs'.1 z hzc le_rfl hs.2

/-- **Payoff equivalence for payment functions** when the payments and the beliefs do not depend on
the true signal: two incentive compatible payment functions that vanish at `0` agree. -/
theorem payments_eq_of_independent {NA NB : ℝ → ℝ → ℝ} (hA : IsIncentive M v NA)
    (hB : IsIncentive M v NB) (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hL : ∀ x ∈ M.types, ∀ x' ∈ M.types, M.highestLaw x = M.highestLaw x')
    (iA : ∀ z, ∀ x ∈ M.types, ∀ x' ∈ M.types, NA z x = NA z x')
    (iB : ∀ z, ∀ x ∈ M.types, ∀ x' ∈ M.types, NB z x = NB z x')
    (h2A : Tendsto (fun x => NA x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : Tendsto (fun x => NB x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ x ∈ openSupport M.ω, NA x x = NB x x := by
  intro b hb
  have hoc := openSupport_subset_closedSupport M.ω
  have hbt := hty b hb
  have hGc : Continuous fun y => ∫ s in (0 : ℝ)..y, M.highestDensity b s :=
    intervalIntegral.continuous_primitive
      (fun _ _ => (SymmetricModel.integrable_highestDensity hbt).intervalIntegrable) 0
  have hsub : ∀ {a : ℝ}, 0 < a → a ≤ b → a ∈ openSupport M.ω := fun h1 h2 =>
    ⟨h1, lt_of_le_of_lt (by exact_mod_cast h2) hb.2⟩
  have hG : ∀ x ∈ M.types, ∀ y, M.highestCdf x y = M.highestCdf b y := fun x hx y => by
    unfold SymmetricModel.highestCdf; rw [hL x hx b hbt]
  have hconst : ∀ a ∈ Set.Ioc 0 b, NA a a - NB a a = NA b b - NB b b := by
    intro a ha
    refine eq_of_product_bound (D := fun x => NA x x - NB x x) (d := fun x => v x x) ha.2 hGc
      (hv.monotoneOn_diag.mono fun y hy => hoc (hsub (ha.1.trans_le hy.1) hy.2)) ?_
    intro x hx y hy hxy
    have hx0 := ha.1.trans_le hx.1
    have hxo := hsub hx0 hx.2
    have hyo := hsub (hx0.trans_le hxy) hy.2
    have hxt := hty x hxo
    have hyt := hty y hyo
    have g1 := winValue_growth hv hxt hxy
    have g2 := winValue_growth_le hv hyt hx0.le hxy
    have a1 := hA x hxt y (hoc hyo)
    have a2 := hA y hyt x (hoc hxo)
    have b1 := hB x hxt y (hoc hyo)
    have b2 := hB y hyt x (hoc hxo)
    rw [iA y x hxt y hyt] at a1
    rw [iA x y hyt x hxt] at a2
    rw [iB y x hxt y hyt] at b1
    rw [iB x y hyt x hxt] at b2
    rw [hG x hxt, hG x hxt] at g1
    rw [hG y hyt, hG y hyt] at g2
    simp only [← SymmetricModel.highestCdf_eq_interval hbt hx0.le,
      ← SymmetricModel.highestCdf_eq_interval hbt (hx0.trans_le hxy).le]
    rw [abs_le]
    constructor <;> linarith
  have hlim := h2A.sub h2B
  rw [sub_zero] at hlim
  have h0 := tendsto_nhds_unique (hlim.congr' (f₂ := fun _ => NA b b - NB b b) (by
    filter_upwards [Ioc_mem_nhdsGT hb.1] with a ha using hconst a ha)) tendsto_const_nhds
  linarith

/-- **Revenue equivalence with interdependent values and independent signals** (Krishna, p. 107).
Any two standard auctions with symmetric and increasing equilibria whose expected payments vanish
at the signal `0` yield the same expected payment of every type and the same expected revenue. -/
theorem claim_7_revenue_equivalence {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hf : ∀ x, M.f x = ∏ i, p (x i)) (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB)
    (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (h2A : ∀ i, Tendsto (fun x => mimicPay M A βA i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : ∀ i, Tendsto (fun x => mimicPay M B βB i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    M.expRevenue A βA = M.expRevenue B βB ∧
      ∀ i, ∀ x ∈ openSupport M.ω, mimicPay M A βA i x x = mimicPay M B βB i x x := by
  have key := fun i => payments_eq_of_independent (hA.isIncentive hv i) (hB.isIncentive hv i) hv hty
    (fun x hx x' hx' => highestLaw_independent hf hx hx')
    (fun z x hx x' hx' => mimicPay_independent hf A βA i z hx hx')
    (fun z x hx x' hx' => mimicPay_independent hf B βB i z hx hx') (h2A i) (h2B i)
  exact ⟨le_antisymm (expRevenue_mono hB hA fun i x _ hx => (key i x hx).le)
    (expRevenue_mono hA hB fun i x _ hx => (key i x hx).ge), key⟩

/-- With independent signals the expected payment of the winner vanishes at the signal `0`. -/
theorem mimicPay_tendsto_zero (hf : ∀ x, M.f x = ∏ i, p (x i)) (pA : ∀ b i, A.payLose b i = 0)
    (h : IsIncreasingEq M A β) (hv : M.IsReducedValue v) (i : Fin (k + 2))
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hW0 : ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x) :
    Tendsto (fun x => mimicPay M A β i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hoc := openSupport_subset_closedSupport M.ω
  obtain ⟨c, hc0, hc⟩ := EReal.lt_iff_exists_real_btwn.1 M.ω_pos
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hco : c ∈ openSupport M.ω := ⟨hc0', hc⟩
  have hct := hty c hco
  have hmem : ∀ x ∈ Set.Ioo 0 c, x ∈ openSupport M.ω := fun x hx =>
    ⟨hx.1, lt_trans (by exact_mod_cast hx.2) hc⟩
  have hGc : Continuous fun y => ∫ s in (0 : ℝ)..y, M.highestDensity c s :=
    intervalIntegral.continuous_primitive
      (fun _ _ => (SymmetricModel.integrable_highestDensity hct).intervalIntegrable) 0
  have hlim : Tendsto (fun y => (∫ s in (0 : ℝ)..y, M.highestDensity c s) * v c c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := ((hGc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const (v c c)
    simpa using this
  have hbd : ∀ x ∈ Set.Ioo 0 c, 0 ≤ mimicPay M A β i x x ∧ mimicPay M A β i x x ≤
      (∫ s in (0 : ℝ)..x, M.highestDensity c s) * v c c := by
    intro x hx
    have hxo := hmem x hx
    have hxt := hty x hxo
    have hxc := hoc hxo
    rw [mimicPay_eq_mul_winPrice pA h.strict h.sold hxt hxc i,
      ← SymmetricModel.highestCdf_eq_interval hct hx.1.le,
      show M.highestCdf c x = M.highestCdf x x by
        unfold SymmetricModel.highestCdf; rw [highestLaw_independent hf hct hxt]]
    refine ⟨mul_nonneg (hG x hxo).le (hW0 x hxo), mul_le_mul_of_nonneg_left ?_ (hG x hxo).le⟩
    exact (winPrice_le_value pA h hv i hxt (hG x hxo)).trans
      (hv.monotoneOn_diag hxc (hoc hco) hx.2.le)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Ioo_mem_nhdsGT hc0'] with x hx using (hbd x hx).1
  · filter_upwards [Ioo_mem_nhdsGT hc0'] with x hx using (hbd x hx).2

/-- **Revenue equivalence for auctions in which only the winner pays** (Krishna, p. 107), with
interdependent values and independent signals: the expected prices on winning agree for every type,
and so do the expected revenues. The condition at the signal `0` holds automatically. -/
theorem claim_7_revenue_equivalence_winnerPays {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hf : ∀ x, M.f x = ∏ i, p (x i)) (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB)
    (pA : ∀ b i, A.payLose b i = 0) (pB : ∀ b i, B.payLose b i = 0) (hv : M.IsReducedValue v)
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hA0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A βA i x x)
    (hB0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M B βB i x x) :
    M.expRevenue A βA = M.expRevenue B βB ∧
      ∀ i, ∀ x ∈ openSupport M.ω, winPrice M A βA i x x = winPrice M B βB i x x := by
  obtain ⟨h1, h2⟩ := claim_7_revenue_equivalence hf hA hB hv hty
    (fun i => mimicPay_tendsto_zero hf pA hA hv i hty hG (hA0 i))
    (fun i => mimicPay_tendsto_zero hf pB hB hv i hty hG (hB0 i))
  refine ⟨h1, fun i x hx => ?_⟩
  have h3 := h2 i x hx
  have hxc := openSupport_subset_closedSupport _ hx
  rw [mimicPay_eq_mul_winPrice pA hA.strict hA.sold (hty x hx) hxc i,
    mimicPay_eq_mul_winPrice pB hB.strict hB.sold (hty x hx) hxc i] at h3
  exact mul_left_cancel₀ (hG x hx).ne' h3

end Krishna.LinkagePrinciple
