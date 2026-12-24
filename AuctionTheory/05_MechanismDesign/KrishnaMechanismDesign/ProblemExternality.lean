/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.ProblemPartnership
import KrishnaMechanismDesign.BudgetBalance

/-!
# Problem 5.4: a license with a negative externality

Krishna, *Auction Theory*, Problem 5.4 (p. 81). One of two firms obtains a license. The profit of
the winner `i` rises by `x_i`; the profit of the other firm `j` falls by `α x_j`, where `0 < α < 1`.
The values are independent and uniform on `[0, 1]`.

The problem fits the model of §5.3: an outcome is a vector `a` for which `a_i x_i` is the change of
firm `i`'s profit, so that the winner has `a_i = 1` and the loser `a_j = -α` (`licenseAlloc`).

* `problem_5_4_a`: in the first-price auction bidding `(1 + α) x / 2` is an equilibrium and the
  expected revenue is `(1 + α)/3`. `problem_5_4_a_unique`: no other strictly increasing strategy is
  a symmetric equilibrium.
* `problem_5_4_b`: in the VCG mechanism the winner pays `(1 + α) x_j` and the loser nothing. The
  expected payments are the same as in the first-price auction. `problem_5_4_b_payoff`: a firm with
  a low value is worse off than without any license being sold, but not worse off than if its rival
  gets the license for sure.
* `problem_5_4_c`: in the AGV mechanism firm `i` pays `(1 + α)(x_i² - x_j²)/2`. It is individually
  rational for every `α`, even if the outside option is that no license is sold. So an efficient,
  incentive compatible, individually rational mechanism with a balanced budget exists.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {α : ℝ}

/-- The first-price auction of the license; a negative bid cannot win. The quantity of firm `i` is
`1` if it wins and `-α` if its rival wins, and the winner pays his bid. -/
noncomputable def licenseAuction (α : ℝ) : Mechanism fun _ : Fin 2 => ℝ where
  alloc b i := winProb 0 b i - α * winProb 0 b i.rev
  pay b i := (firstPrice (Fin 2) 0).payment b i

/-- The changes of the profits, per unit of value, that a lottery over the license can produce. -/
def licenseAlloc (α : ℝ) : Set (Fin 2 → ℝ) :=
  {a | ∃ w ∈ saleAlloc (Fin 2), ∀ i, a i = w i - α * w i.rev}

/-- The firm with the higher value gets the license. -/
noncomputable def licenseRule (α : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  pick x i - α * pick x i.rev

/-- The equilibrium strategy `(1 + α) x / 2`. -/
noncomputable def licenseBid (α : ℝ) : ℝ → ℝ := fun x => (1 + α) / 2 * x

theorem winProb_eq_pick {b : Fin 2 → ℝ} {i : Fin 2} (h : 0 ≤ b i.rev) :
    winProb 0 b i = pick b i ∧ winProb 0 b i.rev = 1 - pick b i := by
  by_cases hi : 0 ≤ b i
  · have h0 : ∀ j, 0 ≤ b j := fun j => by
      by_cases hj : j = i
      · rwa [hj]
      · rwa [(fin_two_rev i).2 j hj]
    exact ⟨(pick_eq_winProb h0 i).symm, by rw [← pick_eq_winProb h0, pick_rev]⟩
  · have hlt := (not_le.1 hi).trans_le h
    have h1 := (winProb_two b i).2 h hlt
    have h2 : pick b i = 0 := by simp only [pick, hlt, not_lt.2 hlt.le, ↓reduceIte]
    rw [h2, h1.1, h1.2]
    exact ⟨rfl, by ring⟩

theorem licenseAuction_eq {b : Fin 2 → ℝ} {i : Fin 2} (h : 0 ≤ b i.rev) :
    (licenseAuction α).alloc b i = pick b i - α * (1 - pick b i) ∧
      (licenseAuction α).pay b i = pick b i * b i := by
  obtain ⟨h1, h2⟩ := winProb_eq_pick h
  refine ⟨?_, ?_⟩
  · change winProb 0 b i - α * winProb 0 b i.rev = _
    rw [h1, h2]
  · change winProb 0 b i * b i + (1 - winProb 0 b i) * 0 = _
    rw [h1]; ring

/-- The expected payoff from the bid `b` at the value `x`; `w` is `2 b / (1 + α)` moved to the
interval `[0, 1]`. -/
theorem license_interim (h0 : 0 < α) (i : Fin 2) (x b : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < b / ((1 + α) / 2) ↔ t < w) :
    (licenseAuction α).interimPayoff uniformPair (fun _ => licenseBid α) i x b =
      (x - b) * w - α * x * (1 - w) := by
  have hκ : 0 < (1 + α) / 2 := by linarith
  have h := (integral_pick i hw hzw (x - b) 0 (-(α * x)) 0).2
  rw [Mechanism.interimPayoff]
  refine Eq.trans (integral_congr_ae ?_) (h.trans (by ring))
  filter_upwards [uniformPair.ae_isProfile] with y hy
  have h1 : 0 ≤ Function.update (fun j => licenseBid α (y j)) i b i.rev := by
    rw [Function.update_of_ne (fin_two_rev_ne i)]
    exact mul_nonneg hκ.le (uniformPair_mem.1 (hy _)).1
  have h2 := pick_bid hκ y i b
  obtain ⟨h3, h4⟩ := licenseAuction_eq (α := α) h1
  rw [h3, h4, Function.update_self]
  simp only [licenseBid] at h2 ⊢
  rw [h2]
  ring

/-- For strictly increasing nonnegative strategies the license goes to the firm with the higher
value, and the expected payment is `x β(x)`. -/
theorem license_direct {β : ℝ → ℝ} (hβ : StrictMonoOn β (Set.Icc 0 1))
    (hβ0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) :
    ((licenseAuction α).direct fun _ => β).IsRegular uniformPair ∧
      (∀ x, uniformPair.IsProfile x →
        ((licenseAuction α).direct fun _ => β).Q x = licenseRule α x) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ((licenseAuction α).direct fun _ => β).q uniformPair i x = x - α * (1 - x) ∧
        ((licenseAuction α).direct fun _ => β).m uniformPair i x = x * β x := by
  have hp : ∀ x, uniformPair.IsProfile x → ∀ i, pick (fun j => β (x j)) i = pick x i :=
    fun x hx i => by
      have h1 := uniformPair_mem.1 (hx i)
      have h2 := uniformPair_mem.1 (hx i.rev)
      simp only [pick, hβ.lt_iff_lt h1 h2, hβ.lt_iff_lt h2 h1]
  have key : ∀ x, uniformPair.IsProfile x → ∀ i,
      ((licenseAuction α).direct fun _ => β).Q x i = pick x i - α * (1 - pick x i) ∧
        ((licenseAuction α).direct fun _ => β).M x i = pick x i * β (x i) := fun x hx i => by
    have h := licenseAuction_eq (α := α) (b := fun j => β (x j)) (i := i)
      (hβ0 _ (uniformPair_mem.1 (hx _)))
    rw [hp x hx] at h
    exact h
  have hq := fun i x (hx : x ∈ Set.Icc (0 : ℝ) 1) =>
    integral_pick i hx (fun _ _ => Iff.rfl) 1 0 (-α) 0
  have hm := fun i x (hx : x ∈ Set.Icc (0 : ℝ) 1) =>
    integral_pick i hx (fun _ _ => Iff.rfl) (β x) 0 0 0
  have eq : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, (fun y => pick (Function.update y i x) i *
      (1 + 0 * y i.rev) + (1 - pick (Function.update y i x) i) * (-α + 0 * y i.rev))
        =ᵐ[uniformPair.prior] fun y =>
          ((licenseAuction α).direct fun _ => β).Q (Function.update y i x) i := fun i x hx => by
    filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
    rw [(key _ hy i).1]; ring
  have em : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, (fun y => pick (Function.update y i x) i *
      (β x + 0 * y i.rev) + (1 - pick (Function.update y i x) i) * (0 + 0 * y i.rev))
        =ᵐ[uniformPair.prior] fun y =>
          ((licenseAuction α).direct fun _ => β).M (Function.update y i x) i := fun i x hx => by
    filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
    rw [(key _ hy i).2, Function.update_self]; ring
  refine ⟨⟨fun i x hx => ?_, fun i x hx => ?_⟩, fun x hx => funext fun i => ?_, fun i x hx =>
    ⟨?_, ?_⟩⟩
  · exact (hq i x (uniformPair_mem.1 hx)).1.congr (eq i x (uniformPair_mem.1 hx))
  · exact (hm i x (uniformPair_mem.1 hx)).1.congr (em i x (uniformPair_mem.1 hx))
  · rw [(key x hx i).1, licenseRule, pick_rev]
  · exact (integral_congr_ae (eq i x hx)).symm.trans ((hq i x hx).2.trans (by ring))
  · exact (integral_congr_ae (em i x hx)).symm.trans ((hm i x hx).2.trans (by ring))

theorem licenseBid_strictMono (h0 : 0 < α) : StrictMonoOn (licenseBid α) (Set.Icc 0 1) :=
  fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by linarith)

theorem licenseBid_nonneg (h0 : 0 < α) : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ licenseBid α x :=
  fun _ hx => mul_nonneg (by linarith) hx.1

/-- **Problem 5.4.a** (Krishna, p. 81): in the first-price auction, bidding `β(x) = (1 + α) x / 2`
is a symmetric equilibrium. The expected payment of a firm with the value `x` is `(1 + α) x²/2`, and
the expected revenue of the seller is `(1 + α)/3`. -/
theorem problem_5_4_a (h0 : 0 < α) :
    (licenseAuction α).IsEquilibrium uniformPair (fun _ => licenseBid α) ∧
      (∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i x =
          (1 + α) * x ^ 2 / 2) ∧
      ((licenseAuction α).direct fun _ => licenseBid α).revenue uniformPair = (1 + α) / 3 := by
  have hκ : 0 < (1 + α) / 2 := by linarith
  have hm : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i x =
        (1 + α) * x ^ 2 / 2 := fun i x hx => by
    rw [((license_direct (α := α) (licenseBid_strictMono h0) (licenseBid_nonneg h0)).2.2 i x hx).2]
    change x * ((1 + α) / 2 * x) = _
    ring
  refine ⟨fun i x hx b => ?_, hm, ?_⟩
  · have hx := uniformPair_mem.1 hx
    obtain ⟨w, hw, hzw, h1, h2⟩ := exists_clamp (b / ((1 + α) / 2))
    rw [license_interim h0 i x b hw hzw, license_interim h0 i x (licenseBid α x) hx
      fun t _ => by rw [licenseBid, mul_div_cancel_left₀ _ hκ.ne'], licenseBid]
    have h3 : (1 + α) / 2 * w * w ≤ b * w := by
      rcases lt_or_ge (b / ((1 + α) / 2)) 0 with h | h
      · rw [h2 h]; simp
      · refine mul_le_mul_of_nonneg_right ?_ hw.1
        have := (le_div_iff₀ hκ).1 (h1 h)
        linarith
    nlinarith [mul_nonneg hκ.le (sq_nonneg (x - w))]
  · have h : ∀ i, ∫ z, ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i z
        ∂(uniformPair.μ i) = (1 + α) / 6 := fun i => by
      have h1 : ∫ z, ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i z
          ∂(uniformPair.μ i) = ∫ z, ((1 + α) / 2 * z ^ 2 + 0 * z + 0) ∂unif.law := by
        refine integral_congr_ae ((uniformPair.carried i).mono fun z hz => ?_)
        beta_reduce
        rw [hm i z (uniformPair_mem.1 hz)]; ring
      rw [h1, integral_uniform, integral_quadratic]
      ring
    rw [DirectMechanism.revenue, Fin.sum_univ_two, h, h]
    ring

/-- **Problem 5.4.a** (Krishna, p. 81), uniqueness: a strictly increasing nonnegative strategy that
is a symmetric equilibrium of the first-price auction is `(1 + α) x / 2` for all `0 < x ≤ 1`. The
strategy need not be differentiable or continuous. (A firm with the value `0` never wins, whatever
it bids below the others.) -/
theorem problem_5_4_a_unique {β : ℝ → ℝ} (hβ : StrictMonoOn β (Set.Icc 0 1))
    (hβ0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x)
    (heq : (licenseAuction α).IsEquilibrium uniformPair fun _ => β) :
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, β x = licenseBid α x := by
  intro x hx
  obtain ⟨hreg, -, hqm⟩ := license_direct (α := α) hβ hβ0
  have hIC : ((licenseAuction α).direct fun _ => β).IsIC uniformPair := fun i x hx z _ => by
    rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
    exact heq i x hx _
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h1 := DirectMechanism.equation_5_7 hreg hIC (i := 0) (uniformPair_mem.2 hx')
  have h2 : ∫ t in (0 : ℝ)..x, ((licenseAuction α).direct fun _ => β).q uniformPair 0 t =
      ∫ t in (0 : ℝ)..x, (0 * t ^ 2 + (1 + α) * t + -α) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx.1.le] at ht
      rw [(hqm 0 t ⟨ht.1, ht.2.trans hx.2⟩).1]; ring
  rw [uniformPair_lo, h2, integral_quadratic,
    DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx'),
    DirectMechanism.payoff_eq hreg (uniformPair_mem.2 h00), (hqm 0 x hx').1, (hqm 0 x hx').2,
    (hqm 0 0 h00).1, (hqm 0 0 h00).2] at h1
  have h3 : x * (β x - (1 + α) / 2 * x) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h hx.1.ne'
  · rw [licenseBid]; linarith

/-! ### Efficiency -/

theorem licenseAlloc_bounded (h0 : 0 < α) (h1 : α < 1) : BoundedAlloc (licenseAlloc α) := by
  rintro a ⟨w, hw, ha⟩ i
  have h2 := hw.1 i
  have h3 := hw.1 i.rev
  have h4 := saleAlloc_le_one hw i
  have h5 := saleAlloc_le_one hw i.rev
  rw [ha, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The total change of the profits. -/
theorem license_welfare {a w x : Fin 2 → ℝ} (ha : ∀ i, a i = w i - α * w i.rev) (i : Fin 2) :
    ∑ j, a j * x j = w i * (x i - α * x i.rev) + w i.rev * (x i.rev - α * x i) := by
  rw [sum_two i, ha, ha, Fin.rev_rev]
  ring

theorem welfare_licenseRule (x : Fin 2 → ℝ) (i : Fin 2) : ∑ j, licenseRule α x j * x j =
    pick x i * (x i - α * x i.rev) + (1 - pick x i) * (x i.rev - α * x i) := by
  rw [license_welfare (a := licenseRule α x) (w := fun i => pick x i) (fun _ => rfl) i, pick_rev]

/-- Selling to the firm with the higher value is efficient, in spite of the externality. The
license is sold in every case, because the gain of the winner exceeds the loss of the other firm. -/
theorem licenseRule_efficient (h0 : 0 < α) (h1 : α < 1) :
    IsEfficientRule uniformPair (licenseAlloc α) (licenseRule α) := by
  refine ⟨fun i => (measurable_pick i).sub ((measurable_pick i.rev).const_mul α),
    fun x _ => ⟨fun i => pick x i, ⟨fun i => (pick_mem x i).1, ?_⟩, fun i => rfl⟩, ?_⟩
  · rw [sum_two 0, pick_rev]; linarith
  · rintro x hx a ⟨w, hw, ha⟩
    have hx0 : ∀ i, 0 ≤ x i := fun i => (uniformPair_mem.1 (hx i)).1
    have key : ∀ i : Fin 2, x i.rev ≤ x i → ∑ j, a j * x j ≤ x i - α * x i.rev := fun i hle => by
      rw [license_welfare ha i]
      have hs := hw.2
      rw [sum_two i] at hs
      have hA : 0 ≤ x i - α * x i.rev := by nlinarith [hx0 i.rev]
      have hB : x i.rev - α * x i ≤ x i - α * x i.rev := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hB (hw.1 i.rev), hw.1 i, hw.1 i.rev]
    have hr : ∀ i : Fin 2, ∑ j, licenseRule α x j * x j =
        pick x i * ((1 + α) * (x i - x i.rev)) + (x i.rev - α * x i) := fun i => by
      rw [welfare_licenseRule x i]; ring
    have hv : ∀ i : Fin 2, x i.rev ≤ x i → ∑ j, licenseRule α x j * x j = x i - α * x i.rev :=
      fun i hle => by
        have h := pick_mul_sub x i
        rw [max_eq_left (by linarith)] at h
        rw [hr i]
        linear_combination (1 + α) * h
    rcases le_total (x (Fin.rev 0)) (x 0) with h | h
    · rw [welfare, hv 0 h]; exact key 0 h
    · have h' : x (Fin.rev (Fin.rev 0)) ≤ x (Fin.rev 0) := by rwa [Fin.rev_rev]
      rw [welfare, hv _ h']; exact key _ h'

/-- If the values differ, every efficient rule sells to the firm with the higher value. -/
theorem license_efficient_unique (h0 : 0 < α) (h1 : α < 1) {Q : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hQ : IsEfficientRule uniformPair (licenseAlloc α) Q) {x : Fin 2 → ℝ}
    (hx : uniformPair.IsProfile x) {i : Fin 2} (hlt : x i.rev < x i) :
    Q x i = 1 ∧ Q x i.rev = -α := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (uniformPair_mem.1 (hx i)).1
  obtain ⟨w, hw, ha⟩ := hQ.mem x hx
  have h2 : ∑ j, licenseRule α x j * x j ≤ ∑ j, Q x j * x j :=
    hQ.opt x hx _ ((licenseRule_efficient h0 h1).mem x hx)
  have hp : pick x i = 1 := by simp only [pick, hlt, ↓reduceIte]
  rw [license_welfare ha i, welfare_licenseRule x i, hp] at h2
  have hs := hw.2
  rw [sum_two i] at hs
  have hA : 0 < x i - α * x i.rev := by nlinarith [hx0 i.rev]
  have hB : 0 < (x i - α * x i.rev) - (x i.rev - α * x i) := by nlinarith
  have h3 : (w i + w i.rev) * (x i - α * x i.rev) ≤ x i - α * x i.rev :=
    mul_le_of_le_one_left hA.le hs
  have h4 : w i.rev = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (hw.1 _)
    have := mul_pos h hB
    linarith
  have h5 : w i = 1 := by
    refine le_antisymm (by linarith) (le_of_not_gt fun h => ?_)
    have := mul_pos (sub_pos.2 h) hA
    rw [h4] at h2
    linarith
  rw [ha, ha, Fin.rev_rev, h4, h5]
  constructor <;> ring

/-! ### Part b: the VCG mechanism -/

/-- `q_i(z) = z - α (1 - z)`. -/
theorem licenseRule_q (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, licenseRule α (Function.update y i z) i ∂uniformPair.prior = z - α * (1 - z) := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) 1 0 (-α) 0).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  beta_reduce
  rw [licenseRule, pick_rev]
  ring

/-- **Problem 5.4.b** (Krishna, p. 81): in the VCG mechanism of every efficient rule the winner `i`
pays `(1 + α) x_j` and the loser pays nothing. The expected payment of a firm with the value `x` is
`(1 + α) x²/2`, the same as in the first-price auction. -/
theorem problem_5_4_b (h0 : 0 < α) (h1 : α < 1) :
    (∀ Q, IsEfficientRule uniformPair (licenseAlloc α) Q → ∀ x, uniformPair.IsProfile x → ∀ i,
      (x i.rev < x i → (vcg uniformPair Q).M x i = (1 + α) * x i.rev) ∧
        (x i < x i.rev → (vcg uniformPair Q).M x i = 0)) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (vcg uniformPair (licenseRule α)).m uniformPair i x = (1 + α) * x ^ 2 / 2 ∧
          (vcg uniformPair (licenseRule α)).m uniformPair i x =
            ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i x := by
  have hE := licenseRule_efficient h0 h1
  have hbase : ∀ x, uniformPair.IsProfile x → ∀ i,
      welfare (licenseRule α) (Function.update x i 0) = x i.rev := fun x hx i => by
    have h := pick_mul_max (Function.update x i 0) i
    rw [welfare, welfare_licenseRule _ i]
    rw [Function.update_self, Function.update_of_ne (fin_two_rev_ne i)] at h ⊢
    rw [max_eq_right (uniformPair_mem.1 (hx _)).1] at h
    linear_combination (1 + α) * h
  have hM : ∀ Q, IsEfficientRule uniformPair (licenseAlloc α) Q → ∀ x, uniformPair.IsProfile x →
      ∀ i, (vcg uniformPair Q).M x i = x i.rev - Q x i.rev * x i.rev := fun Q hQ x hx i => by
    have hx' : uniformPair.IsProfile (Function.update x i 0) :=
      uniformPair.isProfile_update hx (uniformPair_mem.2 (by simp))
    rw [equation_5_22, uniformPair_lo, welfare_congr hQ hE hx', hbase x hx, welfareOthers,
      erase_two, Finset.sum_singleton]
  refine ⟨fun Q hQ x hx i => ⟨fun hlt => ?_, fun hlt => ?_⟩, fun i x hx => ?_⟩
  · rw [hM Q hQ x hx, (license_efficient_unique h0 h1 hQ hx hlt).2]; ring
  · have h := (license_efficient_unique h0 h1 hQ hx (i := i.rev) (by rwa [Fin.rev_rev])).1
    rw [hM Q hQ x hx, h]; ring
  · have hm : (vcg uniformPair (licenseRule α)).m uniformPair i x = (1 + α) * x ^ 2 / 2 := by
      have h := (integral_pick i hx (fun _ _ => Iff.rfl) 0 (1 + α) 0 0).2
      refine Eq.trans (integral_congr_ae ?_) (h.trans (by ring))
      filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
      rw [hM _ hE _ hy, licenseRule, Fin.rev_rev, pick_rev,
        Function.update_of_ne (fin_two_rev_ne i)]
      ring
    exact ⟨hm, by rw [hm, (problem_5_4_a h0).2.1 i x hx]⟩

/-- The expected payoff in the VCG mechanism, relative to the situation without a license, is
`(1 + α) x²/2 - α x`. It is negative for `0 < x < 2α/(1 + α)`; the first-price auction yields the
same payoff. It is never lower than `-α x`, the payoff if the rival gets the license for sure. -/
theorem problem_5_4_b_payoff (h0 : 0 < α) (h1 : α < 1) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (vcg uniformPair (licenseRule α)).payoff uniformPair i x = (1 + α) * x ^ 2 / 2 - α * x ∧
      ((licenseAuction α).direct fun _ => licenseBid α).payoff uniformPair i x =
        (1 + α) * x ^ 2 / 2 - α * x ∧
      ((vcg uniformPair (licenseRule α)).payoff uniformPair i x < 0 ↔
        0 < x ∧ x < 2 * α / (1 + α)) ∧
      -α * x ≤ (vcg uniformPair (licenseRule α)).payoff uniformPair i x := by
  have hreg := vcgAt_isRegular uniformPair_finiteMeans (licenseAlloc_bounded h0 h1)
    (licenseRule_efficient h0 h1) uniformPair.lo_mem
  have ha : 0 < 1 + α := by linarith
  have h : (vcg uniformPair (licenseRule α)).payoff uniformPair i x =
      (1 + α) * x ^ 2 / 2 - α * x := by
    refine (DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx)).trans ?_
    change (∫ y, licenseRule α (Function.update y i x) i ∂uniformPair.prior) * x -
      (vcg uniformPair (licenseRule α)).m uniformPair i x = _
    rw [licenseRule_q i hx, ((problem_5_4_b h0 h1).2 i x hx).1]
    ring
  obtain ⟨hr2, -, hq2⟩ := license_direct (α := α) (licenseBid_strictMono h0) (licenseBid_nonneg h0)
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [DirectMechanism.payoff_eq hr2 (uniformPair_mem.2 hx), (hq2 i x hx).1,
      (problem_5_4_a h0).2.1 i x hx]
    ring
  · rw [h, lt_div_iff₀ ha]
    constructor
    · intro hn
      have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h' => by rw [← h'] at hn; norm_num at hn
      refine ⟨hx0, ?_⟩
      by_contra hc
      have := mul_nonneg hx0.le (sub_nonneg.2 (not_lt.1 hc))
      nlinarith
    · rintro ⟨hx0, hlt⟩
      have := mul_pos hx0 (sub_pos.2 hlt)
      nlinarith
  · rw [h]
    have : 0 ≤ (1 + α) * x ^ 2 / 2 := by positivity
    linarith

/-! ### Part c: the AGV mechanism -/

/-- `E[W_{-i}(z, X_j)] = 1/2 - (1 + α) z²/2`. -/
theorem license_expOthers (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    expOthers uniformPair (licenseRule α) i z = 1 / 2 - (1 + α) * z ^ 2 / 2 := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) 0 (-α) 0 1).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  beta_reduce
  rw [welfareOthers, erase_two, Finset.sum_singleton, licenseRule, Fin.rev_rev, pick_rev,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 5.4.c** (Krishna, p. 81): in the "expected externality" mechanism firm `i` pays
`(1 + α)(x_i² - x_j²)/2`. The expected payoff of a firm with the value `x` is
`(1 + α) x²/2 - α x + (1 + α)/6`, which is positive for every `0 < α < 1`. So the mechanism is
individually rational, also relative to the situation without a license, and with it an efficient,
incentive compatible and individually rational mechanism that balances the budget exists. -/
theorem problem_5_4_c (h0 : 0 < α) (h1 : α < 1) :
    (∀ x, uniformPair.IsProfile x → ∀ i,
      (agv uniformPair (licenseRule α)).M x i = (1 + α) * (x i ^ 2 - x i.rev ^ 2) / 2) ∧
    (∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (agv uniformPair (licenseRule α)).payoff uniformPair i x =
          (1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6 ∧
        0 < (agv uniformPair (licenseRule α)).payoff uniformPair i x) ∧
    IsBalancedMechanism uniformPair (licenseAlloc α) (agv uniformPair (licenseRule α)) := by
  have hE := licenseRule_efficient h0 h1
  have hA := licenseAlloc_bounded h0 h1
  have hreg := agv_isRegular uniformPair_finiteMeans hA hE
  have hM : ∀ x, uniformPair.IsProfile x → ∀ i,
      (agv uniformPair (licenseRule α)).M x i = (1 + α) * (x i ^ 2 - x i.rev ^ 2) / 2 :=
    fun x hx i => by
      change ((Fintype.card (Fin 2) : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        expOthers uniformPair (licenseRule α) j (x j) -
          expOthers uniformPair (licenseRule α) i (x i) = _
      rw [erase_two, Finset.sum_singleton, license_expOthers _ (uniformPair_mem.1 (hx _)),
        license_expOthers _ (uniformPair_mem.1 (hx _)), Fintype.card_fin]
      norm_num
      ring
  have hU : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (agv uniformPair (licenseRule α)).payoff uniformPair i x =
          (1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6 ∧
        0 < (agv uniformPair (licenseRule α)).payoff uniformPair i x := fun i x hx => by
    have hm : (agv uniformPair (licenseRule α)).m uniformPair i x =
        (1 + α) * x ^ 2 / 2 - (1 + α) / 6 := by
      have h2 := integral_uniformPair i.rev
        (g := fun t => -((1 + α) / 2) * t ^ 2 + 0 * t + (1 + α) * x ^ 2 / 2)
        (by fun_prop : Continuous _).aestronglyMeasurable
      rw [integral_quadratic] at h2
      refine Eq.trans (integral_congr_ae ?_) (h2.trans (by ring))
      filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
      rw [hM _ hy, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
      ring
    have h : (agv uniformPair (licenseRule α)).payoff uniformPair i x =
        (1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6 := by
      rw [DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx), hm]
      change (∫ y, licenseRule α (Function.update y i x) i ∂uniformPair.prior) * x - _ = _
      rw [licenseRule_q i hx]
      ring
    refine ⟨h, ?_⟩
    rw [h]
    have ha : 0 < 1 + α := by linarith
    have h3 : (1 + α) * ((1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6) =
        ((1 + α) * x - α) ^ 2 / 2 + ((1 + α) ^ 2 - 3 * α ^ 2) / 6 := by ring
    have h4 : 0 < (1 + α) ^ 2 - 3 * α ^ 2 := by nlinarith
    have h5 : 0 < (1 + α) * ((1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6) := by
      rw [h3]; positivity
    exact pos_of_mul_pos_right h5 ha.le
  exact ⟨hM, hU, hreg, agv_M_integrable uniformPair_finiteMeans hA hE, hE,
    (agv_isIC uniformPair_finiteMeans hA hE).1,
    fun i x hx => (hU i x (uniformPair_mem.1 hx)).2.le,
    fun x _ => agv_balanced uniformPair (licenseRule α) x⟩

end Krishna.MechanismDesign
