/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.FirstPriceSequential

/-!
# Equilibrium of the sequential second-price auctions

Krishna, *Auction Theory*, Proposition 15.3 (pp. 221-224).

`secondStrategy D N K` bids `β^II_k(x) = β^I_{k+1}(x)` in auction `k < K` and the value `x` in the
last auction, whatever prices have been announced. The announced price of a second-price auction
reveals the value of the runner-up, who is still active, and not the value of the winner. Therefore
the statements here fix the rival `j` with the highest value `t` among the active rivals; the values
of the others are independent draws below `t`.

* `second_le_top`: no plan gives more than `E[max(x - Y_m, 0)]`, for *each* such `t`;
* `second_eq_top`: the strategy gives exactly this, for each `t`.

So the strategy is optimal whatever a bidder has learnt about the highest value of his active rivals
(`secondStrategy_sequentially_optimal`), and in particular before the first auction
(`secondStrategy_isSymmetricEq`).
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-- **Proposition 15.3** (Krishna, p. 223), the strategy: in auction `k` bid `β^II_k(x)`,
independently of the announced prices. -/
noncomputable def secondStrategy (D : ValueDist) (N K : ℕ) : Strategy :=
  fun x h => secondBid D N K h.length x

theorem isMeasurable_secondStrategy (D : ValueDist) {N K : ℕ} (hK : K < N) :
    IsMeasurableStrategy (secondStrategy D N K) := fun k => by
  have : (fun q : ℝ × (Fin k → ℝ) => secondStrategy D N K q.1 (List.ofFn q.2)) =
      fun q => secondBid D N K k q.1 := by
    funext q; simp [secondStrategy]
  rw [this]
  exact (isBidFunction_secondBid D hK k).cont.measurable.comp measurable_fst

/-! ### One second-price auction -/

variable {N K : ℕ} {i : ι} {x : ℝ} {a : List ℝ → ℝ} {m : ℕ} {r : List (ι × ℝ)} {j : ι} {t : ℝ}
  {w : ι → ℝ}

omit [Fintype ι] in
theorem second_rival_bid (v : ι → ℝ) {l : ι} (hli : l ≠ i) :
    plansAt (secondStrategy D N K) i a v l (announced r) = secondBid D N K r.length (v l) := by
  rw [plansAt_of_ne _ _ _ hli, secondStrategy, length_announced]

omit [Fintype ι] in
/-- The price is the bid of a highest bidder among the other active bidders. -/
theorem secondRule_eq {A : Finset ι} {b : ι → ℝ} {l l' : ι} (hl' : l' ∈ A.erase l)
    (h : ∀ u ∈ A.erase l, b u ≤ b l') : secondRule ι A b l = b l' :=
  orderStat_one_eq_of_forall_le (x := fun u : {u // u ∈ A.erase l} => b u) (i := ⟨l', hl'⟩)
    fun u => h u u.2

/-- The weight of winning: `1` if the bid `b` is above the highest rival bid `c`, `1/2` in a tie,
and `0` if it is below. -/
noncomputable def winWeight (b c : ℝ) : ℝ := if c < b then 1 else if b = c then 1 / 2 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem winWeight_mem (b c : ℝ) : winWeight b c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold winWeight; split_ifs <;> norm_num

/-- One second-price auction when rival `j` has the highest value `t`: bidder `i` wins at the price
`β_k(t)` with probability `winWeight`, and otherwise the sale continues without `j`. -/
theorem second_step (hK : K < N) (hi : i ∈ active r) (hm : m + 1 ≤ (active r).card)
    (hj : j ∈ (active r).erase i) (htω : t ∈ closedSupport D.ω)
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t))
    (hwω : ∀ l, w l ∈ closedSupport D.ω) :
    expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j t))
      (profit i x) (m + 1) r =
    winWeight (a (announced r)) (secondBid D N K r.length t) *
        (x - secondBid D N K r.length t) +
      (1 - winWeight (a (announced r)) (secondBid D N K r.length t)) *
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a w) (profit i x) m
          (r ++ [(j, secondRule ι (active r) (fun l =>
            plansAt (secondStrategy D N K) i a w l (announced r)) j)]) := by
  obtain ⟨hji, hjr⟩ := Finset.mem_erase.1 hj
  have hβ := (isBidFunction_secondBid D hK r.length).strict
  set s := plansAt (secondStrategy D N K) i a (Function.update w j t) with hsdef
  have hsi : s i (announced r) = a (announced r) := by rw [hsdef, plansAt_self]
  have hsj : s j (announced r) = secondBid D N K r.length t := by
    rw [hsdef, second_rival_bid _ hji, Function.update_self]
  have hsl : ∀ l ∈ active r, l ≠ i → l ≠ j → s l (announced r) < s j (announced r) := by
    intro l hl hli hlj
    rw [hsj, hsdef, second_rival_bid _ hli, Function.update_of_ne hlj]
    exact hβ (hwω l) htω (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))
  have hle : ∀ l ∈ (active r).erase i, s l (announced r) ≤ s j (announced r) := by
    intro l hl
    obtain ⟨hli, hlr⟩ := Finset.mem_erase.1 hl
    by_cases hlj : l = j
    · rw [hlj]
    · exact (hsl l hlr hli hlj).le
  have hpi : secondRule ι (active r) (fun l => s l (announced r)) i =
      secondBid D N K r.length t := by rw [secondRule_eq hj hle, hsj]
  have hwin : expect (secondRule ι) s (profit i x) m (r ++ [(i,
      secondRule ι (active r) (fun l => s l (announced r)) i)]) =
      x - secondBid D N K r.length t := by rw [expect_profit_win x hi hm, hpi]
  have hpj : secondRule ι (active r) (fun l => s l (announced r)) j =
      secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j := by
    unfold secondRule
    congr 1
    funext l
    have hlj := Finset.ne_of_mem_erase l.2
    by_cases hli : l.1 = i
    · simp only [hsdef, hli, plansAt_self]
    · simp only [hsdef]
      rw [ plansAt_of_ne _ _ _ hli, plansAt_of_ne _ _ _ hli, Function.update_of_ne hlj]
  have hlose : expect (secondRule ι) s (profit i x) m (r ++ [(j,
      secondRule ι (active r) (fun l => s l (announced r)) j)]) =
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a w) (profit i x) m
          (r ++ [(j, secondRule ι (active r) (fun l =>
            plansAt (secondStrategy D N K) i a w l (announced r)) j)]) := by
    rw [hpj]
    refine expect_congr isLocalRule_second m _ fun l hl => ?_
    rw [active_append] at hl
    by_cases hli : l = i
    · rw [hsdef, hli, plansAt_self, plansAt_self]
    · rw [hsdef, plansAt_of_ne _ _ _ hli, plansAt_of_ne _ _ _ hli,
        Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [← hlose]
  rcases lt_trichotomy (a (announced r)) (secondBid D N K r.length t) with h | h | h
  · have hW : winWeight (a (announced r)) (secondBid D N K r.length t) = 0 := by
      simp [winWeight, h.not_gt, h.ne]
    rw [hW, expect_succ_of_lt hjr fun l hl hlj => ?_]
    · ring
    · by_cases hli : l = i
      · rw [hli, hsi, hsj]; exact h
      · exact hsl l hl hli hlj
  · have hW : winWeight (a (announced r)) (secondBid D N K r.length t) = 1 / 2 := by
      simp [winWeight, h]
    have htop : topBidders (active r) (fun l => s l (announced r)) = {i, j} := by
      ext l
      rw [mem_topBidders, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hlm⟩
        by_contra hne
        rw [not_or] at hne
        exact absurd (hlm j hjr) (not_le.2 (hsl l hl hne.1 hne.2))
      · have hall : ∀ l ∈ active r, s l (announced r) ≤ secondBid D N K r.length t := by
          intro l hl
          by_cases hli : l = i
          · rw [hli, hsi, h]
          · rw [← hsj]; exact hle l (Finset.mem_erase.2 ⟨hli, hl⟩)
        rintro (rfl | rfl)
        · exact ⟨hi, fun l hl => by rw [hsi, h]; exact hall l hl⟩
        · exact ⟨hjr, fun l hl => by rw [hsj]; exact hall l hl⟩
    rw [hW, expect_succ, htop, Finset.sum_pair hji.symm, Finset.card_pair hji.symm, hwin]
    push_cast
    ring
  · have hW : winWeight (a (announced r)) (secondBid D N K r.length t) = 1 := by
      simp [winWeight, h]
    rw [hW, expect_succ_of_lt hi fun l hl hli => ?_, hwin]
    · ring
    · rw [hsi]
      refine lt_of_le_of_lt (hle l (Finset.mem_erase.2 ⟨hli, hl⟩)) ?_
      rw [hsj]; exact h

/-- The price when `j` wins and `j'` has the highest value `t'` among the other rivals: the larger
of the bids of `i` and `j'`. -/
theorem second_price_next (hK : K < N) (hi : i ∈ active r) (hj : j ∈ (active r).erase i)
    {j' : ι} (hj' : j' ∈ ((active r).erase i).erase j) {t' : ℝ}
    (hw : w ∈ Below ((((active r).erase i).erase j).erase j') (Set.Iio t')) :
    secondRule ι (active r) (fun l => plansAt (secondStrategy D N K) i a
      (Function.update w j' t') l (announced r)) j =
      max (a (announced r)) (secondBid D N K r.length t') := by
  have hβ := (isBidFunction_secondBid D hK r.length).mono
  obtain ⟨hj'j, hj'A⟩ := Finset.mem_erase.1 hj'
  obtain ⟨hj'i, hj'r⟩ := Finset.mem_erase.1 hj'A
  have hji := Finset.ne_of_mem_erase hj
  have hbj' : plansAt (secondStrategy D N K) i a (Function.update w j' t') j' (announced r) =
      secondBid D N K r.length t' := by rw [second_rival_bid _ hj'i, Function.update_self]
  have hall : ∀ l ∈ (active r).erase j, l ≠ i →
      plansAt (secondStrategy D N K) i a (Function.update w j' t') l (announced r) ≤
        secondBid D N K r.length t' := by
    intro l hl hli
    rw [second_rival_bid _ hli]
    refine hβ ?_
    have hl' := Finset.mem_erase.1 hl
    have := update_le_of_mem_below hw l
      (Finset.mem_erase.2 ⟨hl'.1, Finset.mem_erase.2 ⟨hli, hl'.2⟩⟩)
    rwa [Function.update_self] at this
  rcases le_total (a (announced r)) (secondBid D N K r.length t') with h | h
  · rw [max_eq_right h, ← hbj']
    refine secondRule_eq (Finset.mem_erase.2 ⟨hj'j, hj'r⟩) fun l hl => ?_
    rw [hbj']
    by_cases hli : l = i
    · rw [hli, plansAt_self]; exact h
    · exact hall l hl hli
  · rw [max_eq_left h]
    have hbi : plansAt (secondStrategy D N K) i a (Function.update w j' t') i (announced r) =
      a (announced r) := by rw [plansAt_self]
    rw [← hbi]
    refine secondRule_eq (Finset.mem_erase.2 ⟨hji.symm, hi⟩) fun l hl => ?_
    rw [hbi]
    by_cases hli : l = i
    · rw [hli, plansAt_self]
    · exact (hall l hl hli).trans h

/-- The event that `m + 1` objects remain and bidder `i` loses the present auction: the expected
profit from the remaining auctions, by the highest value `t'` among the rivals who stay. -/
theorem second_lose_integral (hK : K < N) (hi : i ∈ active r) (hj : j ∈ (active r).erase i)
    (hne : (((active r).erase i).erase j).Nonempty) (x t : ℝ)
    (hL : IntegrableOn (fun w => expect (secondRule ι) (plansAt (secondStrategy D N K) i a w)
      (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j)]))
      (Below (((active r).erase i).erase j) (Set.Iio t)) (Measure.pi fun _ => D.law)) :
    (∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a w) (profit i x) m
        (r ++ [(j, secondRule ι (active r) (fun l =>
          plansAt (secondStrategy D N K) i a w l (announced r)) j)])
      ∂(Measure.pi fun _ => D.law) =
    ∑ j' ∈ ((active r).erase i).erase j, ∫ t' in Set.Iio t,
      ∫ w in Below ((((active r).erase i).erase j).erase j') (Set.Iio t'),
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
          (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))])
        ∂(Measure.pi fun _ => D.law) ∂D.law) ∧
    ∀ j' ∈ ((active r).erase i).erase j,
      IntegrableOn (fun t' => ∫ w in Below ((((active r).erase i).erase j).erase j') (Set.Iio t'),
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
          (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))])
        ∂(Measure.pi fun _ => D.law)) (Set.Iio t) D.law ∧
      ∀ᵐ t' ∂(D.law.restrict (Set.Iio t)), IntegrableOn (fun w =>
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
          (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]))
        (Below ((((active r).erase i).erase j).erase j') (Set.Iio t'))
        (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hcongr : ∀ j' ∈ ((active r).erase i).erase j, ∀ t' : ℝ,
      ∀ w ∈ Below ((((active r).erase i).erase j).erase j') (Set.Iio t'),
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
        (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
          plansAt (secondStrategy D N K) i a (Function.update w j' t') l (announced r)) j)]) =
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
        (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]) :=
    fun j' hj' t' w hw => by rw [second_price_next hK hi hj hj' hw]
  refine ⟨?_, fun j' hj' => ⟨?_, ?_⟩⟩
  · rw [setIntegral_below hne (isLowerSet_Iio t) hL]
    exact Finset.sum_congr rfl fun j' hj' => integral_congr_ae (Filter.Eventually.of_forall
      fun t' => setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) (hcongr j' hj' t'))
  · exact (integrable_below (isLowerSet_Iio t) hj' hL).congr (Filter.Eventually.of_forall
      fun t' => setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) (hcongr j' hj' t'))
  · filter_upwards [ae_integrable_below (isLowerSet_Iio t) hj' hL] with t' ht'
    exact ht'.congr_fun (hcongr j' hj' t') (measurableSet_below _ measurableSet_Iio)

/-! ### No plan is better -/

/-- **No plan is better** (Krishna, pp. 221-224). After any record `r`, if the others follow
`secondStrategy`, the active rival `j` has the highest value `t` and the values of the other active
rivals are independent draws below `t`, the expected profit of any plan `a` is at most the
expectation of `max(x - Y_m, 0)`. -/
theorem second_le_top (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    (i : ι) (x : ℝ) (a : List ℝ → ℝ) (m : ℕ) : ∀ (r : List (ι × ℝ)) (j : ι) (t : ℝ),
      i ∈ active r → (active r).card + r.length = Fintype.card ι → r.length + m = K →
      j ∈ (active r).erase i → t ∈ closedSupport D.ω →
      IntegrableOn (fun w => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K)
        i a (Function.update w j t)) (profit i x) m r)
        (Below (((active r).erase i).erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) →
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t), expect (secondRule ι)
        (plansAt (secondStrategy D (Fintype.card ι) K) i a (Function.update w j t)) (profit i x) m r
        ∂(Measure.pi fun _ => D.law) ≤
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
        max (x - kth ((active r).erase i) m (Function.update w j t)) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  induction m with
  | zero =>
    intro r j t hi _ _ _ _ _
    simp only [expect_zero, profit_of_mem_active hi, integral_zero]
    exact integral_nonneg fun v => le_max_right _ _
  | succ m ih =>
    intro r j t hi hcard hKm hj htω hint
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    have hjr := Finset.mem_erase.1 hj
    have hbid : secondBid D N K r.length t = restMean D (A.card - 1) m t := by
      rw [secondBid, hAc]; congr 1 <;> omega
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    set θ := winWeight (a (announced r)) (secondBid D N K r.length t) with hθ
    obtain ⟨hθ0, hθ1⟩ := winWeight_mem (a (announced r)) (secondBid D N K r.length t)
    rw [← hθ] at hθ0 hθ1
    set L : (ι → ℝ) → ℝ := fun w => expect (secondRule ι) (plansAt (secondStrategy D N K) i a w)
      (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j)]) with hLdef
    have hstep : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j t))
          (profit i x) (m + 1) r =
          θ * (x - secondBid D N K r.length t) + (1 - θ) * L w := by
      filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
      exact second_step hK hi hma hj htω hw
        fun l => openSupport_subset_closedSupport _ (hwω l)
    have hint2 := hint.congr_fun_ae ((ae_restrict_iff' hmB).2 hstep)
    rw [setIntegral_congr_ae hmB hstep]
    set R := ∫ w in Below (A.erase j) (Set.Iio t),
        max (x - kth A (m + 1) (Function.update w j t)) 0 ∂(Measure.pi fun _ => D.law) with hR
    have hwin : ∫ _ in Below (A.erase j) (Set.Iio t), (x - secondBid D N K r.length t)
        ∂(Measure.pi fun _ : ι => D.law) ≤ R := by
      rw [setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul, hbid]
      exact setIntegral_sub_kth_update_le hD hmA hj t x
    rcases hθ1.eq_or_lt with h1 | h1
    · simp only [h1, one_mul, sub_self, zero_mul, add_zero]
      exact hwin
    have hci : IntegrableOn (fun _ : ι → ℝ => θ * (x - secondBid D N K r.length t))
        (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) :=
      (integrable_const _).integrableOn
    have hLi : IntegrableOn L (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
      have h2 := (hint2.sub hci).const_mul (1 - θ)⁻¹
      refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
      have : 1 - θ ≠ 0 := by linarith
      simp only [Pi.sub_apply]
      field_simp
      ring
    have hlose : ∫ w in Below (A.erase j) (Set.Iio t), L w ∂(Measure.pi fun _ => D.law) ≤ R := by
      have hact : ∀ p : ℝ, (active (r ++ [(j, p)])).erase i = A.erase j := fun p => by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : ∀ p : ℝ, i ∈ active (r ++ [(j, p)]) := fun p => by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [hLdef, expect_zero, profit_of_mem_active (hir _), integral_zero]
        exact integral_nonneg fun w => le_max_right _ _
      have hne : (A.erase j).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hj]; omega)
      have hgi := (integrable_gain hD (A.erase j) m x).integrableOn
        (s := Below (A.erase j) (Set.Iio t))
      obtain ⟨h2, h3⟩ := second_lose_integral hK hi hj hne x t hLi
      rw [hLdef, h2, hR, setIntegral_gain_update_succ hpos hmA hj t x,
        setIntegral_below hne (isLowerSet_Iio t) hgi]
      refine Finset.sum_le_sum fun j' hj' => ?_
      obtain ⟨h4, h5⟩ := h3 j' hj'
      refine setIntegral_mono_ae_restrict h4 (integrable_below (isLowerSet_Iio t) hj' hgi) ?_
      filter_upwards [h5, ae_restrict_of_ae D.ae_mem_openSupport] with t' ht' ht'ω
      have hih := ih (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]) j' t'
        (hir _) (by
          rw [card_active_append hjr.2]
          simp only [List.length_append, List.length_singleton]
          omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [hact]; exact hj') (openSupport_subset_closedSupport _ ht'ω)
        (by rw [hact]; exact ht')
      rw [hact] at hih
      exact hih
    rw [integral_add hci (hLi.const_mul _), integral_const_mul, integral_const_mul]
    calc _ ≤ θ * R + (1 - θ) * R :=
          add_le_add (mul_le_mul_of_nonneg_left hwin hθ0)
            (mul_le_mul_of_nonneg_left hlose (by linarith))
      _ = R := by ring

/-! ### The strategy attains the bound -/

omit [Fintype ι] in
/-- The second price is a bid of an active bidder, or `0` if there is no other active bidder. -/
theorem secondRule_mem {A : Finset ι} {b : ι → ℝ} {l : ι} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, b u ∈ Set.Icc 0 M) : secondRule ι A b l ∈ Set.Icc 0 M := by
  unfold secondRule
  rcases Nat.eq_zero_or_pos (Fintype.card {u // u ∈ A.erase l}) with h0 | h0
  · have : IsEmpty {u // u ∈ A.erase l} := Fintype.card_eq_zero_iff.1 h0
    have h1 : (orderStat 1 fun u : {u // u ∈ A.erase l} => b u) = 0 := by
      unfold orderStat
      simp
    rw [h1]
    exact ⟨le_rfl, hM⟩
  · obtain ⟨u, hu⟩ := exists_orderStat_eq le_rfl h0 fun u : {u // u ∈ A.erase l} => b u
    rw [hu]
    exact h u

/-- If all bids are in `[0, M]`, the profit is at most `|x| + M` in absolute value. -/
theorem second_abs_profit_le {s : ι → List ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ l h', s l h' ∈ Set.Icc 0 M) (x : ℝ) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) : |expect (secondRule ι) s (profit i x) m r| ≤ |x| + M := by
  rw [abs_le, ← Set.mem_Icc]
  refine expect_mem (convex_Icc _ _) (fun r => profit i x r ∈ Set.Icc (-(|x| + M)) (|x| + M))
    (fun r hr w hw => ?_) (fun r hr => hr) m r hm (by
      rw [profit_of_mem_active hi]
      exact ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩)
  rw [profit_append]
  by_cases hwi : w = i
  · subst hwi
    have hp := secondRule_mem (A := active r) (l := w) hM fun u => h u (announced r)
    rw [profit_of_mem_active hw]
    simp only [↓reduceIte, zero_add]
    exact ⟨by linarith [neg_abs_le x, hp.2], by linarith [le_abs_self x, hp.1]⟩
  · simpa [hwi] using hr

/-- Integrability of the equilibrium profit, if the others' values are given by `u`. -/
theorem second_integrable_comp {K : ℕ} (hK : K < Fintype.card ι) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport D.ω) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) {u : (ι → ℝ) → ι → ℝ} (hu : Measurable u) {g : (ι → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi fun _ : ι => D.law))
    (hug : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), 0 ≤ g w ∧
      ∀ l, u w l ∈ closedSupport D.ω ∧ u w l ≤ g w) :
    Integrable (fun w => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K) i
      (secondStrategy D (Fintype.card ι) K x) (u w)) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hσ := isMeasurable_secondStrategy D hK
  have hsum : Integrable (fun w : ι → ℝ => |x| + (x + g w)) (Measure.pi fun _ : ι => D.law) :=
    (integrable_const _).add ((integrable_const _).add hg)
  refine hsum.mono' ((measurable_expect_profit isMeasurableRule_second hσ i x (hσ.plan x) m
    r).comp hu).aestronglyMeasurable ?_
  filter_upwards [hug] with w hw
  have hbd : ∀ (z : ℝ) (h' : List ℝ), z ∈ closedSupport D.ω →
      secondStrategy D (Fintype.card ι) K z h' ∈ Set.Icc 0 z := fun z h' hz =>
    ⟨restMean_nonneg D (by omega) hz.1, restMean_le D _ _ (by omega) hz.1⟩
  refine second_abs_profit_le (add_nonneg hx.1 hw.1) (fun l h' => ?_) x hi hm
  by_cases hl : l = i
  · rw [hl, plansAt_self]
    have := hbd x h' hx
    exact ⟨this.1, by linarith [this.2, hw.1]⟩
  · rw [plansAt_of_ne _ _ _ hl]
    have h1 := hbd (u w l) h' (hw.2 l).1
    exact ⟨h1.1, by linarith [h1.2, (hw.2 l).2, hx.1]⟩

omit [DecidableEq ι] in
theorem integrable_sum_abs (hD : Integrable (fun x => x) D.law) :
    Integrable (fun v : ι → ℝ => ∑ l, |v l|) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine integrable_finsetSum _ fun l _ => ?_
  exact ((measurePreserving_eval (fun _ : ι => D.law) l).integrable_comp
    hD.aestronglyMeasurable).2 hD |>.abs

omit [DecidableEq ι] in
theorem le_sum_abs (v : ι → ℝ) (l : ι) : v l ≤ ∑ l, |v l| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |v l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ l))

theorem second_integrable (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {i : ι} {x : ℝ} (hx : x ∈ closedSupport D.ω) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) :
    Integrable (fun v => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K) i
      (secondStrategy D (Fintype.card ι) K x) v) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  refine second_integrable_comp hK hx hi hm measurable_id (integrable_sum_abs hD) ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv
  exact ⟨Finset.sum_nonneg fun l _ => abs_nonneg _,
    fun l => ⟨openSupport_subset_closedSupport _ (hv l), le_sum_abs v l⟩⟩

theorem second_integrable_update (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {i : ι} {x : ℝ} (hx : x ∈ closedSupport D.ω) {m : ℕ}
    {r : List (ι × ℝ)} (hi : i ∈ active r) (hm : m ≤ (active r).card) (j : ι) {t : ℝ}
    (ht : t ∈ closedSupport D.ω) :
    Integrable (fun w => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K) i
      (secondStrategy D (Fintype.card ι) K x) (Function.update w j t)) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine second_integrable_comp hK hx hi hm (u := fun w => Function.update w j t)
    measurable_update_left ((integrable_const t).add (integrable_sum_abs hD)) ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv
  have hS : 0 ≤ ∑ l, |v l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨add_nonneg ht.1 hS, fun l => ?_⟩
  simp only [Pi.add_apply]
  by_cases hl : l = j
  · rw [hl, Function.update_self]
    exact ⟨ht, by linarith⟩
  · rw [Function.update_of_ne hl]
    exact ⟨openSupport_subset_closedSupport _ (hv l), by linarith [le_sum_abs v l, ht.1]⟩

/-- **The strategy attains the bound of `second_le_top`** (Krishna, pp. 221-224). After any record
`r` with `m ≥ 1` objects left, if the others follow `secondStrategy`, the active rival `j` has the
highest value `t` and the values of the other active rivals are independent draws below `t`, a
bidder with value `x ∈ [0, ω]` who follows `secondStrategy` has the expected profit
`E[max(x - Y_m, 0)]`. -/
theorem second_eq_top (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) (m : ℕ) : ∀ (r : List (ι × ℝ)) (j : ι) (t : ℝ),
      1 ≤ m → i ∈ active r → (active r).card + r.length = Fintype.card ι → r.length + m = K →
      j ∈ (active r).erase i → t ∈ closedSupport D.ω →
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t), expect (secondRule ι)
        (plansAt (secondStrategy D (Fintype.card ι) K) i (secondStrategy D (Fintype.card ι) K x)
          (Function.update w j t)) (profit i x) m r ∂(Measure.pi fun _ => D.law) =
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
        max (x - kth ((active r).erase i) m (Function.update w j t)) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  induction m with
  | zero => intro r j t h1; omega
  | succ m ih =>
    intro r j t _ hi hcard hKm hj htω
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    have hjr := Finset.mem_erase.1 hj
    have hbid : secondBid D N K r.length t = restMean D (A.card - 1) m t := by
      rw [secondBid, hAc]; congr 1 <;> omega
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hint := (second_integrable_update hD hK hx hi hma j htω).integrableOn
      (s := Below (A.erase j) (Set.Iio t))
    set a := secondStrategy D N K x with ha
    have hb : a (announced r) = secondBid D N K r.length x := by
      rw [ha, secondStrategy, length_announced]
    have hstrict := (isBidFunction_secondBid D hK r.length).strict
    set θ := winWeight (a (announced r)) (secondBid D N K r.length t) with hθ
    have hθ1 : t < x → θ = 1 := fun h => by
      rw [hθ, hb, winWeight]
      simp [hstrict htω hx h]
    have hθ0 : x < t → θ = 0 := fun h => by
      have := hstrict hx htω h
      rw [hθ, hb, winWeight]
      simp [this.not_gt, this.ne]
    set L : (ι → ℝ) → ℝ := fun w => expect (secondRule ι) (plansAt (secondStrategy D N K) i a w)
      (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j)]) with hLdef
    have hstep : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j t))
          (profit i x) (m + 1) r =
          θ * (x - secondBid D N K r.length t) + (1 - θ) * L w := by
      filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
      exact second_step hK hi hma hj htω hw
        fun l => openSupport_subset_closedSupport _ (hwω l)
    have hint2 := hint.congr_fun_ae ((ae_restrict_iff' hmB).2 hstep)
    rw [setIntegral_congr_ae hmB hstep]
    set R := ∫ w in Below (A.erase j) (Set.Iio t),
        max (x - kth A (m + 1) (Function.update w j t)) 0 ∂(Measure.pi fun _ => D.law) with hR
    have hwin : t ≤ x → ∫ _ in Below (A.erase j) (Set.Iio t), (x - secondBid D N K r.length t)
        ∂(Measure.pi fun _ : ι => D.law) = R := fun htx => by
      rw [setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul, hbid]
      exact (setIntegral_gain_update_of_le hD hmA hj htx).symm
    rcases lt_or_ge t x with h1 | hxt
    · simp only [hθ1 h1, one_mul, sub_self, zero_mul, add_zero]
      exact hwin h1.le
    have hci : IntegrableOn (fun _ : ι → ℝ => θ * (x - secondBid D N K r.length t))
        (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) :=
      (integrable_const _).integrableOn
    have h1θ : 1 - θ ≠ 0 := by
      rcases hxt.eq_or_lt with h | h
      · have : θ = 1 / 2 := by rw [hθ, hb, winWeight, h]; simp
        rw [this]; norm_num
      · rw [hθ0 h]; norm_num
    have hLi : IntegrableOn L (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
      have h2 := (hint2.sub hci).const_mul (1 - θ)⁻¹
      refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.sub_apply]
      field_simp
      ring
    have hlose : ∫ w in Below (A.erase j) (Set.Iio t), L w ∂(Measure.pi fun _ => D.law) = R := by
      have hact : ∀ p : ℝ, (active (r ++ [(j, p)])).erase i = A.erase j := fun p => by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : ∀ p : ℝ, i ∈ active (r ++ [(j, p)]) := fun p => by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [hLdef, expect_zero, profit_of_mem_active (hir _), integral_zero]
        refine (setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_).symm
        rw [kth_one_update hj hw]
        exact max_eq_right (sub_nonpos.2 hxt)
      have hne : (A.erase j).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hj]; omega)
      have hgi := (integrable_gain hD (A.erase j) m x).integrableOn
        (s := Below (A.erase j) (Set.Iio t))
      obtain ⟨h2, -⟩ := second_lose_integral hK hi hj hne x t hLi
      rw [hLdef, h2, hR, setIntegral_gain_update_succ hpos hmA hj t x,
        setIntegral_below hne (isLowerSet_Iio t) hgi]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae D.ae_mem_openSupport] with t' ht'ω
      have hih := ih (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]) j' t'
        hpos (hir _) (by
          rw [card_active_append hjr.2]
          simp only [List.length_append, List.length_singleton]
          omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [hact]; exact hj') (openSupport_subset_closedSupport _ ht'ω)
      rw [hact] at hih
      exact hih
    rw [integral_add hci (hLi.const_mul _), integral_const_mul, integral_const_mul, hlose]
    rcases hxt.eq_or_lt with h | h
    · rw [hwin h.symm.le]; ring
    · rw [hθ0 h]; ring

/-! ### Equilibrium -/

/-- The equilibrium profit is `E[max(x - Y_K, 0)]`, as in the first-price format. -/
theorem second_interimPayoff (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    interimPayoff (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) i x
      (secondStrategy D (Fintype.card ι) K x) =
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hc : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by omega)
  have hint := second_integrable hD hK hx (m := K) (r := []) (i := i) (by simp)
    (by rw [active_nil, Finset.card_univ]; omega)
  have hgi := integrable_gain hD (Finset.univ.erase i) K x
  have e1 := setIntegral_below hne isLowerSet_univ (hint.integrableOn (s := Below _ Set.univ))
  have e2 := setIntegral_below hne isLowerSet_univ (hgi.integrableOn (s := Below _ Set.univ))
  simp only [below_univ, Measure.restrict_univ] at e1 e2
  rw [interimPayoff, continuationPayoff, e1, e2]
  refine Finset.sum_congr rfl fun j hj => integral_congr_ae ?_
  filter_upwards [D.ae_mem_openSupport] with t ht
  have h := second_eq_top hD hK i hx K [] j t h1 (by simp) (by simp) (by simp) (by simpa using hj)
    (openSupport_subset_closedSupport _ ht)
  simpa using h

theorem second_interimPayoff_le (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) (i : ι) (x : ℝ) (a : List ℝ → ℝ) :
    interimPayoff (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) i x a ≤
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  rcases Nat.eq_zero_or_pos K with h0 | h1
  · subst h0
    simp only [interimPayoff, continuationPayoff, expect_zero, profit, List.map_nil, List.sum_nil,
      integral_zero]
    exact integral_nonneg fun v => le_max_right _ _
  by_cases hint : Integrable (fun v => expect (secondRule ι)
      (plansAt (secondStrategy D (Fintype.card ι) K) i a v) (profit i x) K [])
      (Measure.pi fun _ : ι => D.law)
  · have hc : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by omega)
    have hgi := integrable_gain hD (Finset.univ.erase i) K x
    have i1 := hint.integrableOn (s := Below (Finset.univ.erase i) Set.univ)
    have i2 := hgi.integrableOn (s := Below (Finset.univ.erase i) Set.univ)
    have e1 := setIntegral_below hne isLowerSet_univ i1
    have e2 := setIntegral_below hne isLowerSet_univ i2
    simp only [below_univ, Measure.restrict_univ] at e1 e2
    rw [interimPayoff, continuationPayoff, e1, e2]
    refine Finset.sum_le_sum fun j hj => ?_
    have j1 := integrable_below isLowerSet_univ hj i1
    have j2 := integrable_below isLowerSet_univ hj i2
    have j3 := ae_integrable_below isLowerSet_univ hj i1
    simp only [IntegrableOn, Measure.restrict_univ] at j1 j2 j3
    refine integral_mono_ae j1 j2 ?_
    filter_upwards [D.ae_mem_openSupport, j3] with t ht ht3
    have h := second_le_top hD hK i x a K [] j t (by simp) (by simp) (by simp)
      (by simpa using hj) (openSupport_subset_closedSupport _ ht)
      (by simpa [IntegrableOn] using ht3)
    simpa using h
  · rw [interimPayoff, continuationPayoff, integral_undef hint]
    exact integral_nonneg fun v => le_max_right _ _

/-- **Proposition 15.3** (Krishna, p. 223), equilibrium. `K` objects are sold in a sequence of
second-price auctions to `N > K` bidders with single-unit demand, whose values are independent draws
from `D` with a finite mean. Then `secondStrategy` is a symmetric equilibrium: no plan, however it
depends on the announced prices, gives a bidder more. -/
theorem secondStrategy_isSymmetricEq (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) := fun i x hx a => by
  rw [second_interimPayoff hD h1 hK i hx]
  exact second_interimPayoff_le hD hK i x a

/-- The belief of bidder `i`, after the record `r`, that the active rival `j` has the highest value
`t` and that the values of the other active rivals are independent draws below `t`. -/
noncomputable def topBelief (D : ValueDist) (r : List (ι × ℝ)) (i j : ι) (t : ℝ) :
    Measure (ι → ℝ) :=
  (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
    (Below (((active r).erase i).erase j) (Set.Iio t))).map fun w => Function.update w j t

/-- **Sequential rationality** in the second-price format. After *every* record `r` of fewer than
`K` auctions, whatever prices have been announced and whatever bidder `i` himself has bid before,
`secondStrategy` is optimal for `i` against every plan for the remaining auctions, given that the
others follow it, for every rival `j` and every value `t` of `j`, if `j` has the highest value among
the active rivals and the values of the others are independent draws below `t`. Since the strategy
does not depend on `j` and `t`, it is optimal for every belief about them. -/
theorem secondStrategy_sequentially_optimal (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {r : List (ι × ℝ)} (hr : (r.map Prod.fst).Nodup) (hrK : r.length < K)
    {i j : ι} (hi : i ∈ active r) (hj : j ∈ (active r).erase i) {x t : ℝ}
    (hx : x ∈ closedSupport D.ω) (ht : t ∈ closedSupport D.ω) (a : List ℝ → ℝ) :
    continuationPayoff (secondRule ι) (secondStrategy D (Fintype.card ι) K) (topBelief D r i j t)
      (K - r.length) r i x a ≤
    continuationPayoff (secondRule ι) (secondStrategy D (Fintype.card ι) K) (topBelief D r i j t)
      (K - r.length) r i x (secondStrategy D (Fintype.card ι) K x) := by
  have := D.isProbabilityMeasure_law
  have hcard := card_active hr
  have hσ := isMeasurable_secondStrategy D hK
  have hu : Measurable fun w : ι → ℝ => Function.update w j t := measurable_update_left
  have key : ∀ g : (ι → ℝ) → ℝ, ∫ w, g w ∂(ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
      (Below (((active r).erase i).erase j) (Set.Iio t))) =
      ((Measure.pi fun _ : ι => D.law) (Below (((active r).erase i).erase j)
        (Set.Iio t)))⁻¹.toReal * ∫ w in Below (((active r).erase i).erase j) (Set.Iio t), g w
          ∂(Measure.pi fun _ : ι => D.law) := fun g => by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  have hnn : 0 ≤ ((Measure.pi fun _ : ι => D.law) (Below (((active r).erase i).erase j)
        (Set.Iio t)))⁻¹.toReal := ENNReal.toReal_nonneg
  have heq := second_eq_top hD hK i hx (K - r.length) r j t (by omega) hi hcard (by omega) hj ht
  have hR : 0 ≤ ∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
      max (x - kth ((active r).erase i) (K - r.length) (Function.update w j t)) 0
      ∂(Measure.pi fun _ => D.law) := integral_nonneg fun v => le_max_right _ _
  unfold continuationPayoff topBelief
  rw [integral_map hu.aemeasurable (measurable_expect_profit isMeasurableRule_second hσ i x
    (hσ.plan x) _ r).aestronglyMeasurable, key, heq]
  by_cases hint : Integrable (fun y => expect (secondRule ι)
      (plansAt (secondStrategy D (Fintype.card ι) K) i a y) (profit i x) (K - r.length) r)
      ((ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
        (Below (((active r).erase i).erase j) (Set.Iio t))).map fun w => Function.update w j t)
  · rw [integral_map hu.aemeasurable hint.aestronglyMeasurable, key]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    by_cases h2 : IntegrableOn (fun w => expect (secondRule ι)
        (plansAt (secondStrategy D (Fintype.card ι) K) i a (Function.update w j t)) (profit i x)
        (K - r.length) r) (Below (((active r).erase i).erase j) (Set.Iio t))
        (Measure.pi fun _ => D.law)
    · exact second_le_top hD hK i x a (K - r.length) r j t hi hcard (by omega) hj ht h2
    · rw [integral_undef h2]; exact hR
  · rw [integral_undef hint]
    exact mul_nonneg hnn hR

end Krishna.SequentialSales
