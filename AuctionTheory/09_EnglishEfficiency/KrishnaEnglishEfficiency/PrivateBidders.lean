/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.SecondPriceAuction

/-!
# Bidders who know their values

Krishna, *Auction Theory*, p. 129 (private values) and Example 9.3, p. 142.

* `stay_until_value_optimal`: in the English auction, a bidder who knows his value `a` cannot do
  better than to stay until the price reaches `a`, whatever plans the others follow.
* `claim_9_private_english`, `claim_9_private_second_price`: with private values, dropping out at
  (or bidding) one's value is an efficient ex post equilibrium of the English and of the
  second-price auction.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The price, read off at any stage at which the auction is over. -/
theorem salePrice_eq_of_over {s : ι → ExitPlan ι} {n : ℕ} (ho : IsOver s (clockStage s n)) :
    salePrice s = if (clockStage s n).active.card ≤ 1 then (clockStage s n).clock else
      nextExit s (clockStage s n) := by
  have h : clockFinal s = clockStage s n := by
    rcases le_total n (Fintype.card ι) with h | h
    · exact clockStage_eq_of_over h ho
    · exact (clockStage_eq_of_over h (clockFinal_over s)).symm
  rw [salePrice, h]

/-- The current price never falls. -/
theorem clockStage_clock_mono (s : ι → ExitPlan ι) {m n : ℕ} (h : m ≤ n) :
    (clockStage s m).clock ≤ (clockStage s n).clock := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    rw [clockStage_succ]
    by_cases ho : IsOver s (clockStage s n)
    · rw [clockStep_over ho]
    · rw [clockStep_not_over ho]; exact clock_le_nextExit s _

/-- The final price is at least the current price at every stage. -/
theorem clock_le_salePrice (s : ι → ExitPlan ι) (n : ℕ) : (clockStage s n).clock ≤ salePrice s := by
  have h : (clockStage s n).clock ≤ (clockFinal s).clock := by
    rcases le_total n (Fintype.card ι) with h | h
    · exact clockStage_clock_mono s h
    · rw [clockStage_eq_of_over h (clockFinal_over s)]; rfl
  refine h.trans ?_
  by_cases hc : (clockFinal s).active.card ≤ 1
  · simp only [salePrice, hc, ↓reduceIte, le_refl]
  · simp only [salePrice, hc, ↓reduceIte]; exact clock_le_nextExit s _

/-- A bidder who stays until the price reaches `a ≥ 0` never pays more than `a`. -/
theorem salePrice_le_of_stay {s : ι → ExitPlan ι} {k : ι} {a : ℝ} (ha : 0 ≤ a)
    (hk : s k = fun _ _ => a) (hw : k ∈ winners s) : salePrice s ≤ a := by
  have hcl : ∀ n, k ∈ (clockStage s n).active → (clockStage s n).clock ≤ a := by
    intro n
    induction n with
    | zero => exact fun _ => ha
    | succ n ih =>
      intro h
      have h1 := clockStage_antitone s n.le_succ h
      rw [clockStage_succ]
      by_cases ho : IsOver s (clockStage s n)
      · rw [clockStep_over ho]; exact ih h1
      · rw [clockStep_not_over ho]
        refine (nextExit_le s h1).trans ?_
        rw [plannedExit, hk]
        exact max_le le_rfl (ih h1)
  have h1 := hcl (Fintype.card ι) hw
  by_cases hc : (clockFinal s).active.card ≤ 1
  · simp only [salePrice, hc, ↓reduceIte]; exact h1
  · simp only [salePrice, hc, ↓reduceIte]
    refine (nextExit_le s hw).trans ?_
    rw [plannedExit, hk]
    exact max_le le_rfl h1

/-- **Staying until one's value is optimal.** If the value of bidder `k` at the signals `x` is `a`,
then dropping out when the price reaches `a`, whatever has happened, is at least as good for him as
any other plan `d`, against all plans of the others. -/
theorem stay_until_value_optimal (V : Valuations ι) {x : ι → ℝ} {s : ι → ExitPlan ι} {k : ι} {a : ℝ}
    (ha : 0 ≤ a) (hv : V.v k x = a) (hk : s k = fun _ _ => a) (d : ExitPlan ι) :
    englishPayoff V x (Function.update s k d) k ≤ englishPayoff V x s k := by
  classical
  have h0 : 0 ≤ englishPayoff V x s k := by
    by_cases hw : k ∈ winners s
    · simp only [englishPayoff, hw, ↓reduceIte]
      exact div_nonneg (by linarith [salePrice_le_of_stay ha hk hw]) (Nat.cast_nonneg _)
    · simp only [englishPayoff, hw, ↓reduceIte, le_refl]
  set s' := Function.update s k d with hs'
  by_cases hw : k ∈ winners s'
  swap
  · refine le_trans (le_of_eq ?_) h0
    simp only [englishPayoff, hw, ↓reduceIte]
  by_cases hp : a ≤ salePrice s'
  · refine le_trans ?_ h0
    simp only [englishPayoff, hw, ↓reduceIte]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [not_le] at hp
  have hact : ∀ n, k ∈ (clockStage s' n).active := by
    intro n
    rcases le_total n (Fintype.card ι) with h | h
    · exact clockStage_antitone s' h hw
    · rw [clockStage_eq_of_over h (clockFinal_over s')]; exact hw
  have hplan : ∀ σ, ∀ i, i ≠ k → plannedExit s σ i = plannedExit s' σ i := by
    intro σ i hi
    rw [plannedExit, plannedExit, hs', Function.update_of_ne hi]
  have hplank : ∀ σ, a ≤ plannedExit s σ k := by
    intro σ
    rw [plannedExit, hk]
    exact le_max_left _ _
  -- as long as the next exit price is below `a`, the two plans make no difference
  have hstage : ∀ n, (∀ m < n, ¬ IsOver s' (clockStage s' m)) →
      clockStage s n = clockStage s' n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hno
      have heq := ih fun m hm => hno m (hm.trans n.lt_succ_self)
      have ho := hno n n.lt_succ_self
      set σ := clockStage s' n with hσ
      have hlt : nextExit s' σ < a := by
        have := clock_le_salePrice s' (n + 1)
        rw [clockStage_succ, clockStep_not_over ho] at this
        exact lt_of_le_of_lt this hp
      have hkl : k ∉ leavers s' σ := fun h => notMem_winners h ho hw
      obtain ⟨i, hi⟩ := leavers_nonempty s' (σ := σ) ⟨k, hact n⟩
      have hik : i ≠ k := fun h => hkl (h ▸ hi)
      have hi' := Finset.mem_filter.1 hi
      have hnext : nextExit s σ = nextExit s' σ := by
        refine le_antisymm ?_ ?_
        · rw [← hi'.2, ← hplan σ i hik]; exact nextExit_le s hi'.1
        · obtain ⟨j, hj⟩ := leavers_nonempty s (σ := σ) ⟨k, hact n⟩
          rw [← (Finset.mem_filter.1 hj).2]
          by_cases hjk : j = k
          · rw [hjk]; exact hlt.le.trans (hplank σ)
          · rw [hplan σ j hjk]; exact nextExit_le s' (Finset.mem_filter.1 hj).1
      have hleave : leavers s σ = leavers s' σ := by
        ext j
        rw [leavers, leavers, Finset.mem_filter, Finset.mem_filter, hnext]
        by_cases hjk : j = k
        · subst hjk
          refine ⟨fun h => absurd h.2 (ne_of_gt (hlt.trans_le (hplank σ))), fun h => ?_⟩
          exact absurd (Finset.mem_filter.2 h) hkl
        · rw [hplan σ j hjk]
      have ho' : ¬ IsOver s σ := by rw [IsOver, hleave]; exact ho
      rw [clockStage_succ, clockStage_succ, heq, clockStep_not_over ho', clockStep_not_over ho,
        hleave, hnext]
  -- the first stage at which the auction with the plan `d` is over
  have hex : ∃ n, IsOver s' (clockStage s' n) := ⟨_, clockFinal_over s'⟩
  set N := Nat.find hex with hN
  have hoN : IsOver s' (clockStage s' N) := Nat.find_spec hex
  have heq := hstage N fun m hm => Nat.find_min hex hm
  have hw' := winners_eq_of_over hoN
  have hp' := salePrice_eq_of_over hoN
  set σ := clockStage s' N with hσ
  by_cases hc : σ.active.card ≤ 1
  · have ho : IsOver s (clockStage s N) := by rw [heq]; exact Or.inl hc
    have h1 := winners_eq_of_over ho
    have h2 := salePrice_eq_of_over ho
    rw [heq] at h1 h2
    simp only [hc, ↓reduceIte] at h2 hp'
    rw [englishPayoff, englishPayoff, h1, h2, hw', hp']
  · have hall := hoN.resolve_left hc
    simp only [hc, ↓reduceIte] at hp'
    have hpl : ∀ i ∈ σ.active, plannedExit s' σ i = salePrice s' := fun i hi => by
      rw [hp']
      exact (Finset.mem_filter.1 (show i ∈ leavers s' σ from hall.symm ▸ hi)).2
    obtain ⟨i, hi, hik⟩ : ∃ i ∈ σ.active, i ≠ k :=
      Finset.exists_mem_ne (by omega) k
    have hnext : nextExit s σ = salePrice s' := by
      refine le_antisymm ?_ ?_
      · rw [← hpl i hi, ← hplan σ i hik]; exact nextExit_le s hi
      · obtain ⟨j, hj⟩ := leavers_nonempty s (σ := σ) ⟨k, hact N⟩
        rw [← (Finset.mem_filter.1 hj).2]
        by_cases hjk : j = k
        · rw [hjk]; exact hp.le.trans (hplank σ)
        · rw [hplan σ j hjk, hpl j (Finset.mem_filter.1 hj).1]
    have hleave : leavers s σ = σ.active.erase k := by
      ext j
      rw [leavers, Finset.mem_filter, hnext, Finset.mem_erase]
      by_cases hjk : j = k
      · subst hjk
        exact ⟨fun h => absurd h.2 (ne_of_gt (hp.trans_le (hplank σ))), fun h => absurd rfl h.1⟩
      · exact ⟨fun h => ⟨hjk, h.1⟩, fun h => ⟨h.2, by rw [hplan σ j hjk, hpl j h.2]⟩⟩
    have ho : ¬ IsOver s σ := by
      rintro (h | h)
      · exact hc h
      · have : k ∈ σ.active.erase k := by rw [← hleave, h]; exact hact N
        exact Finset.notMem_erase k _ this
    have hstep : clockStage s (N + 1) = clockStep s σ := by rw [clockStage_succ, heq]
    rw [clockStep_not_over ho] at hstep
    have hact1 : (clockStage s (N + 1)).active = {k} := by
      rw [hstep]
      ext j
      simp only [Finset.mem_sdiff, hleave, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, h⟩
        by_contra hjk
        exact h ⟨hjk, hj⟩
      · rintro rfl
        exact ⟨hact N, fun h => h.1 rfl⟩
    have ho1 : IsOver s (clockStage s (N + 1)) :=
      Or.inl (by rw [hact1, Finset.card_singleton])
    have h1 : winners s = {k} := by rw [winners_eq_of_over ho1, hact1]
    have h2 : salePrice s = salePrice s' := by
      rw [salePrice_eq_of_over ho1, hact1, Finset.card_singleton]
      simp only [le_refl, ↓reduceIte]
      rw [hstep, hnext]
    have hk1 : k ∈ winners s := by rw [h1]; exact Finset.mem_singleton_self k
    simp only [englishPayoff, hw, hk1, ↓reduceIte]
    rw [h2, h1, Finset.card_singleton, Nat.cast_one, div_one, hv]
    refine div_le_self (sub_nonneg.2 hp.le) ?_
    exact_mod_cast Finset.card_pos.2 ⟨k, hw⟩

omit [Fintype ι] in
/-- Constant plans are regular, with the constants as exit prices. -/
theorem regularPlans_const {J : Finset ι} {τ : ι → ℝ} {s : ι → ExitPlan ι}
    (hs : ∀ i, i ∉ J → s i = fun _ _ => τ i) : RegularPlans J τ s := by
  intro A q _ _ _ _ _ t _ _ i hi
  rw [hs i (Finset.mem_sdiff.1 hi).2]
  exact ⟨id, id⟩

/-- **Private values: the English auction** (Krishna, p. 129). If `v_i(x) = u_i(x_i)`, dropping out
when the price reaches one's value is an ex post equilibrium, and it is efficient. -/
theorem claim_9_private_english (V : Valuations ι) {u : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) :
    IsExPostEquilibrium V (fun i t _ _ => u i t) ∧ IsEfficient V (fun i t _ _ => u i t) := by
  constructor
  · intro x hx i d
    exact stay_until_value_optimal V (a := u i (x i)) (hv i x hx ▸ V.v_nonneg i hx) (hv i x hx)
      rfl d
  · intro x hx i hi k
    have hreg : RegularPlans ∅ (fun i => u i (x i)) (plansAt (fun i t _ _ => u i t) x) :=
      regularPlans_const fun i _ => rfl
    rw [hv k x hx, hv i x hx]
    exact (hreg.winners (fun i => hv i x hx ▸ V.v_nonneg i hx) hi).1 k

/-- A bidder's rival bid does not depend on his own bid. -/
theorem rivalBid_update (b : ι → ℝ) (i : ι) (d : ℝ) :
    rivalBid (Function.update b i d) i = rivalBid b i := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · simp only [rivalBid, h, ↓reduceDIte]
    exact Finset.sup'_congr h rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  · simp only [rivalBid, h, ↓reduceDIte]

/-- Bids below the rival bid do not win. -/
theorem rivalBid_le_of_mem {b : ι → ℝ} (hb : ∀ k, 0 ≤ b k) {i : ι} (hi : i ∈ highBidders b) :
    rivalBid b i ≤ b i := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · simp only [rivalBid, h, ↓reduceDIte]
    exact Finset.sup'_le h _ fun k _ => mem_highBidders.1 hi k
  · simp only [rivalBid, h, ↓reduceDIte]; exact hb i

/-- A bid above the rival bid wins alone. -/
theorem highBidders_eq_singleton {b : ι → ℝ} {i : ι} (h : rivalBid b i < b i) :
    highBidders b = {i} := by
  have hlt : ∀ k, k ≠ i → b k < b i := by
    intro k hk
    have hk' : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
    have hne : (Finset.univ.erase i).Nonempty := ⟨k, hk'⟩
    refine lt_of_le_of_lt ?_ h
    simp only [rivalBid, hne, ↓reduceDIte]
    exact Finset.le_sup' b hk'
  ext k
  rw [mem_highBidders, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hki
    exact absurd (hk i) (not_le.2 (hlt k hki))
  · rintro rfl j
    by_cases hj : j = k
    · rw [hj]
    · exact (hlt j hj).le

/-- **Private values: the second-price auction** (Krishna, p. 129). Bidding one's value is an ex
post equilibrium, and it is efficient. -/
theorem claim_9_private_second_price (V : Valuations ι) {u : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) :
    IsSecondPriceEquilibrium V u ∧ IsSecondPriceEfficient V u := by
  constructor
  · intro x hx i d hd
    set b : ι → ℝ := fun k => u k (x k) with hb
    have hb0 : ∀ k, 0 ≤ b k := fun k => (V.v_nonneg k hx).trans_eq (hv k x hx)
    have hvi : V.v i x = b i := hv i x hx
    have h0 : 0 ≤ secondPricePayoff V x b i := by
      by_cases hi : i ∈ highBidders b
      · simp only [secondPricePayoff, hi, ↓reduceIte]
        exact div_nonneg (by linarith [rivalBid_le_of_mem hb0 hi]) (Nat.cast_nonneg _)
      · simp only [secondPricePayoff, hi, ↓reduceIte, le_refl]
    by_cases hi : i ∈ highBidders (Function.update b i d)
    · by_cases hr : rivalBid b i < b i
      · have h1 := highBidders_eq_singleton hr
        have h2 : i ∈ highBidders b := by rw [h1]; exact Finset.mem_singleton_self i
        simp only [secondPricePayoff, hi, h2, ↓reduceIte]
        rw [rivalBid_update, h1, Finset.card_singleton, Nat.cast_one, div_one]
        refine div_le_self (by linarith) ?_
        exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
      · refine le_trans ?_ h0
        simp only [secondPricePayoff, hi, ↓reduceIte]
        rw [rivalBid_update]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hr]) (Nat.cast_nonneg _)
    · refine le_trans (le_of_eq ?_) h0
      simp only [secondPricePayoff, hi, ↓reduceIte]
  · intro x hx i hi k
    rw [hv k x hx, hv i x hx]
    exact mem_highBidders.1 hi k

end Krishna.EnglishEfficiency
