/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.GeneralizedVCG
import KrishnaEnglishEfficiency.BreakEvenStrategies

/-!
# The generalized VCG mechanism, the second-price auction and the English auction

Krishna, *Auction Theory*, p. 150.

* `claim_10_private_second_price`: with private values the generalized VCG mechanism is the
  second-price auction in which everybody bids his value. `claim_10_private_dominant`:
  truth-telling is then optimal whatever the others report.
* `claim_10_two_buyers`: with two buyers the mechanism has the allocation, the price and the payoffs
  of the efficient equilibrium of the English auction in Proposition 9.1.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Private values -/

omit [DecidableEq ι] in
/-- Equal division is the allocation of a standard auction in which the bids are the values. -/
theorem equalShare_eq_winProb {X : ι → Type*} {v : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j}
    (h0 : ∀ i, 0 ≤ v i x) (i : ι) :
    equalShare v x i = PrivateValues.winProb 0 (fun k => v k x) i := by
  have hw : PrivateValues.winners 0 (fun k => v k x) = highBidders fun k => v k x := by
    ext k
    rw [PrivateValues.mem_winners, mem_highBidders]
    exact and_iff_right (h0 k)
  by_cases h : ∀ k, v k x ≤ v i x
  · rw [PrivateValues.winProb_of_mem (by rw [hw]; exact mem_highBidders.2 h), hw, equalShare]
    simp only [h, implies_true, ↓reduceIte]
  · rw [PrivateValues.winProb_of_notMem (by rw [hw]; exact fun h' => h (mem_highBidders.1 h')),
      equalShare]
    simp only [h, ↓reduceIte]

/-- **With private values the generalized VCG mechanism is the second-price auction** (Krishna,
p. 150). If `v_i(x) = u_i(x_i)`, the allocation and the payments at the reports `x` are those of the
second-price auction in which every buyer bids `u_i(x_i)`. -/
theorem claim_10_private_second_price [Nontrivial ι] {V : Valuations ι} {u : ι → ℝ → ℝ}
    (hu : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) (x : ∀ j, SignalOf V j) (i : ι) :
    (generalizedVCG V).alloc x i = PrivateValues.winProb 0 (fun k => u k (x k)) i ∧
      (generalizedVCG V).pay x i =
        (PrivateValues.secondPrice ι 0).payment (fun k => u k (x k)) i := by
  have hx := signal_mem_box V x
  have hb : (fun k => u k (x k)) = fun k => valueOf V k x := funext fun k => (hu k _ hx).symm
  have h0 : ∀ k, 0 ≤ valueOf V k x := fun k => V.v_nonneg k hx
  rw [hb]
  have ha := equalShare_eq_winProb h0 i
  refine ⟨ha, ?_⟩
  rw [equation_10_3, PrivateValues.secondPrice_payment]
  change equalShare (valueOf V) x i * _ = _
  rw [ha]
  by_cases hw : ∀ k, valueOf V k x ≤ valueOf V i x
  swap
  · have : PrivateValues.winProb 0 (fun k => valueOf V k x) i = 0 := by
      rw [← ha]
      exact le_antisymm (not_lt.1 fun hp => hw (equalShare_pos_iff.1 hp))
        ((efficientRule_equalShare (valueOf V) x).1.1 i)
    rw [this, zero_mul, zero_mul]
  congr 1
  have hne : (topSignals V i fun j => (x j : ℝ)).Nonempty :=
    ⟨x i, (x i).2, fun j _ => by rw [Function.update_eq_self]; exact hw j⟩
  have hl := pivotalSignal_isLeast V x i hne
  rw [hl.csInf_eq]
  set y : ℝ := (pivotalSignal (equalShare (valueOf V)) i x : ℝ)
  have hyb := Valuations.update_mem_Icc hx hl.1.1
  -- the others' values do not depend on `x_i`
  have hj : ∀ j, j ≠ i → V.v j (Function.update (fun j => (x j : ℝ)) i y) = valueOf V j x := by
    intro j hj
    rw [hu j _ hyb, Function.update_of_ne hj, ← hu j _ hx]
    rfl
  have hle : PrivateValues.highestRival (fun k => valueOf V k x) i ≤
      V.v i (Function.update (fun j => (x j : ℝ)) i y) :=
    (PrivateValues.highestRival_le_iff _ i _).2 fun j hne => (hj j hne).ge.trans (hl.1.2 j hne)
  obtain ⟨m, hm, hm'⟩ := PrivateValues.exists_highestRival_eq (fun k => valueOf V k x) i
  rw [max_eq_right (hm' ▸ h0 m)]
  refine le_antisymm ?_ hle
  rcases hl.1.1.1.eq_or_lt with h | h
  · have : V.v i (Function.update (fun j => (x j : ℝ)) i y) = 0 := by
      rw [hu i _ hyb, Function.update_self, ← V.v_zero i, hu i 0 V.zero_mem, ← h]
      rfl
    rw [this, hm']
    exact h0 m
  · obtain ⟨j, hne, he⟩ := claim_10_price V _ hx i hl h
    rw [← he, hj j hne]
    exact PrivateValues.le_highestRival (fun k => valueOf V k x) hne

/-- **With private values truth-telling is optimal in the generalized VCG mechanism whatever the
others report** (Krishna, p. 150), in the sense of dominance used in Chapter 2. -/
theorem claim_10_private_dominant [Nonempty ι] {V : Valuations ι} {u : ι → ℝ → ℝ}
    (hu : ∀ i, ∀ x ∈ V.box, V.v i x = u i (x i)) (S : SignalStructure (SignalOf V)) (i : ι) :
    (mechanismGame (generalizedVCG V) (valueOf V) S).IsAlwaysOptimal i
      (truthful (SignalOf V) i) :=
  have hV := averageCrossing_singleCrossing (private_averageCrossing V hu)
  (proposition_10_1 hV).1.isAlwaysOptimal (fun i x y h => by
    rw [valueOf, valueOf, hu i _ (signal_mem_box V x), hu i _ (signal_mem_box V y), h]) S i

/-! ### Two buyers -/

/-- Two buyers, `i` and `j`. If `j` leaves the English auction first, at the price `p`, then `p` is
the common value of both at the signals `(y, x_j)`, where `y = y_i(x_j)` is the smallest signal with
which `i` has the highest value. -/
theorem two_buyers_core (h2 : Fintype.card ι = 2) {V : Valuations ι} (hV : V.SingleCrossing)
    {x : ι → ℝ} (hx : x ∈ V.box) {i j : ι} (hij : j ≠ i)
    (hle : exitTime V V.ω j (x j) ≤ exitTime V V.ω i (x i)) :
    ∃ y, IsLeast (topSignals V i x) y ∧ y ≤ x i ∧
      (exitTime V V.ω j (x j) < exitTime V V.ω i (x i) → y < x i) ∧
      V.v i (Function.update x i y) = exitTime V V.ω j (x j) ∧
      V.v j (Function.update x i y) = exitTime V V.ω j (x j) := by
  have H := averageCrossing_hasBreakEvenPaths ((averageCrossing_iff_singleCrossing h2).2 hV)
  have hω := V.omega_mem
  have htwo : ∀ k, k = i ∨ k = j := by
    intro k
    by_contra h
    rw [not_or] at h
    have h3 : ({k, i, j} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hij.symm]
    have := Finset.card_le_univ ({k, i, j} : Finset ι)
    omega
  have hp0 := exitTime_nonneg (V := V) (c := V.ω) j (x j)
  set p := exitTime V V.ω j (x j)
  have hj : breakEvenPath V V.ω p j = x j := breakEvenPath_exitTime H hω (hx.1 j) (hx.2 j)
  have hprof : breakEvenPath V V.ω p = Function.update x i (breakEvenPath V V.ω p i) := by
    funext k
    rcases htwo k with rfl | rfl
    · rw [Function.update_self]
    · rw [Function.update_of_ne hij, hj]
  have hvi := v_eq_of_le_exitTime H hω (hx.2 i) hp0 hle
  have hvj : V.v j (breakEvenPath V V.ω p) = p := v_exitTime H hω (hx.2 j)
  have hmem := breakEvenPath_mem H hω hp0
  have hyx : breakEvenPath V V.ω p i ≤ x i := by
    have := breakEvenPath_mono H hω hp0 hle i
    rwa [breakEvenPath_exitTime H hω (hx.1 i) (hx.2 i)] at this
  refine ⟨breakEvenPath V V.ω p i, ⟨⟨⟨hmem.1 i, hmem.2 i⟩, fun k hk => ?_⟩, fun z hz => ?_⟩, hyx,
    fun h => (lt_exitTime_iff H hω (hx.2 i) hp0).1 h, by rw [← hprof, hvi], by rw [← hprof, hvj]⟩
  · rw [(htwo k).resolve_left hk, ← hprof, hvi, hvj]
  · by_contra hlt
    rw [not_le] at hlt
    have hmax : IsMaximal V.v (Function.update x i z) i := by
      intro k
      rcases htwo k with rfl | rfl
      · exact le_rfl
      · exact hz.2 _ hij
    have := Valuations.singleCrossing_raise hV (Valuations.update_mem_Icc hx hz.1) hmax
      (by simpa using hlt) (hmem.2 i) hij
    rw [Function.update_idem, ← hprof, hvi, hvj] at this
    exact lt_irrefl _ this

/-- **With two buyers the generalized VCG mechanism is the direct mechanism of the English auction**
(Krishna, p. 150). Let the bidders in the English auction follow the efficient ex post equilibrium
of Proposition 9.1 (`breakEvenStrategy`). At every profile `x` of signals, the bidders who may get
the object in the auction are those with positive probability in the mechanism, with the same
probabilities; the auction price is the price `v_i(y_i(x_{-i}), x_{-i})` of (10.3); and payoffs
agree. -/
theorem claim_10_two_buyers (h2 : Fintype.card ι = 2) {V : Valuations ι} (hV : V.SingleCrossing) :
    (IsExPostEquilibrium V (breakEvenStrategy V) ∧ IsEfficient V (breakEvenStrategy V)) ∧
    ∀ (x : ∀ j, SignalOf V j) (i : ι),
      (generalizedVCG V).alloc x i =
          (if i ∈ winners (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) then
            ((winners (plansAt (breakEvenStrategy V) fun j => (x j : ℝ))).card : ℝ)⁻¹ else 0) ∧
        (i ∈ winners (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) →
          salePrice (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) =
            V.v i (Function.update (fun j => (x j : ℝ)) i
              (sInf (topSignals V i fun j => (x j : ℝ))))) ∧
        outcomePayoff (generalizedVCG V) (valueOf V) i x x =
          englishPayoff V (fun j => (x j : ℝ))
            (plansAt (breakEvenStrategy V) fun j => (x j : ℝ)) i := by
  have hA := (averageCrossing_iff_singleCrossing h2).2 hV
  have H := averageCrossing_hasBreakEvenPaths hA
  refine ⟨proposition_9_2_strategy hA, fun x i => ?_⟩
  have hx := signal_mem_box V x
  set xr : ι → ℝ := fun j => (x j : ℝ) with hxr
  obtain ⟨hw, hprice⟩ := twoBidder_outcome h2 (plansAt (breakEvenStrategy V) xr)
  have hbid : planBid (plansAt (breakEvenStrategy V) xr) = fun k => exitTime V V.ω k (xr k) := by
    funext k
    have : inferredCaps V Finset.univ 0 = V.ω := inferredCaps_eq H V.omega_mem (fun _ _ => rfl)
      fun k hk => absurd (Finset.mem_univ k) hk
    rw [planBid, plansAt, breakEvenStrategy, this]
    exact max_eq_left (exitTime_nonneg k _)
  have htwo : ∀ i : ι, ∃ j, j ≠ i ∧ ∀ k, k = i ∨ k = j := by
    intro i
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    refine ⟨j, hj, fun k => ?_⟩
    by_contra h
    rw [not_or] at h
    have h3 : ({k, i, j} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hj.symm]
    have := Finset.card_le_univ ({k, i, j} : Finset ι)
    omega
  -- a bidder who may stay longest has the highest value, and conversely
  have hupper : ∀ i j, j ≠ i → exitTime V V.ω j (xr j) ≤ exitTime V V.ω i (xr i) →
      V.v j xr ≤ V.v i xr ∧
        (exitTime V V.ω j (xr j) < exitTime V V.ω i (xr i) → V.v j xr < V.v i xr) := by
    intro i j hij hle
    obtain ⟨y, hy, hyx, hylt, hvi, hvj⟩ := two_buyers_core h2 hV hx hij hle
    have hstrict : y < xr i → V.v j xr < V.v i xr := by
      intro hlt
      have hmax : IsMaximal V.v (Function.update xr i y) i := by
        intro k
        by_cases hk : k = i
        · rw [hk]
        · exact hy.1.2 k hk
      have := Valuations.singleCrossing_raise hV (Valuations.update_mem_Icc hx hy.1.1) hmax
        (by simpa using hlt) (hx.2 i) hij
      rwa [Function.update_idem, Function.update_eq_self] at this
    refine ⟨?_, fun h => hstrict (hylt h)⟩
    rcases hyx.eq_or_lt with h | h
    · rw [h, Function.update_eq_self] at hvi hvj
      rw [hvi, hvj]
    · exact (hstrict h).le
  have hset : highBidders (planBid (plansAt (breakEvenStrategy V) xr)) =
      highBidders fun k => valueOf V k x := by
    ext i
    rw [mem_highBidders, mem_highBidders, hbid]
    obtain ⟨j, hij, hk⟩ := htwo i
    constructor
    · intro h k
      rcases hk k with rfl | rfl
      · exact le_rfl
      · exact (hupper i k hij (h k)).1
    · intro h k
      rcases hk k with rfl | rfl
      · exact le_rfl
      · by_contra hlt
        exact absurd (h k) (not_le.2 ((hupper k i hij.symm (not_le.1 hlt).le).2 (not_le.1 hlt)))
  have ha : (generalizedVCG V).alloc x i =
      if i ∈ winners (plansAt (breakEvenStrategy V) xr) then
        ((winners (plansAt (breakEvenStrategy V) xr)).card : ℝ)⁻¹ else 0 := by
    rw [hw, hset]
    simp only [mem_highBidders]
    rfl
  have hp : i ∈ winners (plansAt (breakEvenStrategy V) xr) →
      salePrice (plansAt (breakEvenStrategy V) xr) =
        V.v i (Function.update xr i (sInf (topSignals V i xr))) := by
    intro hi
    obtain ⟨j, hij, -⟩ := htwo i
    rw [hprice i hi, rivalBid_two h2 _ hij, hbid]
    rw [hw, mem_highBidders, hbid] at hi
    obtain ⟨y, hy, -, -, hvi, -⟩ := two_buyers_core h2 hV hx hij (hi j)
    rw [hy.csInf_eq, hvi]
  refine ⟨ha, hp, ?_⟩
  rw [outcomePayoff, equation_10_3, ha, englishPayoff]
  split_ifs with hi
  · rw [hp hi, valueOf]
    ring
  · ring

end Krishna.InterdependentMechanisms
