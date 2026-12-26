/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultipleInterdependent.ThresholdPrices

/-!
# Proposition 18.1: the generalized VCG mechanism for several units

Krishna, *Auction Theory*, §18.1.1, pp. 252-255.

* `vcgPayoff V r i y`: the payoff of buyer `i` at the reports `r` if the marginal values are `y`. A
  winning set, that is, `K` highest marginal values at the reports, is drawn (uniformly, if there
  are ties), and buyer `i` pays the price `p_k^i` for the `k`-th unit that he wins.
* `proposition_18_1`: truth-telling is an ex post equilibrium: no buyer gains from any other report
  at any signals, and every possible outcome is efficient. `proposition_18_1_nonneg`: nobody has a
  negative payoff. `proposition_18_1_game`: the statement for the game of incomplete information,
  for every joint distribution of the signals; the payoffs are measurable.
* `proposition_18_1_raisesAbove`: the same from the global crossing condition alone.
* `claim_18_private_values`: with private values the mechanism is the Vickrey multiunit auction and
  truth-telling is optimal whatever the others report.
* `claim_18_vickrey_prices`: with Vickrey's own prices, the defeated competing bids at the reports,
  a buyer gains by reporting a lower signal.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

namespace MultiunitValuations

variable (V : MultiunitValuations ι K)

/-- **The generalized VCG mechanism for `K` units** (Krishna, pp. 252-253). The reports are `r`. The
units go to the `K` highest marginal values at the reports, and buyer `i` pays `∑_{k ≤ k^i} p_k^i`
for `k^i` units. The payoff is that of buyer `i` if his marginal values are `y`. -/
noncomputable def vcgPayoff (r : ι → ℝ) (i : ι) (y : Fin K → ℝ) : ℝ :=
  tieAverage (V.marginals r) fun S =>
    totalValue y (units S i) - totalValue (V.price r i) (units S i)

variable {V} [Nontrivial ι]

/-- Truth-telling is optimal at every profile of signals under the global crossing condition. -/
theorem RaisesAbove.no_regret (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc 0 (V.ω i)) :
    V.vcgPayoff (Function.update x i z) i (V.marginals x i) ≤
      V.vcgPayoff x i (V.marginals x i) := by
  have hr := Valuations.update_mem_Icc hx hz
  set y : Fin K → ℝ := fun k => V.marginals x i k - V.price x i k with hy
  have hp : V.price (Function.update x i z) i = V.price x i := funext fun k => price_update x i z k
  simp only [vcgPayoff, hp, totalValue_sub_totalValue]
  refine tieAverage_le fun S hS => le_tieAverage fun T hT => ?_
  -- units that cannot be won at any report never count
  set m := units S i with hm
  have h1 : totalValue y m = totalValue (fun k => if (k : ℕ) < m then y k else min (y k) 0) m := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < m <;> simp [hk]
  rw [h1]
  refine (totalValue_le_of_sign (n := units T i) (fun k hk => ?_) (fun k hk => ?_) m).trans
    (totalValue_mono_left (fun k => ?_) _)
  · have h2 : 0 ≤ y k :=
      sub_nonneg.2 (price_le hx (hT.competing_le (V.marginals_antitone hx) hk))
    split_ifs
    exacts [h2, (min_eq_right h2).ge]
  · split_ifs with h
    · refine sub_nonpos.2 (hV.le_price hx (hT.le_competing (V.marginals_antitone hx) hk)
        ⟨z, hz, hS.competing_le (V.marginals_antitone hr) h⟩)
    · exact min_le_right _ _
  · split_ifs
    exacts [le_rfl, min_le_left _ _]

/-- No buyer has a negative payoff from the truth. -/
theorem vcgPayoff_truthful_nonneg {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) :
    0 ≤ V.vcgPayoff x i (V.marginals x i) := by
  refine le_tieAverage fun S hS => ?_
  rw [totalValue_sub_totalValue]
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with hk
  · exact sub_nonneg.2 (price_le hx (hS.competing_le (V.marginals_antitone hx) hk))
  · exact le_rfl

/-- **Proposition 18.1** (Krishna, p. 255) under the global crossing condition. -/
theorem proposition_18_1_raisesAbove (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) :
    (∀ i, ∀ z ∈ Set.Icc 0 (V.ω i), V.vcgPayoff (Function.update x i z) i (V.marginals x i) ≤
      V.vcgPayoff x i (V.marginals x i)) ∧
    ∀ S, IsWinning (V.marginals x) S → IsEfficientAlloc (V.marginals x) (units S) :=
  ⟨fun i _ hz => hV.no_regret hx i hz, fun _ hS =>
    hS.isEfficientAlloc (V.marginals_antitone hx) fun i k => V.v_nonneg i k hx⟩

/-- **Proposition 18.1** (Krishna, p. 255). Signals are one-dimensional and the valuations satisfy
the multiunit single crossing condition. Then truth-telling is an efficient ex post equilibrium of
the generalized VCG mechanism: at every profile `x` of signals no buyer `i` gains from any report
`z` when the others tell the truth, and every winning set at the true signals gives an efficient
allocation. -/
theorem proposition_18_1 (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) :
    (∀ i, ∀ z ∈ Set.Icc 0 (V.ω i), V.vcgPayoff (Function.update x i z) i (V.marginals x i) ≤
      V.vcgPayoff x i (V.marginals x i)) ∧
    ∀ S, IsWinning (V.marginals x) S → IsEfficientAlloc (V.marginals x) (units S) :=
  proposition_18_1_raisesAbove hV.raisesAbove hx

/-- **p. 255** (Krishna): a buyer who tells the truth makes a nonnegative profit, on each unit that
he wins and altogether. -/
theorem proposition_18_1_nonneg {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) :
    (∀ S, IsWinning (V.marginals x) S → ∀ k : Fin K, (k : ℕ) < units S i →
      V.price x i k ≤ V.v i k x) ∧ 0 ≤ V.vcgPayoff x i (V.marginals x i) :=
  ⟨fun _ hS _ hk => price_le hx (hS.competing_le (V.marginals_antitone hx) hk),
    vcgPayoff_truthful_nonneg hx i⟩

/-- **p. 255** (Krishna): with a report above the true signal buyer `i` wins at least as many units
as with the truth, and with a lower report at most as many. If there are ties this holds up to the
way in which they are broken: every unit that he may win at the lower report defeats its competing
bid at the higher one. -/
theorem claim_18_units_monotone (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) {z : ℝ}
    (hxz : x i < z) (hz : z ≤ V.ω i) {S T : Finset (ι × Fin K)}
    (hS : IsWinning (V.marginals x) S)
    (hT : IsWinning (V.marginals (Function.update x i z)) T) : units S i ≤ units T i := by
  have hr := Valuations.update_mem_Icc hx ⟨(hx.1 i).trans hxz.le, hz⟩
  by_contra hlt
  rw [not_le] at hlt
  have hk : units T i < K := hlt.trans_le (units_le S i)
  have h1 := hT.le_competing (V.marginals_antitone hr) (k := ⟨units T i, hk⟩) le_rfl
  have h2 := hS.competing_le (V.marginals_antitone hx) (k := ⟨units T i, hk⟩) hlt
  exact absurd (hV x hx i _ h2 z hxz hz) (not_lt.2 h1)

/-! ### The game of incomplete information -/

omit [DecidableEq ι] [Nontrivial ι] in
/-- The marginal values depend measurably on the signals. -/
theorem measurable_marginals (V : MultiunitValuations ι K) :
    Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => V.marginals fun j => (x j : ℝ) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => Continuous.measurable ?_
  have h : Continuous fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => (fun j => (x j : ℝ) : ι → ℝ) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  exact continuousOn_univ.1 ((V.v_cont i k).comp h.continuousOn
    fun x _ => ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩)

/-- The threshold is a possible signal. -/
theorem threshold_mem {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) (k : Fin K) :
    V.threshold x i k ∈ Set.Icc 0 (V.ω i) := by
  rcases (V.winningSignals x i k).eq_empty_or_nonempty with h | h
  · rw [threshold, h, Real.sInf_empty]
    exact ⟨le_rfl, (V.ω_pos i).le⟩
  · exact (threshold_isLeast hx h).1.1

omit [Nontrivial ι] in
/-- The set of winning signals is an interval up to the highest signal. -/
theorem RaisesAbove.winning_upward (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k : Fin K} {s t : ℝ} (hs : s ∈ V.winningSignals x i k) (hst : s ≤ t) (ht : t ≤ V.ω i) :
    t ∈ V.winningSignals x i k := by
  rcases hst.lt_or_eq with h | rfl
  · refine ⟨⟨hs.1.1.trans hst, ht⟩, ?_⟩
    have := hV _ (Valuations.update_mem_Icc hx hs.1) i k hs.2 t (by simpa using h) ht
    rw [Function.update_idem] at this
    exact this.le
  · exact hs

/-- The prices of the generalized VCG mechanism are measurable functions of the signals. -/
theorem RaisesAbove.measurable_price (hV : V.RaisesAbove) (i : ι) (k : Fin K) :
    Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => V.price (fun j => (x j : ℝ)) i k := by
  have hbox : ∀ x : ∀ j, Set.Icc (0 : ℝ) (V.ω j), (fun j => (x j : ℝ)) ∈ V.box :=
    fun x => ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  -- competing bids at a measurable own report
  have hcomp : ∀ g : (∀ j, Set.Icc (0 : ℝ) (V.ω j)) → Set.Icc (0 : ℝ) (V.ω i), Measurable g →
      Measurable fun x => V.marginals (Function.update (fun j => (x j : ℝ)) i (g x)) := by
    intro g hg
    have h1 : Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => Function.update x i (g x) :=
      measurable_update'.comp (measurable_id.prodMk hg)
    have h2 := V.measurable_marginals.comp h1
    refine (congrArg Measurable (funext fun x => ?_)).mp h2
    exact congrArg V.marginals (InterdependentMechanisms.coe_update x i (g x))
  have hc : ∀ g : (∀ j, Set.Icc (0 : ℝ) (V.ω j)) → Set.Icc (0 : ℝ) (V.ω i), Measurable g →
      Measurable fun x =>
        V.competingValues (Function.update (fun j => (x j : ℝ)) i (g x)) i (Fin.rev k) :=
    fun g hg => (measurable_competing i (Fin.rev k)).comp (hcomp g hg)
  -- whether a fixed signal is winning
  have hwin : ∀ z : Set.Icc (0 : ℝ) (V.ω i), MeasurableSet {x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) |
      (z : ℝ) ∈ V.winningSignals (fun j => (x j : ℝ)) i k} := by
    intro z
    have h1 := measurableSet_le (hc (fun _ => z) measurable_const)
      ((measurable_bid i k).comp (hcomp (fun _ => z) measurable_const))
    convert h1 using 1
    ext x
    exact and_iff_right z.2
  have hthr : Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) =>
      V.threshold (fun j => (x j : ℝ)) i k := by
    refine measurable_of_Iic fun c => ?_
    by_cases hc0 : 0 ≤ c
    · have hω : V.ω i ∈ Set.Icc 0 (V.ω i) := ⟨(V.ω_pos i).le, le_rfl⟩
      have hcω : min c (V.ω i) ∈ Set.Icc 0 (V.ω i) :=
        ⟨le_min hc0 (V.ω_pos i).le, min_le_right _ _⟩
      convert (hwin ⟨_, hω⟩).compl.union (hwin ⟨_, hcω⟩) using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro h
        by_cases hx : V.ω i ∈ V.winningSignals (fun j => (x j : ℝ)) i k
        · have hy := threshold_isLeast (hbox x) ⟨_, hx⟩
          exact Or.inr (hV.winning_upward (hbox x) hy.1 (le_min h hy.1.1.2) (min_le_right _ _))
        · exact Or.inl hx
      · rintro (h | h)
        · have he : V.winningSignals (fun j => (x j : ℝ)) i k = ∅ := by
            refine Set.eq_empty_iff_forall_notMem.2 fun z hz => h ?_
            exact hV.winning_upward (hbox x) hz hz.1.2 le_rfl
          rw [threshold, he, Real.sInf_empty]
          exact hc0
        · exact ((threshold_isLeast (hbox x) ⟨_, h⟩).2 h).trans (min_le_left _ _)
    · convert MeasurableSet.empty using 1
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hc0 ?_
      exact (threshold_mem (hbox x) i k).1.trans hx
  exact hc (fun x => ⟨_, threshold_mem (hbox x) i k⟩) (hthr.subtype_mk)

/-- The generalized VCG mechanism as a game of incomplete information. The signals have any joint
distribution, and actions are reports of signals. -/
noncomputable def vcgGame (V : MultiunitValuations ι K)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    IncompleteGame (fun j => Set.Icc (0 : ℝ) (V.ω j)) fun j => Set.Icc (0 : ℝ) (V.ω j) where
  signals := S
  payoff i r x := V.vcgPayoff (fun j => (r j : ℝ)) i (V.marginals (fun j => (x j : ℝ)) i)

/-- **Proposition 18.1** (Krishna, p. 255) in the sense of Appendix F. Whatever the joint
distribution of the signals, truth-telling is an ex post equilibrium of the game: a Bayesian-Nash
equilibrium without regret at any profile of signals. All expectations exist. -/
theorem proposition_18_1_game (hV : V.SingleCrossing)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    (V.vcgGame S).IsExPost fun _ x => x := by
  have hbox : ∀ x : ∀ j, Set.Icc (0 : ℝ) (V.ω j), (fun j => (x j : ℝ)) ∈ V.box :=
    fun x => ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  have hω : V.ω ∈ V.box := ⟨fun j => (V.ω_pos j).le, le_rfl⟩
  refine noRegret_isExPost (C := fun i _ => totalValue (V.marginals V.ω i) K) ?_ ?_ ?_ ?_
  · intro i x z
    change V.vcgPayoff (fun j => ((Function.update x i z j : Set.Icc (0 : ℝ) (V.ω j)) : ℝ)) i _ ≤ _
    rw [InterdependentMechanisms.coe_update]
    exact (proposition_18_1 hV (hbox x)).1 i z z.2
  · intro i
    refine measurable_tieAverage V.measurable_marginals fun T => ?_
    exact ((measurable_totalValue _).comp (measurable_pi_iff.1 V.measurable_marginals i)).sub
      ((measurable_totalValue _).comp
        (measurable_pi_iff.2 fun k => hV.raisesAbove.measurable_price i k))
  · exact fun i x => vcgPayoff_truthful_nonneg (hbox x) i
  · intro i x
    refine tieAverage_le fun T _ => ?_
    have h1 : 0 ≤ totalValue (V.price (fun j => (x j : ℝ)) i) (units T i) :=
      totalValue_nonneg (fun k => competing_nonneg (fun j l =>
        V.v_nonneg j l (Valuations.update_mem_Icc (hbox x) (threshold_mem (hbox x) i k))) i _) _
    have h2 := totalValue_mono_left (x := V.marginals (fun j => (x j : ℝ)) i)
      (y := V.marginals V.ω i) (fun k => V.v_mono i k (hbox x) hω (hbox x).2) (units T i)
    have h3 : totalValue (V.marginals V.ω i) (units T i) ≤ totalValue (V.marginals V.ω i) K := by
      refine Finset.sum_le_sum fun k _ => ?_
      have := V.v_nonneg i k hω
      simp only [k.2, ↓reduceIte]
      split_ifs
      exacts [le_rfl, this]
    exact (sub_le_self _ h1).trans (h2.trans h3)

/-! ### Private values -/

/-- **p. 255** (Krishna): "in the case of private values, the generalized VCG mechanism reduces to
the Vickrey multiunit auction", in which the bids are the marginal values at the reports, and it is
optimal to tell the truth whatever the others report. Here `x i` is the true signal of buyer `i`,
and `r` are the reports. The signals `x` of the others are irrelevant to him. -/
theorem claim_18_private_values
    (hp : ∀ i k, ∀ x ∈ V.box, ∀ y ∈ V.box, x i = y i → V.v i k x = V.v i k y)
    {r x : ι → ℝ} (hr : r ∈ V.box) (hx : x ∈ V.box) (i : ι) :
    (∀ y, V.vcgPayoff r i y = (vickrey ι K).payoff (V.marginals r) i (totalValue y)) ∧
      V.vcgPayoff r i (V.marginals x i) ≤
        V.vcgPayoff (Function.update r i (x i)) i (V.marginals x i) := by
  have key : ∀ s ∈ V.box, ∀ y, V.vcgPayoff s i y =
      (vickrey ι K).payoff (V.marginals s) i (totalValue y) := by
    intro s hs y
    have hpr : V.price s i = fun k => competing (V.marginals s) i (Fin.rev k) := by
      funext k
      refine congrFun (competing_congr fun j hj => funext fun l => ?_) _
      exact hp j l _ (Valuations.update_mem_Icc hs (threshold_mem hs i k)) _ hs
        (Function.update_of_ne hj _ _)
    rw [vcgPayoff, hpr]
    rfl
  refine ⟨key r hr, ?_⟩
  have hu := Valuations.update_mem_Icc hr (j := i) (t := x i) ⟨hx.1 i, hx.2 i⟩
  rw [key r hr, key _ hu, vickrey_payoff_eq]
  have hxi : V.marginals x i = V.marginals (Function.update r i (x i)) i :=
    funext fun k => hp i k _ hx _ hu (Function.update_self i (x i) r).symm
  have hcomp : ∀ k, competing (V.marginals r) i k =
      competing (V.marginals (Function.update r i (x i))) i k := fun k =>
    congrFun (competing_congr fun j hj => funext fun l => hp j l _ hr _ hu
      (Function.update_of_ne hj _ _).symm) k
  rw [hxi]
  simp only [hcomp]
  exact tieAverage_le fun T _ => vickrey_le_truthful (V.marginals_antitone hu) i _

end MultiunitValuations

/-- **p. 255** (Krishna): if buyers paid the competing bids at the reports that they defeat, as in
the Vickrey auction, they would report lower signals. Two units are sold to two buyers with
`v^i(x) = (3 x_i + x_j, 2 x_i + x_j)`, which satisfy the single crossing condition. At the signals
`(1, 1/4)` buyer 1 wins both units with the truth and also with the report `3/4`, which lowers the
defeated bids and raises the payoff from `9/4` to `11/4`. -/
theorem claim_18_vickrey_prices :
    ∃ V : MultiunitValuations (Fin 2) 2, V.SingleCrossing ∧ ∃ x ∈ V.box, ∃ z ∈ Set.Icc 0 (V.ω 0),
      z < x 0 ∧
        (vickrey (Fin 2) 2).payoff (V.marginals x) 0 (totalValue (V.marginals x 0)) = 9 / 4 ∧
        (vickrey (Fin 2) 2).payoff (V.marginals (Function.update x 0 z)) 0
          (totalValue (V.marginals x 0)) = 11 / 4 := by
  have ha : Antitone (![3, 2] : Fin 2 → ℝ) := by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases k
    simp
    norm_num
  have hab : ∀ k, (1 : ℝ) < (![3, 2] : Fin 2 → ℝ) k := fun k => by
    fin_cases k <;> simp
  set V := linearUnits (Fin 2) ![3, 2] 1 ha zero_le_one hab with hV
  have hval : ∀ t : ℝ, V.marginals ![t, 1 / 4] =
      ![![3 * t + 1 / 4, 2 * t + 1 / 4], ![t + 3 / 4, t + 1 / 2]] := by
    intro t
    funext i k
    change ∑ j, (if j = i then (![3, 2] : Fin 2 → ℝ) k else 1) * (![t, 1 / 4] : Fin 2 → ℝ) j = _
    fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two] <;> ring
  have hx : (![1, 1 / 4] : Fin 2 → ℝ) ∈ V.box := by
    constructor <;> intro j <;> fin_cases j <;> norm_num [hV, linearUnits]
  have hz : (3 / 4 : ℝ) ∈ Set.Icc 0 (V.ω 0) := by
    change (3 / 4 : ℝ) ∈ Set.Icc 0 1
    norm_num
  have hu : Function.update (![1, 1 / 4] : Fin 2 → ℝ) 0 (3 / 4) = ![3 / 4, 1 / 4] := by
    funext j; fin_cases j <;> simp
  have hpay : ∀ t : ℝ, 1 / 2 < t → t ≤ 1 →
      (vickrey (Fin 2) 2).payoff (V.marginals ![t, 1 / 4]) 0
        (totalValue (V.marginals ![1, 1 / 4] 0)) = 11 / 2 - (2 * t + 5 / 4) := by
    intro t ht ht1
    have hb : (![t, 1 / 4] : Fin 2 → ℝ) ∈ V.box := by
      constructor <;> intro j <;> fin_cases j <;> simp [hV, linearUnits] <;> linarith
    have hanti := V.marginals_antitone hb
    have hcomp : ∀ k, competing (V.marginals ![t, 1 / 4]) 0 k = V.marginals ![t, 1 / 4] 1 k :=
      competing_of_two hanti (by decide) (by decide)
    have hun : ∀ S, IsWinning (V.marginals ![t, 1 / 4]) S → units S 0 = 2 := by
      rw [claim_12_units_iff _ hanti 0 le_rfl]
      refine ⟨fun k hk => ?_, fun k hk => absurd k.2 (by omega)⟩
      obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [hcomp, hval]
      simp
      linarith
    have hpr : (fun k : Fin 2 => competing (V.marginals ![t, 1 / 4]) 0 (Fin.rev k)) =
        ![t + 1 / 2, t + 3 / 4] := by
      funext k
      rw [hcomp, hval]
      fin_cases k <;> rfl
    rw [MultiunitFormat.payoff_eq_of_units _ hun]
    change _ - totalValue (fun k => competing _ 0 (Fin.rev k)) 2 = _
    rw [hpr, hval]
    simp [totalValue, Fin.sum_univ_two]
    ring
  refine ⟨V, (linearUnits_singleCrossing (Fin 2) ha zero_le_one hab).1, _, hx, 3 / 4, hz,
    ?_, ?_, ?_⟩
  · simp; norm_num
  · rw [hpay 1 (by norm_num) le_rfl]; norm_num
  · rw [hu, hpay (3 / 4) (by norm_num) (by norm_num)]; norm_num

end Krishna.MultipleInterdependent
