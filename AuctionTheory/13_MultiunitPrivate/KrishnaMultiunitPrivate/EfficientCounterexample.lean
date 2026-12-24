/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.EfficientStrategies

/-!
# An efficient equilibrium that is not separable

Krishna, *Auction Theory*, Proposition 13.3 (p. 190): "An equilibrium of a standard auction is
efficient if and only if the bidding strategies are separable and symmetric across both bidders and
objects."

As printed "only if" is false. In the *kinked Vickrey auction* the `K` highest bids win, and the
price of a unit is `ρ(c)` instead of the bid `c` to be defeated, where `ρ` is constant on `[1, 2]`.
A bidder whose value is `1` is indifferent between all bids in `[1, 2]`. In the equilibrium
`kinkBid` the bid for the first unit then depends on the value of the *second* unit. Still the
allocation is efficient for every realization of the values:
`proposition_13_3_printed_false`. The exceptional values are those in the countable set of
`proposition_13_3_countable`; here it is `{1}`.

`claim_13_weakly_increasing_false`: in "increasing function" the word must be read strictly.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### The auction -/

/-- The price of a unit if the bid to be defeated is `c`: it is constant for `c ∈ [1, 2]`. -/
noncomputable def kinkPrice (c : ℝ) : ℝ := max (min c 1) (c - 1)

theorem kinkPrice_mono : Monotone kinkPrice := fun _ _ h =>
  max_le_max (min_le_min_right 1 h) (sub_le_sub_right h 1)

theorem measurable_kinkPrice : Measurable kinkPrice :=
  (measurable_id.min measurable_const).max (measurable_id.sub_const 1)

theorem kinkPrice_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ kinkPrice c :=
  le_max_of_le_left (le_min h zero_le_one)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The **kinked Vickrey auction**, a standard auction: the price of the `k`-th unit is `ρ(c)`,
where `c` is the bid to be defeated for this unit. -/
noncomputable def kinkedVickrey (K : ℕ) : MultiunitFormat ι K where
  pay b i n := totalValue (fun k => kinkPrice (competing b i (Fin.rev k))) n

theorem kinkedVickrey_isMeasurable {K : ℕ} : (kinkedVickrey ι K).IsMeasurable := fun i n =>
  (measurable_totalValue n).comp (measurable_pi_iff.2 fun k =>
    measurable_kinkPrice.comp (measurable_competing i (Fin.rev k)))

variable [Nontrivial ι] {K : ℕ}

/-- Every bid vector `b_i` with `ρ(b_k) = x_k` wins exactly units on which something is to be
gained. So it is optimal whatever the others bid. -/
theorem kinked_optimal {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι} {x : Fin K → ℝ}
    (hx : ∀ k, kinkPrice (b i k) = x k) (m : ℕ) :
    totalValue (fun k => x k - kinkPrice (competing b i (Fin.rev k))) m ≤
      (kinkedVickrey ι K).payoff b i (totalValue x) := by
  refine le_tieAverage fun S hS => ?_
  change _ ≤ _ - totalValue _ _
  rw [totalValue_sub_totalValue]
  refine totalValue_le_of_sign (fun k hk => ?_) (fun k hk => ?_) m
  · rw [← hx k]
    exact sub_nonneg.2 (kinkPrice_mono (hS.competing_le hb hk))
  · rw [← hx k]
    exact sub_nonpos.2 (kinkPrice_mono (hS.le_competing hb hk))

/-! ### The strategy -/

/-- The bid for a unit of value `t ≠ 1`. -/
noncomputable def kinkUnitBid (t : ℝ) : ℝ := if t ≤ 1 then t else t + 1

/-- The strategy for two units. If the first unit has the value `1`, the bid for it is `1 + x_2`. -/
noncomputable def kinkBid (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0), kinkUnitBid (x 1)]

/-- The bids for the possible values of a unit. -/
theorem kinkBid_spec {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (k : Fin 2) :
    (x k < 1 → kinkBid x k = x k) ∧ (x k = 1 → 1 ≤ kinkBid x k ∧ kinkBid x k ≤ 2) ∧
      (1 < x k → kinkBid x k = x k + 1) := by
  have h10 : x 1 ≤ x 0 := hx.1 (by decide)
  have h1 := (hx.2 1).1
  fin_cases k
  · change (x 0 < 1 → (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) = x 0) ∧
      (x 0 = 1 → 1 ≤ (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) ∧
        (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) ≤ 2) ∧
      (1 < x 0 → (if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)) = x 0 + 1)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h.ne), kinkUnitBid,
        ite_eq_left_of_eq_true _ _ (eq_true h.le)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      constructor <;> linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h.ne'), kinkUnitBid,
        ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 h))]
  · change (x 1 < 1 → kinkUnitBid (x 1) = x 1) ∧
      (x 1 = 1 → 1 ≤ kinkUnitBid (x 1) ∧ kinkUnitBid (x 1) ≤ 2) ∧
        (1 < x 1 → kinkUnitBid (x 1) = x 1 + 1)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [kinkUnitBid, ite_eq_left_of_eq_true _ _ (eq_true h.le)]
    · rw [kinkUnitBid, ite_eq_left_of_eq_true _ _ (eq_true h.le), h]
      norm_num
    · rw [kinkUnitBid, ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 h))]

/-- Higher values lead to higher bids. -/
theorem kinkBid_lt {x y : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (hy : y ∈ valueSet 2 2) {k l : Fin 2}
    (h : y l < x k) : kinkBid y l < kinkBid x k := by
  obtain ⟨a1, a2, a3⟩ := kinkBid_spec hx k
  obtain ⟨b1, b2, b3⟩ := kinkBid_spec hy l
  rcases lt_trichotomy (x k) 1 with h1 | h1 | h1
  · rw [a1 h1, b1 (h.trans h1)]; exact h
  · rw [b1 (h1 ▸ h)]
    exact (h1 ▸ h : y l < 1).trans_le (a2 h1).1
  · rw [a3 h1]
    rcases lt_trichotomy (y l) 1 with h2 | h2 | h2
    · rw [b1 h2]; linarith
    · linarith [(b2 h2).2]
    · rw [b3 h2]; linarith

theorem kinkPrice_kinkBid {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (k : Fin 2) :
    kinkPrice (kinkBid x k) = x k := by
  obtain ⟨a1, a2, a3⟩ := kinkBid_spec hx k
  rcases lt_trichotomy (x k) 1 with h1 | h1 | h1
  · rw [a1 h1, kinkPrice, min_eq_left h1.le]
    exact max_eq_left (by linarith)
  · rw [h1, kinkPrice, min_eq_right (a2 h1).1]
    exact max_eq_left (by linarith [(a2 h1).2])
  · rw [a3 h1, kinkPrice, min_eq_right (by linarith)]
    rw [add_sub_cancel_right]
    exact max_eq_right h1.le

theorem kinkBid_antitone {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) : Antitone (kinkBid x) := by
  refine Fin.antitone_iff_succ_le.2 fun k => ?_
  fin_cases k
  change kinkBid x 1 ≤ kinkBid x 0
  have h10 : x 1 ≤ x 0 := hx.1 (by decide)
  rcases h10.lt_or_eq with h | h
  · exact (kinkBid_lt hx hx h).le
  · obtain ⟨a1, -, a3⟩ := kinkBid_spec hx 0
    obtain ⟨b1, -, b3⟩ := kinkBid_spec hx 1
    rcases lt_trichotomy (x 0) 1 with h1 | h1 | h1
    · rw [a1 h1, b1 (h ▸ h1)]; exact h10
    · have h2 : x 1 = 1 := h.trans h1
      change kinkUnitBid (x 1) ≤ if x 0 = 1 then 1 + x 1 else kinkUnitBid (x 0)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), h2, kinkUnitBid,
        ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
      norm_num
    · rw [a3 h1, b3 (h ▸ h1)]; linarith

theorem kinkBid_nonneg {x : Fin 2 → ℝ} (hx : x ∈ valueSet 2 2) (k : Fin 2) : 0 ≤ kinkBid x k := by
  obtain ⟨a1, a2, a3⟩ := kinkBid_spec hx k
  have h0 := (hx.2 k).1
  rcases lt_trichotomy (x k) 1 with h1 | h1 | h1
  · rw [a1 h1]; exact h0
  · linarith [(a2 h1).1]
  · rw [a3 h1]; linarith

theorem measurable_kinkBid : Measurable kinkBid := by
  have hu : Measurable kinkUnitBid :=
    Measurable.ite measurableSet_Iic measurable_id (measurable_id.add_const 1)
  refine measurable_pi_iff.2 fun k => ?_
  fin_cases k
  · exact Measurable.ite ((measurableSet_singleton 1).preimage (measurable_pi_apply 0))
      ((measurable_pi_apply 1).const_add 1) (hu.comp (measurable_pi_apply 0))
  · exact hu.comp (measurable_pi_apply 1)

/-- The strategy `kinkBid` in the game with signals in `X`. -/
noncomputable def kinkStrategy (x : valueSet 2 2) : BidVec 2 :=
  ⟨kinkBid x.1, kinkBid_antitone x.2, kinkBid_nonneg x.2⟩

/-- The profile `kinkStrategy` is an ex post equilibrium of the kinked Vickrey auction for two
units, for any number of bidders and any joint distribution of the values. -/
theorem kinkStrategy_isExPost (S : SignalStructure fun _ : ι => valueSet 2 2) :
    ((kinkedVickrey ι 2).privateGame S fun _ => valueBid).IsExPost fun _ => kinkStrategy := by
  have hbid : Measurable fun x : ι → valueSet 2 2 => fun j => kinkBid (x j).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_kinkBid.comp (measurable_subtype_coe.comp (measurable_pi_apply j))
  have hopt : ∀ i, ((kinkedVickrey ι 2).privateGame S fun _ => valueBid).IsAlwaysOptimal i
      kinkStrategy := by
    intro i x a b
    change (kinkedVickrey ι 2).payoff (fun j => (Function.update a i b j).1) i _ ≤
      (kinkedVickrey ι 2).payoff (fun j => (Function.update a i (kinkStrategy (x i)) j).1) i _
    set c : ι → Fin 2 → ℝ := fun j => (Function.update a i (kinkStrategy (x i)) j).1 with hc
    have hci : c i = kinkBid (x i).1 := by simp [hc, kinkStrategy]
    have hcomp : competing (fun j => (Function.update a i b j).1) i = competing c i :=
      competing_congr fun j hj => by simp [hc, hj]
    refine tieAverage_le fun T _ => ?_
    change _ - totalValue _ _ ≤ _
    rw [hcomp]
    refine (totalValue_sub_totalValue _ _ _).trans_le ?_
    exact kinked_optimal (fun j => (Function.update a i (kinkStrategy (x i)) j).2.1)
      (fun k => by
        change kinkPrice (c i k) = _
        rw [hci]
        exact kinkPrice_kinkBid (x i).2 k) _
  refine noRegret_isExPost (IncompleteGame.noRegret_of_isAlwaysOptimal hopt) (fun i => ?_)
    (fun i x => ?_) (C := fun _ t => totalValue t.1 2) fun i x => ?_
  · exact kinkedVickrey_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp
        (measurable_subtype_coe.comp (measurable_valueBid.comp (measurable_pi_apply i)))
  · have h := kinked_optimal (b := fun j => kinkBid (x j).1) (fun j => kinkBid_antitone (x j).2)
      (i := i) (fun k => kinkPrice_kinkBid (x i).2 k) 0
    rwa [totalValue_zero] at h
  · refine tieAverage_le fun T _ => ?_
    have h1 : 0 ≤ (kinkedVickrey ι 2).pay (fun j => kinkBid (x j).1) i (units T i) :=
      totalValue_nonneg (fun k => kinkPrice_nonneg
        (competing_nonneg (fun j => kinkBid_nonneg (x j).2) i _)) _
    have h2 : totalValue (x i).1 (units T i) ≤ totalValue (x i).1 2 :=
      Finset.sum_le_sum fun k _ => by
        have := ((x i).2.2 k).1
        split_ifs <;> first | exact le_rfl | exact this | exact absurd k.2 ‹_›
    change totalValue (x i).1 _ - (kinkedVickrey ι 2).pay (fun j => kinkBid (x j).1) i _ ≤ _
    linarith

omit [Nontrivial ι] in
/-- The strategy profile is efficient for every realization of the values. -/
theorem kinkBid_efficient {x : ι → Fin 2 → ℝ} (hx : ∀ i, x i ∈ valueSet 2 2) :
    EfficientAt (fun _ : ι => kinkBid) x :=
  efficientAt_of_lt hx fun i j _ _ h => kinkBid_lt (hx i) (hx j) h

theorem pair_mem_valueSet {a b : ℝ} (h0 : 0 ≤ b) (hab : b ≤ a) (h2 : a ≤ 2) :
    (![a, b] : Fin 2 → ℝ) ∈ valueSet 2 2 := by
  refine ⟨Fin.antitone_iff_succ_le.2 fun k => ?_, fun k => ?_⟩
  · fin_cases k; exact hab
  · fin_cases k
    · exact ⟨h0.trans hab, h2⟩
    · exact ⟨h0, hab.trans h2⟩

/-- With the values `(1, a)`, `a ≤ 1`, the bid for the first unit is `1 + a`. -/
theorem kinkBid_one (a : ℝ) : kinkBid ![1, a] 0 = 1 + a := by
  simp [kinkBid]

/-- **Proposition 13.3** (Krishna, p. 190), as printed, is **false**: there are a standard auction
and an equilibrium of it (even an ex post equilibrium, for every joint distribution of the values)
that allocates efficiently for every realization of the values, although the strategies are not
separable: there is no function `φ` at all with `β^i_k(x) = φ(x_k)`. -/
theorem proposition_13_3_printed_false (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ∃ (A : MultiunitFormat ι 2) (β : (Fin 2 → ℝ) → Fin 2 → ℝ) (β' : valueSet 2 2 → BidVec 2),
      (∀ x, (β' x).1 = β x) ∧
      (∀ S : SignalStructure fun _ : ι => valueSet 2 2,
        (A.privateGame S fun _ => valueBid).IsExPost fun _ => β') ∧
      (∀ x : ι → Fin 2 → ℝ, (∀ i, x i ∈ valueSet 2 2) → EfficientAt (fun _ : ι => β) x) ∧
      ¬ ∃ φ : ℝ → ℝ, ∀ x ∈ valueSet 2 2, ∀ k, β x k = φ (x k) := by
  refine ⟨kinkedVickrey ι 2, kinkBid, kinkStrategy, fun x => rfl, kinkStrategy_isExPost,
    fun x hx => kinkBid_efficient hx, ?_⟩
  rintro ⟨φ, hφ⟩
  have h1 := hφ ![1, 0] (pair_mem_valueSet le_rfl zero_le_one one_le_two) 0
  have h2 := hφ ![1, 1] (pair_mem_valueSet zero_le_one le_rfl one_le_two) 0
  rw [kinkBid_one] at h1 h2
  have h3 : (1 : ℝ) + 0 = 1 + 1 := h1.trans h2.symm
  norm_num at h3

/-- **Equation (13.4)** (Krishna, p. 189), as printed, is not necessary for efficiency: the strategy
`kinkBid` always allocates efficiently, but two units of the same value get different bids, so
"`x_k > y_l` if and only if `β_k(x) > β_l(y)`" fails. -/
theorem equation_13_4_printed_false (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    (∀ x : ι → Fin 2 → ℝ, (∀ i, x i ∈ valueSet 2 2) → EfficientAt (fun _ : ι => kinkBid) x) ∧
      ¬ ∀ x ∈ valueSet 2 2, ∀ y ∈ valueSet 2 2, ∀ k l : Fin 2,
        (y l < x k ↔ kinkBid y l < kinkBid x k) := by
  refine ⟨fun x hx => kinkBid_efficient hx, fun h => ?_⟩
  have h1 := (h ![1, 1] (pair_mem_valueSet zero_le_one le_rfl one_le_two) ![1, 0]
    (pair_mem_valueSet le_rfl zero_le_one one_le_two) 0 0).2
      (by rw [kinkBid_one, kinkBid_one]; norm_num)
  exact lt_irrefl _ h1

/-- In Proposition 13.3 "increasing" has to be read as *strictly* increasing: if all bids are `0`, a
bidder with the values `(0, 0)` can win both units against a bidder with the values `(1, 1)`. -/
theorem claim_13_weakly_increasing_false :
    Monotone (fun _ : ℝ => (0 : ℝ)) ∧
      ¬ EfficientAt (fun _ : Fin 2 => fun (y : Fin 2 → ℝ) k => (fun _ : ℝ => (0 : ℝ)) (y k))
        ![![1, 1], ![0, 0]] := by
  refine ⟨monotone_const, fun h => ?_⟩
  have h1 := h {(1, 0), (1, 1)} ⟨by decide, fun _ _ _ _ => le_rfl⟩
  have h2 := h1.opt ![2, 0] (by simp)
  have h3 : units ({(1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) = ![0, 2] := by decide
  rw [h3] at h2
  simp [allocWelfare, totalValue, Fin.sum_univ_two] at h2
  norm_num at h2

end Krishna.MultiunitPrivate
