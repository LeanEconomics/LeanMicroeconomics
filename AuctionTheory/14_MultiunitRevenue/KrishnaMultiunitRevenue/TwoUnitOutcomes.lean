/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DiscriminatoryPayoffs
import KrishnaMultiunitRevenue.PositiveRevenue

/-!
# Outcomes with two units and two bidders

Tools for the examples on Krishna, *Auction Theory*, p. 206 ("no general ranking of the revenues can
be obtained").

* `sweep_units`, `sweep_revenue`: the outcome if one bidder outbids the other one on both units.
* `flatBid`, `flat_revenue`: the revenues if both bidders submit the same bid for the two units.
* `discriminatory_interim_le`: a bound on the expected payoff from any bids in the discriminatory
  auction, for any numbers of units and bidders.
* `uniform_deviation_le`: a bound on the payoff from any bids in the uniform-price auction.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

theorem rival_ne : ∀ i : Fin 2, i + 1 ≠ i ∧ i + 1 + 1 = i ∧ ∀ l, l = i ∨ l = i + 1 := by decide

theorem competing_two (b : Fin 2 → BidVec 2) (i : Fin 2) (k : Fin 2) :
    competing (fun j => (b j).1) i k = (b (i + 1)).1 k :=
  competing_of_two (fun j => (b j).2.1) (rival_ne i).1 (rival_ne i).2.2 k

theorem totalValue_two (y : Fin 2 → ℝ) : totalValue y 0 = 0 ∧ totalValue y 1 = y 0 ∧
    totalValue y 2 = y 0 + y 1 := by
  simp [totalValue, Fin.sum_univ_two]

/-- If the second bid of bidder `i` exceeds the first bid of the rival, he wins both units, and the
price in the uniform-price auction is the first bid of the rival. -/
theorem sweep_units (b : Fin 2 → BidVec 2) (i : Fin 2) (h : (b (i + 1)).1 0 < (b i).1 1) :
    (∀ S, IsWinning (fun j => (b j).1) S → units S i = 2 ∧ units S (i + 1) = 0) ∧
      clearingPrice (fun j => (b j).1) = (b (i + 1)).1 0 := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  have h1 : ∀ S, IsWinning (fun j => (b j).1) S → units S i = 2 := by
    refine (claim_12_units_iff _ hb i le_rfl).2 ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [competing_two]
      exact h
    · exact absurd k.2 (by omega)
  have h2 : ∀ S, IsWinning (fun j => (b j).1) S → units S (i + 1) = 0 := fun S hS => by
    have h3 := sum_units S
    have h4 := h1 S hS
    rw [hS.card, Fin.sum_univ_two] at h3
    revert h4 h3
    fin_cases i
    · change units S 0 + units S 1 = 2 → units S 0 = 2 → units S 1 = 0
      omega
    · change units S 0 + units S 1 = 2 → units S 1 = 2 → units S 0 = 0
      omega
  refine ⟨fun S hS => ⟨h1 S hS, h2 S hS⟩, ?_⟩
  obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
  exact ((claim_12_price_a hb hS (i := i) (k := 1) (h1 S hS)).2 rfl).trans (competing_two b i _)

theorem sum_two (f : Fin 2 → ℝ) (i : Fin 2) : ∑ j, f j = f i + f (i + 1) := by
  rw [Fin.sum_univ_two]
  fin_cases i
  · rfl
  · exact add_comm _ _

/-- The revenues in the three auctions if bidder `i` wins both units. -/
theorem sweep_revenue (b : Fin 2 → BidVec 2) (i : Fin 2) (h : (b (i + 1)).1 0 < (b i).1 1) :
    ∑ j, (ofFormat (discriminatory (Fin 2) 2)).pay b j = (b i).1 0 + (b i).1 1 ∧
      ∑ j, (ofFormat (uniformPrice (Fin 2) 2)).pay b j = 2 * (b (i + 1)).1 0 ∧
        ∑ j, (ofFormat (vickrey (Fin 2) 2)).pay b j = (b (i + 1)).1 0 + (b (i + 1)).1 1 := by
  obtain ⟨hu, hp⟩ := sweep_units b i h
  have h1 : ∀ A : MultiunitFormat (Fin 2) 2, (ofFormat A).pay b i = A.pay (fun j => (b j).1) i 2 ∧
      (ofFormat A).pay b (i + 1) = A.pay (fun j => (b j).1) (i + 1) 0 := fun A =>
    ⟨tieAverage_eq fun S hS => by rw [(hu S hS).1], tieAverage_eq fun S hS => by rw [(hu S hS).2]⟩
  have h0 := pay_zero (fun j => (b j).1) (i + 1)
  rw [sum_two _ i, sum_two _ i, sum_two _ i, (h1 _).1, (h1 _).2, (h1 _).1, (h1 _).2, (h1 _).1,
    (h1 _).2, h0.1, h0.2.1, h0.2.2, add_zero, add_zero, add_zero]
  refine ⟨(totalValue_two _).2.2, ?_, ?_⟩
  · change ((2 : ℕ) : ℝ) * clearingPrice _ = _
    rw [hp, Nat.cast_ofNat]
  · change totalValue (fun k => competing (fun j => (b j).1) i (Fin.rev k)) 2 = _
    rw [(totalValue_two _).2.2, competing_two, competing_two]
    exact add_comm _ _

/-! ### Flat demands -/

/-- The same bid `z` for both units. -/
def flatBid (z : {z : ℝ // 0 ≤ z}) : BidVec 2 := ⟨fun _ => z.1, fun _ _ _ => le_rfl, fun _ => z.2⟩

theorem measurable_flatBid : Measurable flatBid :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun _ => measurable_subtype_coe)

/-- If both bidders submit flat demands, both units are sold at the higher bid in the discriminatory
auction, and at the lower bid in the other two auctions. Ties do not matter. -/
theorem flat_revenue (z : Fin 2 → {z : ℝ // 0 ≤ z}) :
    ∑ j, (ofFormat (discriminatory (Fin 2) 2)).pay (fun j => flatBid (z j)) j =
        2 * max (z 0).1 (z 1).1 ∧
      ∑ j, (ofFormat (uniformPrice (Fin 2) 2)).pay (fun j => flatBid (z j)) j =
        2 * min (z 0).1 (z 1).1 ∧
      ∑ j, (ofFormat (vickrey (Fin 2) 2)).pay (fun j => flatBid (z j)) j =
        2 * min (z 0).1 (z 1).1 := by
  rcases lt_trichotomy (z 0).1 (z 1).1 with h | h | h
  · obtain ⟨h1, h2, h3⟩ := sweep_revenue (fun j => flatBid (z j)) 1 h
    rw [h1, h2, h3, max_eq_right h.le, min_eq_left h.le]
    change (z 1).1 + (z 1).1 = _ ∧ 2 * (z 0).1 = _ ∧ (z 0).1 + (z 0).1 = _
    refine ⟨?_, rfl, ?_⟩ <;> ring
  · have hz : ∀ j, (z j).1 = (z 0).1 := Fin.forall_fin_two.2 ⟨rfl, h.symm⟩
    set b : Fin 2 → Fin 2 → ℝ := fun j => (flatBid (z j)).1 with hb
    have hsum : ∀ S, IsWinning b S → (units S 0 : ℝ) + units S 1 = 2 := fun S hS => by
      have h3 := sum_units S
      rw [hS.card, Fin.sum_univ_two] at h3
      exact_mod_cast h3
    have hflat : ∀ (c : ℝ) (n : ℕ), n ≤ 2 → totalValue (fun _ : Fin 2 => c) n = n * c :=
      fun c n hn => by rw [totalValue_eq_sum_fin _ hn]; simp
    have key : ∀ A : MultiunitFormat (Fin 2) 2, (∀ j, ∀ n ≤ 2, A.pay b j n = n * (z 0).1) →
        ∑ j, (ofFormat A).pay (fun j => flatBid (z j)) j = 2 * (z 0).1 := fun A hA => by
      change ∑ j, tieAverage b (fun S => A.pay b j (units S j)) = _
      rw [← tieAverage_sum]
      refine tieAverage_eq fun S hS => ?_
      rw [Fin.sum_univ_two, hA _ _ (units_le S 0), hA _ _ (units_le S 1), ← add_mul, hsum S hS]
    rw [← h, max_self, min_self]
    refine ⟨key _ fun j n hn => ?_, key _ fun j n hn => ?_, key _ fun j n hn => ?_⟩
    · change totalValue (fun _ : Fin 2 => (z j).1) n = _
      rw [hz j, hflat _ _ hn]
    · change (n : ℝ) * clearingPrice b = _
      obtain ⟨j', k, hk⟩ := exists_eq_clearingPrice two_pos b
      rw [← hk]
      change (n : ℝ) * (z j').1 = _
      rw [hz j']
    · have hc : (fun k : Fin 2 => competing b j (Fin.rev k)) = fun _ => (z 0).1 := funext fun k =>
        (competing_two (fun j => flatBid (z j)) j _).trans (hz _)
      change totalValue (fun k : Fin 2 => competing b j (Fin.rev k)) n = _
      rw [hc, hflat _ _ hn]
  · obtain ⟨h1, h2, h3⟩ := sweep_revenue (fun j => flatBid (z j)) 0 h
    rw [h1, h2, h3, max_eq_left h.le, min_eq_right h.le]
    change (z 0).1 + (z 0).1 = _ ∧ 2 * (z 1).1 = _ ∧ (z 1).1 + (z 1).1 = _
    refine ⟨?_, rfl, ?_⟩ <;> ring

/-! ### Bounds on payoffs from deviations -/

/-- The expected payoff in the discriminatory auction is at most the sum over the units of
`P(c ≤ b_k) max {x_k - b_k, 0}`: ties are resolved in favour of the bidder if he gains. -/
theorem discriminatory_interim_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {val β : ∀ i, X i → BidVec K}
    (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i)) (i : ι) (t : X i)
    (a : BidVec K) :
    ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i t a ≤
      ∑ l, (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x ≤ a.1 l} *
        max ((val i t).1 l - a.1 l) 0 := by
  have hm := fun l => measurable_rivalBid hβ i (Fin.rev l)
  have g := fun l => integral_bidGain (P := Measure.pi μ) (hm l) ((val i t).1 l) (a.1 l)
  have u := fun l => integral_unitTie (P := Measure.pi μ) (hm l) ((val i t).1 l) (a.1 l)
  rw [interim_eq_integral discriminatory_isMeasurable μ hval hβ]
  refine (integral_mono (integrable_discriminatory_payoff μ hβ i (val i t) a)
    (integrable_finsetSum Finset.univ fun l _ => (g l).1.add (u l).1) fun x => ?_).trans ?_
  · refine (discriminatory_payoff_le_units (bidsWith_antitone (playAt β x) i a) i _).trans ?_
    refine le_of_eq ?_
    simp only [competing_bidsWith, bidsWith_self]
    rfl
  · rw [integral_finsetSum _ fun l _ => (g l).1.add (u l).1]
    refine Finset.sum_le_sum fun l _ => ?_
    change ∫ x, (bidGain _ _ _ + unitTie _ _ _) ∂_ ≤ _
    rw [integral_add (g l).1 (u l).1, (g l).2, (u l).2]
    have h1 : (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x ≤ a.1 l} =
        (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x < a.1 l} +
          (Measure.pi μ).real {x | rivalBid β i (Fin.rev l) x = a.1 l} := by
      have hd : Disjoint {x | rivalBid β i (Fin.rev l) x < a.1 l}
          {x | rivalBid β i (Fin.rev l) x = a.1 l} :=
        Set.disjoint_left.2 fun x (h1 : rivalBid β i (Fin.rev l) x < a.1 l)
          (h2 : rivalBid β i (Fin.rev l) x = a.1 l) => h1.ne h2
      rw [← measureReal_union hd (hm l (measurableSet_singleton _))]
      congr 1
      ext x
      exact le_iff_lt_or_eq (a := rivalBid β i (Fin.rev l) x) (b := a.1 l)
    rw [h1, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) measureReal_nonneg) le_rfl

/-- In the uniform-price auction for two units, a bidder who wins one unit pays at least the second
bid of the rival, and a bidder who wins two units pays at least his first bid for each of them. -/
theorem uniform_deviation_le (b : Fin 2 → BidVec 2) (i : Fin 2) (x : Fin 2 → ℝ) {M : ℝ}
    (h0 : 0 ≤ M) (h1 : x 0 - (b (i + 1)).1 1 ≤ M)
    (h2 : x 0 + x 1 - 2 * (b (i + 1)).1 0 ≤ M) :
    (uniformPrice (Fin 2) 2).payoff (fun j => (b j).1) i (totalValue x) ≤ M := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  refine tieAverage_le fun S hS => ?_
  change totalValue x (units S i) - (units S i : ℝ) * clearingPrice (fun j => (b j).1) ≤ M
  have h3 := sum_units S
  have h4 : units S i + units S (i + 1) = 2 := by
    rw [hS.card, Fin.sum_univ_two] at h3
    fin_cases i
    exacts [h3, (add_comm _ _).trans h3]
  have h5 := units_le S i
  obtain ⟨t0, t1, t2⟩ := totalValue_two x
  generalize hn : units S i = n at *
  interval_cases n
  · rw [t0]
    simpa using h0
  · have h6 := hS.le_clearingPrice hb (i := i + 1) (k := 1) (by change units S (i + 1) ≤ 1; omega)
    rw [t1, Nat.cast_one, one_mul]
    linarith
  · have h6 := hS.le_clearingPrice hb (i := i + 1) (k := 0) (by change units S (i + 1) ≤ 0; omega)
    rw [t2, Nat.cast_ofNat]
    linarith

end Krishna.MultiunitRevenue
