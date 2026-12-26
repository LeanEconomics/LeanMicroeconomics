/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.TwoBidderBeliefs

/-!
# The second-price auction with two bidders and interdependent values

Krishna, *Auction Theory*, §8.2, p. 118.

* `duel S v₁ v₂`: two bidders with signals `x` and `y` in `[0, ω]`, drawn from any joint
  distribution, and values `v₁(x, y)` and `v₂(x, y)`; the higher bid wins and pays the lower one.
  Ties are broken at random, and a negative bid means staying out.
* `duel_noRegret`: a test for ex post equilibria.
* `duel_undominated_iff`: a strategy with nonnegative bids is undominated, in the sense of
  Appendix F, if and only if at every signal the bid lies between the lowest and the highest value
  that the object can have given this signal.
* `claim_8_2_symmetric`: `β^II(x) = v₁(x, x)` is an ex post equilibrium of the symmetric auction.
* `claim_8_2_never_drops`, `claim_8_2_never_drops_dominated`: the equilibrium in which bidder 1
  never drops out, and why it uses a dominated strategy.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The signals in `[0, ω]`. -/
abbrev Sig (ω : ℝ) : Type := Set.Icc (0 : ℝ) ω

/-- The lowest signal. -/
def sigLow {ω : ℝ} (hω : 0 ≤ ω) : Sig ω := ⟨0, le_rfl, hω⟩

/-- The highest signal. -/
def sigTop {ω : ℝ} (hω : 0 ≤ ω) : Sig ω := ⟨ω, hω, le_rfl⟩

theorem sigLow_le {ω : ℝ} (hω : 0 ≤ ω) (x : Sig ω) : sigLow hω ≤ x := x.2.1

theorem le_sigTop {ω : ℝ} (hω : 0 ≤ ω) (x : Sig ω) : x ≤ sigTop hω := x.2.2

/-- The profit in a second-price auction from the bid `b` against the bid `p`, if the object is
worth `V`. -/
noncomputable def duelProfit (b p V : ℝ) : ℝ := winShare b p * (V - max 0 p)

/-- **The second-price auction with two bidders** (Krishna, p. 118): bidder 1 has the signal `x`
and the value `v₁(x, y)`, and bidder 2 the signal `y` and the value `v₂(x, y)`. -/
noncomputable def duel {ω : ℝ} (S : SignalStructure fun _ : Fin 2 => Sig ω)
    (v₁ v₂ : Sig ω → Sig ω → ℝ) : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => Sig ω) where
  signals := S
  payoff i b x := (secondPrice (Fin 2) 0).payoff b i (![v₁ (x 0) (x 1), v₂ (x 0) (x 1)] i)

theorem secondPrice_two_payoff (b : Fin 2 → ℝ) (i : Fin 2) (V : ℝ) :
    (secondPrice (Fin 2) 0).payoff b i V = duelProfit (b i) (b i.rev) V := by
  rw [secondPrice_payoff, winProb_eq_winShare, highestRival_fin_two, sub_zero, sub_zero, duelProfit]

theorem duelProfit_neg {b : ℝ} (hb : b < 0) (p V : ℝ) : duelProfit b p V = 0 := by
  rw [duelProfit, winShare_of_neg hb, zero_mul]

theorem duelProfit_win {b p : ℝ} (hb : 0 ≤ b) (h : p < b) (V : ℝ) :
    duelProfit b p V = V - max 0 p := by rw [duelProfit, winShare_of_lt hb h, one_mul]

theorem duelProfit_lose {b p : ℝ} (h : b < p) (V : ℝ) : duelProfit b p V = 0 := by
  rw [duelProfit, winShare_of_gt h, zero_mul]

theorem duelProfit_tie {b : ℝ} (hb : 0 ≤ b) (V : ℝ) : duelProfit b b V = (V - b) / 2 := by
  rw [duelProfit, winShare_self hb, max_eq_right hb]; ring

/-- No bid yields more than the value less the price, or zero. -/
theorem duelProfit_le (b p V : ℝ) : duelProfit b p V ≤ max 0 (V - max 0 p) := by
  obtain ⟨h0, h1⟩ := winShare_mem b p
  rcases le_total 0 (V - max 0 p) with h | h
  · exact (mul_le_of_le_one_left h h1).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (le_max_left _ _)

/-- The bid `V` is optimal when the object is worth `V ≥ 0`. -/
theorem duelProfit_value {p V : ℝ} (hV : 0 ≤ V) : duelProfit V p V = max 0 (V - max 0 p) := by
  rcases lt_trichotomy p V with h | rfl | h
  · rw [duelProfit_win hV h, max_eq_right (sub_nonneg.2 (max_le hV h.le))]
  · rw [duelProfit_tie hV, max_eq_right hV]; simp
  · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (h.le.trans (le_max_right _ _)))]

variable {ω : ℝ} {S : SignalStructure fun _ : Fin 2 => Sig ω} {v₁ v₂ : Sig ω → Sig ω → ℝ}

theorem duel_payoff_one (b : Fin 2 → ℝ) (x : Fin 2 → Sig ω) :
    (duel S v₁ v₂).payoff 0 b x = duelProfit (b 0) (b 1) (v₁ (x 0) (x 1)) :=
  secondPrice_two_payoff b 0 _

theorem duel_payoff_two (b : Fin 2 → ℝ) (x : Fin 2 → Sig ω) :
    (duel S v₁ v₂).payoff 1 b x = duelProfit (b 1) (b 0) (v₂ (x 0) (x 1)) :=
  secondPrice_two_payoff b 1 _

/-- **A test for ex post equilibria**: with nonnegative bids nobody has regrets if at each pair of
signals the winner's value is at least the price, and the loser's value is at most the winner's
bid. In a tie both values have to equal the common bid. -/
theorem duel_noRegret {β₁ β₂ : Sig ω → ℝ} (h1 : ∀ x, 0 ≤ β₁ x) (h2 : ∀ y, 0 ≤ β₂ y)
    (hw : ∀ x y, β₂ y ≤ β₁ x → β₂ y ≤ v₁ x y ∧ v₂ x y ≤ β₁ x)
    (hl : ∀ x y, β₁ x ≤ β₂ y → β₁ x ≤ v₂ x y ∧ v₁ x y ≤ β₂ y) :
    (duel S v₁ v₂).NoRegret ![β₁, β₂] := by
  intro i x a
  have e0 : playAt (![β₁, β₂] : Fin 2 → Sig ω → ℝ) x 0 = β₁ (x 0) := rfl
  have e1 : playAt (![β₁, β₂] : Fin 2 → Sig ω → ℝ) x 1 = β₂ (x 1) := rfl
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rw [duel_payoff_one, duel_payoff_one, Function.update_self,
      Function.update_of_ne (by decide), e0, e1]
    refine (duelProfit_le _ _ _).trans ?_
    rw [max_eq_right (h2 _)]
    rcases lt_trichotomy (β₂ (x 1)) (β₁ (x 0)) with h | h | h
    · rw [duelProfit_win (h1 _) h, max_eq_right (h2 _),
        max_eq_right (sub_nonneg.2 (hw _ _ h.le).1)]
    · have h3 := (hw _ _ h.le).1
      have h4 := (hl _ _ h.ge).2
      rw [h, duelProfit_tie (h1 _), le_antisymm h4 h3, h]; simp
    · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (hl _ _ h.le).2)]
  · rw [duel_payoff_two, duel_payoff_two, Function.update_self,
      Function.update_of_ne (by decide), e0, e1]
    refine (duelProfit_le _ _ _).trans ?_
    rw [max_eq_right (h1 _)]
    rcases lt_trichotomy (β₁ (x 0)) (β₂ (x 1)) with h | h | h
    · rw [duelProfit_win (h2 _) h, max_eq_right (h1 _),
        max_eq_right (sub_nonneg.2 (hl _ _ h.le).1)]
    · have h3 := (hl _ _ h.le).1
      have h4 := (hw _ _ h.ge).2
      rw [h, duelProfit_tie (h2 _), le_antisymm h4 h3, h]; simp
    · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (hw _ _ h.le).2)]

/-- Interim payoffs exist for bounded measurable values and measurable strategies. -/
theorem duel_interimIntegrable {C : ℝ} (hm1 : Measurable fun p : Sig ω × Sig ω => v₁ p.1 p.2)
    (hm2 : Measurable fun p : Sig ω × Sig ω => v₂ p.1 p.2) (hC1 : ∀ x y, |v₁ x y| ≤ C)
    (hC2 : ∀ x y, |v₂ x y| ≤ C) {β₁ β₂ : Sig ω → ℝ} (h1 : Measurable β₁) (h2 : Measurable β₂)
    {B : ℝ} (hB1 : ∀ x, |β₁ x| ≤ B) (hB2 : ∀ x, |β₂ x| ≤ B) :
    (duel S v₁ v₂).InterimIntegrable ![β₁, β₂] := by
  intro i t a
  have := ((duel S v₁ v₂).post_spec i).markov
  have hp : Measurable fun x : Fin 2 → Sig ω => (x 0, x 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hsh : Measurable fun q : ℝ × ℝ => winShare a q.1 * (q.2 - max 0 q.1) :=
    ((measurable_winShare a).comp measurable_fst).mul
      (measurable_snd.sub (measurable_const.max measurable_fst))
  have hbd : ∀ p V : ℝ, |p| ≤ B → |V| ≤ C → ‖duelProfit a p V‖ ≤ C + B := fun p V hp hV => by
    obtain ⟨h0, h3⟩ := winShare_mem a p
    rw [duelProfit, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    have h5 : |max 0 p| ≤ |p| := by
      rcases le_total 0 p with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, abs_zero]; exact abs_nonneg p
    have h6 : |V - max 0 p| ≤ C + B := (abs_sub _ _).trans (add_le_add hV (h5.trans hp))
    calc _ ≤ 1 * |V - max 0 p| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h6
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · have e : (duel S v₁ v₂).devPayoff ![β₁, β₂] 0 a =
        fun x => duelProfit a (β₂ (x 1)) (v₁ (x 0) (x 1)) := by
      funext x
      rw [IncompleteGame.devPayoff, duel_payoff_one, Function.update_self,
        Function.update_of_ne (by decide)]
      rfl
    rw [e]
    exact (integrable_const (C + B)).mono'
      (hsh.comp ((h2.comp (measurable_pi_apply 1)).prodMk (hm1.comp hp))).aestronglyMeasurable
      (.of_forall fun x => hbd _ _ (hB2 _) (hC1 _ _))
  · have e : (duel S v₁ v₂).devPayoff ![β₁, β₂] 1 a =
        fun x => duelProfit a (β₁ (x 0)) (v₂ (x 0) (x 1)) := by
      funext x
      rw [IncompleteGame.devPayoff, duel_payoff_two, Function.update_self,
        Function.update_of_ne (by decide)]
      rfl
    rw [e]
    exact (integrable_const (C + B)).mono'
      (hsh.comp ((h1.comp (measurable_pi_apply 0)).prodMk (hm2.comp hp))).aestronglyMeasurable
      (.of_forall fun x => hbd _ _ (hB1 _) (hC2 _ _))

/-! ### Dominated strategies -/

/-- If the object is never worth more than `h`, the bid `h` is at least as good as any higher bid,
and strictly better against bids in between. -/
theorem duelProfit_cap {h b p V : ℝ} (h0 : 0 ≤ h) (hb : h < b) (hV : V ≤ h) :
    duelProfit b p V ≤ duelProfit h p V ∧
      (h < p → p < b → duelProfit b p V < duelProfit h p V) := by
  have hb0 := h0.trans hb.le
  constructor
  · rcases lt_trichotomy p h with hp | rfl | hp
    · rw [duelProfit_win h0 hp, duelProfit_win hb0 (hp.trans hb)]
    · rw [duelProfit_win hb0 hb, duelProfit_tie h0, max_eq_right h0]; linarith
    · rw [duelProfit_lose hp]
      refine mul_nonpos_of_nonneg_of_nonpos (winShare_mem _ _).1 ?_
      have := le_max_right 0 p
      linarith
  · intro hp hpb
    rw [duelProfit_lose hp, duelProfit_win hb0 hpb, max_eq_right (h0.trans hp.le)]
    linarith

/-- If the object is always worth at least `l`, the bid `l` is at least as good as any lower bid,
and strictly better against bids in between. -/
theorem duelProfit_floor {l b p V : ℝ} (h0 : 0 ≤ b) (hb : b < l) (hV : l ≤ V) :
    duelProfit b p V ≤ duelProfit l p V ∧
      (b < p → p < l → duelProfit b p V < duelProfit l p V) := by
  have hl0 := h0.trans hb.le
  constructor
  · rcases lt_trichotomy p b with hp | rfl | hp
    · rw [duelProfit_win h0 hp, duelProfit_win hl0 (hp.trans hb)]
    · rw [duelProfit_win hl0 hb, duelProfit_tie h0, max_eq_right h0]; linarith
    · rw [duelProfit_lose hp]
      rcases lt_trichotomy p l with hp' | rfl | hp'
      · rw [duelProfit_win hl0 hp', max_eq_right (h0.trans hp.le)]; linarith
      · rw [duelProfit_tie hl0]; linarith
      · rw [duelProfit_lose hp']
  · intro hp hpl
    rw [duelProfit_lose hp, duelProfit_win hl0 hpl, max_eq_right (h0.trans hp.le)]
    linarith

/-- A bid between the lowest value `l` and the highest value `h` cannot be improved upon against
all rival bids, whatever the value turns out to be. -/
theorem duelProfit_between {l h b b' : ℝ} (hl : 0 ≤ l) (h1 : l ≤ b) (h2 : b ≤ h) (hne : b' ≠ b)
    (hall : ∀ p, duelProfit b p l ≤ duelProfit b' p l ∧ duelProfit b p h ≤ duelProfit b' p h) :
    ∀ p V, duelProfit b' p V ≤ duelProfit b p V ∨ V < 0 ∨ h < V := by
  have hb0 := hl.trans h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hb0.eq_or_lt with h0 | h0
    · -- the bid zero
      intro p V
      by_cases hV : V < 0
      · exact Or.inr (Or.inl hV)
      left
      rw [duelProfit_neg (by rw [h0]; exact hlt)]
      rw [← h0]
      rcases lt_trichotomy p 0 with hp | rfl | hp
      · rw [duelProfit_win le_rfl hp, max_eq_left hp.le]; linarith
      · rw [duelProfit_tie le_rfl]; linarith
      · rw [duelProfit_lose hp]
    · exfalso
      obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt h0 hlt)
      have h3 := (hall p).2
      rw [duelProfit_win hb0 hp2, duelProfit_lose ((le_max_right _ _).trans_lt hp1),
        max_eq_right ((le_max_left _ _).trans hp1.le)] at h3
      linarith
  · exfalso
    obtain ⟨p, hp1, hp2⟩ := exists_between hgt
    have h3 := (hall p).1
    rw [duelProfit_lose hp1, duelProfit_win (hb0.trans hgt.le) hp2,
      max_eq_right (hb0.trans hp1.le)] at h3
    linarith

/-- **Undominated bids of bidder 1** (Krishna, pp. 118-119). A strategy with nonnegative bids is
undominated if and only if `v₁(x, 0) ≤ β₁(x) ≤ v₁(x, ω)` for all `x`. -/
theorem duel_undominated_iff (hω : 0 ≤ ω) (h0 : ∀ x y, 0 ≤ v₁ x y) (hm : ∀ x, Monotone (v₁ x))
    {β : Sig ω → ℝ} (hβ : ∀ x, 0 ≤ β x) :
    (duel S v₁ v₂).IsUndominated 0 β ↔
      ∀ x, v₁ x (sigLow hω) ≤ β x ∧ β x ≤ v₁ x (sigTop hω) := by
  classical
  have key : ∀ (a : Fin 2 → ℝ) (b : ℝ) (x : Fin 2 → Sig ω),
      (duel S v₁ v₂).payoff 0 (Function.update a 0 b) x =
        duelProfit b (a 1) (v₁ (x 0) (x 1)) := fun a b x => by
    rw [duel_payoff_one, Function.update_self, Function.update_of_ne (by decide)]
  constructor
  · intro h x
    by_contra hc
    refine h ?_
    have hcase : v₁ x (sigTop hω) < β x ∨ β x < v₁ x (sigLow hω) := by
      by_contra hc'
      push Not at hc'
      exact hc ⟨hc'.2, hc'.1⟩
    rcases hcase with hx | hx
    · refine ⟨Function.update β x (v₁ x (sigTop hω)), fun z a => ?_, ?_⟩
      · rw [key, key]
        by_cases hz : z 0 = x
        · rw [hz, Function.update_self]
          exact (duelProfit_cap (h0 _ _) hx (hm x (le_sigTop hω _))).1
        · rw [Function.update_of_ne hz]
      · obtain ⟨p, hp1, hp2⟩ := exists_between hx
        refine ⟨fun _ => x, fun _ => p, ?_⟩
        rw [key, key, Function.update_self]
        exact (duelProfit_cap (h0 _ _) hx (hm x (le_sigTop hω _))).2 hp1 hp2
    · refine ⟨Function.update β x (v₁ x (sigLow hω)), fun z a => ?_, ?_⟩
      · rw [key, key]
        by_cases hz : z 0 = x
        · rw [hz, Function.update_self]
          exact (duelProfit_floor (hβ _) hx (hm x (sigLow_le hω _))).1
        · rw [Function.update_of_ne hz]
      · obtain ⟨p, hp1, hp2⟩ := exists_between hx
        refine ⟨fun _ => x, fun _ => p, ?_⟩
        rw [key, key, Function.update_self]
        exact (duelProfit_floor (hβ _) hx (hm x (sigLow_le hω _))).2 hp1 hp2
  · rintro h ⟨α, h1, z, a, hlt⟩
    rw [key, key] at hlt
    have hne : α (z 0) ≠ β (z 0) := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
    have h3 := duelProfit_between (h0 _ _) (h (z 0)).1 (h (z 0)).2 hne (fun p => by
      have e1 := h1 ![z 0, sigLow hω] fun _ => p
      have e2 := h1 ![z 0, sigTop hω] fun _ => p
      rw [key, key] at e1 e2
      exact ⟨e1, e2⟩) (a 1) (v₁ (z 0) (z 1))
    rcases h3 with h3 | h3 | h3
    · exact absurd h3 (not_le.2 hlt)
    · exact absurd h3 (not_lt.2 (h0 _ _))
    · exact absurd h3 (not_lt.2 (hm _ (le_sigTop hω _)))

/-- **Undominated bids of bidder 2**: `v₂(0, y) ≤ β₂(y) ≤ v₂(ω, y)` for all `y`. -/
theorem duel_undominated_iff_two (hω : 0 ≤ ω) (h0 : ∀ x y, 0 ≤ v₂ x y)
    (hm : ∀ y, Monotone fun x => v₂ x y) {β : Sig ω → ℝ} (hβ : ∀ x, 0 ≤ β x) :
    (duel S v₁ v₂).IsUndominated 1 β ↔
      ∀ y, v₂ (sigLow hω) y ≤ β y ∧ β y ≤ v₂ (sigTop hω) y := by
  rw [← duel_undominated_iff (S := S) (v₁ := fun y x => v₂ x y) (v₂ := fun y x => v₂ x y) hω
    (fun x y => h0 y x) hm hβ]
  have key1 : ∀ (a : Fin 2 → ℝ) (b : ℝ) (x : Fin 2 → Sig ω),
      (duel S v₁ v₂).payoff 1 (Function.update a 1 b) x =
        duelProfit b (a 0) (v₂ (x 0) (x 1)) := fun a b x => by
    rw [duel_payoff_two, Function.update_self, Function.update_of_ne (by decide)]
  have key0 : ∀ (a : Fin 2 → ℝ) (b : ℝ) (x : Fin 2 → Sig ω),
      (duel S (fun y x => v₂ x y) fun y x => v₂ x y).payoff 0 (Function.update a 0 b) x =
        duelProfit b (a 1) (v₂ (x 1) (x 0)) := fun a b x => by
    rw [duel_payoff_one, Function.update_self, Function.update_of_ne (by decide)]
  refine not_congr (exists_congr fun α => ?_)
  unfold IncompleteGame.Dominates
  simp only [key0, key1]
  constructor
  · rintro ⟨h1, x, a, h2⟩
    exact ⟨fun x a => h1 ![x 1, x 0] ![a 1, a 0], ![x 1, x 0], ![a 1, a 0], h2⟩
  · rintro ⟨h1, x, a, h2⟩
    exact ⟨fun x a => h1 ![x 1, x 0] ![a 1, a 0], ![x 1, x 0], ![a 1, a 0], h2⟩

/-! ### The symmetric equilibrium, and the equilibrium in which one bidder never drops out -/

/-- **The symmetric equilibrium** (Krishna, p. 118). In a symmetric situation,
`v₂(x, y) = v₁(y, x)`, the bids `β^II(x) = v₁(x, x)` form an equilibrium without regret, for any
distribution of the signals, if values are nondecreasing in both signals. -/
theorem claim_8_2_symmetric {v : Sig ω → Sig ω → ℝ} (h0 : ∀ x y, 0 ≤ v x y)
    (hm : ∀ x x' y y', x ≤ x' → y ≤ y' → v x y ≤ v x' y')
    (hs : StrictMono fun x => v x x) :
    (duel S v fun x y => v y x).NoRegret ![fun x => v x x, fun y => v y y] := by
  refine duel_noRegret (fun x => h0 x x) (fun y => h0 y y) (fun x y h => ?_) fun x y h => ?_
  · have hyx := hs.le_iff_le.1 h
    exact ⟨hm _ _ _ _ hyx le_rfl, hm _ _ _ _ hyx le_rfl⟩
  · have hxy := hs.le_iff_le.1 h
    exact ⟨hm _ _ _ _ hxy le_rfl, hm _ _ _ _ hxy le_rfl⟩

/-- **An equilibrium in which bidder 1 never drops out** (Krishna, p. 118): if values lie in
`[0, 1]`, bidder 1 bids `1` whatever his signal, and bidder 2 bids `0`, then nobody has regrets,
whatever the distribution of the signals; and this is a Bayesian-Nash equilibrium. -/
theorem claim_8_2_never_drops (h1 : ∀ x y, v₁ x y ∈ Set.Icc (0 : ℝ) 1)
    (h2 : ∀ x y, v₂ x y ∈ Set.Icc (0 : ℝ) 1)
    (hm1 : Measurable fun p : Sig ω × Sig ω => v₁ p.1 p.2)
    (hm2 : Measurable fun p : Sig ω × Sig ω => v₂ p.1 p.2) :
    (duel S v₁ v₂).IsExPost ![fun _ => 1, fun _ => 0] := by
  have hC : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → |t| ≤ 1 := fun h => by
    rw [abs_of_nonneg h.1]; exact h.2
  refine (duel_noRegret (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun x y _ => ⟨(h1 x y).1, (h2 x y).2⟩) fun x y h => absurd h (by norm_num)).isExPost
    (duel_interimIntegrable hm1 hm2 (fun x y => hC (h1 x y)) (fun x y => hC (h2 x y))
      measurable_const measurable_const (B := 1) (by simp) (by simp))

/-- **Staying in beyond `v₁(x, 1)` is dominated** (Krishna, p. 118). If the strategy `β` of
bidder 1 bids more than `v₁(x, ω)`, the highest possible value given `x`, at some signal `x`, then
it is dominated. This does not require that `x` is less than the highest signal. -/
theorem claim_8_2_dominated (hω : 0 ≤ ω) (h0 : ∀ x y, 0 ≤ v₁ x y) (hm : ∀ x, Monotone (v₁ x))
    {β : Sig ω → ℝ} (hβ : ∀ x, 0 ≤ β x) {x : Sig ω} (hx : v₁ x (sigTop hω) < β x) :
    ∃ α, (duel S v₁ v₂).Dominates 0 α β := by
  by_contra h
  exact absurd (((duel_undominated_iff hω h0 hm hβ).1 h) x).2 (not_le.2 hx)

/-- **The equilibrium in which bidder 1 never drops out uses a dominated strategy** (Krishna,
p. 118), if the object is worth less than `1` to him for some signal `x`, whatever the signal of
bidder 2. This holds for all `x < ω` if `v₁(ω, ω) = 1` and `v₁` is strictly increasing in `x`. -/
theorem claim_8_2_never_drops_dominated (hω : 0 < ω) (h0 : ∀ x y, 0 ≤ v₁ x y)
    (hm : ∀ x, Monotone (v₁ x)) (hs : StrictMono fun x => v₁ x (sigTop hω.le))
    (h1 : v₁ (sigTop hω.le) (sigTop hω.le) = 1) :
    (∀ x, x < sigTop hω.le → v₁ x (sigTop hω.le) < 1) ∧
      ∃ α, (duel S v₁ v₂).Dominates 0 α fun _ => 1 := by
  have h2 : ∀ x, x < sigTop hω.le → v₁ x (sigTop hω.le) < 1 := fun x hx => h1 ▸ hs hx
  exact ⟨h2, claim_8_2_dominated hω.le h0 hm (fun _ => zero_le_one) (h2 (sigLow hω.le) hω)⟩

end Krishna.Asymmetries
