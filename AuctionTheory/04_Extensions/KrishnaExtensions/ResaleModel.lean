/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricRegularity

/-!
# A first-price auction followed by resale

Krishna, *Auction Theory*, §4.4 (pp. 54-55). Two bidders with independent private values on
`[0, ω]` take part in a first-price auction. Both bids are announced. Then one of the parties makes
a take-it-or-leave-it offer to the other: either the winner offers to sell the object
(`IsSellerOfferEq`), or the loser offers to buy it (`IsBuyerOfferEq`).

A strategy of bidder `i` (`ResaleProfile`) consists of a bid for every value, of a price for every
value and every pair of announced bids, which he offers when it is his turn to make an offer, and
of a rule for accepting offers, which may randomize. Prices are between `0` and `ω`. Not to make an
offer is the same as making one that is rejected, so that it is not modelled separately.

An equilibrium requires that

* offers are accepted if this is strictly profitable, and rejected if it is strictly unprofitable;
  nothing is required of an indifferent bidder;
* at every value, the bid of a bidder together with his plan of offers (a price for every bid of the
  rival) is optimal against all other bids and plans.

These conditions hold in every perfect Bayesian equilibrium, whatever the beliefs after unexpected
bids: see `KrishnaExtensions.ResaleSequential`. Hence what is shown for all equilibria
here holds for those.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Strategies, payoffs and equilibrium -/

/-- Strategies in a first-price auction followed by resale. `offer i x b c` is the price that bidder
`i` with value `x` offers after having bid `b` against the rival's bid `c`, and `accept i x b c p`
is the probability that he then accepts the price `p`. -/
structure ResaleProfile where
  bid : Fin 2 → ℝ → ℝ
  offer : Fin 2 → ℝ → ℝ → ℝ → ℝ
  accept : Fin 2 → ℝ → ℝ → ℝ → ℝ → ℝ

/-- The strategies are measurable, the bids are nonnegative, the prices are in `[0, w]` and the
probabilities in `[0, 1]`. -/
structure ResaleProfile.IsAdmissible (s : ResaleProfile) (w : ℝ) : Prop where
  bid_meas : ∀ i, Measurable (s.bid i)
  offer_meas : ∀ i, Measurable fun z : ℝ × ℝ × ℝ => s.offer i z.1 z.2.1 z.2.2
  accept_meas : ∀ i, Measurable fun z : ℝ × ℝ × ℝ × ℝ => s.accept i z.1 z.2.1 z.2.2.1 z.2.2.2
  bid_nonneg : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ s.bid i x
  offer_mem : ∀ i x b c, s.offer i x b c ∈ Set.Icc 0 w
  accept_mem : ∀ i x b c p, s.accept i x b c p ∈ Set.Icc (0 : ℝ) 1

/-- If the winner makes the offer, the loser accepts prices below his value and rejects prices above
it. -/
def ResaleProfile.BuyerRational (s : ResaleProfile) : Prop :=
  ∀ i x b c p, (p < x → s.accept i x b c p = 1) ∧ (x < p → s.accept i x b c p = 0)

/-- If the loser makes the offer, the winner accepts prices above his value and rejects prices below
it. -/
def ResaleProfile.OwnerRational (s : ResaleProfile) : Prop :=
  ∀ i x b c p, (x < p → s.accept i x b c p = 1) ∧ (p < x → s.accept i x b c p = 0)

/-- The payoff of bidder `i` with value `x` who bids `b` and, if he wins, offers to sell at the
price `q(c)` after the rival's bid `c`, when the rival's value is `t`. If he wins, he gets the price
if it is accepted and the value of the object otherwise, and pays his bid. If he loses, he can
accept the rival's offer. -/
noncomputable def sellerIntegrand (s : ResaleProfile) (i j : Fin 2) (x b : ℝ) (q : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  pairWin 0 b (s.bid j t) *
      (s.accept j t (s.bid j t) b (q (s.bid j t)) * q (s.bid j t) +
        (1 - s.accept j t (s.bid j t) b (q (s.bid j t))) * x - b) +
    pairWin 0 (s.bid j t) b *
      (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * (x - s.offer j t (s.bid j t) b))

/-- The payoff of bidder `i` with value `x` who bids `b` and, if he loses, offers to buy at the
price `q(c)` after the rival's bid `c`, when the rival's value is `t`. -/
noncomputable def buyerIntegrand (s : ResaleProfile) (i j : Fin 2) (x b : ℝ) (q : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  pairWin 0 b (s.bid j t) *
      (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * s.offer j t (s.bid j t) b +
        (1 - s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b)) * x - b) +
    pairWin 0 (s.bid j t) b *
      (s.accept j t (s.bid j t) b (q (s.bid j t)) * (x - q (s.bid j t)))

/-- The expected payoff over the rival's value when the winner makes the offer. -/
noncomputable def sellerPayoff (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (x b : ℝ)
    (q : ℝ → ℝ) : ℝ := ∫ t, sellerIntegrand s i j x b q t ∂E.law

/-- The expected payoff over the rival's value when the loser makes the offer. -/
noncomputable def buyerPayoff (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (x b : ℝ)
    (q : ℝ → ℝ) : ℝ := ∫ t, buyerIntegrand s i j x b q t ∂E.law

/-- **An equilibrium of the first-price auction followed by a take-it-or-leave-it offer of the
winner** (Krishna, p. 55): offers are accepted rationally, and at every value the bid and the plan
of offers are optimal against all bids and all plans. -/
def IsSellerOfferEq (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) : Prop :=
  s.BuyerRational ∧ ∀ i j, j ≠ i → ∀ x ∈ Set.Icc 0 w, ∀ b, ∀ q : ℝ → ℝ, Measurable q →
    (∀ c, q c ∈ Set.Icc 0 w) →
      sellerPayoff (D j) s i j x b q ≤
        sellerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- **An equilibrium of the first-price auction followed by a take-it-or-leave-it offer of the
loser** (Krishna, pp. 55, 57). -/
def IsBuyerOfferEq (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) : Prop :=
  s.OwnerRational ∧ ∀ i j, j ≠ i → ∀ x ∈ Set.Icc 0 w, ∀ b, ∀ q : ℝ → ℝ, Measurable q →
    (∀ c, q c ∈ Set.Icc 0 w) →
      buyerPayoff (D j) s i j x b q ≤
        buyerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- The probability that bidder `i` with value `x` owns the object in the end if his rival has the
value `t`, when the winner makes the offer. -/
noncomputable def sellerOwner (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) : ℝ :=
  pairWin 0 (s.bid i x) (s.bid j t) *
      (1 - s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))) +
    pairWin 0 (s.bid j t) (s.bid i x) *
      s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))

/-- The probability that bidder `i` with value `x` owns the object in the end if his rival has the
value `t`, when the loser makes the offer. -/
noncomputable def buyerOwner (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) : ℝ :=
  pairWin 0 (s.bid i x) (s.bid j t) *
      (1 - s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))) +
    pairWin 0 (s.bid j t) (s.bid i x) *
      s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))

/-- The outcome is **efficient** if almost surely the object is sold, and ends up with a bidder who
values it the most. Here `own i j x t` is the probability that bidder `i` owns the object in the end
if his value is `x` and that of his rival `j` is `t`. -/
def IsResaleEfficient (D : Fin 2 → ValueDist) (s : ResaleProfile)
    (own : Fin 2 → Fin 2 → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(@Measure.pi (Fin 2) (fun _ => ℝ) _ _ fun i => (D i).law),
    (∃ i, 0 ≤ s.bid i (x i)) ∧ ∀ i j, j ≠ i → 0 < own i j (x i) (x j) → x j ≤ x i

/-! ### Winning probabilities -/

theorem pairWin_add_of_nonneg {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    pairWin 0 c b = 1 - pairWin 0 b c := by linarith [pairWin_add hb hc]

theorem half_le_pairWin {b c : ℝ} (hb : 0 ≤ b) (hcb : c ≤ b) : 1 / 2 ≤ pairWin 0 b c := by
  rcases hcb.eq_or_lt with h | h
  · rw [h, pairWin_self hb]
  · rw [pairWin_of_gt hb h]; norm_num

theorem pairWin_pos_iff {b c : ℝ} (hb : 0 ≤ b) : 0 < pairWin 0 b c ↔ c ≤ b := by
  constructor
  · intro h
    by_contra! hn
    rw [pairWin_of_lt hn] at h
    exact lt_irrefl _ h
  · intro h
    linarith [half_le_pairWin hb h]

/-! ### Pools of values that make the same bid -/

/-- The lower end of the values in `[0, w]` that bid at least `b` according to `g`. -/
noncomputable def poolBot (g : ℝ → ℝ) (w b : ℝ) : ℝ :=
  sSup {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ g t < b)}

/-- The upper end of the values in `[0, w]` that bid at most `b` according to `g`. -/
noncomputable def poolTop (g : ℝ → ℝ) (w b : ℝ) : ℝ :=
  sInf {t | t ∈ Set.Icc 0 w ∧ (t = w ∨ b < g t)}

variable {g : ℝ → ℝ} {w : ℝ}

theorem poolBot_mem (hw : 0 ≤ w) (b : ℝ) : poolBot g w b ∈ Set.Icc 0 w :=
  ⟨le_csSup ⟨w, fun _ ht => ht.1.2⟩ ⟨⟨le_rfl, hw⟩, Or.inl rfl⟩,
    csSup_le ⟨0, ⟨le_rfl, hw⟩, Or.inl rfl⟩ fun _ ht => ht.1.2⟩

theorem poolTop_mem (hw : 0 ≤ w) (b : ℝ) : poolTop g w b ∈ Set.Icc 0 w :=
  ⟨le_csInf ⟨w, ⟨hw, le_rfl⟩, Or.inl rfl⟩ fun _ ht => ht.1.1,
    csInf_le ⟨0, fun _ ht => ht.1.1⟩ ⟨⟨hw, le_rfl⟩, Or.inl rfl⟩⟩

theorem poolBot_mono (hw : 0 ≤ w) : Monotone (poolBot g w) := fun _ _ hab =>
  csSup_le_csSup ⟨w, fun _ ht => ht.1.2⟩ ⟨0, ⟨le_rfl, hw⟩, Or.inl rfl⟩
    fun _ ht => ⟨ht.1, ht.2.imp id fun h => h.trans_le hab⟩

theorem poolTop_mono (hw : 0 ≤ w) : Monotone (poolTop g w) := fun _ _ hab =>
  csInf_le_csInf ⟨0, fun _ ht => ht.1.1⟩ ⟨w, ⟨hw, le_rfl⟩, Or.inl rfl⟩
    fun _ ht => ⟨ht.1, ht.2.imp id fun h => hab.trans_lt h⟩

/-- A value is not below the lower end of its pool. -/
theorem poolBot_le (hg : MonotoneOn g (Set.Icc 0 w)) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    poolBot g w (g x) ≤ x := by
  refine csSup_le ⟨0, ⟨le_rfl, hx.1.trans hx.2⟩, Or.inl rfl⟩ fun t ht => ?_
  rcases ht.2 with h | h
  · rw [h]; exact hx.1
  · by_contra! hn
    exact absurd (hg hx ht.1 hn.le) (not_le.2 h)

/-- A value is not above the upper end of its pool. -/
theorem le_poolTop (hg : MonotoneOn g (Set.Icc 0 w)) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    x ≤ poolTop g w (g x) := by
  refine le_csInf ⟨w, ⟨hx.1.trans hx.2, le_rfl⟩, Or.inl rfl⟩ fun t ht => ?_
  rcases ht.2 with h | h
  · rw [h]; exact hx.2
  · by_contra! hn
    exact absurd (hg ht.1 hx hn.le) (not_le.2 h)

/-- The values between the lower end of the pool of `x` and `x` make the same bid. -/
theorem eq_of_poolBot_lt (hg : MonotoneOn g (Set.Icc 0 w)) {x t : ℝ} (hx : x ∈ Set.Icc 0 w)
    (h1 : poolBot g w (g x) < t) (h2 : t ≤ x) : g t = g x := by
  have ht : t ∈ Set.Icc 0 w :=
    ⟨(poolBot_mem (hx.1.trans hx.2) _).1.trans h1.le, h2.trans hx.2⟩
  refine le_antisymm (hg ht hx h2) ?_
  by_contra! hn
  have hbdd : BddAbove {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ g t < g x)} := ⟨w, fun _ ht => ht.1.2⟩
  exact absurd (le_csSup hbdd ⟨ht, Or.inr hn⟩) (not_le.2 h1)

/-- The values between `x` and the upper end of the pool of `x` make the same bid. -/
theorem eq_of_lt_poolTop (hg : MonotoneOn g (Set.Icc 0 w)) {x t : ℝ} (hx : x ∈ Set.Icc 0 w)
    (h1 : t < poolTop g w (g x)) (h2 : x ≤ t) : g t = g x := by
  have ht : t ∈ Set.Icc 0 w :=
    ⟨hx.1.trans h2, h1.le.trans (poolTop_mem (hx.1.trans hx.2) _).2⟩
  refine le_antisymm ?_ (hg hx ht h2)
  by_contra! hn
  have hbdd : BddBelow {t | t ∈ Set.Icc 0 w ∧ (t = w ∨ g x < g t)} := ⟨0, fun _ ht => ht.1.1⟩
  exact absurd (csInf_le hbdd ⟨ht, Or.inr hn⟩) (not_le.2 h1)

/-! ### Integrability -/

variable {s : ResaleProfile}

theorem sellerIntegrand_measurable (hs : s.IsAdmissible w) (i j : Fin 2) (x b : ℝ) {q : ℝ → ℝ}
    (hq : Measurable q) : Measurable (sellerIntegrand s i j x b q) := by
  have hb := hs.bid_meas j
  have h1 : Measurable fun t => pairWin 0 b (s.bid j t) :=
    (measurable_pairWin 0).comp (measurable_const.prodMk hb)
  have h2 : Measurable fun t => pairWin 0 (s.bid j t) b :=
    (measurable_pairWin 0).comp (hb.prodMk measurable_const)
  have h3 : Measurable fun t => s.accept j t (s.bid j t) b (q (s.bid j t)) :=
    (hs.accept_meas j).comp
      (measurable_id.prodMk (hb.prodMk (measurable_const.prodMk (hq.comp hb))))
  have h4 : Measurable fun t => s.offer j t (s.bid j t) b :=
    (hs.offer_meas j).comp (measurable_id.prodMk (hb.prodMk measurable_const))
  have h5 : Measurable fun t => s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) :=
    (hs.accept_meas i).comp
      (measurable_const.prodMk (measurable_const.prodMk (hb.prodMk h4)))
  unfold sellerIntegrand
  exact (h1.mul (((h3.mul (hq.comp hb)).add ((measurable_const.sub h3).mul
    measurable_const)).sub measurable_const)).add (h2.mul (h5.mul (measurable_const.sub h4)))

theorem buyerIntegrand_measurable (hs : s.IsAdmissible w) (i j : Fin 2) (x b : ℝ) {q : ℝ → ℝ}
    (hq : Measurable q) : Measurable (buyerIntegrand s i j x b q) := by
  have hb := hs.bid_meas j
  have h1 : Measurable fun t => pairWin 0 b (s.bid j t) :=
    (measurable_pairWin 0).comp (measurable_const.prodMk hb)
  have h2 : Measurable fun t => pairWin 0 (s.bid j t) b :=
    (measurable_pairWin 0).comp (hb.prodMk measurable_const)
  have h3 : Measurable fun t => s.accept j t (s.bid j t) b (q (s.bid j t)) :=
    (hs.accept_meas j).comp
      (measurable_id.prodMk (hb.prodMk (measurable_const.prodMk (hq.comp hb))))
  have h4 : Measurable fun t => s.offer j t (s.bid j t) b :=
    (hs.offer_meas j).comp (measurable_id.prodMk (hb.prodMk measurable_const))
  have h5 : Measurable fun t => s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) :=
    (hs.accept_meas i).comp
      (measurable_const.prodMk (measurable_const.prodMk (hb.prodMk h4)))
  unfold buyerIntegrand
  exact (h1.mul (((h5.mul h4).add ((measurable_const.sub h5).mul
    measurable_const)).sub measurable_const)).add (h2.mul (h3.mul (measurable_const.sub
      (hq.comp hb))))

/-- A bound for payoffs of the form `u (a p + (1 - a) x - b) + v (a' (x - p'))`. -/
theorem resale_bound {u v a a' p p' x b : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (ha' : a' ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc 0 w) (hp' : p' ∈ Set.Icc 0 w) (hx : x ∈ Set.Icc 0 w) :
    |u * (a * p + (1 - a) * x - b) + v * (a' * (x - p'))| ≤ 2 * w + |b| := by
  have h1 : |a * p + (1 - a) * x - b| ≤ w + |b| := by
    have h2 : a * p + (1 - a) * x ≤ w := by
      nlinarith [mul_le_mul_of_nonneg_left hp.2 ha.1,
        mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 ha.2)]
    have h3 : 0 ≤ a * p + (1 - a) * x :=
      add_nonneg (mul_nonneg ha.1 hp.1) (mul_nonneg (sub_nonneg.2 ha.2) hx.1)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le b, le_abs_self b]
  have h2 : |x - p'| ≤ w := abs_le.2 ⟨by linarith [hx.1, hp'.2], by linarith [hx.2, hp'.1]⟩
  have h3 : |u * (a * p + (1 - a) * x - b)| ≤ w + |b| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans h1
  have h4 : |v * (a' * (x - p'))| ≤ w := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv.1, abs_of_nonneg ha'.1]
    exact (mul_le_of_le_one_left (mul_nonneg ha'.1 (abs_nonneg _)) hv.2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) ha'.2).trans h2)
  exact (abs_add_le _ _).trans (by linarith)

theorem sellerIntegrand_integrable (hs : s.IsAdmissible w) (E : ValueDist) (i j : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc 0 w) (b : ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w) : Integrable (sellerIntegrand s i j x b q) E.law := by
  have := E.isProbabilityMeasure_law
  refine Integrable.of_bound (sellerIntegrand_measurable hs i j x b hq).aestronglyMeasurable
    (2 * w + |b|) (Eventually.of_forall fun t => ?_)
  exact resale_bound ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩
    ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩ (hs.accept_mem _ _ _ _ _)
    (hs.accept_mem _ _ _ _ _) (hqw _) (hs.offer_mem _ _ _ _) hx

theorem buyerIntegrand_integrable (hs : s.IsAdmissible w) (E : ValueDist) (i j : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc 0 w) (b : ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w) : Integrable (buyerIntegrand s i j x b q) E.law := by
  have := E.isProbabilityMeasure_law
  refine Integrable.of_bound (buyerIntegrand_measurable hs i j x b hq).aestronglyMeasurable
    (2 * w + |b|) (Eventually.of_forall fun t => ?_)
  exact resale_bound ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩
    ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩ (hs.accept_mem _ _ _ _ _)
    (hs.accept_mem _ _ _ _ _) (hs.offer_mem _ _ _ _) (hqw _) hx

/-- A bidder's plan of offers after his bid is measurable. -/
theorem offer_plan_measurable (hs : s.IsAdmissible w) (i : Fin 2) (x b : ℝ) :
    Measurable (s.offer i x b) :=
  (hs.offer_meas i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-! ### Efficiency for almost every pair of values -/

/-- Under efficiency the owner is the bidder with the higher value, for almost every value of the
one bidder and almost every value of the other. -/
theorem resale_efficient_ae {D : Fin 2 → ValueDist} {own : Fin 2 → Fin 2 → ℝ → ℝ → ℝ}
    (h : IsResaleEfficient D s own) {i j : Fin 2} (hij : j ≠ i) :
    ∀ᵐ x ∂(D i).law, ∀ᵐ t ∂(D j).law, (0 < own i j x t → t ≤ x) ∧ (0 < own j i t x → x ≤ t) := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  rcases eq_or_eq_rival i j with rfl | rfl
  · exact absurd rfl hij
  · exact ae_ae_of_ae_pi (μ := fun i => (D i).law) h i fun y hy =>
      ⟨hy.2 i _ hij, hy.2 _ i hij.symm⟩

end Krishna.Extensions
