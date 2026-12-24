/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.LinearExamples
import KrishnaEnglishEfficiency.PrivateBidders
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Problem 9.1 (b): iterated elimination of weakly dominated strategies

Krishna, *Auction Theory*, pp. 143-144. Two bidders have the values `v_1 = (2/3) x_1 + (1/3) x_2`
and `v_2 = (1/3) x_1 + (2/3) x_2`, with signals in `[0, 1]`.

A strategy is a function from signals to nonnegative bids in the second-price auction, or
equivalently the price at which to leave the two-bidder English auction (`twoBidder_payoff`).
`survivors n i` is the set of strategies of bidder `i` left after `n` steps. In every step all
strategies are discarded that are weakly dominated in the reduced game: another remaining strategy
is at least as good at all signals against all remaining strategies of the opponent, and sometimes
better. So the notion does not refer to a distribution of signals.

* `survivors_succ`: after `n + 1` steps exactly the strategies in a strip around the diagonal are
  left. Its width is halved in every step.
* `problem_9_1_b`: bidding one's signal survives all steps, and it is the only strategy to do so.
* `problem_9_1_b_rounds`: no finite number of steps is enough.
-/

namespace Krishna.EnglishEfficiency

/-! ### The payoff -/

/-- The payoff of a bidder with the signal `x` and the bid `b` against an opponent with the signal
`y` and the bid `c`. -/
noncomputable def bidPayoff (x y b c : ℝ) : ℝ :=
  if c < b then 2/3 * x + 1/3 * y - c else if b = c then (2/3 * x + 1/3 * y - c) / 2 else 0

/-- This is the payoff in the second-price auction with the values of Problem 9.1. -/
theorem secondPricePayoff_problem (x b : Fin 2 → ℝ) {i j : Fin 2} (hij : j ≠ i) :
    secondPricePayoff problemValuations x b i = bidPayoff (x i) (x j) (b i) (b j) := by
  have hv : problemValuations.v i x = 2/3 * x i + 1/3 * x j := by
    obtain ⟨h1, h2⟩ := problemValuations_v x
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h1
    · exact h2.trans (add_comm _ _)
    · exact absurd rfl hij
  have hr : rivalBid b i = b j := rivalBid_two (Fintype.card_fin 2) b hij
  have hall : ∀ k : Fin 2, k = i ∨ k = j := fun k => by omega
  unfold secondPricePayoff bidPayoff
  rw [hv, hr]
  rcases lt_trichotomy (b j) (b i) with h | h | h
  · have h1 := highBidders_eq_singleton (b := b) (i := i) (by rw [hr]; exact h)
    have h2 : i ∈ highBidders b := by rw [h1]; exact Finset.mem_singleton_self i
    simp only [h2, h, ↓reduceIte]
    rw [h1, Finset.card_singleton, Nat.cast_one, div_one]
  · have h1 : highBidders b = Finset.univ := by
      refine Finset.eq_univ_iff_forall.2 fun k => mem_highBidders.2 fun l => ?_
      rcases hall k with rfl | rfl <;> rcases hall l with rfl | rfl <;> simp [h]
    have h2 : i ∈ highBidders b := by rw [h1]; exact Finset.mem_univ i
    simp only [h2, h, lt_irrefl, ↓reduceIte]
    rw [h1, Finset.card_univ, Fintype.card_fin, Nat.cast_two]
  · have h2 : i ∉ highBidders b := fun h' => absurd (mem_highBidders.1 h' j) (not_le.2 h)
    simp only [h2, not_lt.2 h.le, h.ne, ↓reduceIte]

/-! ### Elimination -/

/-- The bids at the signals `x` when bidder `i` uses the strategy `f` and his opponent `h`. -/
def bidsOf (x : Fin 2 → Set.Icc (0 : ℝ) 1) (i : Fin 2) (f h : Set.Icc (0 : ℝ) 1 → ℝ) :
    Fin 2 → ℝ := fun k => if k = i then f (x k) else h (x k)

/-- The strategy `f` of bidder `i` is **weakly dominated** in the reduced game in which bidder `k`
may use the strategies in `S k`: some `g ∈ S i` is at least as good at all signals and against all
remaining strategies of the opponent, and better in some case. -/
def IsWeaklyDominated (S : Fin 2 → Set (Set.Icc (0 : ℝ) 1 → ℝ)) (i : Fin 2)
    (f : Set.Icc (0 : ℝ) 1 → ℝ) : Prop :=
  ∃ g ∈ S i,
    (∀ x : Fin 2 → Set.Icc (0 : ℝ) 1, ∀ h ∈ S (i + 1),
      secondPricePayoff problemValuations (fun k => x k) (bidsOf x i f h) i ≤
        secondPricePayoff problemValuations (fun k => x k) (bidsOf x i g h) i) ∧
    ∃ x : Fin 2 → Set.Icc (0 : ℝ) 1, ∃ h ∈ S (i + 1),
      secondPricePayoff problemValuations (fun k => x k) (bidsOf x i f h) i <
        secondPricePayoff problemValuations (fun k => x k) (bidsOf x i g h) i

/-- **Iterated elimination of weakly dominated strategies** (Krishna, p. 144). At the start all
functions from signals to nonnegative bids are allowed. In each step all strategies that are weakly
dominated in the current reduced game are discarded for both bidders. -/
def survivors : ℕ → Fin 2 → Set (Set.Icc (0 : ℝ) 1 → ℝ)
  | 0 => fun _ => {f | ∀ t, 0 ≤ f t}
  | n + 1 => fun i => {f ∈ survivors n i | ¬ IsWeaklyDominated (survivors n) i f}

/-- Weak dominance in terms of `bidPayoff`, when both bidders have the same remaining strategies. -/
theorem isWeaklyDominated_iff {S : Set (Set.Icc (0 : ℝ) 1 → ℝ)} {i : Fin 2}
    {f : Set.Icc (0 : ℝ) 1 → ℝ} : IsWeaklyDominated (fun _ => S) i f ↔ ∃ g ∈ S,
      (∀ x y : Set.Icc (0 : ℝ) 1, ∀ h ∈ S, bidPayoff x y (f x) (h y) ≤ bidPayoff x y (g x) (h y)) ∧
        ∃ x y : Set.Icc (0 : ℝ) 1, ∃ h ∈ S,
          bidPayoff x y (f x) (h y) < bidPayoff x y (g x) (h y) := by
  have hne : i + 1 ≠ i := by revert i; decide
  have key : ∀ (x : Fin 2 → Set.Icc (0 : ℝ) 1) (f h : Set.Icc (0 : ℝ) 1 → ℝ),
      secondPricePayoff problemValuations (fun k => x k) (bidsOf x i f h) i =
        bidPayoff (x i) (x (i + 1)) (f (x i)) (h (x (i + 1))) := by
    intro x f h
    rw [secondPricePayoff_problem _ _ hne]
    simp only [bidsOf, hne, ↓reduceIte]
  simp only [IsWeaklyDominated, key]
  constructor
  · rintro ⟨g, hg, h1, x, h, hh, h2⟩
    refine ⟨g, hg, fun s t h hh => ?_, x i, x (i + 1), h, hh, h2⟩
    have := h1 (fun k => if k = i then s else t) h hh
    simpa [hne] using this
  · rintro ⟨g, hg, h1, s, t, h, hh, h2⟩
    refine ⟨g, hg, fun x h hh => h1 _ _ h hh, fun k => if k = i then s else t, h, hh, ?_⟩
    simpa [hne] using h2

/-- **One step of the elimination.** Suppose the remaining strategies are those with
`R x (f x)` for all signals `x`, where `R` contains the diagonal. Suppose winning at a price
`c ≤ lo x` never hurts a bidder with the signal `x`, while winning at some prices just above `lo x`
may; and that winning at a price `c ≥ hi x` never helps, while winning just below `hi x` may. Then
the step leaves exactly the strategies with `lo ≤ f ≤ hi`. -/
theorem elimination_step {R : Set.Icc (0 : ℝ) 1 → ℝ → Prop} {lo hi : Set.Icc (0 : ℝ) 1 → ℝ}
    (diag : ∀ x : Set.Icc (0 : ℝ) 1, R x x) (hlohi : ∀ x, lo x ≤ hi x)
    (sub : ∀ x b, lo x ≤ b → b ≤ hi x → R x b)
    (low : ∀ x y : Set.Icc (0 : ℝ) 1, ∀ c, R y c → c ≤ lo x → c ≤ 2/3 * (x : ℝ) + 1/3 * y)
    (high : ∀ x y : Set.Icc (0 : ℝ) 1, ∀ c, R y c → hi x ≤ c → 2/3 * (x : ℝ) + 1/3 * y ≤ c)
    (low_strict : ∀ x b, R x b → b < lo x → ∃ c, b < c ∧ c < lo x ∧ ∃ y : Set.Icc (0 : ℝ) 1,
      R y c ∧ c < 2/3 * (x : ℝ) + 1/3 * y)
    (high_strict : ∀ x b, R x b → hi x < b → ∃ c, hi x < c ∧ c < b ∧ ∃ y : Set.Icc (0 : ℝ) 1,
      R y c ∧ 2/3 * (x : ℝ) + 1/3 * y < c)
    (low_sharp : ∀ x b b', R x b' → lo x ≤ b → b < b' → ∃ c, b < c ∧ c < b' ∧
      ∃ y : Set.Icc (0 : ℝ) 1, R y c ∧ 2/3 * (x : ℝ) + 1/3 * y < c)
    (high_sharp : ∀ x b b', R x b' → b ≤ hi x → b' < b → ∃ c, b' < c ∧ c < b ∧
      ∃ y : Set.Icc (0 : ℝ) 1, R y c ∧ c < 2/3 * (x : ℝ) + 1/3 * y) (i : Fin 2) :
    {f | (∀ x, R x (f x)) ∧ ¬ IsWeaklyDominated (fun _ => {f | ∀ x, R x (f x)}) i f} =
      {f | ∀ x, lo x ≤ f x ∧ f x ≤ hi x} := by
  classical
  -- every point of `R` lies on a remaining strategy
  have through : ∀ (y : Set.Icc (0 : ℝ) 1) c, R y c → ∃ h : Set.Icc (0 : ℝ) 1 → ℝ,
      (∀ x, R x (h x)) ∧ h y = c := by
    intro y c hyc
    refine ⟨Function.update (fun t => (t : ℝ)) y c, fun x => ?_, Function.update_self _ _ _⟩
    by_cases h : x = y
    · subst h; rw [Function.update_self]; exact hyc
    · rw [Function.update_of_ne h]; exact diag x
  ext f
  simp only [Set.mem_ofPred_eq, isWeaklyDominated_iff]
  constructor
  · rintro ⟨hfR, hnd⟩
    by_contra hout
    push Not at hout
    refine hnd ⟨fun x => max (lo x) (min (f x) (hi x)), fun x => ?_, fun x y h hh => ?_, ?_⟩
    · exact sub x _ (le_max_left _ _) (max_le (hlohi x) (min_le_right _ _))
    · have h1 := low x y (h y) (hh y)
      have h2 := high x y (h y) (hh y)
      change bidPayoff x y (f x) (h y) ≤ bidPayoff x y (max (lo x) (min (f x) (hi x))) (h y)
      rcases lt_or_ge (f x) (lo x) with hf | hf
      · rw [show max (lo x) (min (f x) (hi x)) = lo x from
          max_eq_left ((min_le_left _ _).trans hf.le)]
        unfold bidPayoff
        split_ifs <;> first | exact le_rfl | (have := h1 (by linarith); linarith)
      · rcases le_or_gt (f x) (hi x) with hf' | hf'
        · rw [min_eq_left hf', max_eq_right hf]
        · rw [min_eq_right hf'.le, max_eq_right (hlohi x)]
          unfold bidPayoff
          split_ifs <;> first | exact le_rfl | (have := h2 (by linarith); linarith)
    · obtain ⟨x, hx⟩ := hout
      rcases lt_or_ge (f x) (lo x) with hf | hf
      · obtain ⟨c, hc1, hc2, y, hyc, hlt⟩ := low_strict x _ (hfR x) hf
        obtain ⟨h, hh, rfl⟩ := through y c hyc
        refine ⟨x, y, h, hh, ?_⟩
        change bidPayoff x y (f x) (h y) < bidPayoff x y (max (lo x) (min (f x) (hi x))) (h y)
        rw [show max (lo x) (min (f x) (hi x)) = lo x from
          max_eq_left ((min_le_left _ _).trans hf.le)]
        simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte]
        linarith
      · obtain ⟨c, hc1, hc2, y, hyc, hlt⟩ := high_strict x _ (hfR x) (hx hf)
        obtain ⟨h, hh, rfl⟩ := through y c hyc
        refine ⟨x, y, h, hh, ?_⟩
        change bidPayoff x y (f x) (h y) < bidPayoff x y (max (lo x) (min (f x) (hi x))) (h y)
        rw [min_eq_right (hx hf).le, max_eq_right (hlohi x)]
        simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte]
        linarith
  · intro hf
    refine ⟨fun x => sub x _ (hf x).1 (hf x).2, ?_⟩
    rintro ⟨g, hg, hle, x, y₀, h₀, -, hlt⟩
    have hne : f x ≠ g x := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne hne with hfg | hfg
    · obtain ⟨c, hc1, hc2, y, hyc, hneg⟩ := low_sharp x _ _ (hg x) (hf x).1 hfg
      obtain ⟨h, hh, rfl⟩ := through y c hyc
      have := hle x y h hh
      simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte] at this
      linarith
    · obtain ⟨c, hc1, hc2, y, hyc, hpos⟩ := high_sharp x _ _ (hg x) (hf x).2 hfg
      obtain ⟨h, hh, rfl⟩ := through y c hyc
      have := hle x y h hh
      simp only [bidPayoff, not_lt.2 hc1.le, hc1.ne, hc2, ↓reduceIte] at this
      linarith

/-! ### The strips -/

/-- The strip around the diagonal with the parameters `d` and `e`: the bid `b` of the signal `x`
satisfies `x - b ≤ d b`, `x - b ≤ e (1 - b)`, `b - x ≤ d (1 - b)` and `b - x ≤ e b`. -/
def Strip (d e : ℝ) (x : Set.Icc (0 : ℝ) 1) (b : ℝ) : Prop :=
  (x - b ≤ d * b ∧ x - b ≤ e * (1 - b)) ∧ b - x ≤ d * (1 - b) ∧ b - x ≤ e * b

/-- The diagonal lies in every strip. -/
theorem strip_diag {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (x : Set.Icc (0 : ℝ) 1) : Strip d e x x := by
  have h1 := x.2.1
  have h2 := sub_nonneg.2 x.2.2
  unfold Strip
  rw [sub_self]
  exact ⟨⟨mul_nonneg hd h1, mul_nonneg he h2⟩, mul_nonneg hd h2, mul_nonneg he h1⟩

/-- Bids in a strip lie between `0` and `1`. -/
theorem Strip.mem {d e : ℝ} (hd : 0 ≤ d) {x : Set.Icc (0 : ℝ) 1} {b : ℝ} (h : Strip d e x b) :
    0 ≤ b ∧ b ≤ 1 := by
  have h1 := x.2.1
  have h2 := x.2.2
  obtain ⟨⟨h3, -⟩, h4, -⟩ := h
  constructor
  · by_contra hb
    rw [not_le] at hb
    nlinarith [mul_nonneg hd (neg_nonneg.2 hb.le)]
  · by_contra hb
    rw [not_le] at hb
    nlinarith [mul_nonneg hd (sub_nonneg.2 hb.le)]

/-- **The first step** leaves the bids between `(2/3) x` and `(2/3) x + 1/3`, the lowest and the
highest possible value. -/
theorem first_step (i : Fin 2) :
    {f : Set.Icc (0 : ℝ) 1 → ℝ | (∀ x, 0 ≤ f x) ∧
      ¬ IsWeaklyDominated (fun _ => {f | ∀ x, 0 ≤ f x}) i f} =
      {f | ∀ x, Strip (1/2) 1 x (f x)} := by
  have h0 : ∀ x : Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ x := fun x => x.2.1
  have h1 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ 1 := fun x => x.2.2
  rw [elimination_step (R := fun _ b => 0 ≤ b) (lo := fun x => 2/3 * (x : ℝ))
    (hi := fun x => 2/3 * (x : ℝ) + 1/3)]
  · ext f
    refine forall_congr' fun x => ?_
    have := h0 x
    have := h1 x
    unfold Strip
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h, -⟩, h', -⟩
      constructor <;> linarith
  · exact h0
  · intro x; linarith
  · intro x b h _; linarith [h0 x]
  · intro x y c _ h; linarith [h0 y]
  · intro x y c _ h; linarith [h1 y]
  · intro x b hb h
    refine ⟨(b + 2/3 * x) / 2, by linarith, by linarith, ⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have := h0 x
      have hb' : 0 ≤ b := hb
      change 0 ≤ _
      linarith
    · linarith
  · intro x b hb h
    refine ⟨(b + (2/3 * x + 1/3)) / 2, by linarith, by linarith, ⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have := h0 x
      have hb' : 0 ≤ b := hb
      change 0 ≤ _
      linarith
    · linarith [h0 x]
  · intro x b b' _ h h'
    refine ⟨(b + b') / 2, by linarith, by linarith, ⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have := h0 x
      change 0 ≤ _
      linarith
    · linarith
  · intro x b b' hb' h h'
    refine ⟨(b + b') / 2, by linarith, by linarith, ⟨1, zero_le_one, le_rfl⟩, ?_, ?_⟩
    · have hb'' : 0 ≤ b' := hb'
      change 0 ≤ _
      linarith
    · linarith

/-- **Every further step** turns the strip with parameters `d, e` into the strip with parameters
`e / 2, d / 2`, provided `d ≤ 2 e` and `e ≤ 2 d`. -/
theorem later_step {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hd1 : d ≤ 1) (he1 : e ≤ 1)
    (hde : d ≤ 2 * e) (hed : e ≤ 2 * d) (i : Fin 2) :
    {f : Set.Icc (0 : ℝ) 1 → ℝ | (∀ x, Strip d e x (f x)) ∧
      ¬ IsWeaklyDominated (fun _ => {f | ∀ x, Strip d e x (f x)}) i f} =
      {f | ∀ x, Strip (e / 2) (d / 2) x (f x)} := by
  have h0 : ∀ x : Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ x := fun x => x.2.1
  have h1 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ 1 := fun x => x.2.2
  have pe : (0 : ℝ) < 1 + e / 2 := by linarith
  have pd : (0 : ℝ) < 1 - d / 2 := by linarith
  set lo : Set.Icc (0 : ℝ) 1 → ℝ := fun x =>
    max (x / (1 + e / 2)) ((x - d / 2) / (1 - d / 2))
  set hi : Set.Icc (0 : ℝ) 1 → ℝ := fun x =>
    min ((x + e / 2) / (1 + e / 2)) (x / (1 - d / 2))
  -- the bounds in linear form
  have lo_le : ∀ x c, lo x ≤ c ↔ (x : ℝ) - c ≤ e / 2 * c ∧ (x : ℝ) - c ≤ d / 2 * (1 - c) := by
    intro x c
    change max _ _ ≤ c ↔ _
    rw [max_le_iff, div_le_iff₀ pe, div_le_iff₀ pd]
    constructor <;> rintro ⟨g1, g2⟩ <;> constructor <;> linarith
  have le_hi : ∀ x c, c ≤ hi x ↔ c - (x : ℝ) ≤ e / 2 * (1 - c) ∧ c - (x : ℝ) ≤ d / 2 * c := by
    intro x c
    change c ≤ min _ _ ↔ _
    rw [le_min_iff, le_div_iff₀ pe, le_div_iff₀ pd]
    constructor <;> rintro ⟨g1, g2⟩ <;> constructor <;> linarith
  have le_lo : ∀ x c, c ≤ lo x ↔ e / 2 * c ≤ (x : ℝ) - c ∨ d / 2 * (1 - c) ≤ (x : ℝ) - c := by
    intro x c
    change c ≤ max _ _ ↔ _
    rw [le_max_iff, le_div_iff₀ pe, le_div_iff₀ pd]
    constructor <;> rintro (g | g) <;> [left; right; left; right] <;> linarith
  have hi_le : ∀ x c, hi x ≤ c ↔ e / 2 * (1 - c) ≤ c - (x : ℝ) ∨ d / 2 * c ≤ c - (x : ℝ) := by
    intro x c
    change min _ _ ≤ c ↔ _
    rw [min_le_iff, div_le_iff₀ pe, div_le_iff₀ pd]
    constructor <;> rintro (g | g) <;> [left; right; left; right] <;> linarith
  have lo_diag : ∀ x, lo x ≤ x := fun x => by
    rw [lo_le, sub_self]
    exact ⟨mul_nonneg (by linarith) (h0 x), mul_nonneg (by linarith) (by linarith [h1 x])⟩
  have hi_diag : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ hi x := fun x => by
    rw [le_hi, sub_self]
    exact ⟨mul_nonneg (by linarith) (by linarith [h1 x]), mul_nonneg (by linarith) (h0 x)⟩
  have lo_nonneg : ∀ x, 0 ≤ lo x := fun x =>
    (div_nonneg (h0 x) pe.le).trans (le_max_left _ _)
  have hi_le_one : ∀ x, hi x ≤ 1 := fun x => by
    rw [hi_le]; left; linarith [h1 x]
  -- sharp opponents
  have sharp_low : ∀ x : Set.Icc (0 : ℝ) 1, ∀ c, lo x < c → c ≤ 1 → ∃ y : Set.Icc (0 : ℝ) 1,
      Strip d e y c ∧ 2/3 * (x : ℝ) + 1/3 * y < c := by
    intro x c hc hc1
    have hc0 : 0 ≤ c := (lo_nonneg x).trans hc.le
    have h3 := mt (le_lo x c).2 (not_le.2 hc)
    push Not at h3
    have m1 : 0 ≤ e * c := mul_nonneg he hc0
    have m2 : 0 ≤ d * (1 - c) := mul_nonneg hd (by linarith)
    have m3 : e * c ≤ c := mul_le_of_le_one_left hc0 he1
    have m4 : 0 ≤ d * c := mul_nonneg hd hc0
    have m5 : 0 ≤ e * (1 - c) := mul_nonneg he (by linarith)
    rcases le_total (e * c) (d * (1 - c)) with h | h
    · refine ⟨⟨c - e * c, by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.1]
    · refine ⟨⟨c - d * (1 - c), by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.2]
  have sharp_high : ∀ x : Set.Icc (0 : ℝ) 1, ∀ c, 0 ≤ c → c < hi x → ∃ y : Set.Icc (0 : ℝ) 1,
      Strip d e y c ∧ c < 2/3 * (x : ℝ) + 1/3 * y := by
    intro x c hc0 hc
    have hc1 : c ≤ 1 := hc.le.trans (hi_le_one x)
    have h3 := mt (hi_le x c).2 (not_le.2 hc)
    push Not at h3
    have m1 : 0 ≤ e * c := mul_nonneg he hc0
    have m2 : 0 ≤ d * (1 - c) := mul_nonneg hd (by linarith)
    have m3 : e * (1 - c) ≤ 1 - c := mul_le_of_le_one_left (by linarith) he1
    have m4 : 0 ≤ d * c := mul_nonneg hd hc0
    have m5 : 0 ≤ e * (1 - c) := mul_nonneg he (by linarith)
    rcases le_total (e * (1 - c)) (d * c) with h | h
    · refine ⟨⟨c + e * (1 - c), by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.1]
    · refine ⟨⟨c + d * c, by linarith, by linarith⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        simp only <;> linarith [h3.2]
  rw [elimination_step (lo := lo) (hi := hi) (strip_diag hd he)
    (fun x => (lo_diag x).trans (hi_diag x))]
  · ext f
    refine forall_congr' fun x => ?_
    rw [lo_le, le_hi]
    rfl
  · intro x b h h'
    have hb0 := (lo_nonneg x).trans h
    have hb1 := h'.trans (hi_le_one x)
    obtain ⟨g1, g2⟩ := (lo_le x b).1 h
    obtain ⟨g3, g4⟩ := (le_hi x b).1 h'
    have m1 := mul_nonneg (sub_nonneg.2 hed) hb0
    have m2 := mul_nonneg (sub_nonneg.2 hed) (sub_nonneg.2 hb1)
    have m3 := mul_nonneg (sub_nonneg.2 hde) hb0
    have m4 := mul_nonneg (sub_nonneg.2 hde) (sub_nonneg.2 hb1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro x y c hR hc
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hR
    rcases (le_lo x c).1 hc with h | h <;> linarith
  · intro x y c hR hc
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hR
    rcases (hi_le x c).1 hc with h | h <;> linarith
  · intro x b hb h
    have hb0 := (hb.mem hd).1
    have h2 := lo_diag x
    have h3 := h1 x
    refine ⟨(b + lo x) / 2, by linarith, by linarith, ⟨(b + lo x) / 2, by linarith, by linarith⟩,
      strip_diag hd he _, ?_⟩
    simp only
    linarith
  · intro x b hb h
    have hb1 := (hb.mem hd).2
    have h2 := hi_diag x
    have h3 := h0 x
    refine ⟨(b + hi x) / 2, by linarith, by linarith, ⟨(b + hi x) / 2, by linarith, by linarith⟩,
      strip_diag hd he _, ?_⟩
    simp only
    linarith
  · intro x b b' hb' h h'
    have hb1 := (hb'.mem hd).2
    obtain ⟨y, hy⟩ := sharp_low x ((b + b') / 2) (by linarith) (by linarith)
    exact ⟨_, by linarith, by linarith, y, hy⟩
  · intro x b b' hb' h h'
    have hb0 := (hb'.mem hd).1
    obtain ⟨y, hy⟩ := sharp_high x ((b + b') / 2) (by linarith) (by linarith)
    exact ⟨_, by linarith, by linarith, y, hy⟩

/-- The parameters of the strip after `n + 1` steps: `(1/2, 1)`, `(1/2, 1/4)`, `(1/8, 1/4)`, ... -/
noncomputable def stripWidth : ℕ → ℝ × ℝ
  | 0 => (1/2, 1)
  | n + 1 => ((stripWidth n).2 / 2, (stripWidth n).1 / 2)

/-- Bounds for the parameters. -/
theorem stripWidth_spec (n : ℕ) : 0 < (stripWidth n).1 ∧ 0 < (stripWidth n).2 ∧
    (stripWidth n).1 ≤ (1/2) ^ n ∧ (stripWidth n).2 ≤ (1/2) ^ n ∧
      (stripWidth n).1 ≤ 2 * (stripWidth n).2 ∧ (stripWidth n).2 ≤ 2 * (stripWidth n).1 := by
  induction n with
  | zero => simp only [stripWidth]; norm_num
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    simp only [stripWidth, pow_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The strategies left after `n + 1` steps** are those in the strip with the parameters
`stripWidth n`. -/
theorem survivors_succ (n : ℕ) (i : Fin 2) :
    survivors (n + 1) i = {f | ∀ x, Strip (stripWidth n).1 (stripWidth n).2 x (f x)} := by
  induction n generalizing i with
  | zero => exact first_step i
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stripWidth_spec n
    have hp : ((1:ℝ)/2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hS : survivors (n + 1) =
        fun _ => {f | ∀ x, Strip (stripWidth n).1 (stripWidth n).2 x (f x)} := funext ih
    change {f ∈ survivors (n + 1) i | ¬ IsWeaklyDominated (survivors (n + 1)) i f} = _
    rw [hS]
    exact later_step h1.le h2.le (h3.trans hp) (h4.trans hp) h5 h6 i

/-! ### Problem 9.1 (b) -/

/-- **Problem 9.1 (b)** (Krishna, pp. 143-144). The equilibrium strategies `β_i(x_i) = x_i` of part
(a) survive every step of the iterated elimination of weakly dominated strategies, and they are the
only strategies that do so. -/
theorem problem_9_1_b (i : Fin 2) (f : Set.Icc (0 : ℝ) 1 → ℝ) :
    (∀ n, f ∈ survivors n i) ↔ f = fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) := by
  constructor
  · intro h
    funext x
    have hmem : ∀ n, Strip (stripWidth n).1 (stripWidth n).2 x (f x) := fun n => by
      have := h (n + 1)
      rw [survivors_succ] at this
      exact this x
    have hb := (hmem 0).mem (stripWidth_spec 0).1.le
    have hdist : ∀ n : ℕ, |f x - x| ≤ (1/2) ^ n := by
      intro n
      obtain ⟨h1, h2, h3, h4, -, -⟩ := stripWidth_spec n
      obtain ⟨⟨g1, -⟩, -, g2⟩ := hmem n
      have m1 : (stripWidth n).1 * f x ≤ (stripWidth n).1 := mul_le_of_le_one_right h1.le hb.2
      have m2 : (stripWidth n).2 * f x ≤ (stripWidth n).2 := mul_le_of_le_one_right h2.le hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto (fun n : ℕ => ((1:ℝ)/2) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := ge_of_tendsto' hlim hdist
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  · rintro rfl n
    cases n with
    | zero => exact fun x => x.2.1
    | succ n =>
      rw [survivors_succ]
      exact strip_diag (stripWidth_spec n).1.le (stripWidth_spec n).2.1.le

/-- **No finite number of steps is enough**: after every finite number of steps the bidders have
other strategies left besides those of the equilibrium. -/
theorem problem_9_1_b_rounds (n : ℕ) (i : Fin 2) :
    ∃ f ∈ survivors n i, f ≠ fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) := by
  classical
  -- it is enough to consider the strategies left after one more step
  suffices h : ∃ f ∈ survivors (n + 1) i, f ≠ fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) by
    obtain ⟨f, hf, hne⟩ := h
    exact ⟨f, hf.1, hne⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := stripWidth_spec n
  have hp : ((1:ℝ)/2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set δ := min (stripWidth n).1 (stripWidth n).2 / 4 with hδ
  have hδ0 : 0 < δ := div_pos (lt_min h1 h2) (by norm_num)
  have hδ1 : 4 * δ ≤ (stripWidth n).1 := by
    rw [hδ]; linarith [min_le_left (stripWidth n).1 (stripWidth n).2]
  have hδ2 : 4 * δ ≤ (stripWidth n).2 := by
    rw [hδ]; linarith [min_le_right (stripWidth n).1 (stripWidth n).2]
  set m : Set.Icc (0 : ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩ with hm
  have hmv : (m : ℝ) = 1/2 := rfl
  refine ⟨Function.update (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) m (1/2 + δ), ?_, fun h => ?_⟩
  · rw [survivors_succ]
    intro x
    by_cases hx : x = m
    · rw [hx, Function.update_self]
      unfold Strip
      rw [hmv]
      have m1 : 4 * δ * (1/4) ≤ (stripWidth n).1 * (1/2 - δ) :=
        mul_le_mul hδ1 (by linarith) (by norm_num) h1.le
      have m2 : 4 * δ * (1/4) ≤ (stripWidth n).2 * (1/2 - δ) :=
        mul_le_mul hδ2 (by linarith) (by norm_num) h2.le
      have m3 := mul_pos h1 hδ0
      have m4 := mul_pos h2 hδ0
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · rw [Function.update_of_ne hx]
      exact strip_diag h1.le h2.le x
  · have := congrFun h m
    rw [Function.update_self, hmv] at this
    linarith

end Krishna.EnglishEfficiency
