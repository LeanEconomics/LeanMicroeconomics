/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.AuctionMixed

/-!
# Asymmetric equilibria of the two-bidder first-bid auction

Tirole, footnote 18 and Exercise 11.10 (p. 435) with two bidders who may use different (pure or
mixed) strategies; valuations i.i.d. `F(t) = t^α`, ties broken at random.

* `AsymEq2` bundles the equilibrium conditions for two bid distributions (`BidDist`).
* **Structure of any equilibrium** (`fb_asym_core`, Maskin-Riley/Lebrun for identical priors):
  no atoms (`fb_asym_noatom`), bids strictly increasing in type (`fb_asym_mono`, `fb_asym_flat`,
  `fb_asym_pos`, `fb_asym_order`), own rank `G(b(t)) = F(t)` (`fb_asym_rank`), bids below
  values (`fb_asym_below`), a common top bid (`fb_asym_top`), no gaps (`fb_asym_nogapL`,
  `fb_asym_nogapR`, `fb_asym_range`); then the comparison of the two bid distributions
  (`fb_asym_compare`): where bidder 1's type at a bid is the higher one, the ratio of the bid
  distribution functions can only increase with the bid, which contradicts their equality at
  the top; so `b₁ = b₂` on `(0, 1]` (`fb_asym_not_lt`) and the envelope lemma pins the bids.
* **Results**: every asymmetric pure equilibrium with measurable strategies is the symmetric
  linear one on `(0, 1]` (`exercise_11_10_asym_two`, `footnote_11_18_asym`; nonvacuous,
  `exercise_11_10_asym_two_instance`), and so is every asymmetric mixed equilibrium
  (`exercise_11_10_mixed_asym_two`, `footnote_11_18_mixed_asym`). The `n`-bidder asymmetric case
  is in `AuctionAsymmetricN`.
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set ProbabilityTheory

/-! ### Two bidders using possibly different strategies -/

/-- A strategy relation: `R x c` says that type `x` may bid `c`. -/
abbrev BidRel : Type := ℝ → ℝ → Prop

/-- The hypotheses of an equilibrium of the two-bidder auction with random tie-breaking, from
the point of view of bidder 1 (unprimed: distribution `(G, T)`, bids `R`) facing bidder 2
(primed). Bidder `i` wins against a bid distribution `(G, T)` at bid `c` with probability
`G c + T c / 2`. -/
structure AsymEq2 (α : ℝ) (G T : ℝ → ℝ) (R : BidRel) (G' T' : ℝ → ℝ) (R' : BidRel) : Prop where
  /-- Bidder 1's bid distribution. -/
  dist : BidDist α G T R
  /-- Bidder 2's bid distribution. -/
  dist' : BidDist α G' T' R'
  /-- Every type of bidder 1 uses some bid. -/
  uses : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R t c
  /-- Every type of bidder 2 uses some bid. -/
  uses' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R' t c
  /-- Every bid of bidder 1 is a best reply to bidder 2. -/
  best : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d,
    (t - d) * (G' d + T' d / 2) ≤ (t - c) * (G' c + T' c / 2)
  /-- Every bid of bidder 2 is a best reply to bidder 1. -/
  best' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R' t c → ∀ d,
    (t - d) * (G d + T d / 2) ≤ (t - c) * (G c + T c / 2)

/-- Exchanging the roles of the two bidders. -/
theorem AsymEq2.swap {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') : AsymEq2 α G' T' R' G T R :=
  ⟨h.dist', h.dist, h.uses', h.uses, h.best', h.best⟩

/-- **Overbidding an atom.** If type `x > c` bidding `c` wins with probability `B`, while every bid
`c + ε` wins with probability at least `A > B`, then bidding `c` is not optimal. -/
theorem fb_overbid {x c A B : ℝ} {W : ℝ → ℝ} (hxc : c < x) (hB : 0 ≤ B) (hBA : B < A)
    (hW : ∀ ε > 0, A ≤ W (c + ε)) (hopt : ∀ d, (x - d) * W d ≤ (x - c) * B) : False := by
  have hA0 : 0 < A := lt_of_le_of_lt hB hBA
  set d := x - c with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set ε := d * (A - B) / (2 * A) with hε
  have hε0 : 0 < ε := by rw [hε]; have := sub_pos.2 hBA; positivity
  have hεd : ε < d := by
    rw [hε, div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 : (d - ε) * A ≤ (x - (c + ε)) * W (c + ε) := by
    rw [show x - (c + ε) = d - ε by rw [hd]; ring]
    exact mul_le_mul_of_nonneg_left (hW ε hε0) (by linarith)
  have h2 : (d - ε) * A = d * (A + B) / 2 := by
    rw [hε]; field_simp; ring
  have h3 := hopt (c + ε)
  have : 0 < d * (A - B) / 2 := by have := sub_pos.2 hBA; positivity
  nlinarith

/-- **No atoms** (asymmetric two-bidder auction). In an equilibrium (`AsymEq2`), bidder 2's bid
distribution has no atom. Writing `c` for a putative atom, `w` for the probability that bidder 2
wins at `c`: if `w = 0`, an atom type gains by bidding half his value; otherwise bidder 1 has no
atom at `c` (else bidder 2 overbids), and either some type of bidder 1 above `c` bids below `c`,
which leaves a gap in bidder 1's bids just below `c` into which bidder 2's atom types can lower
their bid, or all of bidder 1's types above `c` bid at least `c`, which forces bidder 2 to bid at
least `c` almost surely and his types below `c` to lose money. -/
theorem fb_asym_noatom {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') : ∀ c, T' c = 0 := by
  have D := h.dist
  have D' := h.dist'
  have hG := D.nonneg_G
  have hT := D.nonneg_T
  have hG' := D'.nonneg_G
  have hT' := D'.nonneg_T
  -- winning probabilities: `W'` for bidder 1 (facing 2), `W` for bidder 2 (facing 1)
  have hW'mono : ∀ c c', c ≤ c' → G' c + T' c / 2 ≤ G' c' + T' c' / 2 := by
    intro c c' hcc
    rcases eq_or_lt_of_le hcc with e | hlt
    · rw [e]
    · linarith [D'.add_le c c' hlt, hT' c, hT' c']
  have hWmono : ∀ c c', c ≤ c' → G c + T c / 2 ≤ G c' + T c' / 2 := by
    intro c c' hcc
    rcases eq_or_lt_of_le hcc with e | hlt
    · rw [e]
    · linarith [D.add_le c c' hlt, hT c, hT c']
  intro c
  by_contra hne
  obtain ⟨x0, hx0, hx0c, hRx0⟩ := D'.witness c hne
  have hx0I : x0 ∈ Icc (0 : ℝ) 1 := ⟨hx0.1.le, hx0.2⟩
  have hτ : 0 < T' c := lt_of_le_of_ne (hT' c) (Ne.symm hne)
  have hown' := h.best' x0 hx0I c hRx0
  set w := G c + T c / 2 with hw
  have hw0 : 0 ≤ w := by rw [hw]; linarith [hG c, hT c]
  -- above an atom bidder 1 wins with probability at least `G' c + T' c`
  have hjump : ∀ d, c < d → G' c + T' c ≤ G' d + T' d / 2 := fun d hd => by
    linarith [D'.add_le c d hd, hT' d]
  rcases eq_or_lt_of_le hw0 with hw00 | hwpos
  · -- (A1) `w = 0`
    have hGc : G c = 0 := by linarith [hG c, hT c]
    have hTc : T c = 0 := by linarith [hG c, hT c]
    have hu := D.below_union c (x0 / 2) (x0 / 2) (by linarith [hx0.1]) (by linarith [hx0.2])
      (fun z hz c'' hc'' => by
        by_cases hle : c'' ≤ c
        · exact Or.inr hle
        · left
          push Not at hle
          have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, by linarith [hz.2, hx0.2]⟩
          have h1 := h.best z hzI c'' hc'' z
          rw [sub_self, zero_mul] at h1
          have hpos : 0 < G' c'' + T' c'' / 2 :=
            lt_of_lt_of_le (by linarith [hG' c]) (hjump c'' hle)
          by_contra hge
          push Not at hge
          have : (z - c'') * (G' c'' + T' c'' / 2) < 0 :=
            mul_neg_of_neg_of_pos (by linarith [hz.2]) hpos
          linarith)
    rw [hGc, hTc, add_zero, add_zero] at hu
    have hdev := hown' (x0 / 2)
    rw [← hw00, mul_zero] at hdev
    have hpos : 0 < (x0 / 2) ^ α := Real.rpow_pos_of_pos (by linarith [hx0.1]) α
    have : 0 < (x0 - x0 / 2) * (G (x0 / 2) + T (x0 / 2) / 2) := by
      have := hT (x0 / 2)
      apply mul_pos (by linarith [hx0.1])
      linarith
    linarith
  -- (A2) `w > 0`: the atom types are above `c`
  have hcx0 : c < x0 := by
    have h1 := hown' x0
    rw [sub_self, zero_mul] at h1
    rcases lt_or_gt_of_ne hx0c with hlt | hgt
    · have : (x0 - c) * w < 0 := mul_neg_of_neg_of_pos (by linarith) hwpos
      linarith
    · exact hgt
  -- (A3) bidder 1 has no atom at `c`
  have hTc : T c = 0 := by
    by_contra hT0
    have hTpos : 0 < T c := lt_of_le_of_ne (hT c) (Ne.symm hT0)
    refine fb_overbid (W := fun d => G d + T d / 2) (A := G c + T c) hcx0 hw0 (by linarith)
      (fun ε hε => ?_) hown'
    linarith [D.add_le c (c + ε) (by linarith), hT (c + ε)]
  have hwG : w = G c := by rw [hw, hTc, zero_div, add_zero]
  by_cases hα' : ∃ y0 ∈ Ioc (0 : ℝ) 1, c < y0 ∧ ∃ c0, R y0 c0 ∧ c0 < c
  · obtain ⟨y0, hy0, hcy0, c0, hRc0, hc0c⟩ := hα'
    have hy0I : y0 ∈ Icc (0 : ℝ) 1 := ⟨hy0.1.le, hy0.2⟩
    have hown0 := h.best y0 hy0I c0 hRc0
    have hWc0 : G' c0 + T' c0 / 2 ≤ (G' c) := by
      linarith [D'.add_le c0 c hc0c, hT' c0]
    -- bidding just above `c` gives type `y0` a positive payoff
    have hUpos : 0 < (y0 - c0) * (G' c0 + T' c0 / 2) := by
      have h1 := hown0 (c + (y0 - c) / 2)
      have h2 := hjump (c + (y0 - c) / 2) (by linarith)
      have : 0 < (y0 - (c + (y0 - c) / 2)) * (G' (c + (y0 - c) / 2) + T' (c + (y0 - c) / 2) / 2) :=
        mul_pos (by linarith) (by linarith [hG' c])
      linarith
    rcases eq_or_lt_of_le (hG' c) with hK0 | hKpos
    · -- `(G' c) = 0`
      have : G' c0 + T' c0 / 2 ≤ 0 := by rw [← hK0] at hWc0; linarith
      have : (y0 - c0) * (G' c0 + T' c0 / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) this
      linarith
    -- `(G' c) > 0`: a type `y > c` bidding below `c` bids at most `c − (y − c)(T' c)/(G' c)`
    have hbound : ∀ y ∈ Ioc (0 : ℝ) 1, c < y → ∀ c'', R y c'' → c'' < c →
        (y - c) * (T' c) ≤ (c - c'') * (G' c) := by
      intro y hy hcy c'' hc'' hc''c
      by_contra hlt
      push Not at hlt
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      have hWc'' : G' c'' + T' c'' / 2 ≤ (G' c) := by
        linarith [D'.add_le c'' c hc''c, hT' c'']
      set ε := ((y - c) * (T' c) - (c - c'') * (G' c)) / (2 * ((G' c) + (T' c))) with hε
      have hKτ : 0 < (G' c) + (T' c) := by linarith
      have hε0 : 0 < ε := by rw [hε]; apply div_pos <;> linarith
      have hεy : ε < y - c := by
        rw [hε, div_lt_iff₀ (by linarith)]
        nlinarith
      have h1 := h.best y hyI c'' hc'' (c + ε)
      have h2 := hjump (c + ε) (by linarith)
      have h3 : (y - (c + ε)) * ((G' c) + (T' c)) ≤ (y - c'') * (G' c) := by
        calc (y - (c + ε)) * ((G' c) + (T' c))
            ≤ (y - (c + ε)) * (G' (c + ε) + T' (c + ε) / 2) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ ≤ (y - c'') * (G' c'' + T' c'' / 2) := h1
          _ ≤ (y - c'') * (G' c) := mul_le_mul_of_nonneg_left hWc'' (by linarith)
      have h4 : ε * (2 * ((G' c) + (T' c))) = (y - c) * (T' c) - (c - c'') * (G' c) := by
        rw [hε]; field_simp
      nlinarith
    set g := (y0 - c) * (T' c) / (G' c) with hg
    have hg0 : 0 < g := by rw [hg]; apply div_pos (mul_pos (by linarith) hτ) hKpos
    have hc0g : c0 ≤ c - g := by
      have := hbound y0 hy0 hcy0 c0 hRc0 hc0c
      have : g ≤ c - c0 := by
        rw [hg, div_le_iff₀ hKpos]
        nlinarith
      linarith
    have hgap : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ c'', R x c'' → ¬(c - g / 2 ≤ c'' ∧ c'' < c) := by
      intro x hx c'' hc'' ⟨h1, h2⟩
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      rcases lt_or_ge x y0 with hxy | hxy
      · -- below `y0` the bids are at most `c0`
        have hle : c'' ≤ c0 := by
          by_contra hlt
          push Not at hlt
          have hm := hW'mono c0 c'' hlt.le
          have e1 := hown0 c''
          have e2 := h.best x hxI c'' hc'' c0
          have hle' : (y0 - x) * (G' c'' + T' c'' / 2) ≤ (y0 - x) * (G' c0 + T' c0 / 2) := by
            nlinarith
          have heq' : G' c'' + T' c'' / 2 = G' c0 + T' c0 / 2 :=
            le_antisymm (le_of_mul_le_mul_left hle' (by linarith)) hm
          have hr : 0 < G' c0 + T' c0 / 2 := by
            by_contra hr
            push Not at hr
            have : (y0 - c0) * (G' c0 + T' c0 / 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hr
            linarith
          rw [heq'] at e2
          have : c'' * (G' c0 + T' c0 / 2) ≤ c0 * (G' c0 + T' c0 / 2) := by nlinarith
          have := le_of_mul_le_mul_right this hr
          linarith
        linarith
      · have hcx : c < x := lt_of_lt_of_le hcy0 hxy
        have hb := hbound x hx hcx c'' hc'' h2
        have : g ≤ c - c'' := by
          rw [hg, div_le_iff₀ hKpos]
          nlinarith
        linarith
    have hGgap := D.gap (c - g / 2) c (by linarith) hgap
    have hdev := hown' (c - g / 2)
    have hWlow : w ≤ G (c - g / 2) + T (c - g / 2) / 2 := by
      rw [hwG, ← hGgap]
      linarith [hT (c - g / 2)]
    have : (x0 - c) * w < (x0 - (c - g / 2)) * w := by nlinarith
    have : (x0 - (c - g / 2)) * w ≤ (x0 - (c - g / 2)) * (G (c - g / 2) + T (c - g / 2) / 2) :=
      mul_le_mul_of_nonneg_left hWlow (by linarith)
    linarith
  · -- (β) every type of bidder 1 above `c` bids at least `c`
    push Not at hα'
    rcases le_or_gt c 0 with hc0 | hc0
    · have hG0 : G c = 0 := D.zero_of_ge c fun x hx c' hc' =>
        hα' x hx (by linarith [hx.1]) c' hc'
      rw [hG0] at hwG
      linarith
    have hc1 : c < 1 := lt_of_lt_of_le hcx0 hx0.2
    -- bidder 2 bids below `c` with probability zero
    have hlow : ∀ c' < c, G' c' = 0 := by
      intro c' hc'
      by_contra hne'
      have hpos : 0 < G' c' := lt_of_le_of_ne (hG' c') (Ne.symm hne')
      set hh := min (1 - c) ((c - c') * G' c' / 2) with hhdef
      have hh0 : 0 < hh := lt_min (by linarith) (by have := sub_pos.2 hc'; positivity)
      set y := c + hh with hy
      have hmin := min_le_left (1 - c) ((c - c') * G' c' / 2)
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      obtain ⟨c'', hc''⟩ := h.uses y hyI
      have hcc'' : c ≤ c'' := hα' y ⟨by linarith, hyI.2⟩ (by linarith) c'' hc''
      have h1 := h.best y hyI c'' hc'' c'
      have hW1 : G' c'' + T' c'' / 2 ≤ 1 := by linarith [D'.le_one c'', hT' c'']
      have hW0 : 0 ≤ G' c'' + T' c'' / 2 := by linarith [hG' c'', hT' c'']
      have h2 : (y - c'') * (G' c'' + T' c'' / 2) ≤ hh := by
        rcases le_or_gt (y - c'') 0 with hneg | hpos'
        · have := mul_nonpos_of_nonpos_of_nonneg hneg hW0
          linarith
        · have : (y - c'') * (G' c'' + T' c'' / 2) ≤ (y - c'') * 1 :=
            mul_le_mul_of_nonneg_left hW1 hpos'.le
          linarith
      have h3 : (c - c') * G' c' ≤ (y - c') * (G' c' + T' c' / 2) := by
        have := hT' c'
        nlinarith
      have h4 : hh ≤ (c - c') * G' c' / 2 := min_le_right _ _
      have : 0 < (c - c') * G' c' := mul_pos (by linarith) hpos
      linarith
    have hK0 : (G' c) = 0 := D'.left_cont hlow
    -- so some type of bidder 2 below `c` bids at least `c`, and loses money
    by_cases hex : ∃ z ∈ Ioo (0 : ℝ) c, ∃ c''', R' z c''' ∧ c ≤ c'''
    · obtain ⟨z, hz, c''', hRz, hcz⟩ := hex
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, by linarith [hz.2]⟩
      have h1 := h.best' z hzI c''' hRz z
      rw [sub_self, zero_mul] at h1
      have hWz : w ≤ G c''' + T c''' / 2 := hWmono c c''' hcz
      have : (z - c''') * (G c''' + T c''' / 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith [hz.2]) (by linarith)
      linarith
    · push Not at hex
      have := D'.below_ge_lt c c hc0.le hc1.le hex
      rw [hK0] at this
      have := Real.rpow_pos_of_pos hc0 α
      linarith

/-- Without atoms bidder 1's type `t` maximises `(t − d) G'(d)`. -/
theorem fb_asym_best {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT' : ∀ c, T' c = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d, (t - d) * G' d ≤ (t - c) * G' c := by
  intro t ht c hc d
  have := h.best t ht c hc d
  rwa [hT', hT', zero_div, add_zero, add_zero] at this

/-- Revealed preference: bidder 1's probability of outbidding bidder 2 is nondecreasing in his
type. -/
theorem fb_asym_mono {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT' : ∀ c, T' c = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' → G' c ≤ G' c' := by
  intro x hx t ht hxt c c' hc hc'
  have h1 := fb_asym_best h hT' t ht c' hc' c
  have h2 := fb_asym_best h hT' x hx c hc c'
  have : (t - x) * G' c ≤ (t - x) * G' c' := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- No flat at a positive level: two types of bidder 1 with the same positive probability of
outbidding bidder 2 would make every type between them bid the same, an atom. -/
theorem fb_asym_flat {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      G' c = G' c' → 0 < G' c' → False := by
  intro x hx t ht hxt c c' hc hc' hq hpos
  set x' := (2 * x + t) / 3 with hx'
  set t' := (x + 2 * t) / 3 with ht'
  have hz : ∀ z ∈ Icc x' t', ∀ c'', R z c'' → c'' = c := by
    intro z hz c'' hc''
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1, hx.1], by linarith [hz.2, ht.2]⟩
    have hxz : x < z := by linarith [hz.1]
    have hzt : z < t := by linarith [hz.2]
    have hq'' : G' c'' = G' c' := le_antisymm (fb_asym_mono h hT' z hzI t ht hzt c'' c' hc'' hc')
      (hq ▸ fb_asym_mono h hT' x hx z hzI hxz c c'' hc hc'')
    have h1 := fb_asym_best h hT' z hzI c'' hc'' c
    have h2 := fb_asym_best h hT' x hx c hc c''
    rw [hq'', ← hq] at h1 h2
    have hRc : 0 < G' c := by rwa [hq]
    have e1 : c'' * G' c ≤ c * G' c := by nlinarith
    have e2 : c * G' c ≤ c'' * G' c := by nlinarith
    exact le_antisymm (le_of_mul_le_mul_right e1 hRc) (le_of_mul_le_mul_right e2 hRc)
  have hge := h.dist.tie_ge c x' t' (by linarith [hx.1]) (by linarith) (by linarith [ht.2]) hz
  rw [hT] at hge
  have := Real.rpow_lt_rpow (by linarith [hx.1] : (0 : ℝ) ≤ x') (by linarith : x' < t') hα
  linarith

/-- **Positivity** (asymmetric). Every type `t ∈ (0, 1]` of bidder 1 outbids bidder 2 with
positive probability. Otherwise bidder 2 bids at least `t` almost surely; the types of bidder 1
below `t` bid at most the essential infimum `s` of bidder 2's bids, so bidder 1 bids at most `s`
with probability `≥ F(t)`; but some type of bidder 2 below `t` bids above `s` and then wins with
positive probability at a price above his value. -/
theorem fb_asym_pos {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → 0 < G' c := by
  have D := h.dist
  have D' := h.dist'
  intro t ht c0 hc0
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  by_contra hnot
  have hq0 : G' c0 = 0 := le_antisymm (not_lt.1 hnot) (D'.nonneg_G _)
  set Z := {c | G' c = 0} with hZ
  have hZne : Z.Nonempty := ⟨c0, hq0⟩
  obtain ⟨k, hk⟩ := D'.exists_pos
  have hZbdd : BddAbove Z := ⟨k, fun c hc => by
    by_contra hck
    have := D'.mono (not_le.1 hck).le
    rw [show G' c = 0 from hc] at this
    linarith⟩
  have hbelow : ∀ c < sSup Z, G' c = 0 := by
    intro c hc
    obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup hZne hc
    exact le_antisymm ((D'.mono hcc'.le).trans_eq hc') (D'.nonneg_G c)
  have hGs := D'.left_cont hbelow
  -- bidder 2 bids below `t` with probability zero
  have hts : t ≤ sSup Z := by
    by_contra hlt
    push Not at hlt
    set c := (sSup Z + t) / 2 with hc
    have h1 := fb_asym_best h hT' t htI c0 hc0 c
    rw [hq0, mul_zero] at h1
    have hz : G' c = 0 := by
      by_contra hne
      have := mul_pos (by linarith : 0 < t - c) (lt_of_le_of_ne (D'.nonneg_G c) (Ne.symm hne))
      linarith
    have := le_csSup hZbdd (show c ∈ Z from hz)
    linarith
  have hall : ∀ z ∈ Ioo (0 : ℝ) t, ∀ c'', R z c'' → c'' ≤ sSup Z := by
    intro z hz c'' hc''
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
    have := fb_asym_mono h hT' z hzI t htI hz.2 c'' c0 hc'' hc0
    rw [hq0] at this
    exact le_csSup hZbdd (le_antisymm this (D'.nonneg_G _))
  have hge := D.below_ge (sSup Z) t ht.1.le ht.2 hall
  rw [hT, add_zero] at hge
  have htα := Real.rpow_pos_of_pos ht.1 α
  by_cases hex : ∃ z ∈ Ioo (0 : ℝ) t, ∃ e, R' z e ∧ sSup Z < e
  · obtain ⟨z, hz, e, hRz, hsc⟩ := hex
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
    have h1 := h.best' z hzI e hRz z
    rw [sub_self, zero_mul, hT, zero_div, add_zero] at h1
    have hGc := D.mono hsc.le
    have : (z - e) * G e < 0 := mul_neg_of_neg_of_pos (by linarith [hz.2]) (by linarith)
    linarith
  · push Not at hex
    have := D'.below_ge (sSup Z) t ht.1.le ht.2 hex
    rw [hGs, hT', add_zero] at this
    linarith

/-- Strict ordering of bidder 1's bids: a lower type bids strictly less. -/
theorem fb_asym_order {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c' → R t c → c' < c := by
  intro t ht x hx hxt c c' hc' hc
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hlt : G' c' < G' c := lt_of_le_of_ne (fb_asym_mono h hT' x hx t htI hxt c' c hc' hc)
    fun e => fb_asym_flat hα h hT hT' x hx t htI hxt c' c hc' hc e
      (fb_asym_pos h hT hT' t ht c hc)
  by_contra hge
  exact absurd (h.dist'.mono (not_lt.1 hge)) (not_le.2 hlt)

/-- **Own rank** (asymmetric): bidder 1's type `t ∈ (0, 1]` is outbid by his own other types with
probability `F(t)`: `G(c) = t^α` at every bid `c` of type `t`. -/
theorem fb_asym_rank {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → G c = t ^ α := by
  intro t ht c hc
  refine h.dist.rank c t ⟨ht.1.le, ht.2⟩ fun x hx hxt c' hc' => ?_
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  constructor
  · intro hlt
    by_contra hge
    have hgt : t < x := lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hxt)
    exact lt_asymm hlt (fb_asym_order hα h hT hT' x hx t ⟨ht.1.le, ht.2⟩ hgt c' c hc hc')
  · intro hlt
    exact fb_asym_order hα h hT hT' t ht x hxI hlt c c' hc' hc

/-- Every type `t ∈ (0, 1]` of bidder 1 bids strictly below his valuation. -/
theorem fb_asym_below {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → c < t := by
  intro t ht c hc
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hq := fb_asym_pos h hT hT' t ht c hc
  have h1 := fb_asym_best h hT' t htI c hc t
  rw [sub_self, zero_mul] at h1
  have hct : c ≤ t := by
    by_contra hlt
    push Not at hlt
    have : (t - c) * G' c < 0 := mul_neg_of_neg_of_pos (by linarith) hq
    linarith
  rcases eq_or_lt_of_le hct with e | hlt
  · obtain ⟨δ, hδ, hle⟩ := h.dist'.left_lim c (G' c / 2) (by linarith)
    have h2 := fb_asym_best h hT' t htI c hc (c - δ)
    rw [← e, sub_self, zero_mul] at h2
    have : 0 < (c - (c - δ)) * G' (c - δ) := mul_pos (by linarith) (by linarith)
    linarith
  · exact hlt

/-! ### Selections: common top, no gaps, and the comparison of the two bidders -/

/-- **Common top bid.** If bidder 1's highest type bids less than bidder 2's, bidder 2's highest
type wins for sure at any bid in between and gains by lowering his bid. -/
theorem fb_asym_top {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b b' : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t))
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, R' t (b' t)) : ¬ b 1 < b' 1 := by
  intro hlt
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set d := (b 1 + b' 1) / 2 with hd
  have hGd : 1 ≤ G d := by
    have := h.dist.below_ge_lt d 1 zero_le_one le_rfl fun z hz c'' hc'' => by
      have := fb_asym_order hα h hT hT' 1 ⟨one_pos, le_rfl⟩ z ⟨hz.1.le, hz.2.le⟩ hz.2 (b 1)
        c'' hc'' (hb 1 h1I)
      linarith
    rwa [Real.one_rpow] at this
  have hb1 := fb_asym_below h.swap hT' hT 1 ⟨one_pos, le_rfl⟩ (b' 1) (hb' 1 h1I)
  have h2 := fb_asym_best h.swap hT 1 h1I (b' 1) (hb' 1 h1I) d
  have hle1 : G (b' 1) ≤ 1 := by have := h.dist.le_one (b' 1); rw [hT, add_zero] at this; exact this
  have h3 : (1 - b' 1) * G (b' 1) ≤ 1 - b' 1 := by nlinarith [h.dist.nonneg_G (b' 1)]
  have h4 : 1 - d ≤ (1 - d) * G d := by nlinarith
  linarith

/-- **No gap from the left.** A type `t ∈ (0, 1]` of bidder 1 bids at most the supremum of the
bids of the types below him: otherwise bidder 2 does not bid in the gap and type `t` could
lower his bid without lowering his probability of winning. -/
theorem fb_asym_nogapL {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ d < b t, ∃ x ∈ Ioo (0 : ℝ) t, d < b x := by
  intro t ht d hd
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  by_contra hne
  push Not at hne
  have hGc : ∀ c, d < c → c ≤ b t → G c = t ^ α := by
    intro c hdc hct
    refine h.dist.rank c t htI fun x hx hxt c' hc' => ?_
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have hm : (x + t) / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2]⟩
      have h1 := fb_asym_order hα h hT hT' _ hm x hxI (by linarith) _ c' hc'
        (hb _ ⟨hm.1.le, hm.2⟩)
      have h2 := hne ((x + t) / 2) ⟨hm.1, by linarith⟩
      exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · have h1 := fb_asym_order hα h hT hT' x hx t htI hgt c' (b t) (hb t htI) hc'
      exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  have htα := Real.rpow_pos_of_pos ht.1 α
  have hgap : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c', R' y c' → ¬((d + b t) / 2 ≤ c' ∧ c' < b t) := by
    intro y hy c' hc' ⟨h1, h2⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have e := fb_asym_best h.swap hT y hyI c' hc' ((d + c') / 2)
    rw [hGc c' (by linarith) h2.le, hGc ((d + c') / 2) (by linarith) (by linarith)] at e
    nlinarith
  have hG' := h.dist'.gap ((d + b t) / 2) (b t) (by linarith) hgap
  have e := fb_asym_best h hT' t htI (b t) (hb t htI) ((d + b t) / 2)
  rw [hG'] at e
  have := fb_asym_pos h hT hT' t ht (b t) (hb t htI)
  nlinarith

/-- **No gap from the right.** A type `t ∈ (0, 1)` of bidder 1 bids at least the infimum of the
bids of the types above him: otherwise bidder 2 does not bid in the gap, and types just above
`t` could bid inside it, losing almost no probability of winning but paying discretely less. -/
theorem fb_asym_nogapR {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ d, b t < d → ∃ x ∈ Ioc t 1, b x < d := by
  intro t ht d hd
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have htI' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_contra hne
  push Not at hne
  set S := b '' Ioc t 1 with hS
  have hSne : S.Nonempty := ⟨b 1, 1, ⟨ht.2, le_rfl⟩, rfl⟩
  have hSbdd : BddBelow S := ⟨d, by rintro _ ⟨x, hx, rfl⟩; exact hne x hx⟩
  set r := sInf S with hr
  have hdr : d ≤ r := le_csInf hSne (by rintro _ ⟨x, hx, rfl⟩; exact hne x hx)
  have hrb : ∀ x ∈ Ioc t 1, r ≤ b x := fun x hx => csInf_le hSbdd ⟨x, hx, rfl⟩
  have habove : ∀ x ∈ Ioc t 1, ∀ c'', R x c'' → r < c'' := by
    intro x hx c'' hc''
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨ht0, ht1⟩ := ht
    have hm : (t + x) / 2 ∈ Ioc t 1 := ⟨by linarith, by linarith⟩
    have hmI : (t + x) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have := fb_asym_order hα h hT hT' x ⟨by linarith, hx2⟩ ((t + x) / 2) hmI (by linarith) c''
      (b ((t + x) / 2)) (hb _ hmI) hc''
    linarith [hrb _ hm]
  have hGc : ∀ c, b t < c → c ≤ r → G c = t ^ α := by
    intro c hbc hcr
    refine h.dist.rank c t htI fun x hx hxt c' hc' => ?_
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have := fb_asym_order hα h hT hT' t htI' x hxI hlt (b t) c' hc' (hb t htI)
      exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · have := habove x ⟨hgt, hx.2⟩ c' hc'
      exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  have htα := Real.rpow_pos_of_pos ht.1 α
  have hbr : b t < r := lt_of_lt_of_le hd hdr
  set m := (b t + r) / 2 with hm
  have hgap : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c', R' y c' → ¬(m ≤ c' ∧ c' < r) := by
    intro y hy c' hc' ⟨h1, h2⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have e := fb_asym_best h.swap hT y hyI c' hc' ((b t + c') / 2)
    rw [hGc c' (by linarith) h2.le, hGc ((b t + c') / 2) (by linarith) (by linarith)] at e
    nlinarith
  have hG'm := h.dist'.gap m r (by linarith) hgap
  have hG'r : 0 < G' r := lt_of_lt_of_le (fb_asym_pos h hT hT' t htI' (b t) (hb t htI))
    (h.dist'.mono hbr.le)
  have hb1 := fb_asym_below h hT hT' 1 ⟨one_pos, le_rfl⟩ (b 1) (hb 1 h1I)
  have hr1 : r < 1 := lt_of_le_of_lt (hrb 1 ⟨ht.2, le_rfl⟩) hb1
  set ε := (r - m) * G' r / (2 * (1 - r)) with hε
  have hε0 : 0 < ε := by rw [hε]; apply div_pos (mul_pos (by linarith) hG'r) (by linarith)
  obtain ⟨δ, hδ, hle⟩ := h.dist'.right_lim r ε hε0
  rw [hT', add_zero] at hle
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt hSne (by linarith : r < r + δ)
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨(ht.1.trans hx.1).le, hx.2⟩
  have hbx := fb_asym_below h hT hT' x ⟨ht.1.trans hx.1, hx.2⟩ (b x) (hb x hxI)
  have hrbx := hrb x hx
  have hGbx : G' (b x) ≤ G' r + ε := (h.dist'.mono hxlt.le).trans hle
  have hGbx0 := h.dist'.nonneg_G (b x)
  have e := fb_asym_best h hT' x hxI (b x) (hb x hxI) m
  rw [hG'm] at e
  have e2 : (x - b x) * G' (b x) ≤ (x - r) * (G' r + ε) := by
    calc (x - b x) * G' (b x) ≤ (x - r) * G' (b x) :=
          mul_le_mul_of_nonneg_right (by linarith) hGbx0
      _ ≤ (x - r) * (G' r + ε) := mul_le_mul_of_nonneg_left hGbx (by linarith)
  have e3 : (x - r) * ε ≤ (1 - r) * ε := mul_le_mul_of_nonneg_right (by linarith [hx.2]) hε0.le
  have h1r : 1 - r ≠ 0 := by linarith
  have e4 : (1 - r) * ε = (r - m) * G' r / 2 := by
    rw [hε]; field_simp
  have e5 : 0 < (r - m) * G' r := mul_pos (by linarith) hG'r
  nlinarith

/-- **Intermediate values.** Every bid between `b(x₁)` and `b(x₂)` is made by some type of
bidder 1 in `[x₁, x₂]` (`b` is strictly increasing with no gaps). -/
theorem fb_asym_range {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) :
    ∀ x₁ ∈ Ioc (0 : ℝ) 1, ∀ x₂ ∈ Ioc (0 : ℝ) 1, x₁ ≤ x₂ → ∀ c, b x₁ ≤ c → c ≤ b x₂ →
      ∃ t ∈ Icc x₁ x₂, b t = c := by
  intro x₁ hx₁ x₂ hx₂ hx12 c hc1 hc2
  have hsm : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, x < y → b x < b y := fun x hx y hy hxy =>
    fb_asym_order hα h hT hT' y hy x ⟨hx.1.le, hx.2⟩ hxy (b y) (b x) (hb x ⟨hx.1.le, hx.2⟩)
      (hb y ⟨hy.1.le, hy.2⟩)
  set S := {x | x ∈ Icc x₁ x₂ ∧ b x ≤ c} with hS
  have hSne : S.Nonempty := ⟨x₁, ⟨le_rfl, hx12⟩, hc1⟩
  have hSbdd : BddAbove S := ⟨x₂, fun x hx => hx.1.2⟩
  set t := sSup S with ht
  have ht1 : x₁ ≤ t := le_csSup hSbdd ⟨⟨le_rfl, hx12⟩, hc1⟩
  have ht2 : t ≤ x₂ := csSup_le hSne fun x hx => hx.1.2
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx₁.1 ht1, ht2.trans hx₂.2⟩
  refine ⟨t, ⟨ht1, ht2⟩, ?_⟩
  rcases lt_trichotomy (b t) c with hlt | heq | hgt
  · exfalso
    have htx2 : t < x₂ := lt_of_le_of_ne ht2 fun e => by rw [e] at hlt; linarith
    obtain ⟨x, hx, hbx⟩ := fb_asym_nogapR hα h hT hT' hb t ⟨htI.1, by linarith [hx₂.2]⟩ c hlt
    by_cases hxx : x ≤ x₂
    · have : x ≤ t := le_csSup hSbdd ⟨⟨ht1.trans hx.1.le, hxx⟩, hbx.le⟩
      linarith [hx.1]
    · have := hsm x₂ hx₂ x ⟨lt_of_lt_of_le htI.1 hx.1.le, hx.2⟩ (not_le.1 hxx)
      linarith
  · exact heq
  · exfalso
    obtain ⟨x, hx, hbx⟩ := fb_asym_nogapL hα h hT hT' hb t htI c hgt
    obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup hSne hx.2
    have := hsm x ⟨hx.1, hx.2.le.trans htI.2⟩ s ⟨lt_of_lt_of_le hx₁.1 hs.1.1,
      hs.1.2.trans hx₂.2⟩ hxs
    linarith [hs.2]

/-- **The comparison** (Maskin-Riley/Lebrun for identical priors). If at a common bid `c₀`
bidder 1's type `x₀` is above bidder 2's type `y₀`, then the ratio `r(c) = G(c)/G'(c)` of the
two bid distributions satisfies `r(c₀) > 1`; revealed preference of bidder 1's type at a bid `s`
and of bidder 2's type at a slightly higher bid `c'` gives `r(c') ≥ r(s)` whenever bidder 1's
type at `s` is still the higher one, so `r ≥ r(c₀) > 1` up to the common top bid, where
`r = 1`. -/
theorem fb_asym_compare {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b b' : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t))
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, R' t (b' t)) (htop : b 1 = b' 1) :
    ∀ x₀ ∈ Ioc (0 : ℝ) 1, ∀ y₀ ∈ Ioc (0 : ℝ) 1, b x₀ = b' y₀ → y₀ < x₀ → False := by
  intro x₀ hx₀ y₀ hy₀ hc₀ hyx
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs := h.swap
  set c₀ := b x₀ with hc₀def
  set B := b 1 with hB
  have hc₀B : c₀ ≤ B := by
    rcases eq_or_lt_of_le hx₀.2 with e | hlt
    · rw [hc₀def, e]
    · exact (fb_asym_order hα h hT hT' 1 h1 x₀ ⟨hx₀.1.le, hx₀.2⟩ hlt _ _ (hb x₀ ⟨hx₀.1.le,
        hx₀.2⟩) (hb 1 h1I)).le
  -- types of both bidders at every bid of `[c₀, B]`
  have hrange1 : ∀ c ∈ Icc c₀ B, ∃ x ∈ Ioc (0 : ℝ) 1, b x = c := fun c hc => by
    obtain ⟨x, hx, hbx⟩ := fb_asym_range hα h hT hT' hb x₀ hx₀ 1 h1 hx₀.2 c hc.1 hc.2
    exact ⟨x, ⟨lt_of_lt_of_le hx₀.1 hx.1, hx.2⟩, hbx⟩
  have hrange2 : ∀ c ∈ Icc c₀ B, ∃ y ∈ Ioc (0 : ℝ) 1, b' y = c := fun c hc => by
    obtain ⟨y, hy, hby⟩ := fb_asym_range hα hs hT' hT hb' y₀ hy₀ 1 h1 hy₀.2 c
      (by rw [← hc₀]; exact hc.1) (by rw [← htop]; exact hc.2)
    exact ⟨y, ⟨lt_of_lt_of_le hy₀.1 hy.1, hy.2⟩, hby⟩
  have hrk1 : ∀ x ∈ Ioc (0 : ℝ) 1, G (b x) = x ^ α := fun x hx =>
    fb_asym_rank hα h hT hT' x hx _ (hb x ⟨hx.1.le, hx.2⟩)
  have hrk2 : ∀ y ∈ Ioc (0 : ℝ) 1, G' (b' y) = y ^ α := fun y hy =>
    fb_asym_rank hα hs hT' hT y hy _ (hb' y ⟨hy.1.le, hy.2⟩)
  have hGc := h.dist.continuous_of_noatom hT
  have hG'c := h.dist'.continuous_of_noatom hT'
  have hG'pos : ∀ c ∈ Icc c₀ B, 0 < G' c := fun c hc => by
    have := h.dist'.mono (show b' y₀ ≤ c by rw [← hc₀]; exact hc.1)
    rw [hrk2 y₀ hy₀] at this
    linarith [Real.rpow_pos_of_pos hy₀.1 α]
  set r : ℝ → ℝ := fun c => G c / G' c with hr
  have hrc : ContinuousOn r (Icc c₀ B) :=
    hGc.continuousOn.div hG'c.continuousOn fun c hc => (hG'pos c hc).ne'
  have hr0 : 1 < r c₀ := by
    have e1 : G c₀ = x₀ ^ α := hrk1 x₀ hx₀
    have e2 : G' c₀ = y₀ ^ α := by rw [hc₀]; exact hrk2 y₀ hy₀
    simp only [hr]
    rw [e1, e2, one_lt_div (Real.rpow_pos_of_pos hy₀.1 α)]
    exact Real.rpow_lt_rpow hy₀.1.le hyx hα
  have hrB : r B = 1 := by
    have e1 : G B = 1 := by rw [hB, hrk1 1 h1, Real.one_rpow]
    have e2 : G' B = 1 := by rw [htop, hrk2 1 h1, Real.one_rpow]
    simp only [hr]
    rw [e1, e2, div_one]
  set S := Icc c₀ B ∩ r ⁻¹' Ici (r c₀) with hS
  have hSc : IsClosed S := hrc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨c₀, ⟨le_rfl, hc₀B⟩, by change r c₀ ≤ r c₀; exact le_rfl⟩
  have hSbdd : BddAbove S := ⟨B, fun c hc => hc.1.2⟩
  set s := sSup S with hsdef
  have hsS : s ∈ S := hSc.csSup_mem hSne hSbdd
  have hsB : s < B := by
    rcases eq_or_lt_of_le hsS.1.2 with e | hlt
    · have := hsS.2
      simp only [mem_preimage, mem_Ici] at this
      rw [e, hrB] at this
      linarith
    · exact hlt
  have hGs : G' s < G s := by
    have h0 := hG'pos s hsS.1
    have := hsS.2
    simp only [mem_preimage, mem_Ici, hr] at this
    have : 1 < G s / G' s := lt_of_lt_of_le hr0 this
    rwa [one_lt_div h0] at this
  obtain ⟨x, hx, hbx⟩ := hrange1 s hsS.1
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hxs : s < x := by rw [← hbx]; exact fb_asym_below h hT hT' x hx _ (hb x hxI)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hG'c s (G s - G' s) (by linarith)
  set c' := min (s + δ / 2) (min B ((s + x) / 2)) with hc'
  have hc's : s < c' := lt_min (by linarith) (lt_min hsB (by linarith))
  have hc'B : c' ≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have hc'x : c' < x := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by linarith)
  have hG'c' : G' c' < G s := by
    have hd : dist c' s < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (s + δ / 2) (min B ((s + x) / 2))]
    have := hcont c' hd
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hc'I : c' ∈ Icc c₀ B := ⟨by linarith [hsS.1.1], hc'B⟩
  obtain ⟨y, hy, hby⟩ := hrange2 c' hc'I
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  have hyc : c' < y := by rw [← hby]; exact fb_asym_below hs hT' hT y hy _ (hb' y hyI)
  have hyx : y ≤ x := by
    by_contra hlt
    push Not at hlt
    have e1 : G' c' = y ^ α := by rw [← hby]; exact hrk2 y hy
    have e2 : G s = x ^ α := by rw [← hbx]; exact hrk1 x hx
    have := Real.rpow_lt_rpow hx.1.le hlt hα
    linarith
  -- revealed preference of the two types
  have e1 := fb_asym_best h hT' x hxI (b x) (hb x hxI) c'
  have e2 := fb_asym_best hs hT y hyI (b' y) (hb' y hyI) s
  rw [hbx] at e1
  rw [hby] at e2
  have hA := hG'pos s hsS.1
  have hA' := hG'pos c' hc'I
  have hBs : 0 < G s := by linarith
  have hBc' : G s ≤ G c' := h.dist.mono hc's.le
  have hP : (x - s) * (y - c') ≤ (x - c') * (y - s) := by nlinarith
  have hprod : G' c' * (x - c') * (G s * (y - s)) ≤ G' s * (x - s) * (G c' * (y - c')) := by
    apply mul_le_mul (by linarith) (by linarith) (mul_nonneg hBs.le (by linarith))
      (mul_nonneg hA.le (by linarith))
  have hkey : G s * G' c' ≤ G c' * G' s := by
    have hPpos : 0 < (x - c') * (y - s) := mul_pos (by linarith) (by linarith)
    have : G s * G' c' * ((x - c') * (y - s)) ≤ G c' * G' s * ((x - c') * (y - s)) := by
      have h3 : G' s * (x - s) * (G c' * (y - c')) ≤ G' s * G c' * ((x - c') * (y - s)) := by
        have := mul_le_mul_of_nonneg_left hP (mul_nonneg hA.le (by linarith) : 0 ≤ G' s * G c')
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_right this hPpos
  have hc'S : c' ∈ S := by
    refine ⟨hc'I, ?_⟩
    simp only [mem_preimage, mem_Ici, hr]
    have := hsS.2
    simp only [mem_preimage, mem_Ici, hr] at this
    refine this.trans ?_
    rw [div_le_div_iff₀ hA hA']
    linarith
  have := le_csSup hSbdd hc'S
  linarith

/-- **Symmetry** (asymmetric two-bidder auction): bidder 1 never bids less than bidder 2 at the
same type. Otherwise some type of bidder 2 below `t` makes bidder 1's bid at `t`, contradicting
`fb_asym_compare`. -/
theorem fb_asym_not_lt {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b b' : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t))
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, R' t (b' t)) (htop : b 1 = b' 1) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ¬ b t < b' t := by
  intro t ht hlt
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hs := h.swap
  have hpos := fb_asym_pos h hT hT' t ht (b t) (hb t htI)
  have hex : ∃ y ∈ Ioc (0 : ℝ) 1, b' y ≤ b t := by
    by_contra hne
    push Not at hne
    have hz := h.dist'.zero_of_ge (b t) fun y hy c'' hc'' => by
      have hm : y / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have := fb_asym_order hα hs hT' hT y hy (y / 2) ⟨hm.1.le, hm.2⟩ (by linarith [hy.1])
        c'' (b' (y / 2)) (hb' _ ⟨hm.1.le, hm.2⟩) hc''
      linarith [hne (y / 2) hm]
    linarith
  obtain ⟨y₁, hy₁, hby₁⟩ := hex
  have hy₁t : y₁ ≤ t := by
    by_contra hgt
    push Not at hgt
    have := fb_asym_order hα hs hT' hT y₁ hy₁ t htI hgt (b' y₁) (b' t) (hb' t htI)
      (hb' y₁ ⟨hy₁.1.le, hy₁.2⟩)
    linarith
  obtain ⟨y₀, hy₀, hby₀⟩ := fb_asym_range hα hs hT' hT hb' y₁ hy₁ t ht hy₁t (b t) hby₁ hlt.le
  have hy₀t : y₀ < t := lt_of_le_of_ne hy₀.2 fun e => by rw [e] at hby₀; linarith
  exact fb_asym_compare hα h hT hT' hb hb' htop t ht y₀ ⟨lt_of_lt_of_le hy₁.1 hy₀.1,
    hy₀.2.trans ht.2⟩ hby₀.symm hy₀t

/-- **Uniqueness core, asymmetric two-bidder auction** (no regularity assumed). In every
equilibrium of the two-bidder auction with `F(t) = t^α` and random tie-breaking
(`AsymEq2`, possibly different and mixed strategies), every type `t ∈ (0, 1]` of bidder 1 bids
only `αt/(α + 1)` and type `0` only bids `≤ 0`. -/
theorem fb_asym_core {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') :
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → c = α / (α + 1) * t) ∧ (∀ c, R 0 c → c ≤ 0) := by
  have hT' := fb_asym_noatom h
  have hT := fb_asym_noatom h.swap
  have hs := h.swap
  have hsel : ∀ t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R t c := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := h.uses t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ht⟩
  have hsel' : ∀ t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R' t c := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := h.uses' t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose b' hb' using hsel'
  have hα1 : 0 < α + 1 := by linarith
  have hrk2 : ∀ y ∈ Ioc (0 : ℝ) 1, G' (b' y) = y ^ α := fun y hy =>
    fb_asym_rank hα hs hT' hT y hy _ (hb' y ⟨hy.1.le, hy.2⟩)
  have key : ∀ b : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t = α / (α + 1) * t) ∧ G' (b 0) = 0 ∧
        ∀ t ∈ Ioc (0 : ℝ) 1, b t = b' t := by
    intro b hb
    have htop : b 1 = b' 1 := le_antisymm (not_lt.1 (fb_asym_top hα hs hT' hT hb' hb))
      (not_lt.1 (fb_asym_top hα h hT hT' hb hb'))
    have heq : ∀ t ∈ Ioc (0 : ℝ) 1, b t = b' t := fun t ht =>
      le_antisymm (not_lt.1 (fb_asym_not_lt hα hs hT' hT hb' hb htop.symm t ht))
        (not_lt.1 (fb_asym_not_lt hα h hT hT' hb hb' htop t ht))
    have hp : ∀ y ∈ Ioc (0 : ℝ) 1, G' (b y) = y ^ α := fun y hy => by
      rw [heq y hy]; exact hrk2 y hy
    have henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        (y - b y) * G' (b y) + (t - y) * G' (b y) ≤ (t - b t) * G' (b t) := by
      intro t ht y _
      have := fb_asym_best h hT' t ht (b t) (hb t ht) (b y)
      linarith
    obtain ⟨hp00, hU⟩ := fb_envelope (U := fun t => (t - b t) * G' (b t))
      (p := fun t => G' (b t)) hα hp (h.dist'.nonneg_G _) henv
    refine ⟨fun t ht => ?_, hp00, heq⟩
    have h1 := hU t ⟨ht.1.le, ht.2⟩
    rw [hp00, mul_zero, zero_add, hp t ht, Real.rpow_add_one ht.1.ne'] at h1
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht.1 α
    have : t - b t = t / (α + 1) := by
      have h' : (t - b t) * t ^ α = t / (α + 1) * t ^ α := by rw [h1]; ring
      exact mul_right_cancel₀ htα.ne' h'
    have e : b t = t - t / (α + 1) := by linarith
    rw [e]
    field_simp
    ring
  choose b hb using hsel
  have hupd : ∀ t0 c0, R t0 c0 → ∀ t ∈ Icc (0 : ℝ) 1, R t (Function.update b t0 c0 t) := by
    intro t0 c0 hc0 t ht
    by_cases e : t = t0
    · subst e; rw [Function.update_self]; exact hc0
    · rw [Function.update_of_ne e]; exact hb t ht
  have hlin := (key b fun t ht => hb t ht).1
  refine ⟨fun t ht c hc => ?_, fun c hc => ?_⟩
  · have := (key _ (hupd t c hc)).1 t ht
    rwa [Function.update_self] at this
  · have hG := (key _ (hupd 0 c hc)).2.1
    rw [Function.update_self] at hG
    by_contra hc0
    push Not at hc0
    set β := α / (α + 1) with hβ
    have hβ0 : 0 < β := by positivity
    set y := min 1 (c / β) with hy
    have hy0 : 0 < y := lt_min one_pos (by positivity)
    have hy1 : y ≤ 1 := min_le_left _ _
    -- bidder 2's type `y` bids `βy ≤ c`
    have hb'y : b' y = β * y := by
      rw [← (key b fun t ht => hb t ht).2.2 y ⟨hy0, hy1⟩, hlin y ⟨hy0, hy1⟩]
    have hle : b' y ≤ c := by
      rw [hb'y]
      calc β * y ≤ β * (c / β) := by gcongr; exact min_le_right _ _
        _ = c := by field_simp
    have := h.dist'.mono hle
    rw [hG, hrk2 y ⟨hy0, hy1⟩] at this
    have := Real.rpow_pos_of_pos hy0 α
    linarith

/-! ### Exercise 11.10 and footnote 18: asymmetric equilibria -/

/-- **Definition.** A (possibly asymmetric) pure-strategy Bayesian equilibrium of a two-bidder
game with a continuum of types: bidder 1 uses `b₁`, bidder 2 uses `b₂`, and every type `t ∈ T`
of each bidder maximises his payoff `U (rival's strategy) t` at his own bid. -/
def IsTAsymBayesEq2 (U : (ℝ → ℝ) → ℝ → ℝ → ℝ) (T : Set ℝ) (b₁ b₂ : ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ d, U b₂ t d ≤ U b₂ t (b₁ t)) ∧ (∀ t ∈ T, ∀ d, U b₁ t d ≤ U b₁ t (b₂ t))

/-- **Definition.** A (possibly asymmetric) mixed-strategy Bayesian equilibrium of a two-bidder
game: bidder `i` uses the Markov kernel `κᵢ`, and for every type `t ∈ T` almost every bid of
each bidder maximises his payoff against the rival's kernel. -/
def IsTAsymMixedEq2 (U : Kernel ℝ ℝ → ℝ → ℝ → ℝ) (T : Set ℝ) (κ₁ κ₂ : Kernel ℝ ℝ) : Prop :=
  (∀ t ∈ T, ∀ᵐ c ∂(κ₁ t), ∀ d, U κ₂ t d ≤ U κ₂ t c) ∧
    (∀ t ∈ T, ∀ᵐ c ∂(κ₂ t), ∀ d, U κ₁ t d ≤ U κ₁ t c)

/-- The two-bidder coefficient `fbBidN α 2 = α/(α + 1)`. -/
theorem fbBidN_two (α : ℝ) : fbBidN α 2 = α / (α + 1) := by
  simp [fbBidN]

/-- **Exercise 11.10** (Tirole, p. 435), two bidders, asymmetric equilibria. With `F(t) = t^α`
and random tie-breaking, every (possibly asymmetric) pure-strategy Bayesian equilibrium
`(b₁, b₂)` with measurable bid functions (no monotonicity, continuity or differentiability
assumed) is symmetric and linear: `b₁(t) = b₂(t) = αt/(α + 1)` at every type `t ∈ (0, 1]`, and
`b₁(0), b₂(0) ≤ 0`. -/
theorem exercise_11_10_asym_two {α : ℝ} (hα : 0 < α) {b₁ b₂ : ℝ → ℝ} (hb₁ : Measurable b₁)
    (hb₂ : Measurable b₂) (heq : IsTAsymBayesEq2 (fbPayNR α 2) (Icc 0 1) b₁ b₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b₁ t = fbBidN α 2 * t ∧ b₂ t = fbBidN α 2 * t) ∧
      b₁ 0 ≤ 0 ∧ b₂ 0 ≤ 0 := by
  have h : AsymEq2 α (fbBelow α b₁) (fbTie α b₁) (fun x c => b₁ x = c) (fbBelow α b₂)
      (fbTie α b₂) (fun x c => b₂ x = c) :=
    ⟨bidDist_pure hα hb₁, bidDist_pure hα hb₂, fun t _ => ⟨b₁ t, rfl⟩, fun t _ => ⟨b₂ t, rfl⟩,
      fun t ht c hc d => by
        subst hc
        have := heq.1 t ht d
        unfold fbPayNR at this
        rwa [show 2 - 1 = 1 from rfl, fbWinN_one, fbWinN_one] at this,
      fun t ht c hc d => by
        subst hc
        have := heq.2 t ht d
        unfold fbPayNR at this
        rwa [show 2 - 1 = 1 from rfl, fbWinN_one, fbWinN_one] at this⟩
  obtain ⟨h1, h0⟩ := fb_asym_core hα h
  obtain ⟨h1', h0'⟩ := fb_asym_core hα h.swap
  rw [fbBidN_two]
  exact ⟨fun t ht => ⟨h1 t ht _ rfl, h1' t ht _ rfl⟩, h0 _ rfl, h0' _ rfl⟩

/-- **Footnote 18** (Tirole, p. 435; Maskin-Riley), asymmetric equilibria: in the two-bidder
uniform auction (ties broken by a fair coin), every pure-strategy Bayesian equilibrium
`(b₁, b₂)` with measurable bid functions has `b₁(t) = b₂(t) = t/2` at every `t ∈ (0, 1]` and
`b₁(0), b₂(0) ≤ 0`. -/
theorem footnote_11_18_asym {b₁ b₂ : ℝ → ℝ} (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (heq : IsTAsymBayesEq2 fbPay (Icc 0 1) b₁ b₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b₁ t = t / 2 ∧ b₂ t = t / 2) ∧ b₁ 0 ≤ 0 ∧ b₂ 0 ≤ 0 := by
  have heq' : IsTAsymBayesEq2 (fbPayNR 1 2) (Icc 0 1) b₁ b₂ :=
    ⟨fun t ht d => by
      rw [← fbPay_eq_fbPayNR hb₂, ← fbPay_eq_fbPayNR hb₂]; exact heq.1 t ht d,
     fun t ht d => by
      rw [← fbPay_eq_fbPayNR hb₁, ← fbPay_eq_fbPayNR hb₁]; exact heq.2 t ht d⟩
  obtain ⟨h1, h0⟩ := exercise_11_10_asym_two one_pos hb₁ hb₂ heq'
  refine ⟨fun t ht => ?_, h0⟩
  rw [(h1 t ht).1, (h1 t ht).2, fbBidN_two]
  constructor <;> ring

/-- **Exercise 11.10**: the asymmetric hypotheses are met; the symmetric linear profile is an
equilibrium in the sense of `IsTAsymBayesEq2`. -/
theorem exercise_11_10_asym_two_instance {α : ℝ} (hα : 0 < α) :
    IsTAsymBayesEq2 (fbPayNR α 2) (Icc 0 1) (fun t => fbBidN α 2 * t)
      (fun t => fbBidN α 2 * t) :=
  ⟨exercise_11_10_random_ties hα le_rfl, exercise_11_10_random_ties hα le_rfl⟩

/-- **Exercise 11.10** (Tirole, p. 435), two bidders, asymmetric mixed strategies. With
`F(t) = t^α` and random tie-breaking, in every (possibly asymmetric) mixed-strategy Bayesian
equilibrium `(κ₁, κ₂)` both bidders' types `t ∈ (0, 1]` bid `αt/(α + 1)` with probability one,
and type `0` of each bidder bids `≤ 0` almost surely. -/
theorem exercise_11_10_mixed_asym_two {α : ℝ} (hα : 0 < α) (κ₁ κ₂ : Kernel ℝ ℝ)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (heq : IsTAsymMixedEq2 (fbPayK α 2) (Icc 0 1) κ₁ κ₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ₁ t = Measure.dirac (fbBidN α 2 * t) ∧
      κ₂ t = Measure.dirac (fbBidN α 2 * t)) ∧
      (∀ᵐ c ∂(κ₁ 0), c ≤ 0) ∧ ∀ᵐ c ∂(κ₂ 0), c ≤ 0 := by
  set R₁ : ℝ → ℝ → Prop := fun x c => ∀ d, fbPayK α 2 κ₂ x d ≤ fbPayK α 2 κ₂ x c with hR₁
  set R₂ : ℝ → ℝ → Prop := fun x c => ∀ d, fbPayK α 2 κ₁ x d ≤ fbPayK α 2 κ₁ x c with hR₂
  have hbest : ∀ (κ : Kernel ℝ ℝ) (t c : ℝ), (∀ d, fbPayK α 2 κ t d ≤ fbPayK α 2 κ t c) →
      ∀ d, (t - d) * (fbBelowK α κ d + fbTieK α κ d / 2) ≤
        (t - c) * (fbBelowK α κ c + fbTieK α κ c / 2) := by
    intro κ t c hc d
    have := hc d
    unfold fbPayK at this
    rwa [show 2 - 1 = 1 from rfl, fbWinN_one, fbWinN_one] at this
  have h : AsymEq2 α (fbBelowK α κ₁) (fbTieK α κ₁) R₁ (fbBelowK α κ₂) (fbTieK α κ₂) R₂ :=
    ⟨bidDist_kernel hα κ₁ fun x hx => heq.1 x ⟨hx.1.le, hx.2⟩,
      bidDist_kernel hα κ₂ fun x hx => heq.2 x ⟨hx.1.le, hx.2⟩,
      fun t ht => (heq.1 t ht).exists, fun t ht => (heq.2 t ht).exists,
      fun t _ c hc => hbest κ₂ t c hc, fun t _ c hc => hbest κ₁ t c hc⟩
  obtain ⟨h1, h0⟩ := fb_asym_core hα h
  obtain ⟨h1', h0'⟩ := fb_asym_core hα h.swap
  rw [fbBidN_two]
  refine ⟨fun t ht => ⟨fb_eq_dirac ((heq.1 t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1 t ht c hc),
    fb_eq_dirac ((heq.2 t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1' t ht c hc)⟩,
    (heq.1 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0 c hc,
    (heq.2 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0' c hc⟩

/-- **Footnote 18** (Tirole, p. 435), asymmetric mixed strategies: in the two-bidder uniform
auction with ties broken by a fair coin, in every mixed-strategy equilibrium `(κ₁, κ₂)` both
bidders' types `t ∈ (0, 1]` bid `t/2` with probability one, and type `0` bids `≤ 0` almost
surely. -/
theorem footnote_11_18_mixed_asym (κ₁ κ₂ : Kernel ℝ ℝ) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (heq : IsTAsymMixedEq2 (fbPayK 1 2) (Icc 0 1) κ₁ κ₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ₁ t = Measure.dirac (t / 2) ∧ κ₂ t = Measure.dirac (t / 2)) ∧
      (∀ᵐ c ∂(κ₁ 0), c ≤ 0) ∧ ∀ᵐ c ∂(κ₂ 0), c ≤ 0 := by
  obtain ⟨h1, h0⟩ := exercise_11_10_mixed_asym_two one_pos κ₁ κ₂ heq
  refine ⟨fun t ht => ?_, h0⟩
  rw [(h1 t ht).1, (h1 t ht).2, fbBidN_two]
  constructor <;> (congr 1; ring)

end TIO.GameTheoryManual
