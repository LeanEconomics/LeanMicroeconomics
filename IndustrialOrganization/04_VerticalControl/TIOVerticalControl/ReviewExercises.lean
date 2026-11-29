/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOVerticalControl.IntrabrandCompetition
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Review Exercise 19 (first tag [4]): exclusive territories in interbrand competition

Tirole, Review Exercises, pp. 465-466, Exercise 19 [4, 7, 8] (Rey and Stiglitz 1986). Two
manufacturers `i = 1, 2` with unit cost `c` sell imperfect substitutes with symmetric demands
`q_i = D(p_i, p_j)` (`D` is brand 1's demand, own price first). Symmetric two-player games are
MWG normal forms (`rsGame`, payoff `F(s_i, s_j)`), and Nash equilibrium is MWG's
`IsNashEquilibrium` (Ch 8); `rs_nash_symm_iff` reduces a symmetric profile to `F(t, a) ≤ F(a, a)`.

* (i) Manufacturers distribute themselves (`rsDirectProfit`): a symmetric Nash equilibrium
  price satisfies `(p − c)/p = 1/ε(p)`, with Ch 1's elasticity `TIO.Monopoly.elasticity`
  (`review_exercise_19_i`); linear instance `q_i = 12 − 2p_i + p_j`, `c = 1`, unique symmetric
  equilibrium `p = 14/3` (`review_exercise_19_i_instance`).
* (ii) Two undifferentiated retailers per brand. Stage 2 is the four-retailer game
  `rsRetailGame`: it is the product of the two intrabrand Bertrand games of MWG
  (`rs_retailGame_nash_iff`), whose unique equilibrium (MWG Proposition 12.C.1, via
  `claim_4_3_5_a_bertrand`) prices brand `i` at `p_{w_i}` with zero retail margin
  (`review_exercise_19_ii_bertrand`). Retailers then net `−A_i`; at stage 1
  (`rsTwoRetailerPayoff`) a symmetric equilibrium has `A_i = 0` and its wholesale price is an
  equilibrium of (i) (`review_exercise_19_ii`), so the retail price obeys (i)'s formula
  (`review_exercise_19_ii_outcome`); instance `review_exercise_19_ii_instance`.
* (iii) One exclusive retailer per brand with stage-2 retail equilibrium prices
  `p_i* = r(p_{w_i}, p_{w_j})` (`IsRSRetailNash`). The fee equals the retailer's stage-2 profit
  and the stage-1 game in wholesale prices has payoff `(p_i* − c) D_i`
  (`review_exercise_19_iii_fee`);
  with explicit differentiability (chain rule through `p_i*`) a symmetric equilibrium satisfies
  `(p − c)/p = 1/(ε − ε̃ m̃/m)` (`review_exercise_19_iii`). At given elasticities the markup
  exceeds (i)'s when `ε̃, m, m̃ > 0` (`review_exercise_19_iii_markup`). Linear instance: retail
  responses `(60 + 8x + 2y)/15`, unique symmetric equilibrium `p_w = 3/2`, fee `49/2`, retail
  price `5`, `m = 4/25`, `m̃ = 1/25` (`review_exercise_19_iii_instance`); retail price and
  manufacturers' profit are higher than in (i)-(ii) (`5 > 14/3`, `28 > 242/9`):
  `review_exercise_19_iii_private` (exclusive territories are privately desirable).

Departures (docs/corrections.md): the book defines only `ε(p) ≡ ε(p, p)`; `ε̃`, `m`, `m̃` are
read at the symmetric point; in (iii) a deviating manufacturer's rival retailer is taken to
carry its brand (acceptance is not re-examined after a deviation), and a retailer rejecting
its contract leaves the manufacturer with zero; the linear instances of (i) and (iii) use
untruncated linear demand, (ii)'s Bertrand stage uses `max(12 − 2p_i + p_j, 0)`; "private
desirability" is proved for the instance; the "comment" on `m, m̃ > 0` and the Ch 8 taxonomy
question are verbal.
-/

namespace TIO.VerticalControl

open Function

/-! ### Symmetric two-player games -/

/-- A symmetric two-player game (Review Exercise 19): player `i`'s payoff is `F(s_i, s_j)`,
`j = i.rev` the other player, as an MWG normal form. -/
def rsGame {S : Type*} (F : S → S → ℝ) :
    MWG.NoncooperativeGames.NormalForm (Fin 2) (fun _ => S) where
  payoff i s := F (s i) (s i.rev)

/-- The other player of `Fin 2` differs from the player. -/
theorem rs_rev_ne (i : Fin 2) : i.rev ≠ i := by
  fin_cases i <;> decide

/-- A symmetric profile `(a, a)` is an MWG Nash equilibrium of `rsGame F` iff `a` is a best
response to itself: `F(t, a) ≤ F(a, a)` for every `t`. -/
theorem rs_nash_symm_iff {S : Type*} (F : S → S → ℝ) (a : S) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame F) (fun _ => a) ↔
      ∀ t, F t a ≤ F a a := by
  constructor
  · intro h t
    have h0 := h 0 t
    change F (update (fun _ => a) 0 t 0) (update (fun _ => a) 0 t (Fin.rev 0)) ≤ F a a at h0
    rwa [update_self, update_of_ne (rs_rev_ne 0)] at h0
  · intro h i t
    change F (update (fun _ => a) i t i) (update (fun _ => a) i t i.rev) ≤ F a a
    rw [update_self, update_of_ne (rs_rev_ne i)]
    exact h t

/-! ### Elasticities -/

/-- The cross-price elasticity `ε̃ = (∂D₁/∂p₂)/(D₁/p₂)` (Review Exercise 19, p. 465), at a point
where `D₁ = q`, `∂D₁/∂p₂ = D₂` and `p₂ = p`. -/
noncomputable def rsCrossElasticity (D₂ q p : ℝ) : ℝ := D₂ * p / q

/-- The elasticity of a retail-price response `(∂p*/∂p_w)/(p*/p_w)` (Review Exercise 19,
p. 466: `m` with `P = ∂p₁*/∂p_{w₁}`, `m̃` with `P = ∂p₁*/∂p_{w₂}`), at retail price `pstar` and
wholesale price `pw`. -/
noncomputable def rsResponseElasticity (P pstar pw : ℝ) : ℝ := P * pw / pstar

/-! ### (i) Manufacturers distribute themselves -/

/-- Manufacturer `i`'s profit `(p_i − c) D(p_i, p_j)` when it distributes its good itself at no
cost (Review Exercise 19 (i)). -/
def rsDirectProfit (c : ℝ) (D : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (x - c) * D x y

/-- **Review Exercise 19 (i)** (Tirole, p. 465). If the manufacturers distribute the good
themselves, then in a symmetric Nash equilibrium `(p, p)` (with `D(·, p)` differentiable at
`p`, positive demand and `p ≠ 0`) the price satisfies `(p − c)/p = 1/ε(p)`. -/
theorem review_exercise_19_i {c p D₁ : ℝ} {D : ℝ → ℝ → ℝ}
    (hN : MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit c D))
      (fun _ => p))
    (hD : HasDerivAt (fun x => D x p) D₁ p) (hq : 0 < D p p) (hp : p ≠ 0) :
    (p - c) / p = 1 / TIO.Monopoly.elasticity D₁ (D p p) p := by
  have hmax := (rs_nash_symm_iff _ _).1 hN
  have hd : HasDerivAt (fun x => rsDirectProfit c D x p) (1 * D p p + (p - c) * D₁) p :=
    ((hasDerivAt_id p).sub_const c).mul hD
  have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hd
  have hpc : p - c ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero, one_mul] at hfoc
    linarith
  have hD1 : D₁ = -D p p / (p - c) := by
    field_simp
    linarith
  unfold TIO.Monopoly.elasticity
  rw [hD1]
  field_simp

/-! ### (ii) Two undifferentiated retailers per brand -/

/-- Brand `j`'s retail price when its two retailers charge `s (j, 0)` and `s (j, 1)`:
consumers buy brand `j` from the cheaper retailer (Review Exercise 19 (ii)). -/
noncomputable def rsBrandPrice (s : Fin 2 × Fin 2 → ℝ) (j : Fin 2) : ℝ := min (s (j, 0)) (s (j, 1))

/-- **The stage-2 retail game** of Review Exercise 19 (ii) (Tirole, p. 465): retailer `(i, k)`
(retailer `k` of brand `i`) pays the wholesale price `w i` and names `s (i, k)`; brand `i`'s two
retailers split brand `i`'s demand `D(p_i, p_j)` as in MWG's Bertrand model, with `p_j` the
rival brand's retail price. The fee `A_i` is sunk and omitted. -/
noncomputable def rsRetailGame (D : ℝ → ℝ → ℝ) (w : Fin 2 → ℝ) :
    MWG.NoncooperativeGames.NormalForm (Fin 2 × Fin 2) (fun _ => ℝ) where
  payoff ik s := MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice s ik.1.rev))
    (w ik.1) (fun k => s (ik.1, k)) ik.2

/-- The four-retailer game is the product of the two intrabrand Bertrand games: a profile is a
Nash equilibrium iff each brand's pair of retail prices is a Nash equilibrium of MWG's Bertrand
duopoly with demand `D(·, p_j)` and cost `p_{w_i}`. -/
theorem rs_retailGame_nash_iff (D : ℝ → ℝ → ℝ) (w : Fin 2 → ℝ) (s : Fin 2 × Fin 2 → ℝ) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame D w) s ↔
      ∀ i, MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bertrandGame (Fin 2) (fun p => D p (rsBrandPrice s i.rev)) (w i))
        (fun k => s (i, k)) := by
  have hP : ∀ i k t, rsBrandPrice (update s (i, k) t) i.rev = rsBrandPrice s i.rev := by
    intro i k t
    have h0 : ((i.rev, (0 : Fin 2)) : Fin 2 × Fin 2) ≠ (i, k) := fun h =>
      rs_rev_ne i (Prod.ext_iff.1 h).1
    have h1 : ((i.rev, (1 : Fin 2)) : Fin 2 × Fin 2) ≠ (i, k) := fun h =>
      rs_rev_ne i (Prod.ext_iff.1 h).1
    unfold rsBrandPrice
    rw [update_of_ne h0, update_of_ne h1]
  have hU : ∀ i k t, (fun k' => update s (i, k) t (i, k')) = update (fun k' => s (i, k')) k t := by
    intro i k t
    funext k'
    simp only [update_apply, Prod.mk.injEq, true_and]
  constructor
  · intro h i k t
    have h' := h (i, k) t
    change MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice (update s (i, k) t) i.rev))
      (w i) (fun k' => update s (i, k) t (i, k')) k ≤
      MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice s i.rev)) (w i)
        (fun k' => s (i, k')) k at h'
    rw [hP, hU] at h'
    exact h'
  · intro h ik t
    obtain ⟨i, k⟩ := ik
    have h' := h i k t
    change MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice (update s (i, k) t) i.rev))
      (w i) (fun k' => update s (i, k) t (i, k')) k ≤
      MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice s i.rev)) (w i)
        (fun k' => s (i, k')) k
    rw [hP, hU]
    exact h'

/-- **Review Exercise 19 (ii)**, stage 2 (Tirole, p. 465). Intrabrand Bertrand competition
drives each brand's retail price to its wholesale price: with Bertrand demands `D(·, p_{w_j})`
(MWG), positive wholesale prices and positive demand there, every retailer pricing at its
wholesale price is a Nash equilibrium of the four-retailer game, each retailer's variable profit
is zero (so it nets `−A_i`), and in every equilibrium in which brand `i`'s demand `D(·, p_j)` is
a Bertrand demand, positive at `p_{w_i}`, both brand-`i` retailers charge `p_{w_i}`
(MWG Proposition 12.C.1 via `claim_4_3_5_a_bertrand`). -/
theorem review_exercise_19_ii_bertrand {D : ℝ → ℝ → ℝ} {w pbar : Fin 2 → ℝ}
    (hB : ∀ i, MWG.MarketPower.IsBertrandDemand (fun p => D p (w i.rev)) (pbar i))
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < D (w i) (w i.rev)) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame D w) (fun ik => w ik.1) ∧
      (∀ ik, (rsRetailGame D w).payoff ik (fun ik => w ik.1) = 0) ∧
      ∀ s, MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame D w) s → ∀ i (pb : ℝ),
        MWG.MarketPower.IsBertrandDemand (fun p => D p (rsBrandPrice s i.rev)) pb →
        0 < D (w i) (rsBrandPrice s i.rev) → ∀ k, s (i, k) = w i := by
  have hmin : ∀ j, rsBrandPrice (fun ik : Fin 2 × Fin 2 => w ik.1) j = w j := fun j => min_self _
  refine ⟨?_, ?_, ?_⟩
  · rw [rs_retailGame_nash_iff]
    intro i
    rw [hmin]
    exact (claim_4_3_5_a_bertrand (hB i) (hw i) (hx i)).1
  · intro ik
    change MWG.MarketPower.bertrandProfit _ (w ik.1) (fun _ => w ik.1) ik.2 = 0
    simp [MWG.MarketPower.bertrandProfit]
  · intro s hs i pb hBs hxs k
    have h := (claim_4_3_5_a_bertrand hBs (hw i) hxs).2.1 _ ((rs_retailGame_nash_iff D w s).1 hs i)
    exact congrFun h k

/-- Manufacturer `i`'s stage-1 payoff in Review Exercise 19 (ii) from its contract `s = (A_i,
p_{w_i})` against the rival's `t = (A_j, p_{w_j})`. Its two retailers earn zero in stage 2 and
accept iff `A_i ≤ 0`; it then collects `2A_i` and `p_{w_i} − c` per unit sold at the retail
price `p_{w_i}`, its demand being `D(p_{w_i}, p_{w_j})` if the rival's retailers accept
(`A_j ≤ 0`) and the monopoly demand `Dm(p_{w_i})` otherwise. -/
noncomputable def rsTwoRetailerPayoff (c : ℝ) (D : ℝ → ℝ → ℝ) (Dm : ℝ → ℝ) (s t : ℝ × ℝ) : ℝ :=
  if s.1 ≤ 0 then 2 * s.1 + (s.2 - c) * (if t.1 ≤ 0 then D s.2 t.2 else Dm s.2) else 0

/-- **Review Exercise 19 (ii)** (Tirole, p. 465). If selling alone is profitable at some price
(so that no-trade is not an equilibrium), a symmetric contract profile `(A, p_w)` is a Nash
equilibrium of the stage-1 game iff `A = 0` and `p_w` is a symmetric Nash equilibrium price of
the game of (i): the fee must be zero and the outcome is that of (i). -/
theorem review_exercise_19_ii {c A w : ℝ} {D : ℝ → ℝ → ℝ} {Dm : ℝ → ℝ}
    (hm : ∃ x, 0 < (x - c) * Dm x) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsTwoRetailerPayoff c D Dm))
        (fun _ => (A, w)) ↔
      A = 0 ∧ MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit c D))
        (fun _ => w) := by
  rw [rs_nash_symm_iff, rs_nash_symm_iff]
  constructor
  · intro h
    have hA0 : A ≤ 0 := by
      by_contra hA
      push Not at hA
      obtain ⟨x, hx⟩ := hm
      have h1 := h (0, x)
      simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, not_le.2 hA] at h1
      linarith
    have h2 := h (0, w)
    simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, hA0] at h2
    have hA : A = 0 := by linarith
    refine ⟨hA, fun x => ?_⟩
    have h3 := h (0, x)
    simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, hA] at h3
    simpa [rsDirectProfit] using h3
  · rintro ⟨hA, h⟩ ⟨A', x⟩
    subst hA
    have hc := h c
    simp only [rsDirectProfit, sub_self, zero_mul] at hc
    simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, mul_zero, zero_add]
    split_ifs with hA'
    · have := h x
      simp only [rsDirectProfit] at this
      linarith
    · exact hc

/-- **Review Exercise 19 (ii)** (Tirole, p. 465): the outcome is the same as in (i). In a
symmetric stage-1 equilibrium `(A, p_w)` the retail price (`p_w`, by
`review_exercise_19_ii_bertrand`) satisfies `(p_w − c)/p_w = 1/ε(p_w)`. -/
theorem review_exercise_19_ii_outcome {c A w D₁ : ℝ} {D : ℝ → ℝ → ℝ} {Dm : ℝ → ℝ}
    (hm : ∃ x, 0 < (x - c) * Dm x)
    (hN : MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsTwoRetailerPayoff c D Dm))
        (fun _ => (A, w)))
    (hD : HasDerivAt (fun x => D x w) D₁ w) (hq : 0 < D w w) (hw : w ≠ 0) :
    A = 0 ∧ (w - c) / w = 1 / TIO.Monopoly.elasticity D₁ (D w w) w := by
  obtain ⟨hA, hi⟩ := (review_exercise_19_ii hm).1 hN
  exact ⟨hA, review_exercise_19_i hi hD hq hw⟩

/-! ### (iii) Exclusive retailers -/

/-- Retailer `i`'s stage-2 variable profit `(p_i* − p_{w_i}) D(p_i*, p_j*)` in Review
Exercise 19 (iii), where `r x y` is retailer `i`'s equilibrium retail price when its wholesale
price is `x` and the rival's is `y`, so `p_i* = r(p_{w_i}, p_{w_j})`, `p_j* = r(p_{w_j},
p_{w_i})` (the retail game is symmetric). -/
def rsETRetailProfit (D r : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (r x y - x) * D (r x y) (r y x)

/-- `r` gives the stage-2 Nash equilibrium retail prices of Review Exercise 19 (iii): for all
wholesale prices, `p_i* = r(p_{w_i}, p_{w_j})` maximises `(p_i − p_{w_i}) D(p_i, p_j*)`. -/
def IsRSRetailNash (D r : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y p, (p - x) * D p (r y x) ≤ rsETRetailProfit D r x y

/-- Manufacturer `i`'s stage-1 payoff in Review Exercise 19 (iii) from the contract `(A_i,
p_{w_i})` against the rival's wholesale price `p_{w_j}`: the exclusive retailer accepts iff the
fee does not exceed its stage-2 profit; the manufacturer then collects `A_i` plus
`(p_{w_i} − c)` per unit sold at the retail prices `r`. The rival's retailer is taken to carry
the rival brand. -/
noncomputable def rsETPayoff (c : ℝ) (D r : ℝ → ℝ → ℝ) (s t : ℝ × ℝ) : ℝ :=
  if s.1 ≤ rsETRetailProfit D r s.2 t.2 then s.1 + (s.2 - c) * D (r s.2 t.2) (r t.2 s.2) else 0

/-- The reduced stage-1 profit `(p_i* − c) D(p_i*, p_j*)` as a function of the wholesale prices
(Review Exercise 19 (iii)). -/
def rsETProfit (c : ℝ) (D r : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (r x y - c) * D (r x y) (r y x)

/-- **Review Exercise 19 (iii)**, the fee (Tirole, p. 466). With stage-2 retail equilibrium
prices `r`, and some wholesale price against `p_w` earning a positive reduced profit, a
symmetric contract profile `(A, p_w)` is a Nash equilibrium of the stage-1 game iff the fee
equals the retailer's stage-2 profit, `A = [p_i* − p_w] D_i(p_i*, p_j*)`, and `p_w` is a
symmetric equilibrium of the game in wholesale prices with payoff `(p_i* − c) D_i(p_i*, p_j*)`. -/
theorem review_exercise_19_iii_fee {c A w : ℝ} {D r : ℝ → ℝ → ℝ} (hR : IsRSRetailNash D r)
    (hpos : ∃ x, 0 < rsETProfit c D r x w) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsETPayoff c D r)) (fun _ => (A, w)) ↔
      A = rsETRetailProfit D r w w ∧ ∀ x, rsETProfit c D r x w ≤ rsETProfit c D r w w := by
  rw [rs_nash_symm_iff]
  have hsplit : ∀ x y, rsETProfit c D r x y =
      rsETRetailProfit D r x y + (x - c) * D (r x y) (r y x) := by
    intro x y
    unfold rsETProfit rsETRetailProfit
    ring
  constructor
  · intro h
    have hA : A ≤ rsETRetailProfit D r w w := by
      by_contra hA
      obtain ⟨x, hx⟩ := hpos
      have h1 := h (rsETRetailProfit D r x w, x)
      simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h1
      rw [hsplit] at hx
      linarith
    have h2 := h (rsETRetailProfit D r w w, w)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h2
    have hAe : A = rsETRetailProfit D r w w := le_antisymm hA (by linarith)
    refine ⟨hAe, fun x => ?_⟩
    have h3 := h (rsETRetailProfit D r x w, x)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h3
    rw [hsplit, hsplit]
    linarith
  · rintro ⟨hA, h⟩ ⟨A', x⟩
    have h0 := hR c w c
    rw [sub_self, zero_mul] at h0
    have hcc : rsETProfit c D r c w = rsETRetailProfit D r c w := by
      rw [hsplit, sub_self, zero_mul, add_zero]
    have hx := h x
    rw [hsplit, hsplit] at hx
    simp only [rsETPayoff, hA, le_refl, ↓reduceIte]
    split_ifs with hA'
    · linarith
    · have hc2 := h c
      rw [hcc, hsplit w w] at hc2
      linarith

/-- **Review Exercise 19 (iii)** (Tirole, p. 466). Suppose the stage-1 wholesale price `p_w`
maximises the reduced profit `(p_i* − c) D(p_i*, p_j*)` against `p_w` (a symmetric equilibrium,
`review_exercise_19_iii_fee`), with retail price `p = r(p_w, p_w)`. Assume `D` is (Fréchet)
differentiable at `(p, p)` with partials `D₁`, `D₂`, the retail responses are differentiable,
`P = ∂p₁*/∂p_{w₁}`, `Q = ∂p₁*/∂p_{w₂}` (so `∂p_j*/∂p_{w_i} = Q` by symmetry), demand is
positive and `m > 0`. Then `(p − c)/p = 1/(ε − ε̃ m̃/m)`, all evaluated at the symmetric point. -/
theorem review_exercise_19_iii {c w p P Q D₁ D₂ : ℝ} {D r : ℝ → ℝ → ℝ}
    (hN : ∀ x, rsETProfit c D r x w ≤ rsETProfit c D r w w) (hp : r w w = p)
    (hP : HasDerivAt (fun x => r x w) P w) (hQ : HasDerivAt (fun x => r w x) Q w)
    (hD : HasFDerivAt (fun q : ℝ × ℝ => D q.1 q.2)
      (D₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, p))
    (hq : 0 < D p p) (hm : 0 < rsResponseElasticity P p w) :
    (p - c) / p = 1 / (TIO.Monopoly.elasticity D₁ (D p p) p -
      rsCrossElasticity D₂ (D p p) p * rsResponseElasticity Q p w /
        rsResponseElasticity P p w) := by
  subst hp
  have hγ : HasDerivAt (fun x => (r x w, r w x)) (P, Q) w := hP.prodMk hQ
  have hDγ := hD.comp_hasDerivAt w hγ
  have hf : HasDerivAt (fun x => rsETProfit c D r x w)
      (P * D (r w w) (r w w) + (r w w - c) * (D₁ * P + D₂ * Q)) w := by
    have h := (hP.sub_const c).mul hDγ
    simp only [comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h
    exact h
  have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hN) hf
  set p := r w w with hpdef
  set q := D p p with hqdef
  have hm' := hm
  unfold rsResponseElasticity at hm'
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hm'
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hm'
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hm'
    exact lt_irrefl 0 hm'
  have hpc : p - c ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hfoc
    exact mul_ne_zero hP0 hq.ne' hfoc
  have hS : D₁ * P + D₂ * Q = -(P * q) / (p - c) := by
    field_simp
    linarith
  have key : TIO.Monopoly.elasticity D₁ q p -
      rsCrossElasticity D₂ q p * rsResponseElasticity Q p w / rsResponseElasticity P p w =
      -(p * (D₁ * P + D₂ * Q)) / (q * P) := by
    unfold TIO.Monopoly.elasticity rsCrossElasticity rsResponseElasticity
    field_simp
    ring
  rw [key, hS]
  field_simp

/-- **Review Exercise 19 (iii)** (Tirole, p. 466): at given elasticities, the exclusive-
retailer markup `1/(ε − ε̃ m̃/m)` exceeds the markup `1/ε` of (i)-(ii) when `ε̃, m, m̃ > 0` and
`ε − ε̃ m̃/m > 0`. -/
theorem review_exercise_19_iii_markup {ε εt m mt : ℝ} (hεt : 0 < εt) (hm : 0 < m) (hmt : 0 < mt)
    (hpos : 0 < ε - εt * mt / m) : 1 / ε < 1 / (ε - εt * mt / m) := by
  apply one_div_lt_one_div_of_lt hpos
  have : 0 < εt * mt / m := by positivity
  linarith

/-! ### Linear instances -/

/-- Linear differentiated demand `q_i = 12 − 2p_i + p_j` (instances of Review Exercise 19). -/
def rsLinDemand (x y : ℝ) : ℝ := 12 - 2 * x + y

/-- The same demand truncated at zero, `max(12 − 2p_i + p_j, 0)` (Review Exercise 19 (ii)). -/
noncomputable def rsLinDemandPos (x y : ℝ) : ℝ := max (12 - 2 * x + y) 0

/-- A brand's demand `max(12 − 2p, 0)` when the rival brand is not sold (instance of Review
Exercise 19 (ii)). -/
noncomputable def rsLinMonopolyDemand (x : ℝ) : ℝ := max (12 - 2 * x) 0

/-- The stage-2 equilibrium retail price `(60 + 8p_{w_i} + 2p_{w_j})/15` of exclusive
retailers facing `rsLinDemand` (instance of Review Exercise 19 (iii)). -/
noncomputable def rsLinResponse (x y : ℝ) : ℝ := (60 + 8 * x + 2 * y) / 15

/-- For each rival price `y`, `max(12 − 2p + y, 0)` is an MWG Bertrand demand with choke price
`(12 + y)/2`. -/
theorem rs_linPos_bertrand (y : ℝ) :
    MWG.MarketPower.IsBertrandDemand (fun p => rsLinDemandPos p y) ((12 + y) / 2) where
  cont := ((continuous_const.sub (continuous_const.mul continuous_id)).add
    continuous_const).max continuous_const
  nonneg _ := le_max_right _ _
  strictAnti p p' hpp' hpos := by
    simp only [rsLinDemandPos] at hpos ⊢
    have h1 : 0 < 12 - 2 * p' + y := by
      rcases lt_max_iff.mp hpos with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    rw [max_eq_left h1.le, max_eq_left (by linarith)]
    linarith
  zero p hp := by
    simp only [rsLinDemandPos]
    exact max_eq_right (by linarith)

/-- **Review Exercise 19 (i)**, instance (Tirole, p. 465). With `q_i = 12 − 2p_i + p_j` and
`c = 1`, `p = 14/3` is the unique symmetric Nash equilibrium price; it is also an equilibrium
with the demand truncated at zero; and it satisfies `(p − c)/p = 1/ε(p)` with `ε = 14/11`
(`review_exercise_19_i` applies). -/
theorem review_exercise_19_i_instance :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemand))
        (fun _ => 14 / 3) ∧
      (∀ p, MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemand))
        (fun _ => p) → p = 14 / 3) ∧
      MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemandPos))
        (fun _ => 14 / 3) ∧
      ((14 / 3 : ℝ) - 1) / (14 / 3) =
        1 / TIO.Monopoly.elasticity (-2) (rsLinDemand (14 / 3) (14 / 3)) (14 / 3) ∧
      TIO.Monopoly.elasticity (-2) (rsLinDemand (14 / 3) (14 / 3)) (14 / 3) = 14 / 11 := by
  have hN : MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemand))
      (fun _ => (14 / 3 : ℝ)) := by
    rw [rs_nash_symm_iff]
    intro t
    simp only [rsDirectProfit, rsLinDemand]
    nlinarith [sq_nonneg (t - 14 / 3)]
  have hd : HasDerivAt (fun x => rsLinDemand x (14 / 3)) (-2) (14 / 3) := by
    have h := (((hasDerivAt_id (14 / 3 : ℝ)).const_mul 2).const_sub 12).add_const (14 / 3 : ℝ)
    simp only [id, mul_one] at h
    exact h
  refine ⟨hN, ?_, ?_, review_exercise_19_i hN hd (by norm_num [rsLinDemand]) (by norm_num), ?_⟩
  · intro p hp
    have h := (rs_nash_symm_iff _ _).1 hp ((14 + p) / 4)
    simp only [rsDirectProfit, rsLinDemand] at h
    have hsq : (p - (14 + p) / 4) ^ 2 ≤ 0 := by nlinarith
    have h0 : p - (14 + p) / 4 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (le_antisymm hsq (sq_nonneg _))
    linarith
  · rw [rs_nash_symm_iff]
    intro t
    simp only [rsDirectProfit, rsLinDemandPos]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 12 - 2 * (14 / 3) + 14 / 3)]
    rcases le_total (12 - 2 * t + 14 / 3) 0 with h | h
    · rw [max_eq_right h]
      norm_num
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (t - 14 / 3)]
  · norm_num [TIO.Monopoly.elasticity, rsLinDemand]

/-- **Review Exercise 19 (ii)**, instance (Tirole, p. 465). With demand `max(12 − 2p_i + p_j, 0)`,
`c = 1` and monopoly demand `max(12 − 2p, 0)`: the contracts `A_i = 0`, `p_{w_i} = 14/3` form a
symmetric stage-1 equilibrium earning each manufacturer `242/9`, and in stage 2 all four
retailers price at `14/3` (the price of (i)) and earn zero. -/
theorem review_exercise_19_ii_instance :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
        (rsGame (rsTwoRetailerPayoff 1 rsLinDemandPos rsLinMonopolyDemand))
        (fun _ => ((0 : ℝ), (14 / 3 : ℝ))) ∧
      rsTwoRetailerPayoff 1 rsLinDemandPos rsLinMonopolyDemand (0, 14 / 3) (0, 14 / 3) =
        242 / 9 ∧
      MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame rsLinDemandPos fun _ => 14 / 3)
        (fun _ => 14 / 3) ∧
      ∀ ik, (rsRetailGame rsLinDemandPos fun _ => 14 / 3).payoff ik (fun _ => 14 / 3) = 0 := by
  have hm : ∃ x : ℝ, 0 < (x - 1) * rsLinMonopolyDemand x :=
    ⟨2, by norm_num [rsLinMonopolyDemand]⟩
  obtain ⟨-, -, hi, -⟩ := review_exercise_19_i_instance
  obtain ⟨h1, h2, -⟩ := review_exercise_19_ii_bertrand (D := rsLinDemandPos)
    (w := fun _ => 14 / 3) (pbar := fun _ => (12 + 14 / 3) / 2)
    (fun _ => rs_linPos_bertrand _) (fun _ => by norm_num)
    (fun _ => by norm_num [rsLinDemandPos])
  refine ⟨(review_exercise_19_ii hm).2 ⟨rfl, hi⟩, ?_, h1, h2⟩
  norm_num [rsTwoRetailerPayoff, rsLinDemandPos]

/-- The retail prices `rsLinResponse` are the stage-2 Nash equilibrium of exclusive retailers
facing `q_i = 12 − 2p_i + p_j` (Review Exercise 19 (iii)). -/
theorem rs_linResponse_retailNash : IsRSRetailNash rsLinDemand rsLinResponse := by
  intro x y p
  simp only [rsETRetailProfit, rsLinDemand, rsLinResponse]
  nlinarith [sq_nonneg (p - (60 + 8 * x + 2 * y) / 15)]

/-- **Review Exercise 19 (iii)**, instance (Tirole, p. 466). With `q_i = 12 − 2p_i + p_j`,
`c = 1` and exclusive retailers: the contracts `A_i = 49/2` (the retailer's stage-2 profit),
`p_{w_i} = 3/2` form a symmetric stage-1 equilibrium, the only one with trade; the retail price is
`5`, the response elasticities are `m = 4/25 > 0`, `m̃ = 1/25 > 0`, and
`(p − c)/p = 1/(ε − ε̃ m̃/m)` (`review_exercise_19_iii` applies; `ε = 10/7`, `ε̃ = 5/7`). -/
theorem review_exercise_19_iii_instance :
    IsRSRetailNash rsLinDemand rsLinResponse ∧
      MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsETPayoff 1 rsLinDemand rsLinResponse))
        (fun _ => ((49 / 2 : ℝ), (3 / 2 : ℝ))) ∧
      (∀ A w, MWG.SimultaneousMoveGames.IsNashEquilibrium
        (rsGame (rsETPayoff 1 rsLinDemand rsLinResponse)) (fun _ => (A, w)) →
        A ≤ rsETRetailProfit rsLinDemand rsLinResponse w w → A = 49 / 2 ∧ w = 3 / 2) ∧
      rsLinResponse (3 / 2) (3 / 2) = 5 ∧
      rsResponseElasticity (8 / 15) 5 (3 / 2) = 4 / 25 ∧
      rsResponseElasticity (2 / 15) 5 (3 / 2) = 1 / 25 ∧
      ((5 : ℝ) - 1) / 5 = 1 / (TIO.Monopoly.elasticity (-2) (rsLinDemand 5 5) 5 -
        rsCrossElasticity 1 (rsLinDemand 5 5) 5 * rsResponseElasticity (2 / 15) 5 (3 / 2) /
          rsResponseElasticity (8 / 15) 5 (3 / 2)) := by
  have hR := rs_linResponse_retailNash
  have hmax : ∀ x, rsETProfit 1 rsLinDemand rsLinResponse x (3 / 2) ≤
      rsETProfit 1 rsLinDemand rsLinResponse (3 / 2) (3 / 2) := by
    intro x
    simp only [rsETProfit, rsLinDemand, rsLinResponse]
    nlinarith [sq_nonneg (x - 3 / 2)]
  have hNE : MWG.SimultaneousMoveGames.IsNashEquilibrium
      (rsGame (rsETPayoff 1 rsLinDemand rsLinResponse)) (fun _ => ((49 / 2 : ℝ), (3 / 2 : ℝ))) :=
    (review_exercise_19_iii_fee hR ⟨3 / 2, by norm_num [rsETProfit, rsLinDemand, rsLinResponse]⟩).2
      ⟨by norm_num [rsETRetailProfit, rsLinDemand, rsLinResponse], hmax⟩
  have hP : HasDerivAt (fun x => rsLinResponse x (3 / 2)) (8 / 15) (3 / 2) := by
    have h := (((hasDerivAt_id (3 / 2 : ℝ)).const_mul (8 / 15 : ℝ)).add_const (21 / 5 : ℝ))
    have he : (fun x => rsLinResponse x (3 / 2)) = fun x => 8 / 15 * id x + 21 / 5 := by
      funext x
      simp only [rsLinResponse, id]
      ring
    rw [he]
    simpa using h
  have hQ : HasDerivAt (fun x => rsLinResponse (3 / 2) x) (2 / 15) (3 / 2) := by
    have h := (((hasDerivAt_id (3 / 2 : ℝ)).const_mul (2 / 15 : ℝ)).add_const (24 / 5 : ℝ))
    have he : (fun x => rsLinResponse (3 / 2) x) = fun x => 2 / 15 * id x + 24 / 5 := by
      funext x
      simp only [rsLinResponse, id]
      ring
    rw [he]
    simpa using h
  have hD : HasFDerivAt (fun q : ℝ × ℝ => rsLinDemand q.1 q.2)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((5 : ℝ), (5 : ℝ)) := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((5 : ℝ), (5 : ℝ)))).const_mul 2).const_sub 12
      |>.add (hasFDerivAt_snd (𝕜 := ℝ) (p := ((5 : ℝ), (5 : ℝ))))
    refine h.congr_fderiv ?_
    ext <;> simp
  refine ⟨hR, hNE, ?_, by norm_num [rsLinResponse], by norm_num [rsResponseElasticity],
    by norm_num [rsResponseElasticity], ?_⟩
  · intro A w hN hA
    have h := (rs_nash_symm_iff _ _).1 hN
    have h2 := h (rsETRetailProfit rsLinDemand rsLinResponse w w, w)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h2
    have hAe : A = rsETRetailProfit rsLinDemand rsLinResponse w w := le_antisymm hA (by linarith)
    have h3 := h (rsETRetailProfit rsLinDemand rsLinResponse ((330 + 4 * w) / 224) w,
      (330 + 4 * w) / 224)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h3
    rw [hAe] at h3
    simp only [rsETRetailProfit, rsLinDemand, rsLinResponse] at h3
    have hsq : (w - (330 + 4 * w) / 224) ^ 2 ≤ 0 := by nlinarith
    have h0 : w - (330 + 4 * w) / 224 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (le_antisymm hsq (sq_nonneg _))
    have hw : w = 3 / 2 := by linarith
    refine ⟨?_, hw⟩
    rw [hAe, hw]
    norm_num [rsETRetailProfit, rsLinDemand, rsLinResponse]
  · have h5 : rsLinResponse (3 / 2) (3 / 2) = 5 := by norm_num [rsLinResponse]
    exact review_exercise_19_iii hmax h5 hP hQ (h5 ▸ hD) (by norm_num [rsLinDemand])
      (by norm_num [rsResponseElasticity])

/-- **Review Exercise 19 (iii)**, private desirability of retail competition (Tirole, p. 466),
for the linear instance: exclusive territories (no intrabrand competition) raise the
equilibrium retail price from `14/3` ((i) and (ii)) to `5` and each manufacturer's profit from
`242/9` to `28`, so manufacturers prefer to suppress retail competition. -/
theorem review_exercise_19_iii_private :
    (14 / 3 : ℝ) < rsLinResponse (3 / 2) (3 / 2) ∧
      rsDirectProfit 1 rsLinDemand (14 / 3) (14 / 3) = 242 / 9 ∧
      rsETPayoff 1 rsLinDemand rsLinResponse (49 / 2, 3 / 2) (49 / 2, 3 / 2) = 28 ∧
      rsTwoRetailerPayoff 1 rsLinDemandPos rsLinMonopolyDemand (0, 14 / 3) (0, 14 / 3) <
        rsETPayoff 1 rsLinDemand rsLinResponse (49 / 2, 3 / 2) (49 / 2, 3 / 2) := by
  have hET : rsETPayoff 1 rsLinDemand rsLinResponse (49 / 2, 3 / 2) (49 / 2, 3 / 2) = 28 := by
    norm_num [rsETPayoff, rsETRetailProfit, rsLinDemand, rsLinResponse]
  obtain ⟨-, h2, -⟩ := review_exercise_19_ii_instance
  refine ⟨by norm_num [rsLinResponse], by norm_num [rsDirectProfit, rsLinDemand], hET, ?_⟩
  rw [h2, hET]
  norm_num

end TIO.VerticalControl
