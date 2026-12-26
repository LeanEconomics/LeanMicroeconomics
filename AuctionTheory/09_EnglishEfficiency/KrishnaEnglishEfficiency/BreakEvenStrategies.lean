/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenPath
import KrishnaEnglishEfficiency.SecondPriceAuction

/-!
# Efficient equilibria of the English auction

Krishna, *Auction Theory*, Sections 9.2, 9.4 and 9.5, pp. 131-141.

`breakEvenStrategy V` is the profile of strategies `β_i^A` of Lemma 9.1. Given the exit prices of
the bidders outside `A`, a bidder infers their signals (`inferredCaps`), and stays until the
break-even path of the subauction reaches his own signal.

* `lemma_9_1`: this is an ex post equilibrium, against *every* plan of a deviating bidder and at
  *every* profile of signals, including those at which several bidders leave simultaneously.
* `lemma_9_3`: a profile that follows the break-even conditions in every subauction, up to the
  price at which some active bidder reaches his highest signal, is efficient.
* `proposition_9_1` and `proposition_9_2`: existence of an efficient ex post equilibrium under the
  single crossing condition for two bidders, and under the average crossing condition in general.

Lemma 9.1 is false if the functions `φ_i` are only required to satisfy the break-even conditions
up to `min_i φ_i⁻¹(ω_i)`, as in the book: see `lemma_9_1_printed_false` in the module
`BreakEvenCounterexample`. Here the conditions continue after that price for the bidders who have
not reached their highest signals.
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*} [Fintype ι]

/-! ### Inference -/

/-- If two break-even paths agree up to the price `t`, so do exit prices up to `t`. -/
theorem exitTime_congr {V : Valuations ι} (H : HasBreakEvenPaths V) {c c' : ι → ℝ}
    (hc : c ∈ V.box) (hc' : c' ∈ V.box) {t : ℝ} (ht : 0 ≤ t)
    (heq : ∀ p ∈ Set.Icc 0 t, breakEvenPath V c' p = breakEvenPath V c p) {i : ι} {y : ℝ}
    (hy : y ≤ c i) (hy' : y ≤ c' i) :
    (exitTime V c i y ≤ t → exitTime V c' i y = exitTime V c i y) ∧
      (t < exitTime V c i y → t < exitTime V c' i y) := by
  constructor
  · intro h
    have h0 := exitTime_nonneg (V := V) (c := c) i y
    refine le_antisymm ?_ ?_
    · rw [exitTime_le_iff H hc' hy' h0, heq _ ⟨h0, h⟩]
      exact (exitTime_le_iff H hc hy h0).1 le_rfl
    · by_contra hlt
      rw [not_le] at hlt
      have h0' := exitTime_nonneg (V := V) (c := c') i y
      have h1 := (exitTime_le_iff H hc' hy' h0').1 le_rfl
      rw [heq _ ⟨h0', hlt.le.trans h⟩, ← exitTime_le_iff H hc hy h0'] at h1
      exact absurd h1 (not_le.2 hlt)
  · intro h
    rw [lt_exitTime_iff H hc' hy' ht, heq _ ⟨ht, le_rfl⟩, ← lt_exitTime_iff H hc hy ht]
    exact h

/-- Higher signals leave at higher prices (Krishna, p. 137: the strategies are increasing). -/
theorem exitTime_strictMono {V : Valuations ι} (H : HasBreakEvenPaths V) {c : ι → ℝ}
    (hc : c ∈ V.box) (i : ι) : StrictMonoOn (exitTime V c i) (Set.Icc 0 (c i)) := by
  intro t ht t' ht' htt
  rw [lt_exitTime_iff H hc ht'.2 (exitTime_nonneg i t), breakEvenPath_exitTime H hc ht.1 ht.2]
  exact htt

/-- **The signals of the bidders who have left can be inferred** (Krishna, p. 137). If they left at
the prices `q` according to the break-even conditions, then `q` determines their signals. -/
theorem inference_unique {V : Valuations ι} (H : HasBreakEvenPaths V) {A : Finset ι} {q : ι → ℝ}
    {c c' : ι → ℝ} (hc : c ∈ V.box) (hc' : c' ∈ V.box) (hA : ∀ i ∈ A, c i = V.ω i)
    (hA' : ∀ i ∈ A, c' i = V.ω i) (hq : ∀ k, k ∉ A → exitTime V c k (c k) = q k)
    (hq' : ∀ k, k ∉ A → exitTime V c' k (c' k) = q k) : c = c' := by
  classical
  by_contra hne
  have hD : (Finset.univ.filter fun k => c k ≠ c' k).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image _ q hD
  have hDA : ∀ k, c k ≠ c' k → k ∉ A := fun k hk hkA => hk ((hA k hkA).trans (hA' k hkA).symm)
  have hk₀' := (Finset.mem_filter.1 hk₀).2
  have hT0 : 0 ≤ q k₀ := hq k₀ (hDA k₀ hk₀') ▸ exitTime_nonneg k₀ _
  -- both paths agree up to `q k₀` with the path on which the doubtful caps are removed
  set e : ι → ℝ := fun k => if c k = c' k then c k else V.ω k with he
  have hebox : e ∈ V.box := by
    constructor
    · intro k
      by_cases h : c k = c' k
      · simp only [he, h, ↓reduceIte]; exact hc'.1 k
      · simp only [he, h, ↓reduceIte]; exact (V.ω_pos k).le
    · intro k
      by_cases h : c k = c' k
      · simp only [he, h, ↓reduceIte]; exact hc'.2 k
      · simp only [he, h, ↓reduceIte, le_refl]
  have key : ∀ d ∈ V.box, (∀ k, k ∉ A → exitTime V d k (d k) = q k) →
      (∀ k, d k ≠ e k → c k ≠ c' k) → breakEvenPath V e (q k₀) = breakEvenPath V d (q k₀) := by
    intro d hd hdq hde
    refine breakEvenPath_agree H hd hebox (T := q k₀) (fun p hp hpT k hk => ?_) ⟨hT0, le_rfl⟩
    have hkD := hde k hk
    have h1 : breakEvenPath V d p k < d k := by
      rw [← lt_exitTime_iff H hd le_rfl hp, hdq k (hDA k hkD)]
      exact hpT.trans_le (hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hkD⟩))
    refine ⟨h1, h1.trans_le ?_⟩
    simp only [he, hkD, ↓reduceIte]
    exact hd.2 k
  have h1 := key c hc hq fun k hk h => hk (by simp only [he, h, ↓reduceIte])
  have h2 := key c' hc' hq' fun k hk h => hk (by simp only [he, h, ↓reduceIte])
  have h3 := breakEvenPath_exitTime H hc (hc.1 k₀) le_rfl
  have h4 := breakEvenPath_exitTime H hc' (hc'.1 k₀) le_rfl
  rw [hq k₀ (hDA k₀ hk₀'), ← h1, h2] at h3
  rw [hq' k₀ (hDA k₀ hk₀')] at h4
  exact hk₀' (h3.symm.trans h4)

open Classical in
/-- The caps of the subauction with active bidders `A`, inferred from the exit prices `q` of the
others: the highest signal for each `i ∈ A`, and for each `k ∉ A` the signal at which he would
leave at `q k`. (If no signals explain the prices, all caps are the highest signals.) -/
noncomputable def inferredCaps (V : Valuations ι) (A : Finset ι) (q : ι → ℝ) : ι → ℝ :=
  if h : ∃ c ∈ V.box, (∀ i ∈ A, c i = V.ω i) ∧ ∀ k, k ∉ A → exitTime V c k (c k) = q k then
    h.choose else V.ω

/-- **The strategies of Lemma 9.1** (Krishna, p. 137): `β_i^A(x_i, x_{N∖A}) = φ_i⁻¹(x_i)`, with
`x_{N∖A}` inferred from the exit prices. -/
noncomputable def breakEvenStrategy (V : Valuations ι) (i : ι) (t : ℝ) : ExitPlan ι := fun A q =>
  exitTime V (inferredCaps V A q) i t

/-- Correct inference. -/
theorem inferredCaps_eq {V : Valuations ι} (H : HasBreakEvenPaths V) {A : Finset ι} {q : ι → ℝ}
    {c : ι → ℝ} (hc : c ∈ V.box) (hA : ∀ i ∈ A, c i = V.ω i)
    (hq : ∀ k, k ∉ A → exitTime V c k (c k) = q k) : inferredCaps V A q = c := by
  have h : ∃ c ∈ V.box, (∀ i ∈ A, c i = V.ω i) ∧ ∀ k, k ∉ A → exitTime V c k (c k) = q k :=
    ⟨c, hc, hA, hq⟩
  simp only [inferredCaps, h, ↓reduceDIte]
  exact inference_unique H h.choose_spec.1 hc h.choose_spec.2.1 hA h.choose_spec.2.2 hq

/-- **(9.8)** (Krishna, pp. 138-139). In the subauction with caps `c` let bidder `j` leave at the
price `p`, revealing the signal `t ≤ c_j`. The inverse strategies of the next subauction, with
caps `c'`, agree with those of the present one at `p`, and so `φ'_i(p') ≥ φ_i(p)` for `p' ≥ p`. -/
theorem equation_9_8 [DecidableEq ι] {V : Valuations ι} (H : HasBreakEvenPaths V) {c : ι → ℝ}
    (hc : c ∈ V.box) {j : ι} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ c j) :
    breakEvenPath V (Function.update c j t) (exitTime V c j t) =
        breakEvenPath V c (exitTime V c j t) ∧
      ∀ p', exitTime V c j t ≤ p' →
        breakEvenPath V c (exitTime V c j t) ≤ breakEvenPath V (Function.update c j t) p' := by
  have h0 := exitTime_nonneg (V := V) (c := c) j t
  have hc' : Function.update c j t ∈ V.box :=
    Valuations.update_mem_Icc hc ⟨ht0, ht.trans (hc.2 j)⟩
  have h1 : breakEvenPath V (Function.update c j t) (exitTime V c j t) =
      breakEvenPath V c (exitTime V c j t) := by
    refine breakEvenPath_agree H hc hc' (T := exitTime V c j t) (fun p hp hpT i hi => ?_)
      ⟨h0, le_rfl⟩
    have hij : i = j := by
      by_contra h
      exact hi (by rw [Function.update_of_ne h])
    subst hij
    have h2 := (lt_exitTime_iff H hc ht hp).1 hpT
    exact ⟨h2.trans_le ht, by rwa [Function.update_self]⟩
  exact ⟨h1, fun p' hp' => h1 ▸ breakEvenPath_mono H hc' h0 hp'⟩

/-! ### Break-even strategies produce regular plans -/

variable [DecidableEq ι]

/-- The caps when the bidders outside `J` have the signals `x` and those in `J` stay in the auction
as if they had their highest signals. -/
def capsWith (V : Valuations ι) (J : Finset ι) (x : ι → ℝ) : ι → ℝ := fun i =>
  if i ∈ J then V.ω i else x i

/-- These caps are a signal profile. -/
theorem capsWith_mem {V : Valuations ι} (J : Finset ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    capsWith V J x ∈ V.box := by
  constructor
  · intro i
    by_cases h : i ∈ J
    · simp only [capsWith, h, ↓reduceIte]; exact (V.ω_pos i).le
    · simp only [capsWith, h, ↓reduceIte]; exact hx.1 i
  · intro i
    by_cases h : i ∈ J
    · simp only [capsWith, h, ↓reduceIte, le_refl]
    · simp only [capsWith, h, ↓reduceIte]; exact hx.2 i

/-- The caps exceed the signals. -/
theorem le_capsWith {V : Valuations ι} (J : Finset ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    x ≤ capsWith V J x := by
  intro i
  by_cases h : i ∈ J
  · simp only [capsWith, h, ↓reduceIte]; exact hx.2 i
  · simp only [capsWith, h, ↓reduceIte, le_refl]

/-- **The subauctions fit together.** Suppose the bidders outside `A ⊇ J` have left at their exit
prices on the path with caps `capsWith V J x`, before the exit prices of the bidders in `A ∖ J`, of
which the lowest is `t`. Then the path of the subauction with active bidders `A` agrees with the
former path up to `t`, and gives the same exit prices to those who have left. -/
theorem subauction_agree {V : Valuations ι} (H : HasBreakEvenPaths V) {J A : Finset ι} (hJ : J ⊆ A)
    {x : ι → ℝ} (hx : x ∈ V.box) {q : ι → ℝ} {t : ℝ}
    (hq : ∀ k, k ∉ A → q k = exitTime V (capsWith V J x) k (x k))
    (hord : ∀ k, k ∉ A → ∀ i ∈ A \ J,
      exitTime V (capsWith V J x) k (x k) < exitTime V (capsWith V J x) i (x i))
    (hmin : ∀ i ∈ A \ J, t ≤ exitTime V (capsWith V J x) i (x i))
    (hex : ∃ i ∈ A \ J, t = exitTime V (capsWith V J x) i (x i)) :
    0 ≤ t ∧ (∀ p ∈ Set.Icc 0 t, breakEvenPath V (capsWith V A x) p =
      breakEvenPath V (capsWith V J x) p) ∧ inferredCaps V A q = capsWith V A x ∧
      ∀ k, k ∉ A → exitTime V (capsWith V A x) k (x k) = q k := by
  have hcJ := capsWith_mem J hx
  have hcA := capsWith_mem A hx
  obtain ⟨i₀, hi₀, ht⟩ := hex
  have ht0 : 0 ≤ t := ht ▸ exitTime_nonneg i₀ _
  have hagree : ∀ p ∈ Set.Icc 0 t, breakEvenPath V (capsWith V A x) p =
      breakEvenPath V (capsWith V J x) p := by
    intro p hp
    refine breakEvenPath_agree H hcJ hcA (T := t) (fun r hr hrt i hi => ?_) hp
    have hiA : i ∈ A \ J := by
      rw [Finset.mem_sdiff]
      by_contra h
      by_cases hiJ : i ∈ J
      · exact hi (by simp only [capsWith, hiJ, hJ hiJ, ↓reduceIte])
      · have : i ∉ A := fun h' => h ⟨h', hiJ⟩
        exact hi (by simp only [capsWith, hiJ, this, ↓reduceIte])
    have h1 := (lt_exitTime_iff H hcJ (le_capsWith J hx i) hr).1 (hrt.trans_le (hmin i hiA))
    exact ⟨h1.trans_le (le_capsWith J hx i), h1.trans_le (le_capsWith A hx i)⟩
  have hexit : ∀ k, k ∉ A → exitTime V (capsWith V A x) k (x k) = q k := by
    intro k hk
    rw [hq k hk]
    refine (exitTime_congr H hcJ hcA ht0 hagree (le_capsWith J hx k) (le_capsWith A hx k)).1 ?_
    exact ht ▸ (hord k hk i₀ hi₀).le
  refine ⟨ht0, hagree, inferredCaps_eq H hcA (fun i hi => by simp only [capsWith, hi, ↓reduceIte])
    fun k hk => ?_, hexit⟩
  rw [show capsWith V A x k = x k by simp only [capsWith, hk, ↓reduceIte]]
  exact hexit k hk

/-- When all bidders outside `J` follow the break-even strategies, their plans are regular. Their
exit prices are those on the path with caps `capsWith V J x`. -/
theorem breakEvenStrategy_regular {V : Valuations ι} (H : HasBreakEvenPaths V) {J : Finset ι}
    {x : ι → ℝ} (hx : x ∈ V.box) {s : ι → ExitPlan ι}
    (hs : ∀ i, i ∉ J → s i = breakEvenStrategy V i (x i)) :
    RegularPlans J (fun i => exitTime V (capsWith V J x) i (x i)) s := by
  intro A q _ hJ hq _ hord t hmin hex i hi
  obtain ⟨ht0, hagree, hinf, -⟩ := subauction_agree H hJ hx hq hord hmin hex
  have h := exitTime_congr H (capsWith_mem J hx) (capsWith_mem A hx) ht0 hagree
    (le_capsWith J hx i) (le_capsWith A hx i)
  rw [hs i (Finset.mem_sdiff.1 hi).2, breakEvenStrategy, hinf]
  exact ⟨fun h1 => (h.1 h1.le).trans h1, h.2⟩

omit [DecidableEq ι] in
/-- If the exit price of bidder `i` is the highest at the signals `x`, then at that price the
break-even path with caps `x` has reached `x`, his value equals the price, and it is maximal. -/
theorem maximal_of_last {V : Valuations ι} (H : HasBreakEvenPaths V) {x : ι → ℝ} (hx : x ∈ V.box)
    {i : ι} (hi : ∀ k, exitTime V x k (x k) ≤ exitTime V x i (x i)) :
    V.v i x = exitTime V x i (x i) ∧ IsMaximal V.v x i := by
  have h0 := exitTime_nonneg (V := V) (c := x) i (x i)
  have h1 : breakEvenPath V x (exitTime V x i (x i)) = x := by
    funext k
    exact le_antisymm ((breakEvenPath_spec H hx h0).2.1 k)
      ((exitTime_le_iff H hx le_rfl h0).1 (hi k))
  have h2 := v_exitTime H hx (i := i) (t := x i) le_rfl
  rw [h1] at h2
  refine ⟨h2, fun k => ?_⟩
  have h3 := ((breakEvenPath_spec H hx h0).2.2 k).1
  rwa [h1, ← h2] at h3

omit [DecidableEq ι] in
/-- With no bidder set aside, the caps are the signals. -/
theorem capsWith_empty [DecidableEq ι] (V : Valuations ι) (x : ι → ℝ) : capsWith V ∅ x = x := by
  funext i; simp [capsWith]

/-- With one bidder the outcome does not depend on his plan. -/
theorem payoff_single {V : Valuations ι} (h1 : Fintype.card ι ≤ 1) (x : ι → ℝ)
    (s s' : ι → ExitPlan ι) (i : ι) : englishPayoff V x s i = englishPayoff V x s' i := by
  have h : ∀ s : ι → ExitPlan ι, clockFinal s = clockInit ι := fun s =>
    clockStage_eq_of_over (Nat.zero_le _) (Or.inl (by
      rw [clockStage_zero, clockInit, Finset.card_univ]; exact h1))
  have hc : (clockInit ι).active.card ≤ 1 := by rw [clockInit, Finset.card_univ]; exact h1
  simp only [englishPayoff, winners, salePrice, h, hc, ↓reduceIte]

/-! ### Lemma 9.1 -/

/-- **Lemma 9.1** (Krishna, p. 137). Suppose that for all caps the break-even conditions have a
unique continuous nondecreasing solution. Then the strategies `β_i^A = φ_i⁻¹` form an ex post
equilibrium of the English auction. No crossing condition is assumed. Deviating bidders may use any
plan, and no signal profile is excluded. -/
theorem lemma_9_1 {V : Valuations ι} (H : HasBreakEvenPaths V) :
    IsExPostEquilibrium V (breakEvenStrategy V) := by
  intro x hx j d
  rcases Nat.lt_or_ge 1 (Fintype.card ι) with hn | hn
  swap
  · exact (payoff_single hn x _ _ j).le
  set s := plansAt (breakEvenStrategy V) x with hs
  set c := capsWith V {j} x with hc
  have hcb : c ∈ V.box := capsWith_mem {j} hx
  have hck : ∀ k, k ≠ j → c k = x k := fun k hk => by
    simp only [hc, capsWith, Finset.mem_singleton, hk, ↓reduceIte]
  have hxc : x ≤ c := le_capsWith {j} hx
  set τ : ι → ℝ := fun i => exitTime V c i (x i) with hτ
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => exitTime_nonneg i _
  -- the highest exit price of the others
  have hne : (Finset.univ.erase j).Nonempty := by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hn j
    exact ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ τ hne
  have hk₀j := Finset.ne_of_mem_erase hk₀
  have hmax' : ∀ k, k ≠ j → τ k ≤ τ k₀ := fun k hk =>
    hmax k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  set P := τ k₀ with hP
  have hP0 : 0 ≤ P := hτ0 k₀
  have hprice : ∀ s' : ι → ExitPlan ι, (∀ i, i ≠ j → s' i = s i) → j ∈ winners s' →
      salePrice s' = P := by
    intro s' hs' hj
    have hreg : RegularPlans {j} τ s' := breakEvenStrategy_regular H hx fun i hi =>
      hs' i (by simpa using hi)
    obtain ⟨h1, k, hk, h2⟩ := hreg.price hτ0 hn hj
    exact le_antisymm (h2 ▸ hmax' k hk) (h1 k₀ hk₀j)
  -- the point at which the last of the others leaves
  set z := breakEvenPath V c P with hz
  have hzb : z ∈ V.box := breakEvenPath_mem H hcb hP0
  have hzk : ∀ k, k ≠ j → z k = x k := by
    intro k hk
    refine le_antisymm ?_ ((exitTime_le_iff H hcb (hxc k) hP0).1 (hmax' k hk))
    rw [← hck k hk]
    exact (breakEvenPath_spec H hcb hP0).2.1 k
  have hzv : V.v j z ≤ P := ((breakEvenPath_spec H hcb hP0).2.2 j).1
  -- the payoff from any plan
  have hdev : ∀ s' : ι → ExitPlan ι, (∀ i, i ≠ j → s' i = s i) →
      englishPayoff V x s' j ≤ max (V.v j x - P) 0 := by
    intro s' hs'
    by_cases hj : j ∈ winners s'
    · simp only [englishPayoff, hj, ↓reduceIte]
      rw [hprice s' hs' hj]
      have hc1 : (1 : ℝ) ≤ (winners s').card := by exact_mod_cast Finset.card_pos.2 ⟨j, hj⟩
      rw [div_le_iff₀ (by linarith)]
      have h1 := le_max_left (V.v j x - P) 0
      have h2 := le_max_right (V.v j x - P) 0
      nlinarith
    · simp only [englishPayoff, hj, ↓reduceIte]
      exact le_max_right _ _
  refine (hdev _ fun i hi => Function.update_of_ne hi _ _).trans (max_le ?_ ?_)
  · -- if winning is profitable, `j` wins
    by_cases hpos : V.v j x ≤ P
    · refine (sub_nonpos.2 hpos).trans ?_
      by_cases hj : j ∈ winners s
      · have hreg : RegularPlans ∅ (fun i => exitTime V x i (x i)) s := by
          have := breakEvenStrategy_regular H (J := ∅) hx (s := s) fun i _ => rfl
          rwa [capsWith_empty] at this
        have h1 := hreg.winners (fun i => exitTime_nonneg i _) hj
        have h2 := (maximal_of_last H hx h1.1).1
        simp only [englishPayoff, hj, ↓reduceIte]
        exact div_nonneg (by linarith [h1.2]) (Nat.cast_nonneg _)
      · simp only [englishPayoff, hj, ↓reduceIte, le_refl]
    · have hzx : z j < x j := by
        by_contra hle
        have : x ≤ z := fun k => by
          by_cases hk : k = j
          · rw [hk]; exact not_lt.1 hle
          · exact (hzk k hk).ge
        exact hpos ((V.v_mono j hx hzb this).trans hzv)
      have hreg : RegularPlans {j} τ s := breakEvenStrategy_regular H hx fun i _ => rfl
      have hwin : winners s = {j} := by
        refine hreg.wins hτ0 fun A q _ hjA hq _ hord t hmin hex => ?_
        obtain ⟨ht0, hagree, hinf, -⟩ := subauction_agree H (Finset.singleton_subset_iff.2 hjA) hx
          hq hord hmin hex
        have htP : t ≤ P := by
          obtain ⟨i, hi, rfl⟩ := hex
          exact hmax' i (by simpa using (Finset.mem_sdiff.1 hi).2)
        rw [show s j A q = exitTime V (inferredCaps V A q) j (x j) from rfl, hinf,
          lt_exitTime_iff H (capsWith_mem A hx) (le_capsWith A hx j) ht0,
          hagree t ⟨ht0, le_rfl⟩]
        exact (breakEvenPath_mono H hcb ht0 htP j).trans_lt hzx
      have hj : j ∈ winners s := by rw [hwin]; exact Finset.mem_singleton_self j
      simp only [englishPayoff, hj, ↓reduceIte]
      rw [hprice s (fun _ _ => rfl) hj, hwin, Finset.card_singleton, Nat.cast_one, div_one]
  · -- the equilibrium payoff is nonnegative
    by_cases hj : j ∈ winners s
    · have hreg : RegularPlans ∅ (fun i => exitTime V x i (x i)) s := by
        have := breakEvenStrategy_regular H (J := ∅) hx (s := s) fun i _ => rfl
        rwa [capsWith_empty] at this
      have h1 := hreg.winners (fun i => exitTime_nonneg i _) hj
      have h2 := (maximal_of_last H hx h1.1).1
      simp only [englishPayoff, hj, ↓reduceIte]
      exact div_nonneg (by linarith [h1.2]) (Nat.cast_nonneg _)
    · simp only [englishPayoff, hj, ↓reduceIte, le_refl]

/-! ### Lemma 9.3 -/

/-- **Strategies whose inverses satisfy the break-even conditions (9.6)** (Krishna, pp. 137, 140).
Consider a subauction with active bidders `A`, in which the others left at the exit prices `q` of
their signals `c_k`; let `P` be the price at which the first bidder in `A` reaches his highest
signal on the break-even path. A bidder in `A` whose signal the path reaches by the price `P` leaves
when it is reached. For higher signals the strategy only has to exceed `P`; the conditions (9.6) say
nothing more. Signals that would have left before are not restricted. -/
def FollowsBreakEven (V : Valuations ι) (β : ι → ℝ → ExitPlan ι) : Prop :=
  ∀ A : Finset ι, 2 ≤ A.card → ∀ c ∈ V.box, (∀ i ∈ A, c i = V.ω i) → ∀ q : ι → ℝ,
    (∀ k, k ∉ A → q k = exitTime V c k (c k)) → (∀ k ∈ A, q k = 0) →
      ∀ P, (∀ i ∈ A, P ≤ exitTime V c i (V.ω i)) → (∃ i ∈ A, P = exitTime V c i (V.ω i)) →
        ∀ i ∈ A, ∀ t ∈ Set.Icc 0 (V.ω i), (∀ k, k ∉ A → q k < exitTime V c i t) →
          (t ≤ breakEvenPath V c P i → β i t A q = exitTime V c i t) ∧
            (breakEvenPath V c P i < t → P < β i t A q)

omit [DecidableEq ι] in
/-- The strategies of Lemma 9.1 satisfy the break-even conditions. -/
theorem breakEvenStrategy_follows {V : Valuations ι} (H : HasBreakEvenPaths V) :
    FollowsBreakEven V (breakEvenStrategy V) := by
  intro A _ c hc hA q hq _ P _ hex i hi t ht _
  have hP : 0 ≤ P := by obtain ⟨k, -, rfl⟩ := hex; exact exitTime_nonneg k _
  rw [breakEvenStrategy, inferredCaps_eq H hc hA fun k hk => (hq k hk).symm]
  exact ⟨fun _ => rfl, fun h => (lt_exitTime_iff H hc (hA i hi ▸ ht.2) hP).2 h⟩

/-- Efficiency of strategies that follow the break-even conditions, whenever these have unique
solutions. -/
theorem FollowsBreakEven.isEfficient {V : Valuations ι} (H : HasBreakEvenPaths V)
    {β : ι → ℝ → ExitPlan ι} (hβ : FollowsBreakEven V β) : IsEfficient V β := by
  intro x hx i hi
  have hreg : RegularPlans ∅ (fun i => exitTime V (capsWith V ∅ x) i (x i)) (plansAt β x) := by
    intro A q hA hJ hq hq0 hord t hmin hex i hi
    obtain ⟨ht0, hagree, -, hexit⟩ := subauction_agree H hJ hx hq hord hmin hex
    have hcA := capsWith_mem A hx
    have hAω : ∀ i ∈ A, capsWith V A x i = V.ω i := fun i hi => by
      simp only [capsWith, hi, ↓reduceIte]
    have hAx : ∀ k, k ∉ A → capsWith V A x k = x k := fun k hk => by
      simp only [capsWith, hk, ↓reduceIte]
    have hiA := (Finset.mem_sdiff.1 hi).1
    have hcongr : ∀ i, _ := fun i => exitTime_congr H (capsWith_mem ∅ hx) hcA ht0 hagree
      (le_capsWith ∅ hx i) (le_capsWith A hx i)
    have hge : ∀ i ∈ A, t ≤ exitTime V (capsWith V A x) i (x i) := by
      intro i hi
      rcases (hmin i (by simpa using hi)).eq_or_lt with h | h
      · rw [(hcongr i).1 h.ge]; exact h.le
      · exact ((hcongr i).2 h).le
    obtain ⟨m, hm, hPmin⟩ := A.exists_min_image
      (fun i => exitTime V (capsWith V A x) i (V.ω i)) (Finset.card_pos.1 (by omega))
    have htP : t ≤ exitTime V (capsWith V A x) m (V.ω m) := by
      refine (hge m hm).trans ?_
      exact (exitTime_strictMono H hcA m).monotoneOn ⟨hx.1 m, le_capsWith A hx m⟩
        ⟨(V.ω_pos m).le, (hAω m hm).ge⟩ (hx.2 m)
    have hP0 := exitTime_nonneg (V := V) (c := capsWith V A x) m (V.ω m)
    have hord' : ∀ k, k ∉ A → q k < exitTime V (capsWith V A x) i (x i) := by
      intro k hk
      obtain ⟨i₀, hi₀, ht⟩ := hex
      refine lt_of_lt_of_le ?_ (hge i hiA)
      rw [hq k hk, ht]
      exact hord k hk i₀ hi₀
    have hβi := hβ A hA (capsWith V A x) hcA hAω q
      (fun k hk => by rw [hAx k hk]; exact (hexit k hk).symm) hq0 _ hPmin ⟨m, hm, rfl⟩ i hiA (x i)
      ⟨hx.1 i, hx.2 i⟩ hord'
    have hiff := exitTime_le_iff H hcA (le_capsWith A hx i) hP0
    constructor
    · intro h
      have h1 := (hcongr i).1 (le_of_eq h)
      change β i (x i) A q = t
      rw [hβi.1 (hiff.1 (by rw [h1]; exact (le_of_eq h).trans htP)), h1]
      exact h
    · intro h
      change t < β i (x i) A q
      by_cases h2 : x i ≤ breakEvenPath V (capsWith V A x)
          (exitTime V (capsWith V A x) m (V.ω m)) i
      · rw [hβi.1 h2]; exact (hcongr i).2 h
      · exact htP.trans_lt (hβi.2 (not_le.1 h2))
  rw [capsWith_empty] at hreg
  exact (maximal_of_last H hx (hreg.winners (fun i => exitTime_nonneg i _) hi).1).2

/-- **Lemma 9.3** (Krishna, p. 140). Under the average crossing condition, strategies whose inverses
satisfy the break-even conditions (9.6) are efficient, however they are defined above the price at
which some active bidder reaches his highest signal. (They need not form an equilibrium.) -/
theorem lemma_9_3 {V : Valuations ι} (hV : V.AverageCrossing) {β : ι → ℝ → ExitPlan ι}
    (hβ : FollowsBreakEven V β) : IsEfficient V β :=
  hβ.isEfficient (averageCrossing_hasBreakEvenPaths hV)

/-! ### Propositions 9.1 and 9.2 -/

/-- The break-even strategies form an efficient ex post equilibrium under the average crossing
condition. -/
theorem proposition_9_2_strategy {V : Valuations ι} (hV : V.AverageCrossing) :
    IsExPostEquilibrium V (breakEvenStrategy V) ∧ IsEfficient V (breakEvenStrategy V) :=
  have H := averageCrossing_hasBreakEvenPaths hV
  ⟨lemma_9_1 H, lemma_9_3 hV (breakEvenStrategy_follows H)⟩

/-- **Proposition 9.2** (Krishna, p. 135). If the valuations satisfy the average crossing condition,
the English auction has an ex post equilibrium that is efficient. -/
theorem proposition_9_2 {V : Valuations ι} (hV : V.AverageCrossing) :
    ∃ β : ι → ℝ → ExitPlan ι, IsExPostEquilibrium V β ∧ IsEfficient V β :=
  ⟨breakEvenStrategy V, proposition_9_2_strategy hV⟩

/-- **Proposition 9.1** (Krishna, p. 131). If there are two bidders and the valuations satisfy the
single crossing condition, the English auction has an ex post equilibrium that is efficient. -/
theorem proposition_9_1 {V : Valuations ι} (h2 : Fintype.card ι = 2) (hV : V.SingleCrossing) :
    ∃ β : ι → ℝ → ExitPlan ι, IsExPostEquilibrium V β ∧ IsEfficient V β :=
  proposition_9_2 ((averageCrossing_iff_singleCrossing h2).2 hV)

/-- **Proposition 9.1 for the second-price auction** (Krishna, p. 133). -/
theorem proposition_9_1_second_price {V : Valuations ι} (h2 : Fintype.card ι = 2)
    (hV : V.SingleCrossing) :
    ∃ B : ι → ℝ → ℝ, IsSecondPriceEquilibrium V B ∧ IsSecondPriceEfficient V B := by
  obtain ⟨β, h, h'⟩ := proposition_9_1 h2 hV
  exact ⟨_, (twoBidder_equilibrium h2 V β).1 h, (twoBidder_efficient h2 V β).1 h'⟩

end Krishna.EnglishEfficiency
