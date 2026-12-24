/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularGames.GameTools

/-!
# The multimarket oligopoly

Topkis, *Supermodularity and Complementarity*, Section 4.4.3 (pp. 199-200).

Firm `i` chooses a vector `x i j` of activity levels in each market `j`, in a set `U i j ⊆ ℝ^{kᵢⱼ}`.
The return in market `j` is a function `h i j` of the strategies of all firms in market `j`, and the
cost is `g i`. The payoff is `∑ⱼ hᵢⱼ(x₁ⱼ, …, xₙⱼ) - gᵢ(xᵢ)`.

The book remarks that the results generalize to a cost that depends on the joint strategy `x`. The
results are proved in this generality (`claim_4_4_3_general_cost` and others), and the case of the
book, a cost `gᵢ(xᵢ)`, is derived.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι J : Type*} {K : ι → J → Type*}

/-- The strategies of all firms in market `j`. -/
def marketProfile (j : J) (x : ∀ i, ∀ j, K i j → ℝ) : ∀ i, K i j → ℝ := fun i => x i j

/-- The payoff functions of the multimarket oligopoly, with a cost that depends on the joint
strategy (Topkis, p. 199). -/
def oligopolyPayoff [Fintype J] (h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ)
    (g : ι → (∀ i, ∀ j, K i j → ℝ) → ℝ) (i : ι) (x : ∀ i, ∀ j, K i j → ℝ) : ℝ :=
  ∑ j, h i j (marketProfile j x) - g i x

/-- The set `×ⱼ Uᵢⱼ` of strategies of firm `i`. -/
def oligopolyStrategies (U : ∀ i j, Set (K i j → ℝ)) (i : ι) : Set (∀ j, K i j → ℝ) :=
  Set.univ.pi (U i)

/-- **Multimarket oligopoly** with a cost `gᵢ(xᵢ)` (Topkis, p. 199). -/
abbrev oligopolyGame [Fintype J] (U : ∀ i j, Set (K i j → ℝ))
    (h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ) (g : ∀ i, (∀ j, K i j → ℝ) → ℝ) :
    Game ι fun i => ∀ j, K i j → ℝ :=
  Game.box (oligopolyStrategies U) (oligopolyPayoff h fun i x => g i (x i))

/-- The strategies in market `j` of a feasible joint strategy. -/
theorem marketProfile_mem {U : ∀ i j, Set (K i j → ℝ)} {x : ∀ i, ∀ j, K i j → ℝ}
    (hx : x ∈ Set.univ.pi (oligopolyStrategies U)) (j : J) :
    marketProfile j x ∈ Set.univ.pi fun i => U i j := fun i _ => hx i trivial j trivial

variable [DecidableEq ι]

/-- The strategies in market `j` after a change of the strategy of firm `i`. -/
theorem marketProfile_update (j : J) (x : ∀ i, ∀ j, K i j → ℝ) (i : ι) (y : ∀ j, K i j → ℝ) :
    marketProfile j (Function.update x i y) =
      Function.update (marketProfile j x) i (y j) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [marketProfile]
  · simp [marketProfile, hk]

/-- The payoff after a change of the strategy of firm `i`. -/
theorem oligopolyPayoff_update [Fintype J] (h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ)
    (g : ι → (∀ i, ∀ j, K i j → ℝ) → ℝ) (i : ι) (x : ∀ i, ∀ j, K i j → ℝ) (y : ∀ j, K i j → ℝ) :
    oligopolyPayoff h g i (Function.update x i y) =
      ∑ j, h i j (Function.update (marketProfile j x) i (y j)) - g i (Function.update x i y) := by
  simp only [oligopolyPayoff, marketProfile_update]

variable [Fintype J] {U : ∀ i j, Set (K i j → ℝ)}

/-- **Multimarket oligopoly** with a cost that depends on the joint strategy (Topkis, p. 199): let
each `Uᵢⱼ` be a sublattice, each `hᵢⱼ` supermodular in `xᵢⱼ` with increasing differences in
`(xᵢⱼ, xₖⱼ)` for `k ≠ i`, and each `gᵢ(x)` submodular in `xᵢ` with decreasing differences in
`(xᵢ, xₖ)` for `k ≠ i`. Then the game is supermodular. -/
theorem claim_4_4_3_general_cost [Finite ι] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ι → (∀ i, ∀ j, K i j → ℝ) → ℝ} (hU : ∀ i j, IsSublattice (U i j))
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hgs : ∀ i, ∀ x ∈ Set.univ.pi (oligopolyStrategies U),
      SubmodularOn (fun y => g i (Function.update x i y)) (oligopolyStrategies U i))
    (hgd : ∀ i, IncreasingDiffPairs (oligopolyStrategies U) (fun x => -g i x) i) :
    (Game.box (oligopolyStrategies U) (oligopolyPayoff h g)).IsSupermodular := by
  refine box_supermodular (fun i => isSublattice_box (hU i)) (fun i x hx => ?_)
    fun i a ha b hb hab x hx z hz hxz => ?_
  · have h1 : SupermodularOn (fun y : ∀ j, K i j → ℝ =>
        ∑ j, h i j (Function.update (marketProfile j x) i (y j))) (oligopolyStrategies U i) :=
      supermodularOn_sum _ fun j _ p hp q hq =>
        hs i j _ (marketProfile_mem hx j) (hp j trivial) (hq j trivial)
    have h2 := lemma_2_6_1_b h1 (hgs i x hx)
    simpa only [oligopolyPayoff_update, sub_eq_add_neg] using h2
  · simp only [oligopolyPayoff_update]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      pairwise_increasingDiff (hd i j) (a j) (ha j trivial) (b j) (hb j trivial) (hab j)
        _ (marketProfile_mem hx j) _ (marketProfile_mem hz j) fun k hk => hxz k hk j
    have h2 := pairwise_increasingDiff (hgd i) a ha b hb hab x hx z hz hxz
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
    linarith

omit [Fintype J] in
/-- A cost `gᵢ(xᵢ)` that is submodular satisfies the conditions of `claim_4_4_3_general_cost`. -/
theorem oligopoly_own_cost {g : ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i)) :
    (∀ i, ∀ x ∈ Set.univ.pi (oligopolyStrategies U), SubmodularOn
      (fun y => g i (Function.update x i y i)) (oligopolyStrategies U i)) ∧
    ∀ i, IncreasingDiffPairs (oligopolyStrategies U) (fun x => -g i (x i)) i := by
  refine ⟨fun i x _ => by simpa using hg i, fun i j hj w _ a b s t _ _ _ _ _ _ => ?_⟩
  simp [Function.update_of_ne hj.symm]

/-- **Multimarket oligopoly** (Topkis, p. 199): if each `Uᵢⱼ` is a sublattice, each `hᵢⱼ` is
supermodular in `xᵢⱼ` and has increasing differences in `(xᵢⱼ, xₖⱼ)` for each `k ≠ i`, and each
`gᵢ(xᵢ)` is submodular in `xᵢ`, then the game is supermodular. -/
theorem claim_4_4_3_supermodular [Finite ι] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ} (hU : ∀ i j, IsSublattice (U i j))
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i)) :
    (oligopolyGame U h g).IsSupermodular :=
  claim_4_4_3_general_cost hU hs hd (oligopoly_own_cost hg).1 (oligopoly_own_cost hg).2

omit [DecidableEq ι] [Fintype J] in
/-- The meaning of the hypotheses (Topkis, p. 199, with Theorem 2.6.1): the components of the
strategy of firm `i` in market `j` are complements for the return in market `j`; they are
complements of the components of the strategy of each other firm in market `j`; and all components
of the strategy of firm `i` are complements for its cost. Complementarity of two components is
increasing differences of the return, or of the negative of the cost, in these components. -/
theorem claim_4_4_3_complements [DecidableEq ι] [∀ i j, DecidableEq (K i j)]
    [∀ i, DecidableEq (Σ j, K i j)] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i)) (i : ι) :
    (∀ j, ∀ w ∈ Set.univ.pi fun i => U i j,
      IncreasingDiffPiOn (fun y => h i j (Function.update w i y)) (U i j)) ∧
    (∀ j k, k ≠ i → ∀ w ∈ Set.univ.pi fun i => U i j, ∀ (a : K i j) (b : K k j)
      (u : K i j → ℝ) (v : K k j → ℝ), IncreasingDiffOn
        (fun r s => h i j (Function.update (Function.update w i (Function.update u a r)) k
          (Function.update v b s)))
        {p | Function.update u a p.1 ∈ U i j ∧ Function.update v b p.2 ∈ U k j}) ∧
    IncreasingDiffPiOn (fun y : (Σ j, K i j) → ℝ => -g i fun j k => y ⟨j, k⟩)
      {y | (fun j k => y ⟨j, k⟩) ∈ oligopolyStrategies U i} := by
  refine ⟨fun j w hw => theorem_2_6_1 (hs i j w hw), fun j k hk w hw a b u v => ?_, ?_⟩
  · intro r r' s s' hr hss h1 h2 h3 h4
    exact hd i j k hk w hw (update_le_update_iff.2 ⟨hr, fun _ _ => le_rfl⟩)
      (update_le_update_iff.2 ⟨hss, fun _ _ => le_rfl⟩) h1 h2 h3 h4
  · exact theorem_2_6_1 fun p hp q hq => hg i hp hq

/-! ### Existence, entry and parameters -/

/-- The payoffs are upper semicontinuous in the own strategy. -/
theorem oligopolyPayoff_usc {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hu : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h i j (Function.update w i y)) (U i j))
    (hl : ∀ i, LowerSemicontinuousOn (g i) (oligopolyStrategies U i)) :
    ∀ i, ∀ x ∈ Set.univ.pi (oligopolyStrategies U), UpperSemicontinuousOn
      (fun y => oligopolyPayoff h (fun i x => g i (x i)) i (Function.update x i y))
      (oligopolyStrategies U i) := by
  intro i x hx
  simp only [oligopolyPayoff_update, Function.update_self, sub_eq_add_neg]
  refine UpperSemicontinuousOn.add (upperSemicontinuousOn_sum fun j _ => ?_) (usc_neg (hl i))
  exact (hu i j _ (marketProfile_mem hx j)).comp (g := fun y : ∀ j, K i j → ℝ => y j)
    (continuous_apply j).continuousOn fun y hy => hy j trivial

/-- Conditions for the activity levels of each firm in each market in the greatest (least)
equilibrium point to increase as firms enter the markets (Topkis, p. 199): a firm that has not
entered has its least strategy. The equilibrium points exist. -/
theorem claim_4_4_3_entry [Finite ι] {h : ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ}
    {g : ∀ i, (∀ j, K i j → ℝ) → ℝ} (hU : ∀ i j, IsSublattice (U i j))
    (hne : ∀ i j, (U i j).Nonempty) (hc : ∀ i j, IsCompact (U i j))
    (hs : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h i j (Function.update w i y)) (U i j))
    (hd : ∀ i j, IncreasingDiffPairs (fun i => U i j) (h i j) i)
    (hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i))
    (hu : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h i j (Function.update w i y)) (U i j))
    (hl : ∀ i, LowerSemicontinuousOn (g i) (oligopolyStrategies U i)) :
    (oligopolyGame U h g).EntryMonotone :=
  box_entry (claim_4_4_3_supermodular hU hs hd hg)
    (fun i => Set.univ_pi_nonempty_iff.2 (hne i)) (fun i => isCompact_univ_pi (hc i))
    (oligopolyPayoff_usc hu hl)

/-- **Multimarket oligopoly with a parameter** (Topkis, pp. 199-200): let also each `Uᵢⱼ` be
nonempty and compact, `hᵗᵢⱼ` upper semicontinuous in `xᵢⱼ` with increasing differences in
`(xᵢⱼ, t)`, and `gᵗᵢ` lower semicontinuous with decreasing differences in `(xᵢ, t)`. Then the
greatest (least) equilibrium point exists for each `t` and increases with `t`. The
parameters are the elements of any partially ordered set; in the book they form a subset of
`ℝ^q`. -/
theorem claim_4_4_3_parametric [Finite ι] {τ : Type*} [PartialOrder τ]
    {h : τ → ∀ (_ : ι) (j : J), (∀ i, K i j → ℝ) → ℝ} {g : τ → ∀ i, (∀ j, K i j → ℝ) → ℝ}
    (hU : ∀ i j, IsSublattice (U i j)) (hne : ∀ i j, (U i j).Nonempty)
    (hc : ∀ i j, IsCompact (U i j))
    (hs : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h t i j (Function.update w i y)) (U i j))
    (hd : ∀ t i j, IncreasingDiffPairs (fun i => U i j) (h t i j) i)
    (hg : ∀ t i, SubmodularOn (g t i) (oligopolyStrategies U i))
    (hu : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h t i j (Function.update w i y)) (U i j))
    (hl : ∀ t i, LowerSemicontinuousOn (g t i) (oligopolyStrategies U i))
    (hht : ∀ i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      IncreasingDiffOn (fun y t => h t i j (Function.update w i y)) (U i j ×ˢ Set.univ))
    (hgt : ∀ i, DecreasingDiffOn (fun y t => g t i y) (oligopolyStrategies U i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => oligopolyGame U (h t) (g t) := by
  refine box_parametric (fun t => claim_4_4_3_supermodular hU (hs t) (hd t) (hg t))
    (fun i => Set.univ_pi_nonempty_iff.2 (hne i)) (fun i => isCompact_univ_pi (hc i))
    (fun t => oligopolyPayoff_usc (hu t) (hl t)) fun i x hx a b s t hab hst ha hb hc' hd' => ?_
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    hht i j _ (marketProfile_mem hx j) (hab j) hst ⟨ha.1 j trivial, trivial⟩
      ⟨hb.1 j trivial, trivial⟩ ⟨hc'.1 j trivial, trivial⟩ ⟨hd'.1 j trivial, trivial⟩
  have h2 := hgt i hab hst ha hb hc' hd'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
  simp only [oligopolyPayoff_update, Function.update_self] at h2 ⊢
  linarith

/-- An instance with the structure of the model of Bulow, Geanakoplos and Klemperer (Topkis,
p. 199): two firms and two markets, one activity in each market, and firm 2 is not active in market
1, where firm 1 is a monopolist. The levels are in `[0, 1]`; the return in market 1 is `xᵢ₁`, the
return in market 2 is `xᵢ₂ + t x₁₂ x₂₂`, and the cost `(xᵢ₁ + xᵢ₂)² - 3 xᵢ₁ xᵢ₂` has economies of
scope. The greatest and the least equilibrium points increase with the strength `t ≥ 0` of the
complementarity. -/
theorem claim_4_4_3_instance :
    let U : ∀ _ _ : Fin 2, Set (Unit → ℝ) :=
      fun i j => if i = 1 ∧ j = 0 then {0} else Set.Icc 0 1
    let h : {t : ℝ // 0 ≤ t} → Fin 2 → Fin 2 → (Fin 2 → Unit → ℝ) → ℝ :=
      fun t i j w => w i () + if j = 0 then 0 else t.1 * (w 0 () * w 1 ())
    let g : ∀ _ : Fin 2, (∀ _ : Fin 2, Unit → ℝ) → ℝ :=
      fun _ y => (y 0 () + y 1 ()) ^ 2 - 3 * (y 0 () * y 1 ())
    (∀ t, (oligopolyGame U (h t) g).IsSupermodular) ∧
      EquilibriaMonotone fun t => oligopolyGame U (h t) g := by
  intro U h g
  have hU : ∀ i j, IsSublattice (U i j) := fun i j => by
    simp only [U]
    split_ifs
    · exact isSublattice_singleton
    · exact box_Icc_sublattice _ _
  have hne : ∀ i j, (U i j).Nonempty := fun i j => by
    simp only [U]
    split_ifs
    · exact Set.singleton_nonempty _
    · exact Set.nonempty_Icc.2 zero_le_one
  have hc : ∀ i j, IsCompact (U i j) := fun i j => by
    simp only [U]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_Icc
  have h0 : ∀ i j, ∀ y ∈ U i j, 0 ≤ y () := fun i j y hy => by
    simp only [U] at hy
    split_ifs at hy
    · rw [Set.mem_singleton_iff.1 hy]; simp
    · exact hy.1 ()
  have hs : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      SupermodularOn (fun y => h t i j (Function.update w i y)) (U i j) := by
    intro t i j w _ p _ q _
    rcases le_total (p ()) (q ()) with hpq | hpq
    · have : p ≤ q := fun _ => hpq
      rw [sup_eq_right.2 this, inf_eq_left.2 this]; linarith
    · have : q ≤ p := fun _ => hpq
      rw [sup_eq_left.2 this, inf_eq_right.2 this]
  have hd : ∀ t i j, IncreasingDiffPairs (fun i => U i j) (h t i j) i := by
    intro t i j k hk w _ a b s u hab hsu _ _ _ _
    by_cases hj : j = 0
    · simp [h, hj, hk.symm]
    · have h1 := mul_nonneg t.2 (mul_nonneg (sub_nonneg.2 (hab ())) (sub_nonneg.2 (hsu ())))
      fin_cases i <;> fin_cases k <;> simp [h, hj] at hk ⊢ <;> nlinarith
  have hg : ∀ i, SubmodularOn (g i) (oligopolyStrategies U i) := by
    intro i p _ q _
    simp only [g, Pi.sup_apply, Pi.inf_apply]
    rcases le_total (p 0 ()) (q 0 ()) with h1 | h1 <;>
      rcases le_total (p 1 ()) (q 1 ()) with h2 | h2 <;>
      simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, sup_eq_right.2 h1, sup_eq_right.2 h2,
        inf_eq_left.2 h1, inf_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hu : ∀ t i j, ∀ w ∈ Set.univ.pi fun i => U i j,
      UpperSemicontinuousOn (fun y => h t i j (Function.update w i y)) (U i j) := by
    intro t i j w _
    have h1 : Continuous fun y : Unit → ℝ => Function.update w i y :=
      continuous_const.update i continuous_id
    have h2 : Continuous (h t i j) := by
      by_cases hj : j = 0
      · simp only [h, hj, ↓reduceIte]; fun_prop
      · simp only [h, hj, ↓reduceIte]; fun_prop
    exact (h2.comp h1).continuousOn.upperSemicontinuousOn
  have hl : ∀ i, LowerSemicontinuousOn (g i) (oligopolyStrategies U i) := fun i =>
    (by simp only [g]; fun_prop : Continuous (g i)).continuousOn.lowerSemicontinuousOn
  refine ⟨fun t => claim_4_4_3_supermodular hU (hs t) (hd t) hg,
    claim_4_4_3_parametric hU hne hc hs hd (fun _ => hg) hu (fun _ => hl) ?_ ?_⟩
  · intro i j w hw a b s u hab hsu ha _ _ _
    by_cases hj : j = 0
    · simp [h, hj]
    · have hsu' : s.1 ≤ u.1 := hsu
      have hw0 : ∀ k, 0 ≤ w k () := fun k => h0 k j _ (hw k trivial)
      have h1 := mul_nonneg (sub_nonneg.2 hsu') (sub_nonneg.2 (hab ()))
      fin_cases i <;> simp [h, hj]
      · nlinarith [mul_nonneg h1 (hw0 1)]
      · nlinarith [mul_nonneg h1 (hw0 0)]
  · intro i a b s u _ _ _ _ _ _
    simp

end Topkis.SupermodularGames
