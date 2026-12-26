/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularGames.GamePricing

/-!
# The entry of firms in the pricing game

Topkis, *Supermodularity and Complementarity*, p. 197: the price of each firm in the greatest
(least) equilibrium point decreases as firms enter the market. The book derives this from Theorem
4.2.3 with the dual order on the prices: a firm that is not in the market has a price so large that
the firm receives no demand and the demands for the other products are as if the firm were not
present.

* `claim_4_4_1_entry`: the claim, for a firm that is absent if it has its greatest price. The
  condition that such a firm receives no demand is not used.
* `claim_4_4_1_entry_no_interaction`: together with the two conditions on the demands (increasing in
  the other prices, increasing differences) on all prices, the condition that a firm with its
  greatest price receives no demand implies that the demand for each product does not depend on the
  prices of the other firms at all. So the argument sketched in the book covers only markets without
  interaction.
* `claim_4_4_1_entry_no_demand`: a repair. The two conditions on the demand of a firm are imposed at
  the prices below its greatest price only. The game is then quasisupermodular, and the claim holds
  by Theorem 4.2.3 for quasisupermodular games.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*}

/-- The market with the set `M` of firms: `DM i x` is the demand for the product of firm `i` in `M`
at the prices `x` of the firms in `M`, and `SM` is the set of feasible price vectors. -/
abbrev marketGame (M : Set ι) (SM : Set (M → ℝ)) (DM : M → (M → ℝ) → ℝ) (t : ι → ℝ) :
    Game M fun _ => ℝ := ⟨SM, fun i x => (x i - t i) * DM i x⟩

variable [DecidableEq ι]

/-- Prices decrease with entry: for each set `M` of firms the market with the firms in `M` has a
greatest and a least equilibrium point, and for the firms in `M` both decrease if `M` increases. -/
def PricesDecreaseWithEntry (SM : ∀ M : Set ι, Set (M → ℝ)) (DM : ∀ M : Set ι, M → (M → ℝ) → ℝ)
    (t : ι → ℝ) : Prop :=
  (∀ M : Set ι, (marketGame M (SM M) (DM M) t).HasExtremeEquilibria) ∧
  ∀ (M M' : Set ι) (hM : M ⊆ M') (g : M → ℝ) (g' : M' → ℝ),
    (IsGreatest {x | (marketGame M (SM M) (DM M) t).IsEquilibrium x} g →
      IsGreatest {x | (marketGame M' (SM M') (DM M') t).IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩) ∧
    (IsLeast {x | (marketGame M (SM M) (DM M) t).IsEquilibrium x} g →
      IsLeast {x | (marketGame M' (SM M') (DM M') t).IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩)

/-- The markets with the firms in `M` have the equilibrium points of the games in which the other
firms have their greatest prices `x'`, if a firm with the price `x'ⱼ` has the same effect on the
demands for the other products as a firm that is not in the market. -/
theorem market_of_entry {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t x' : ι → ℝ}
    (h : (pricingGame S D t).EntryAntitone) (hx' : IsGreatest S x')
    {SM : ∀ M : Set ι, Set (M → ℝ)} {DM : ∀ M : Set ι, M → (M → ℝ) → ℝ}
    (hSM : ∀ M, SM M = {x | Game.extend (X := fun _ => ℝ) M x' x ∈ S})
    (hDM : ∀ M : Set ι, ∀ i : M, ∀ x ∈ SM M, DM M i x = D i (Game.extend M x' x)) :
    PricesDecreaseWithEntry SM DM t := by
  obtain ⟨y', hy', h1, h2⟩ := h
  obtain rfl : y' = x' := hy'.unique hx'
  have key : ∀ M : Set ι, {x | (marketGame M (SM M) (DM M) t).IsEquilibrium x} =
      {x | ((pricingGame S D t).subgame M y').IsEquilibrium x} := by
    intro M
    have hf : ∀ i : M, ∀ x ∈ SM M, (marketGame M (SM M) (DM M) t).f i x =
        ((pricingGame S D t).subgame M y').f i x := fun i x hx => by
      simp only [Game.subgame, pricingPayoff, hDM M i x hx, Game.extend_mem]
    refine Set.ext fun x => equilibrium_transform (hSM M) (fun i p hp q hq => ?_) x
    rw [hf i p hp, hf i q hq]
  refine ⟨fun M => ?_, fun M M' hM g g' => ?_⟩
  · rw [Game.HasExtremeEquilibria, key]
    exact h1 M
  · rw [key, key]
    exact h2 M M' hM g g'

/-- **Entry in the pricing game** (Topkis, p. 197). Under the conditions of
`claim_4_4_1_equilibria`, let `x'` be the greatest element of `S`, and suppose that a firm with the
price `x'ⱼ` has the same effect on the demands for the other products as a firm that is not in the
market. Then the price of each firm in the greatest (least) equilibrium point decreases as firms
enter the market. -/
theorem claim_4_4_1_entry [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (hS : IsSublattice S) (hne : S.Nonempty) (hc : IsCompact S) (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hm : ∀ i, IncreasingInOthers (priceRange S) (D i) i)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (D i) i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) {x' : ι → ℝ} (hx' : IsGreatest S x')
    {SM : ∀ M : Set ι, Set (M → ℝ)} {DM : ∀ M : Set ι, M → (M → ℝ) → ℝ}
    (hSM : ∀ M, SM M = {x | Game.extend (X := fun _ => ℝ) M x' x ∈ S})
    (hDM : ∀ M : Set ι, ∀ i : M, ∀ x ∈ SM M, DM M i x = D i (Game.extend M x' x)) :
    PricesDecreaseWithEntry SM DM t :=
  market_of_entry (entry_dual (claim_4_4_1_supermodular hS ht hm hd) hne hc
    (pricingPayoff_usc ht hu)) hx' hSM hDM

/-- The argument in the parentheses on p. 197 leaves no interaction between the firms. Let the
demand for product `i` be increasing in the other prices with increasing differences on `×ᵢ Tᵢ`, and
let firm `i` have a price `p` in `Tᵢ`, above all its other prices, at which it receives no demand.
Then the demand for product `i` does not depend on the prices of the other firms. -/
theorem claim_4_4_1_entry_no_interaction [Finite ι] {T : ι → Set ℝ} {D : (ι → ℝ) → ℝ} {i : ι}
    (hm : IncreasingInOthers T D i) (hd : IncreasingDiffPairs T D i) {p : ℝ}
    (hp : IsGreatest (T i) p) (h0 : ∀ x ∈ Set.univ.pi T, x i = p → D x = 0) :
    ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → D x = D z := by
  -- first for ordered price vectors
  have key : ∀ a ∈ T i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, (∀ j, j ≠ i → x j ≤ z j) →
      D (Function.update x i a) = D (Function.update z i a) := by
    intro a ha x hx z hz hxz
    refine le_antisymm (increasingInOthers_le hm ha hx hz hxz) ?_
    have h1 := pairwise_increasingDiff hd a ha p hp.1 (hp.2 ha) x hx z hz hxz
    rw [h0 _ (box_update hx hp.1) (by simp), h0 _ (box_update hz hp.1) (by simp)] at h1
    linarith
  intro x hx z hz hxz
  have hw : x ⊓ z ∈ Set.univ.pi T := fun j hj => by
    rcases min_choice (x j) (z j) with h | h
    · exact (h.symm ▸ hx j hj : min (x j) (z j) ∈ T j)
    · exact (h.symm ▸ hz j hj : min (x j) (z j) ∈ T j)
  have h1 := key (x i) (hx i trivial) _ hw x hx fun j _ => min_le_left _ _
  have h2 := key (x i) (hx i trivial) _ hw z hz fun j _ => min_le_right _ _
  rw [Function.update_eq_self] at h1
  rw [hxz, Function.update_eq_self] at h2
  rw [← h1, hxz, h2]

/-- **Entry with firms that receive no demand** (repair of the argument on p. 197). The prices of
firm `i` are the elements of a set `Pᵢ ⊆ [tᵢ, ∞)` and a price `qᵢ` above all of `Pᵢ` at which the
firm receives no demand. At the prices in `Pᵢ` the demand `Dᵢ` is positive, increasing in the other
prices, and has increasing differences in `(xᵢ, xⱼ)` for `j ≠ i`. Then the pricing game with
`S = ×ᵢ (Pᵢ ∪ {qᵢ})` is quasisupermodular. -/
theorem claim_4_4_1_no_demand_quasisupermodular [Finite ι] {P : ι → Set ℝ} {q t : ι → ℝ}
    {D : ι → (ι → ℝ) → ℝ} (hPt : ∀ i, ∀ a ∈ P i, t i ≤ a) (hPq : ∀ i, ∀ a ∈ P i, a < q i)
    (h0 : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i = q i → D i x = 0)
    (hpos : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i ∈ P i → 0 < D i x)
    (hm : ∀ i, ∀ a ∈ P i, IncreasingInOthers (fun i => insert (q i) (P i))
      (fun x => D i (Function.update x i a)) i)
    (hd : ∀ i j, j ≠ i → ∀ w ∈ Set.univ.pi fun i => insert (q i) (P i), IncreasingDiffOn
      (fun a c => D i (Function.update (Function.update w i a) j c)) (P i ×ˢ insert (q j) (P j))) :
    (pricingGame (Set.univ.pi fun i => insert (q i) (P i)) D t).IsQuasisupermodular := by
  set T : ι → Set ℝ := fun i => insert (q i) (P i) with hT
  refine ⟨⟨fun a ha b hb i hi => (example_2_2_5_a (T i)).supClosed (ha i hi) (hb i hi),
    fun a ha b hb i hi => (example_2_2_5_a (T i)).infClosed (ha i hi) (hb i hi)⟩,
    fun _ _ _ => lemma_2_6_5_a _ _, fun i a ha b hb hab x hx z hz hxz => ?_⟩
  obtain ⟨x', hx', hx1, he⟩ := others_representative hx
  obtain ⟨z', hz', hz1, he'⟩ := others_representative hz
  have hxz' : ∀ j, j ≠ i → x' j ≤ z' j := fun j hj => by
    rw [hx1 j hj, hz1 j hj]; exact hxz j hj
  have ha' : a ∈ T i := box_strategies (T := T) (f := pricingPayoff D t) i ha
  have hb' : b ∈ T i := box_strategies (T := T) (f := pricingPayoff D t) i hb
  simp only [he, he', pricingPayoff, Function.update_self]
  -- the payoff at the price without demand is zero
  have hq : ∀ w ∈ Set.univ.pi T, D i (Function.update w i (q i)) = 0 := fun w hw =>
    h0 i _ (box_update hw (Set.mem_insert _ _)) (by simp)
  have hD : ∀ w ∈ Set.univ.pi T, ∀ c ∈ P i, 0 < D i (Function.update w i c) := fun w hw c hc =>
    hpos i _ (box_update hw (Set.mem_insert_of_mem _ hc)) (by simpa using hc)
  rcases hb' with rfl | hbP
  · rw [hq x' hx', hq z' hz']
    rcases ha' with rfl | haP
    · rw [hq x' hx', hq z' hz']
      exact ⟨fun h => h, fun h => h⟩
    · have h1 := hD x' hx' a haP
      have h2 := hD z' hz' a haP
      have h3 := sub_nonneg.2 (hPt i a haP)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h4 : a - t i = 0 := by
          rcases h3.eq_or_lt with h5 | h5
          · exact h5.symm
          · have := mul_pos h5 h1
            linarith
        rw [h4]; simp
      · have := mul_nonneg h3 h1.le
        linarith
  · have haP : a ∈ P i := by
      rcases ha' with rfl | haP
      · exact absurd (hPq i b hbP) hab.not_gt
      · exact haP
    -- below the price without demand the payoffs have increasing differences
    have h1 : D i (Function.update x' i a) ≤ D i (Function.update z' i a) := by
      have := increasingInOthers_le (hm i a haP) (Set.mem_insert_of_mem _ haP) hx' hz' hxz'
      simpa using this
    have h2 : D i (Function.update x' i b) - D i (Function.update x' i a) ≤
        D i (Function.update z' i b) - D i (Function.update z' i a) := by
      refine box_monotone (T := T)
        (φ := fun w => D i (Function.update w i b) - D i (Function.update w i a))
        (fun j hj w hw c hc d hd' hcd => ?_) (fun w c => by simp) hx' hz' hxz'
      have := hd i j hj w hw hab hcd ⟨haP, hc⟩ ⟨hbP, hc⟩ ⟨haP, hd'⟩ ⟨hbP, hd'⟩
      simp only at this ⊢
      rw [Function.update_comm hj, Function.update_comm hj, Function.update_comm hj,
        Function.update_comm hj]
      linarith
    have h3 := sub_nonneg.2 (hPt i a haP)
    have h4 : (b - t i) * D i (Function.update x' i b) - (a - t i) * D i (Function.update x' i a) ≤
        (b - t i) * D i (Function.update z' i b) -
          (a - t i) * D i (Function.update z' i a) := by
      nlinarith [mul_nonneg (h3.trans (sub_le_sub_right hab (t i))) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h1)]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Entry with firms that receive no demand** (repair of the argument on p. 197): under the
conditions of `claim_4_4_1_no_demand_quasisupermodular`, with demand upper semicontinuous in the own
price on `Pᵢ`, the price of each firm in the greatest (least) equilibrium point decreases as firms
enter the market. A firm that is not in the market has the price `qⱼ`, receives no demand, and does
not affect the demands for the other products. -/
theorem claim_4_4_1_entry_no_demand [Finite ι] {P : ι → Set ℝ} {q t : ι → ℝ}
    {D : ι → (ι → ℝ) → ℝ} (hPc : ∀ i, IsCompact (P i)) (hPt : ∀ i, ∀ a ∈ P i, t i ≤ a)
    (hPq : ∀ i, ∀ a ∈ P i, a < q i)
    (h0 : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i = q i → D i x = 0)
    (hpos : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i), x i ∈ P i → 0 < D i x)
    (hm : ∀ i, ∀ a ∈ P i, IncreasingInOthers (fun i => insert (q i) (P i))
      (fun x => D i (Function.update x i a)) i)
    (hd : ∀ i j, j ≠ i → ∀ w ∈ Set.univ.pi fun i => insert (q i) (P i), IncreasingDiffOn
      (fun a c => D i (Function.update (Function.update w i a) j c)) (P i ×ˢ insert (q j) (P j)))
    (hu : ∀ i, ∀ x ∈ Set.univ.pi fun i => insert (q i) (P i),
      UpperSemicontinuousOn (fun y => D i (Function.update x i y)) (P i))
    {DM : ∀ M : Set ι, M → (M → ℝ) → ℝ}
    (hDM : ∀ M : Set ι, ∀ i : M, ∀ x ∈ Set.univ.pi fun j : M => insert (q j) (P j),
      DM M i x = D i (Game.extend M q x)) :
    PricesDecreaseWithEntry (fun M => Set.univ.pi fun j : M => insert (q j) (P j)) DM t := by
  set T : ι → Set ℝ := fun i => insert (q i) (P i) with hT
  have hqT : q ∈ Set.univ.pi T := fun i _ => Set.mem_insert _ _
  have hquasi := claim_4_4_1_no_demand_quasisupermodular hPt hPq h0 hpos hm hd
  refine market_of_entry (S := Set.univ.pi T) (D := D) (x' := q) (entry_dual_quasi hquasi
    (box_isProduct T _) ⟨q, hqT⟩ (isCompact_univ_pi fun i => (hPc i).insert (q i))
    (box_usc fun i x hx => ?_)) ⟨hqT, fun x hx i => ?_⟩ (fun M => ?_) hDM
  · -- near a price in `P i` only prices in `P i` matter; `q i` is an isolated point
    have hiso : ∀ y ∈ P i, nhdsWithin y (T i) = nhdsWithin y (P i) := fun y hy => by
      have hlt := hPq i y hy
      refine le_antisymm ?_ (nhdsWithin_mono _ (Set.subset_insert _ _))
      rw [nhdsWithin_insert_of_ne hlt.ne]
    intro y hy
    rcases hy with rfl | hy
    · have hcl : nhdsWithin (q i) (T i) = pure (q i) := by
        have hn : q i ∉ closure (P i) := by
          rw [(hPc i).isClosed.closure_eq]
          exact fun h => (hPq i _ h).false
        rw [hT, nhdsWithin_insert, notMem_closure_iff_nhdsWithin_eq_bot.1 hn, sup_bot_eq]
      intro r hr
      rw [hcl]
      exact Filter.eventually_pure.2 hr
    · intro r hr
      rw [hiso y hy]
      refine usc_mul (c := fun y => y - t i) (by fun_prop)
        (fun y hy => sub_nonneg.2 (hPt i y hy)) (hu i x hx) y hy r ?_ |>.mono fun y h => ?_
      · simpa [pricingPayoff] using hr
      · simpa [pricingPayoff] using h
  · rcases hx i trivial with h | h
    · exact h.le
    · exact (hPq i _ h).le
  · ext x
    refine ⟨fun h i _ => ?_, fun h i _ => ?_⟩
    · by_cases hi : i ∈ M
      · rw [Game.extend_mem M q x ⟨i, hi⟩]; exact h ⟨i, hi⟩ trivial
      · rw [Game.extend_notMem M q x hi]; exact Set.mem_insert _ _
    · have := h i trivial
      rwa [Game.extend_mem M q x i] at this

/-- An instance of `claim_4_4_1_entry_no_demand` in which the demands depend on the prices of the
other firms: the unit costs are `1`, each firm has the prices in `[1, 2]` and the price `3`, at
which it receives no demand; the demand of firm `i` at the prices in `[1, 2]` is
`5 - 2 xᵢ + ∑_{j ≠ i} xⱼ`. -/
theorem claim_4_4_1_entry_instance [Fintype ι] :
    let D : ι → (ι → ℝ) → ℝ :=
      fun i x => if x i = 3 then 0 else 5 + -2 * x i + ∑ j ∈ Finset.univ.erase i, 1 * x j
    PricesDecreaseWithEntry (fun M => Set.univ.pi fun _ : M => insert 3 (Set.Icc 1 2))
      (fun M i x => D i (Game.extend M (fun _ => 3) x)) fun _ => 1 := by
  intro D
  set E : ι → (ι → ℝ) → ℝ := fun i x => 5 + -2 * x i + ∑ j ∈ Finset.univ.erase i, 1 * x j with hE
  have hEaff := fun i => claim_4_4_1_affine (fun _ : ι => (5 : ℝ)) (fun _ => -2)
    (γ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => insert 3 (Set.Icc 1 2)) i
  have hne : ∀ y ∈ Set.Icc (1 : ℝ) 2, y ≠ 3 := fun y hy h => by linarith [hy.2]
  have hDE : ∀ i x, x i ∈ Set.Icc (1 : ℝ) 2 → D i x = E i x := fun i x hx => by
    simp [D, E, hne _ hx]
  refine claim_4_4_1_entry_no_demand (P := fun _ => Set.Icc 1 2) (q := fun _ => 3) (t := fun _ => 1)
    (D := D) (fun _ => isCompact_Icc) (fun _ _ ha => ha.1) (fun _ a ha => by linarith [ha.2])
    (fun i x _ h => by simp [D, h]) (fun i x hx hxi => ?_)
    (fun i a ha j hj w hw c hc d hd hcd => ?_)
    (fun i j hj w hw a b s u hab hsu ha hb hc hd => ?_) (fun i x _ => ?_) fun _ _ _ _ => rfl
  · rw [hDE i x hxi]
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, 1 * x j := Finset.sum_nonneg fun j _ => by
      rcases hx j trivial with h | h
      · rw [h]; norm_num
      · linarith [h.1]
    simp only [hE]
    linarith [hxi.2]
  · simp only
    rw [hDE _ _ (by simpa using ha), hDE _ _ (by simpa using ha), Function.update_comm hj,
      Function.update_comm hj]
    exact (hEaff i).1 j hj _ (box_update hw (Set.mem_insert_of_mem _ ha)) hc hd hcd
  · have h1 : ∀ c ∈ Set.Icc (1 : ℝ) 2, ∀ v,
        D i (Function.update (Function.update w i c) j v) =
          E i (Function.update (Function.update w i c) j v) := fun c hc v =>
      hDE i _ (by simpa [hj.symm] using hc)
    simp only [h1 a ha.1, h1 b hb.1]
    exact (hEaff i).2.1 j hj w hw hab hsu ⟨Set.mem_insert_of_mem _ ha.1, ha.2⟩
      ⟨Set.mem_insert_of_mem _ hb.1, hb.2⟩ ⟨Set.mem_insert_of_mem _ hc.1, hc.2⟩
      ⟨Set.mem_insert_of_mem _ hd.1, hd.2⟩
  · have h1 : Set.EqOn (fun y => D i (Function.update x i y))
        (fun y => E i (Function.update x i y)) (Set.Icc 1 2) := fun y hy =>
      hDE i _ (by simpa using hy)
    exact (((hEaff i).2.2.comp (continuous_const.update i continuous_id)).continuousOn.congr
      h1).upperSemicontinuousOn

/-- An instance of `claim_4_4_1_entry`: prices in `[1, 4]`, unit costs `1` and demands
`10 - 2 xᵢ + ∑_{j ≠ i} xⱼ`, where a firm that is not in the market affects the other demands like a
firm with the price `4`. -/
theorem claim_4_4_1_entry_instance_affine [Fintype ι] :
    PricesDecreaseWithEntry (fun M => Set.univ.pi fun _ : M => Set.Icc 1 4)
      (fun M i x => 10 + -2 * x i + ∑ j ∈ Finset.univ.erase (i : ι),
        1 * Game.extend (X := fun _ => ℝ) M (fun _ => 4) x j) fun _ => 1 := by
  have hD := fun i => claim_4_4_1_affine (fun _ : ι => (10 : ℝ)) (fun _ => -2)
    (γ := fun _ _ => 1) (fun _ _ => zero_le_one)
    (priceRange (Set.univ.pi fun _ : ι => Set.Icc (1 : ℝ) 4)) i
  refine claim_4_4_1_entry (S := Set.univ.pi fun _ : ι => Set.Icc (1 : ℝ) 4)
    (x' := fun _ => 4)
    ⟨fun p hp q hq i hi => (example_2_2_5_a _).supClosed (hp i hi) (hq i hi),
      fun p hp q hq i hi => (example_2_2_5_a _).infClosed (hp i hi) (hq i hi)⟩
    ⟨fun _ => 4, fun _ _ => by norm_num⟩ (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun x hx i => (hx i trivial).1) (fun i => (hD i).1) (fun i => (hD i).2.1)
    (fun i x _ => ((hD i).2.2.comp (continuous_const.update i
      continuous_id)).continuousOn.upperSemicontinuousOn)
    ⟨fun _ _ => by norm_num, fun x hx i => (hx i trivial).2⟩ (fun M => ?_) fun M i x _ => ?_
  · ext x
    refine ⟨fun h i _ => ?_, fun h i _ => ?_⟩
    · by_cases hi : i ∈ M
      · rw [Game.extend_mem (X := fun _ => ℝ) M _ x ⟨i, hi⟩]; exact h ⟨i, hi⟩ trivial
      · rw [Game.extend_notMem (X := fun _ => ℝ) M _ x hi]; norm_num
    · have := h i trivial
      rwa [Game.extend_mem (X := fun _ => ℝ) M _ x i] at this
  · simp only [Game.extend_mem]

end Topkis.SupermodularGames
