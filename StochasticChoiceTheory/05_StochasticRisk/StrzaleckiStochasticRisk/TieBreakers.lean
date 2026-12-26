/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiStochasticRisk.FinitelyAdditive

/-!
# Random expected utility with tie-breakers

Strzalecki, *Stochastic Choice Theory*, Theorem 4.19 (ii) (p. 56): a stochastic choice function has
a finitely additive, possibly improper random expected utility representation with a tie-breaker in
the sense of Gul and Pesendorfer iff it has a finitely additive proper one.

The proof that a representation with a tie-breaker satisfies the axioms uses
`exists_finite_support`: on finitely many sets, a finitely additive probability agrees with a
probability with finite support. For finitely many menus the stochastic choice function is therefore
a finite average of the procedures "maximize `u`, then use the tie-breaker", and each of these
satisfies the axioms.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u}

/-! ### Finite support -/

open Classical in
/-- On finitely many sets of an algebra, a finitely additive probability agrees with a probability
that has finite support. -/
theorem exists_finite_support {Ω : Type*} {𝒜 : Set (Set Ω)} {m : Set Ω → ℝ}
    (hm : CE.StochasticChoice.IsFinAddProb 𝒜 m) (hal : IsSetAlgebra 𝒜) (F : Finset (Set Ω))
    (hF : ∀ S ∈ F, S ∈ 𝒜) : ∃ (s : Finset Ω) (c : Ω → ℝ), (∀ ω ∈ s, 0 ≤ c ω) ∧ ∑ ω ∈ s, c ω = 1 ∧
      ∀ S ∈ F, m S = ∑ ω ∈ s with ω ∈ S, c ω := by
  classical
  -- add the whole space to the family
  let G := insert Set.univ F
  have hG : ∀ S ∈ G, S ∈ 𝒜 := fun S hS => by
    rcases Finset.mem_insert.1 hS with rfl | hS
    exacts [hal.univ_mem, hF S hS]
  let φ : Ω → Finset (Set Ω) := fun ω => G.filter fun S => ω ∈ S
  let cell : Finset (Set Ω) → Set Ω := fun J => {ω | φ ω = J}
  have hcell : ∀ J, cell J ∈ 𝒜 := by
    intro J
    by_cases hJ : J ⊆ G
    · have e : cell J = ⋂ S ∈ G, if S ∈ J then S else Sᶜ := by
        ext ω
        simp only [cell, φ, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · rintro rfl S hS
          split_ifs with h
          · exact (Finset.mem_filter.1 h).2
          · exact fun h' => h (Finset.mem_filter.2 ⟨hS, h'⟩)
        · intro h
          ext S
          rw [Finset.mem_filter]
          constructor
          · rintro ⟨hS, hω⟩
            by_contra hSJ
            have := h S hS
            rw [ite_eq_right hSJ] at this
            exact this hω
          · intro hSJ
            have := h S (hJ hSJ)
            rw [ite_eq_left hSJ] at this
            exact ⟨hJ hSJ, this⟩
      rw [e]
      refine hal.biInter_mem G fun S hS => ?_
      split_ifs
      exacts [hG S hS, hal.compl_mem (hG S hS)]
    · have e : cell J = ∅ := Set.eq_empty_of_forall_notMem fun ω (hω : φ ω = J) =>
        hJ (hω ▸ Finset.filter_subset _ _)
      rw [e]
      exact hal.empty_mem
  let N := G.powerset.filter fun J => (cell J).Nonempty
  have hN : ∀ J ∈ N, (cell J).Nonempty := fun J hJ => (Finset.mem_filter.1 hJ).2
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra hΩ
    have h1 : (Set.univ : Set Ω) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω _ => hΩ ⟨ω⟩
    have h2 := hm.univ
    rw [h1, hm.empty hal] at h2
    exact zero_ne_one h2
  have : Nonempty Ω := ⟨ω₀⟩
  choose! r hr using hN
  have hφr : ∀ J ∈ N, φ (r J) = J := hr
  have hinj : Set.InjOn r N := fun J hJ K hK h => by
    rw [← hφr J hJ, ← hφr K hK, h]
  have hmem : ∀ ω, φ ω ∈ N := fun ω =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ω, rfl⟩
  have key : ∀ S ∈ G, m S = ∑ ω ∈ N.image r with ω ∈ S, m (cell (φ ω)) := by
    intro S hS
    have e : S = ⋃ J ∈ N.filter fun J => S ∈ J, cell J := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · exact fun h => ⟨φ ω, ⟨hmem ω, Finset.mem_filter.2 ⟨hS, h⟩⟩, rfl⟩
      · rintro ⟨J, ⟨-, hSJ⟩, hω⟩
        have hω' : φ ω = J := hω
        rw [← hω'] at hSJ
        exact (Finset.mem_filter.1 hSJ).2
    conv_lhs => rw [e]
    rw [hm.sum_biUnion hal _ _ (fun J _ => hcell J) fun J _ K _ hJK =>
      Set.disjoint_left.2 fun ω h1 h2 => hJK ((show φ ω = J from h1).symm.trans h2),
      Finset.sum_filter (fun J => S ∈ J), Finset.sum_filter (fun ω => ω ∈ S),
      Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [hφr J hJ]
    have : S ∈ J ↔ r J ∈ S := by
      conv_lhs => rw [← hφr J hJ]
      exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hS, h⟩⟩
    simp only [this]
  refine ⟨N.image r, fun ω => m (cell (φ ω)), fun ω _ => hm.nonneg _ (hcell _), ?_,
    fun S hS => key S (Finset.mem_insert_of_mem hS)⟩
  rw [← hm.univ, key _ (Finset.mem_insert_self _ _)]
  simp

/-! ### Maximizers of expected utility -/

/-- A mixture maximizes expected utility in a mixture of two menus iff its components do. -/
theorem mix_mem_maximizers {a : unitInterval} (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)
    {A B : Finset (Lottery Z)} {p q : Lottery Z} (hp : p ∈ A) (hq : q ∈ B) (u : Z → ℝ) :
    mix a p q ∈ maximizers (EU u) (mixMenus a A B) ↔
      p ∈ maximizers (EU u) A ∧ q ∈ maximizers (EU u) B := by
  have h := Set.ext_iff.1 (claim_4_3_event_mix h0 h1 hp hq) u
  rw [mem_maximizers, mem_maximizers, mem_maximizers]
  exact ⟨fun h' => ⟨⟨hp, (h.1 h'.2).1⟩, hq, (h.1 h'.2).2⟩,
    fun h' => ⟨mix_mem_mixMenus a hp hq, h.2 ⟨h'.1.2, h'.2.2⟩⟩⟩

theorem maximizers_mixMenus {a : unitInterval} (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)
    (A B : Finset (Lottery Z)) (u : Z → ℝ) : maximizers (EU u) (mixMenus a A B) =
      mixMenus a (maximizers (EU u) A) (maximizers (EU u) B) := by
  ext r
  constructor
  · intro hr
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_mixMenus.1 (mem_maximizers.1 hr).1
    obtain ⟨h2, h3⟩ := (mix_mem_maximizers h0 h1 hp hq u).1 hr
    exact mix_mem_mixMenus a h2 h3
  · intro hr
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_mixMenus.1 hr
    exact (mix_mem_maximizers h0 h1 (mem_maximizers.1 hp).1 (mem_maximizers.1 hq).1 u).2 ⟨hp, hq⟩

theorem maximizers_singleton (u : Z → ℝ) (r : Lottery Z) : maximizers (EU u) {r} = {r} := by
  ext q
  rw [mem_maximizers]
  exact ⟨fun h => h.1, fun h => ⟨h, fun s hs => by
    rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 hs]⟩⟩

theorem mix_half_comm (p q : Lottery Z) :
    mix CE.StochasticChoice.half p q = mix CE.StochasticChoice.half q p := by
  refine lottery_ext fun z => ?_
  have h : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  rw [mix_weights, mix_weights, h]
  ring

theorem mixMenus_half_comm (A B : Finset (Lottery Z)) :
    mixMenus CE.StochasticChoice.half A B = mixMenus CE.StochasticChoice.half B A := by
  ext r
  rw [mem_mixMenus, mem_mixMenus]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ => ⟨q, hq, p, hp, by rw [mix_half_comm, h]⟩,
    fun ⟨p, hp, q, hq, h⟩ => ⟨q, hq, p, hp, by rw [mix_half_comm, h]⟩⟩

variable [Finite Z]

/-- **A finitely additive proper random expected utility defines a stochastic choice function**. -/
theorem exists_finAddREURep {t : Set (Z → ℝ) → ℝ}
    (ht : CE.StochasticChoice.IsFinAddProb (bernoulliAlgebra Z) t)
    (hp : ∀ p q : Lottery Z, p ≠ q → t (tieSet p q) = 0) :
    ∃ τ : SCF (Lottery Z), FinAddREURep t τ := by
  have := Fintype.ofFinite Z
  classical
  have hal := isSetAlgebra_bernoulliAlgebra Z
  have ht' : CE.StochasticChoice.IsFinAddProb (CE.StochasticChoice.optAlgebra Z) t :=
    bernoulliAlgebra_eq (Z := Z) ▸ ht
  have hr : ∀ B : Finset (ProbVector Z), B.Nonempty →
      t (CE.StochasticChoice.uniqueMax B) = 1 := by
    intro B hB
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    have hU : CE.StochasticChoice.uniqueMax (vecMenu A) ∈ bernoulliAlgebra Z := by
      rw [bernoulliAlgebra_eq]
      exact CE.StochasticChoice.uniqueMax_mem _
    have hsub : (CE.StochasticChoice.uniqueMax (vecMenu A))ᶜ ⊆
        ⋃ s ∈ A.offDiag, tieSet s.1 s.2 := by
      intro u hu
      by_contra hn
      refine hu (CE.StochasticChoice.mem_uniqueMax_of_ne hB fun x hx y hy hxy he => hn ?_)
      obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
      obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
      refine Set.mem_biUnion (x := (p, q)) (Finset.mem_offDiag.2
        ⟨mem_vecMenu.1 hx, mem_vecMenu.1 hy, fun e => hxy (congrArg lotteryEquiv e)⟩) ?_
      change EU u p = EU u q
      rw [EU_eq_dot, EU_eq_dot]
      exact he
    have h1 := ht.mono hal (hal.compl_mem hU) (hal.biUnion_mem _ fun s _ => tieSet_mem s.1 s.2) hsub
    have h2 := ht.biUnion_le hal A.offDiag (fun s => tieSet s.1 s.2) fun s _ => tieSet_mem s.1 s.2
    rw [Finset.sum_eq_zero fun s hs => hp _ _ (Finset.mem_offDiag.1 hs).2.2] at h2
    rw [ht.compl hal hU] at h1
    have h3 := ht.mono hal hU hal.univ_mem (Set.subset_univ _)
    rw [ht.univ] at h3
    linarith
  let C := CE.StochasticChoice.ofProb t ht' hr
  let τ : SCF (Lottery Z) :=
    { P := fun A p => C.P (vecMenu A) (lotteryEquiv p)
      nonneg := fun _ _ => C.nonneg _ _
      eq_zero := fun A p hp => C.eq_zero _ _ fun h => hp (mem_vecMenu.1 h)
      sum_eq_one := fun A hA => by
        rw [← C.sum_eq_one _ (vecMenu_nonempty.2 hA), sum_vecMenu] }
  refine ⟨τ, ht, fun A p hp => ?_, hp⟩
  rw [bernoulliEvent_eq]
  exact CE.StochasticChoice.ofProb_apply ht' hr (mem_vecMenu.2 hp)

omit [Finite Z] in
/-- For finitely many menus, a stochastic choice function with a tie-breaker is a finite average of
the procedures "maximize `u`, then choose with the tie-breaker `τ` among the maximizers". -/
theorem FinAddTieBreakerRep.finite_average {m t : Set (Z → ℝ) → ℝ} {ρ τ : SCF (Lottery Z)}
    (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) (V : Finset (Finset (Lottery Z))) :
    ∃ (s : Finset (Z → ℝ)) (c : (Z → ℝ) → ℝ), (∀ u ∈ s, 0 ≤ c u) ∧
      ∀ A ∈ V, ∀ p ∈ A, ρ.P A p = ∑ u ∈ s, c u * τ.P (maximizers (EU u) A) p := by
  classical
  obtain ⟨s, c, h0, -, h1⟩ := exists_finite_support h.prob (isSetAlgebra_bernoulliAlgebra Z)
    (V.biUnion fun A => A.powerset.image fun B => {u : Z → ℝ | maximizers (EU u) A = B})
    fun S hS => by
      obtain ⟨A, -, hS⟩ := Finset.mem_biUnion.1 hS
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hS
      exact maximizers_event_mem
  refine ⟨s, c, h0, fun A hA p hp => ?_⟩
  rw [h.prob_eq A p hp]
  have h2 : ∀ B ∈ A.powerset.filter (p ∈ ·), m {u | maximizers (EU u) A = B} *
      t (bernoulliEvent B p) = ∑ u ∈ s, if maximizers (EU u) A = B then c u * τ.P B p else 0 := by
    intro B hB
    obtain ⟨hB, hpB⟩ := Finset.mem_filter.1 hB
    rw [h1 _ (Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_image.2 ⟨B, hB, rfl⟩⟩), ← hτ.prob_eq B p hpB,
      Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h3
  · rfl
  · have h4 : p ∉ maximizers (EU u) A := fun h' => h3 (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 fun q hq => (mem_maximizers.1 hq).1, h'⟩)
    rw [τ.eq_zero _ _ h4, mul_zero]

variable {m t : Set (Z → ℝ) → ℝ} {ρ τ : SCF (Lottery Z)}

omit [Finite Z] in
/-- Regularity of the procedure for one utility. -/
theorem maximizers_regular (hτ : Regularity τ) (u : Z → ℝ) {A B : Finset (Lottery Z)} (hAB : A ⊆ B)
    {p : Lottery Z} (hp : p ∈ A) :
    τ.P (maximizers (EU u) B) p ≤ τ.P (maximizers (EU u) A) p := by
  by_cases h : p ∈ maximizers (EU u) B
  · have hpA : p ∈ maximizers (EU u) A :=
      mem_maximizers.2 ⟨hp, fun q hq => (mem_maximizers.1 h).2 q (hAB hq)⟩
    refine hτ _ _ (fun q hq => mem_maximizers.2 ⟨hAB (mem_maximizers.1 hq).1, fun r hr => ?_⟩) p hpA
    exact ((mem_maximizers.1 h).2 r hr).trans ((mem_maximizers.1 hq).2 p hp)
  · rw [τ.eq_zero _ _ h]
    exact τ.nonneg _ _

/-- Extremeness of the procedure for one utility: move the utility a little in the direction of a
utility for which `p` is the unique best of the maximizers. -/
theorem maximizers_extreme (hτ : FinAddREURep t τ) (u : Z → ℝ) {A : Finset (Lottery Z)}
    {p : Lottery Z} (hne : τ.P (maximizers (EU u) A) p ≠ 0) : IsExtremeIn A p := by
  have := Fintype.ofFinite Z
  classical
  have hpM : p ∈ maximizers (EU u) A := by
    by_contra h
    exact hne (τ.eq_zero _ _ h)
  obtain ⟨hpA, hmax⟩ := mem_maximizers.1 hpM
  have hC := finAddREURep_iff.1 hτ
  obtain ⟨w, hw⟩ : (CE.StochasticChoice.cell (vecMenu (maximizers (EU u) A))
      (lotteryEquiv p)).Nonempty := by
    by_contra h
    refine hne ?_
    rw [← ceRule_vecMenu, ← hC.cell_eq (mem_vecMenu.2 hpM), Set.not_nonempty_iff_eq_empty.1 h,
      hC.prob.empty (CE.StochasticChoice.isSetAlgebra_optAlgebra Z)]
  have hw' : ∀ q ∈ maximizers (EU u) A, q ≠ p → EU w q < EU w p := fun q hq hqp => by
    rw [EU_eq_dot, EU_eq_dot]
    exact hw _ (mem_vecMenu.2 hq) fun e => hqp (lotteryEquiv.injective e)
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ q ∈ A, q ∉ maximizers (EU u) A →
      ε * (EU w q - EU w p) < EU u p - EU u q := by
    refine (Filter.eventually_all_finset A).2 fun q hq => ?_
    by_cases hqM : q ∈ maximizers (EU u) A
    · exact Filter.Eventually.of_forall fun ε h => absurd hqM h
    have hlt : EU u q < EU u p := by
      by_contra h
      exact hqM (mem_maximizers.2 ⟨hq, fun r hr => (hmax r hr).trans (not_lt.1 h)⟩)
    have hc : Filter.Tendsto (fun ε : ℝ => ε * (EU w q - EU w p)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have h1 : Continuous fun ε : ℝ => ε * (EU w q - EU w p) := by fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h2
    filter_upwards [hc.eventually (eventually_lt_nhds (sub_pos.2 hlt))] with ε hε _
    exact hε
  obtain ⟨ε, h1, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have e : ∀ q : Lottery Z, EU (fun z => u z + (ε * w z + 0)) q = EU u q + ε * EU w q := fun q => by
    rw [EU_add u (fun z => ε * w z + 0) q, EU_affine, add_zero]
  refine isExtremeIn_of_strict hpA (u := fun z => u z + (ε * w z + 0)) fun q hq hqp => ?_
  rw [e, e]
  by_cases hqM : q ∈ maximizers (EU u) A
  · have h2 := mul_lt_mul_of_pos_left (hw' q hqM hqp) hε0
    linarith [hmax q hq]
  · have h2 := h1 q hq hqM
    linarith

omit [Finite Z] in
theorem maximizers_mix_apply (hτ : FinAddREURep t τ) {a : unitInterval} (h0 : 0 < (a : ℝ))
    (h1 : (a : ℝ) < 1) (u : Z → ℝ) {A B : Finset (Lottery Z)} {p q : Lottery Z} (hp : p ∈ A)
    (hq : q ∈ B) [Decidable (p ∈ maximizers (EU u) A ∧ q ∈ maximizers (EU u) B)] :
    τ.P (maximizers (EU u) (mixMenus a A B)) (mix a p q) =
      if p ∈ maximizers (EU u) A ∧ q ∈ maximizers (EU u) B then
        t (bernoulliEvent (maximizers (EU u) A) p ∩ bernoulliEvent (maximizers (EU u) B) q)
      else 0 := by
  split_ifs with h
  · rw [maximizers_mixMenus h0 h1, hτ.prob_eq _ _ (mix_mem_mixMenus a h.1 h.2),
      claim_4_3_event_mix h0 h1 h.1 h.2]
  · exact τ.eq_zero _ _ fun h' => h ((mix_mem_maximizers h0 h1 hp hq u).1 h')

namespace FinAddTieBreakerRep

omit [Finite Z] in
/-- The joint probabilities do not depend on the weight of the mixture. -/
theorem mix_apply (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) {a b : unitInterval}
    (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1) (h2 : 0 < (b : ℝ)) (h3 : (b : ℝ) < 1)
    {A B : Finset (Lottery Z)} {p q : Lottery Z} (hp : p ∈ A) (hq : q ∈ B) :
    ρ.P (mixMenus a A B) (mix a p q) = ρ.P (mixMenus b A B) (mix b p q) := by
  classical
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {mixMenus a A B, mixMenus b A B}
  rw [hc _ (by simp) _ (mix_mem_mixMenus a hp hq), hc _ (by simp) _ (mix_mem_mixMenus b hp hq)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [maximizers_mix_apply hτ h0 h1 u hp hq, maximizers_mix_apply hτ h2 h3 u hp hq]

/-- The marginal of the joint probabilities. -/
theorem sum_half (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ)
    {A B : Finset (Lottery Z)} (hB : B.Nonempty) {p : Lottery Z} (hp : p ∈ A) :
    ∑ q ∈ B, ρ.P (mixMenus CE.StochasticChoice.half A B) (mix CE.StochasticChoice.half p q) =
      ρ.P A p := by
  have := Fintype.ofFinite Z
  classical
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {A, mixMenus CE.StochasticChoice.half A B}
  rw [hc A (by simp) p hp, Finset.sum_congr rfl fun q hq =>
    hc _ (by simp) _ (mix_mem_mixMenus CE.StochasticChoice.half hp hq), Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun q hq => maximizers_mix_apply hτ CE.StochasticChoice.half_pos'
    CE.StochasticChoice.half_lt_one' u hp hq]
  by_cases hpM : p ∈ maximizers (EU u) A
  · simp only [hpM, true_and]
    rw [← Finset.sum_filter]
    have e : B.filter (· ∈ maximizers (EU u) B) = maximizers (EU u) B := by
      ext q
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_maximizers.1 h).1, h⟩⟩
    rw [e, hτ.prob_eq _ _ hpM]
    have h1 := (finAddREURep_iff.1 hτ).sum_inter
      (bernoulliAlgebra_eq (Z := Z) ▸ bernoulliEvent_mem hpM)
      (vecMenu_nonempty.2 (maximizers_nonempty (EU u) hB))
    rw [sum_vecMenu] at h1
    simp only [bernoulliEvent_eq] at h1 ⊢
    exact h1
  · simp only [hpM, false_and, ↓reduceIte, Finset.sum_const_zero]
    exact (τ.eq_zero _ _ hpM).symm

theorem regularity (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) : Regularity ρ := by
  have := Fintype.ofFinite Z
  classical
  intro A B hAB p hp
  obtain ⟨s, c, h0, hc⟩ := h.finite_average hτ {A, B}
  rw [hc A (by simp) p hp, hc B (by simp) p (hAB hp)]
  exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
    (maximizers_regular ((theorem_4_19_i τ).1 ⟨t, hτ⟩).1 u hAB hp) (h0 u hu)

theorem linearity (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) : Linearity ρ := by
  have := Fintype.ofFinite Z
  classical
  intro a h0 h1 A p hp r
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {A, mixMenus a A {r}}
  have hr := Finset.mem_singleton_self r
  rw [hc A (by simp) p hp, hc _ (by simp) _ (mix_mem_mixMenus a hp hr)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  by_cases hpM : p ∈ maximizers (EU u) A
  · rw [maximizers_mixMenus h0 h1, maximizers_singleton]
    exact ((theorem_4_19_i τ).1 ⟨t, hτ⟩).2.1 a h0 h1 _ p hpM r
  · rw [τ.eq_zero _ _ hpM, τ.eq_zero _ _ fun h' =>
      hpM ((mix_mem_maximizers h0 h1 hp hr u).1 h').1]

theorem extremeness (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) : Extremeness ρ := by
  have := Fintype.ofFinite Z
  classical
  refine (extremeness_iff ρ).2 fun A p hp hne => ?_
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {A}
  rw [hc A (by simp) p hp]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_contra h'
  exact hne (maximizers_extreme hτ u (right_ne_zero_of_mul h'))

omit [Finite Z] in
theorem mixtureContinuity [Fintype Z] (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) :
    MixtureContinuity ρ := by
  classical
  rw [← mixtureContinuous_ceRule]
  intro A' B' hA' hB' f hf
  obtain ⟨A, rfl⟩ := exists_vecMenu A'
  obtain ⟨B, rfl⟩ := exists_vecMenu B'
  have hA := vecMenu_nonempty.1 hA'
  have hB := vecMenu_nonempty.1 hB'
  let K : Lottery Z → Lottery Z → ℝ := fun p q =>
    ρ.P (mixMenus CE.StochasticChoice.half A B) (mix CE.StochasticChoice.half p q)
  have key : ∀ a : unitInterval, CE.StochasticChoice.expect (ceRule ρ)
      (CE.StochasticChoice.mixSet a (vecMenu A) (vecMenu B)) f =
        ∑ p ∈ A, ∑ q ∈ B, K p q * f (CE.StochasticChoice.mix a (lotteryEquiv p)
          (lotteryEquiv q)) := by
    intro a
    rcases a.2.1.eq_or_lt with h0 | h0
    · have e : a = 0 := Subtype.ext h0.symm
      subst e
      rw [CE.StochasticChoice.mixSet_zero hA', Finset.sum_comm, CE.StochasticChoice.expect,
        sum_vecMenu]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [CE.StochasticChoice.mix_zero]
      rw [← Finset.sum_mul, ceRule_vecMenu, ← h.sum_half hτ hA hq]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mixMenus_half_comm, mix_half_comm]
    rcases a.2.2.eq_or_lt with h1 | h1
    · have e : a = 1 := Subtype.ext h1
      subst e
      rw [CE.StochasticChoice.mixSet_one _ hB', CE.StochasticChoice.expect, sum_vecMenu]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [CE.StochasticChoice.mix_one]
      rw [← Finset.sum_mul, ceRule_vecMenu, h.sum_half hτ hB hp]
    · have he := (extremeRule_ceRule ρ).2 (h.extremeness hτ)
      rw [CE.StochasticChoice.expect, he.sum_mixSet h0 h1, sum_vecMenu]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [sum_vecMenu]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← vecMenu_mix, ← lotteryEquiv_mix, ceRule_vecMenu, h.mix_apply hτ h0 h1
        CE.StochasticChoice.half_pos' CE.StochasticChoice.half_lt_one' hp hq]
  simp only [key]
  exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
    continuous_const.mul (hf.comp (CE.StochasticChoice.continuous_mix _ _))

end FinAddTieBreakerRep

omit [Finite Z] in
/-- Every finitely additive proper random expected utility is the tie-breaker of a random expected
utility that is as improper as possible: total indifference with probability one. -/
theorem FinAddREURep.tieBreaker_indifference (h : FinAddREURep m ρ) :
    FinAddTieBreakerRep (Measure.dirac (0 : Z → ℝ)).real m ρ ∧
      ∀ p q : Lottery Z, (Measure.dirac (0 : Z → ℝ)).real (tieSet p q) = 1 := by
  classical
  have hmax : ∀ A : Finset (Lottery Z), maximizers (EU (0 : Z → ℝ)) A = A := fun A => by
    ext p
    rw [mem_maximizers]
    have h0 : ∀ q : Lottery Z, EU (0 : Z → ℝ) q = 0 := fun q => EU_const 0 q
    exact ⟨fun h => h.1, fun h => ⟨h, fun q _ => by rw [h0, h0]⟩⟩
  have hd : ∀ S ∈ bernoulliAlgebra Z, (Measure.dirac (0 : Z → ℝ)).real S =
      if (0 : Z → ℝ) ∈ S then 1 else 0 := fun S hS => by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_of_mem_algebra hS),
      Set.indicator_apply]
    split_ifs <;> simp
  refine ⟨⟨isFinAddProb_of_measure _, h.prob, h.proper, fun A p hp => ?_⟩, fun p q => ?_⟩
  · rw [Finset.sum_eq_single_of_mem A (by simp [hp]) fun B _ hBA => ?_,
      hd _ maximizers_event_mem, h.prob_eq A p hp]
    · simp [hmax]
    · rw [hd _ maximizers_event_mem]
      simp [hmax, hBA.symm]
  · rw [hd _ (tieSet_mem p q)]
    simp [tieSet, EU_eq_support]

/-- **Theorem 4.19 (ii)** (Strzalecki, p. 56; Gul and Pesendorfer, 2006): for a finite set of
prizes, a stochastic choice function has a finitely additive, not necessarily proper random expected
utility representation with a tie-breaker iff it has a finitely additive proper random expected
utility representation. -/
theorem theorem_4_19_ii (ρ : SCF (Lottery Z)) :
    (∃ m t, FinAddTieBreakerRep m t ρ) ↔ ∃ m, FinAddREURep m ρ := by
  have := Fintype.ofFinite Z
  constructor
  · rintro ⟨m, t, h⟩
    obtain ⟨τ, hτ⟩ := exists_finAddREURep h.tie_prob h.tie_proper
    exact (theorem_4_19_i ρ).2 ⟨h.regularity hτ, h.linearity hτ, h.extremeness hτ,
      h.mixtureContinuity hτ⟩
  · rintro ⟨m, h⟩
    exact ⟨_, m, h.tieBreaker_indifference.1⟩

end Strzalecki.StochasticRisk
