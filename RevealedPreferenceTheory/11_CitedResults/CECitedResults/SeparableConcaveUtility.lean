/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.SeparableExamples
import CECitedResults.SeparableLeastConcave

/-!
# Theorem 4.4 with a concave separable utility

Chambers and Echenique, *Revealed Preference Theory*, p. 64. Statement (III) of Theorem 4.4 asks for
a concave, continuous and monotonic rationalization that is separable. The project
`04_DemandProduction` proves the theorem when both the subutility and the aggregator are concave.
Here only `u` itself is assumed concave, as the book writes.

* `theorem_4_4_concave_utility`: the inequalities (I) hold iff the data have a concave, continuous
  and monotonic rationalization that is separable in `X₂`, iff they have one with a concave
  aggregator and a concave subutility.
* `separable_aggregator_concave`: the reason. If `u (x₁, x₂) = g x₁ (f x₂)` is concave, then,
  between two levels, `u` is jointly concave in `x₁` and the least concave utility of `x₂`.
* `claim_4_3_quah_concave`: Quah's observation on p. 70 for concave separable utilities.
-/

namespace CE.CitedResults

open CE.Foundations CE.RationalDemand CE.DemandProduction

variable {κ ι₁ ι₂ : Type*} {X₁ : Set (ι₁ → ℝ)} {X₂ : Set (ι₂ → ℝ)}

/-- A utility on `X₁ × X₂` is **separable in `X₂`** (Chambers-Echenique, p. 64, with the groups
exchanged): `u (x₁, x₂) = g x₁ (f x₂)` with `g x₁` strictly increasing on `f(X₂)`. -/
def UtilitySeparableInSecond (X₁ : Set (ι₁ → ℝ)) (X₂ : Set (ι₂ → ℝ)) (u : (ι₁ ⊕ ι₂ → ℝ) → ℝ) :
    Prop :=
  ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ),
    (∀ x₁ ∈ X₁, StrictMonoOn (g x₁) (f '' X₂)) ∧
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, u (Sum.elim x₁ x₂) = g x₁ (f x₂)

variable [Fintype ι₁] [Fintype ι₂]

/-- Statement (III) of Theorem 4.4 as the book writes it, apart from the group of goods: `u` is a
concave, continuous and monotonic rationalization that is separable in `X₂`. -/
structure ConcaveSeparable (u : (ι₁ ⊕ ι₂ → ℝ) → ℝ) (D : Dataset κ (productSpace X₁ X₂)) : Prop where
  concave : ConcaveOn ℝ (productSpace X₁ X₂) u
  continuous : ContinuousOn u (productSpace X₁ X₂)
  monotonic : ∀ x ∈ productSpace X₁ X₂, ∀ y ∈ productSpace X₁ X₂, StrongLT y x → u y < u x
  separable : UtilitySeparableInSecond X₁ X₂ u
  rationalizes : D.UtilityRationalizes u

omit [Fintype ι₁] [Fintype ι₂] in
theorem elim_groups (z : ι₁ ⊕ ι₂ → ℝ) : Sum.elim (firstGoods z) (secondGoods z) = z := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι₁] [Fintype ι₂] in
theorem elim_segPoint (x y : ι₁ → ℝ) (x' y' : ι₂ → ℝ) (t : ℝ) :
    (Sum.elim (segPoint x y t) (segPoint x' y' t) : ι₁ ⊕ ι₂ → ℝ) =
      (1 - t) • Sum.elim x x' + t • Sum.elim y y' := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι₁] [Fintype ι₂] in
/-- **The aggregator is concave in the least concave subutility.** Let `u` be concave on `X₁ × X₂`
and continuous, and let all `u (x₁, ·)` order `X₂` as `F` does. For points `A`, `B` of `X₂` with
`F A < F B` choose for every `r ∈ [0, 1]` a bundle `ρ r` with least concave utility `r`; then
`(x₁, r) ↦ u (x₁, ρ r)` is concave on `X₁ × [0, 1]`. -/
theorem separable_aggregator_concave {u : (ι₁ ⊕ ι₂ → ℝ) → ℝ}
    (hu : ConcaveOn ℝ (productSpace X₁ X₂) u) (huc : ContinuousOn u (productSpace X₁ X₂))
    (h₁ : Convex ℝ X₁) {F : (ι₂ → ℝ) → ℝ}
    (hF : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ y₂ ∈ X₂,
      (u (Sum.elim x₁ x₂) ≤ u (Sum.elim x₁ y₂) ↔ F x₂ ≤ F y₂))
    {A B : ι₂ → ℝ} (h : LevelPair F X₂ A B) :
    ∃ ρ : ℝ → ι₂ → ℝ, (∀ r ∈ Set.Icc (0 : ℝ) 1, ρ r ∈ levelAbove F X₂ A ∧ F (ρ r) ≤ F B ∧
        leastConcave F X₂ A B (ρ r) = r) ∧
      ConcaveOn ℝ (X₁ ×ˢ Set.Icc (0 : ℝ) 1) fun q => u (Sum.elim q.1 (ρ q.2)) := by
  have hex : ∀ r : ℝ, ∃ x, r ∈ Set.Icc (0 : ℝ) 1 → x ∈ levelAbove F X₂ A ∧ F x ≤ F B ∧
      leastConcave F X₂ A B x = r := fun r => by
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨x, h1, h2, h3⟩ := leastConcave_surj h hr
      exact ⟨x, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨A, fun h => absurd h hr⟩
  choose ρ hρ using hex
  refine ⟨ρ, hρ, concaveOn_of_segPoint (h₁.prod (convex_Icc 0 1)) ?_⟩
  rintro ⟨x, r⟩ ⟨hx, hr⟩ ⟨y, r'⟩ ⟨hy, hr'⟩ t ht
  simp only at hx hr hy hr'
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [segPoint_zero]
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp [segPoint_one]
  have e : segPoint (x, r) (y, r') t = (segPoint x y t, segPoint r r' t) := rfl
  have hm : segPoint r r' t ∈ Set.Icc (0 : ℝ) 1 := segPoint_mem (convex_Icc 0 1) hr hr' ht
  obtain ⟨z1, z2, z3⟩ := hρ _ hm
  obtain ⟨x1, x2, x3⟩ := hρ r hr
  obtain ⟨y1, y2, y3⟩ := hρ r' hr'
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint x y s ∈ X₁ := fun s hs => segPoint_mem h₁ hx hy hs
  have hj := leastConcave_joint h (k := fun s p => u (Sum.elim (segPoint x y s) p))
    (fun s hs s' hs' p hp q hq a ha => ?_)
    (fun s hs p hp q hq hpq => (hF _ (hpt s hs) p hp.1 q hq.1).2 hpq) (fun p hp => ?_)
    x1 x2 y1 y2 z1 z2 ⟨ht0, ht1⟩ (by
      rw [z3, x3, y3]
      simp only [segPoint, smul_eq_mul])
  · simpa only [e, segPoint_zero, segPoint_one] using hj
  · have h1 := hu.2 (x := Sum.elim (segPoint x y s) p) ⟨hpt s hs, hp.1⟩
      (y := Sum.elim (segPoint x y s') q) ⟨hpt s' hs', hq.1⟩ (sub_nonneg.2 ha.2) ha.1
      (sub_add_cancel 1 a)
    rw [← elim_segPoint] at h1
    have h2 : segPoint (segPoint x y s) (segPoint x y s') a =
        segPoint x y ((1 - a) * s + a * s') :=
      (segPoint_comb x y (1 - a) a s s' (sub_add_cancel 1 a)).symm
    rw [h2] at h1
    exact h1
  · have hc : ContinuousOn (fun s : ℝ => u (Sum.elim (segPoint x y s) p)) (Set.Icc 0 1) := by
      refine huc.comp (Continuous.continuousOn ?_) fun s hs => ⟨hpt s hs, hp.1⟩
      refine continuous_pi fun i => ?_
      rcases i with i | i
      · simp only [Sum.elim_inl, segPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      · exact continuous_const
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    exact ⟨M, fun s hs => hM ⟨s, hs, rfl⟩⟩

/-- The multipliers for one observation, when the second group matters. -/
theorem ConcaveSeparable.exists_multipliers [Finite κ]
    (hX : IsConsumptionSpace (productSpace X₁ X₂)) (h₁ : Convex ℝ X₁)
    {u : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {D : Dataset κ (productSpace X₁ X₂)} (h : ConcaveSeparable u D)
    {F : (ι₂ → ℝ) → ℝ} (hF : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ y₂ ∈ X₂,
      (u (Sum.elim x₁ x₂) ≤ u (Sum.elim x₁ y₂) ↔ F x₂ ≤ F y₂))
    {A B : ι₂ → ℝ} (hAB : LevelPair F X₂ A B) (hA : ∀ j, F A ≤ F (secondGoods (D.x j)))
    (hB : ∀ j, F (secondGoods (D.x j)) ≤ F B) (k : κ) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ j, u (D.x j) ≤ u (D.x k) +
          lam * (firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k))) +
          lam / mu * (leastConcave F X₂ A B (secondGoods (D.x j)) -
            leastConcave F X₂ A B (secondGoods (D.x k)))) ∧
      ∀ j, leastConcave F X₂ A B (secondGoods (D.x j)) ≤
        leastConcave F X₂ A B (secondGoods (D.x k)) +
          mu * (secondGoods (D.p k) ⬝ᵥ (secondGoods (D.x j) - secondGoods (D.x k))) := by
  have := Fintype.ofFinite κ
  obtain ⟨ρ, hρ, hG⟩ := separable_aggregator_concave h.concave h.continuous h₁ hF hAB
  have hN := hAB.least_normalized
  set v := leastConcave F X₂ A B with hv
  have hY : ∀ j, secondGoods (D.x j) ∈ levelAbove F X₂ A := fun j => ⟨(D.mem j).2, hA j⟩
  have hv01 : ∀ x ∈ levelAbove F X₂ A, v x ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨hN.nonneg hAB.left_above hx hx.2, hN.le_one x hx⟩
  let q : κ → (ι₁ → ℝ) × ℝ := fun j => (firstGoods (D.x j), v (secondGoods (D.x j)))
  have hq : ∀ j, q j ∈ X₁ ×ˢ Set.Icc (0 : ℝ) 1 := fun j => ⟨(D.mem j).1, hv01 _ (hY j)⟩
  -- the utility at an observed bundle in terms of the aggregator
  have hGq : ∀ j, u (Sum.elim (q j).1 (ρ (q j).2)) = u (D.x j) := by
    intro j
    obtain ⟨r1, r2, r3⟩ := hρ _ (hq j).2
    have e1 : F (ρ (q j).2) ≤ F (secondGoods (D.x j)) :=
      (leastConcave_le_iff hAB r1 r2 (hY j)).1 r3.le
    have e2 : F (secondGoods (D.x j)) ≤ F (ρ (q j).2) :=
      (leastConcave_le_iff hAB (hY j) (hB j) r1).1 r3.ge
    conv_rhs => rw [← elim_groups (D.x j)]
    exact le_antisymm ((hF _ (D.mem j).1 _ r1.1 _ (D.mem j).2).2 e1)
      ((hF _ (D.mem j).1 _ (D.mem j).2 _ r1.1).2 e2)
  obtain ⟨lam, th, hlam, hth, h1, h2⟩ := separable_multipliers
    (dU := fun j => u (D.x j) - u (D.x k))
    (a := fun j => firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k)))
    (b := fun j => secondGoods (D.p k) ⬝ᵥ (secondGoods (D.x j) - secondGoods (D.x k)))
    (c := fun j => v (secondGoods (D.x j)) - v (secondGoods (D.x k))) (by
      intro w w' hw hw' hs hs' hU hcost hV
      obtain ⟨m1, k1⟩ := concave_perturbation hG (hq k) hq hw hs
      obtain ⟨m2, k2⟩ := concave_perturbation hN.concave (hY k) hY hw' hs'
      simp only [hGq] at k1
      set r := q k + ∑ j, w j • (q j - q k) with hr
      set y₂ := secondGoods (D.x k) + ∑ j, w' j • (secondGoods (D.x j) - secondGoods (D.x k))
      have hr2 : r.2 = v (secondGoods (D.x k)) +
          ∑ j, w j * (v (secondGoods (D.x j)) - v (secondGoods (D.x k))) := by
        rw [hr, Prod.snd_add, Prod.snd_sum]
        rfl
      have hr1 : r.1 = firstGoods (D.x k) +
          ∑ j, w j • (firstGoods (D.x j) - firstGoods (D.x k)) := by
        rw [hr, Prod.fst_add, Prod.fst_sum]
        rfl
      obtain ⟨r1, r2, r3⟩ := hρ _ m1.2
      have hle : r.2 ≤ v y₂ := by
        rw [hr2]
        exact (add_le_add le_rfl hV).trans k2
      have hy : Sum.elim r.1 y₂ ∈ productSpace X₁ X₂ := ⟨m1.1, m2.1⟩
      have hp : D.p k ⬝ᵥ Sum.elim r.1 y₂ = D.p k ⬝ᵥ D.x k +
          (∑ j, w j * (firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k))) +
            ∑ j, w' j * (secondGoods (D.p k) ⬝ᵥ
              (secondGoods (D.x j) - secondGoods (D.x k)))) := by
        rw [dotProduct_groups, dotProduct_groups (D.p k) (D.x k)]
        change firstGoods (D.p k) ⬝ᵥ r.1 + secondGoods (D.p k) ⬝ᵥ y₂ = _
        simp only [hr1, y₂, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        ring
      have hmono : u (Sum.elim r.1 (ρ r.2)) ≤ u (Sum.elim r.1 y₂) :=
        (hF _ m1.1 _ r1.1 _ m2.1).2 ((leastConcave_le_iff hAB r1 r2 m2).1 (r3.le.trans hle))
      have hopt : u (Sum.elim r.1 y₂) ≤ u (D.x k) := h.rationalizes k _ hy (by linarith)
      refine ⟨by linarith, le_antisymm hcost (not_lt.1 fun hlt => ?_),
        le_antisymm hV (not_lt.1 fun hlt => ?_)⟩
      · obtain ⟨z, hz, hyz, hzp⟩ := exists_affordable_gt hX hy
          (show D.p k ⬝ᵥ Sum.elim r.1 y₂ < D.p k ⬝ᵥ D.x k by linarith)
        have h3 := h.monotonic z hz _ hy hyz
        have h4 : u z ≤ u (D.x k) := h.rationalizes k z hz hzp.le
        linarith
      · have h5 : v (ρ r.2) < v y₂ := by
          rw [r3, hr2]
          exact (add_lt_add_of_le_of_lt le_rfl hlt).trans_le k2
        have h6 : F (ρ r.2) < F y₂ :=
          not_le.1 fun hge => (hN.mono _ m2 _ r1 hge).not_gt h5
        have h3 : u (Sum.elim r.1 (ρ r.2)) < u (Sum.elim r.1 y₂) :=
          not_le.1 fun hge => ((hF _ m1.1 _ m2.1 _ r1.1).1 hge).not_gt h6
        linarith)
  refine ⟨lam, lam / th, hlam, div_pos hlam hth, fun j => ?_, fun j => ?_⟩
  · have := h1 j
    rw [div_div_cancel₀ hlam.ne']
    linarith
  · have := h2 j
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hth, mul_comm]
    exact this

/-- **A concave separable rationalization gives the inequalities (4.1) and (4.2)**, without any
assumption on the aggregator. -/
theorem ConcaveSeparable.exists_numbers [Finite κ] [Nonempty κ]
    (hX : IsConsumptionSpace (productSpace X₁ X₂)) (h₁ : Convex ℝ X₁) (h₂ : Convex ℝ X₂)
    {u : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {D : Dataset κ (productSpace X₁ X₂)} (h : ConcaveSeparable u D) :
    ∃ U V lam mu, SeparableNumbers D U V lam mu := by
  obtain ⟨f, g, hg, hfg⟩ := h.separable
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  set a := firstGoods (D.x k₀) with ha
  have haX : a ∈ X₁ := (D.mem k₀).1
  obtain ⟨hFc, hF⟩ := separableSecond_subutility h.concave hg hfg haX h₂
  set F : (ι₂ → ℝ) → ℝ := fun x₂ => u (Sum.elim a x₂) with hFdef
  by_cases hconst : ∀ x ∈ X₂, ∀ y ∈ X₂, F x = F y
  · -- the second group does not matter
    set b := secondGoods (D.x k₀) with hb
    have hbX : b ∈ X₂ := (D.mem k₀).2
    have hub : ∀ z ∈ productSpace X₁ X₂, u (Sum.elim (firstGoods z) b) = u z := by
      intro z hz
      conv_rhs => rw [← elim_groups z]
      exact le_antisymm ((hF _ hz.1 _ hbX _ hz.2).2 (hconst _ hbX _ hz.2).le)
        ((hF _ hz.1 _ hz.2 _ hbX).2 (hconst _ hz.2 _ hbX).le)
    have hsub : ∀ x ∈ (fun _ : ι₂ → ℝ => (0 : ℝ)) '' X₂, x = 0 := by
      rintro _ ⟨_, _, rfl⟩
      rfl
    refine SeparableRationalizes.exists_numbers hX (f := fun _ => 0)
      (g := fun x₁ _ => u (Sum.elim x₁ b)) (D := D) ⟨continuousOn_const, concaveOn_const 0 h₂, ?_,
        fun x₁ _ v hv w hw hvw => ?_, h.continuous.congr hub, fun x hx y hy hxy => ?_,
        fun k y hy hp => ?_⟩
    · have himg : (fun _ : ι₂ → ℝ => (0 : ℝ)) '' X₂ = {0} :=
        Set.eq_singleton_iff_unique_mem.2 ⟨⟨b, hbX, rfl⟩, hsub⟩
      rw [himg]
      refine concaveOn_of_segPoint (h₁.prod (convex_singleton 0)) ?_
      rintro ⟨x, r⟩ ⟨hx, -⟩ ⟨y, r'⟩ ⟨hy, -⟩ t ht
      have h1 := h.concave.2 (x := Sum.elim x b) ⟨hx, hbX⟩ (y := Sum.elim y b) ⟨hy, hbX⟩
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      rw [← elim_segPoint] at h1
      have h2 : segPoint b b t = b := by
        simp only [segPoint]
        module
      rw [h2] at h1
      exact h1
    · rw [hsub v hv, hsub w hw] at hvw
      exact absurd hvw (lt_irrefl 0)
    · simp only [hub x hx, hub y hy]
      exact h.monotonic x hx y hy hxy
    · simp only [hub y hy, hub _ (D.mem k)]
      exact h.rationalizes k y hy hp
  · push Not at hconst
    obtain ⟨x, hx, y, hy, hxy⟩ := hconst
    -- two levels that enclose the observed ones
    let z : Option (Option κ) → ι₂ → ℝ := fun o =>
      o.elim x fun o => o.elim y fun j => secondGoods (D.x j)
    have hz : ∀ o, z o ∈ X₂ := by
      rintro (- | - | j)
      exacts [hx, hy, (D.mem j).2]
    obtain ⟨oA, hoA⟩ := Finite.exists_min fun o => F (z o)
    obtain ⟨oB, hoB⟩ := Finite.exists_max fun o => F (z o)
    have hlt : F (z oA) < F (z oB) := by
      refine lt_of_le_of_ne (hoA oB) fun he => hxy ?_
      have e1 := hoA none
      have e2 := hoB none
      have e3 := hoA (some none)
      have e4 := hoB (some none)
      exact le_antisymm ((e2.trans he.ge).trans e3) ((e4.trans he.ge).trans e1)
    have hAB : LevelPair F X₂ (z oA) (z oB) := by
      refine ⟨hFc, fun p hp q hq => ?_, hz oA, hz oB, hlt⟩
      refine h.continuous.comp (Continuous.continuousOn ?_)
        fun s hs => ⟨haX, segPoint_mem h₂ hp hq hs⟩
      refine continuous_pi fun i => ?_
      rcases i with i | i
      · exact continuous_const
      · simp only [Sum.elim_inr, segPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
    choose lam mu hlam hmu h1 h2 using fun k => h.exists_multipliers hX h₁ hF hAB
      (fun j => hoA (some (some j))) (fun j => hoB (some (some j))) k
    obtain ⟨c, hc⟩ := exists_shift_pos fun k => u (D.x k)
    obtain ⟨e, he⟩ := exists_shift_pos fun k =>
      leastConcave F X₂ (z oA) (z oB) (secondGoods (D.x k))
    refine ⟨_, _, lam, mu, hc, he, hlam, hmu, fun k l => ?_, fun k l => ?_⟩
    · rw [add_sub_add_right_eq_sub]
      linarith [h1 l k]
    · linarith [h2 l k]

/-- **Theorem 4.4 with a concave separable utility** (Varian; Chambers-Echenique, p. 64). Let
`X = X₁ × X₂` be the product of two convex consumption spaces, with at least one good, and `D` a
finite dataset with at least one observation. The following are equivalent:
(I) there are strictly positive `U`, `V`, `lam`, `mu` satisfying (4.1) and (4.2);
(III) `D` has a concave, continuous and monotonic rationalization `u` that is separable in `X₂`;
(III') `D` has a continuous and monotonic rationalization `g x₁ (f x₂)`, separable in `X₂`, with a
concave aggregator `g` and a concave subutility `f`. -/
theorem theorem_4_4_concave_utility [Finite κ] [Nonempty κ] [Nonempty (ι₁ ⊕ ι₂)]
    (h₁ : IsConsumptionSpace X₁) (h₂ : IsConsumptionSpace X₂) (c₁ : Convex ℝ X₁)
    (c₂ : Convex ℝ X₂) (D : Dataset κ (productSpace X₁ X₂)) :
    [∃ U V lam mu, SeparableNumbers D U V lam mu,
      ∃ u : (ι₁ ⊕ ι₂ → ℝ) → ℝ, ConcaveSeparable u D,
      ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ), SeparableRationalizes f g D].TFAE := by
  tfae_have 1 ↔ 3 := (theorem_4_4 h₁ h₂ c₁ c₂ D).out 1 3
  tfae_have 3 → 2 := fun ⟨f, g, h⟩ => ⟨_, h.concave c₁, h.continuous, h.monotonic,
    ⟨f, g, h.agg_strictMono, fun _ _ _ _ => rfl⟩, h.rationalizes⟩
  tfae_have 2 → 1 := fun ⟨_, h⟩ =>
    h.exists_numbers (isConsumptionSpace_productSpace h₁ h₂ c₁ c₂) c₁ c₂
  tfae_finish

/-- A concrete instance of `ConcaveSeparable`, with two different observed bundles. -/
theorem concaveSeparable_instance :
    ∃ D : Dataset (Fin 2) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}),
      D.x 0 ≠ D.x 1 ∧ ∃ u, ConcaveSeparable u D := by
  obtain ⟨D, h1, h2, -⟩ := theorem_4_4_instance
  exact ⟨D, h1, ((theorem_4_4_concave_utility (isConsumptionSpace_nonneg _)
    (isConsumptionSpace_nonneg _) (convex_Ici 0) (convex_Ici 0) D).out 1 2).1 h2⟩

/-- **Concavity does not come for free with separability** (Chambers-Echenique, pp. 64 and 69-70,
from Quah): the data `quahData`, which have a continuous and strictly increasing separable
rationalization (`claim_4_3_quah`), have no concave, continuous and monotonic rationalization that
is separable in the second group. -/
theorem claim_4_3_quah_concave : ¬ ∃ u, ConcaveSeparable u quahData := fun h =>
  claim_4_3_quah.2 (((theorem_4_4_concave_utility (isConsumptionSpace_nonneg _)
    (isConsumptionSpace_nonneg _) (convex_Ici 0) (convex_Ici 0) quahData).out 2 3).1 h)

end CE.CitedResults
