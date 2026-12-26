/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.AdditiveSeparability
import CEDemandProduction.SeparablePreferences

/-!
# Rationalization by a concave separable utility

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (p. 64) and §4.3 (pp. 69-70): Varian's
Theorem 4.4, stated in the book without proof.

* `SeparableRationalizes f g D`: `u (x₁, x₂) = g x₁ (f x₂)` rationalizes the data, with `f` and `g`
  concave and `g` strictly increasing in the subutility.
* `theorem_4_4`: the equivalence, for the product of two convex consumption spaces.
* `theorem_4_4_printed_false`: statement (III) as printed names the wrong group of goods.
* `claim_4_3_quah`: data with a separable but without a concave separable rationalization.

The step from (III) to (I) uses neither differentiability nor interior bundles. For one
observation, the multipliers exist by the theorem of the alternative unless some weights satisfy
the opposite inequalities, and moving from the observed bundle toward the other ones with these
weights would give an affordable better bundle.

Corrections and departures. The inequalities (4.2) concern the goods of the second group, so (III)
has to say "separable in `X₂`". A concave separable rationalization is read as one whose
aggregator `g` and subutility `f` are concave; then `u` is concave
(`SeparableRationalizes.concave`). Concavity of `u` alone also
suffices: `CE.CitedResults.theorem_4_4_concave_utility` in `../11_CitedResults`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι₁ ι₂ : Type*} {X₁ : Set (ι₁ → ℝ)} {X₂ : Set (ι₂ → ℝ)}

/-- The data on the second group of goods, `{(x₂ k, p₂ k)}`. -/
def secondData (D : Dataset κ (productSpace X₁ X₂)) : Dataset κ X₂ where
  x := fun k => secondGoods (D.x k)
  p := fun k => secondGoods (D.p k)
  mem := fun k => (D.mem k).2
  price_pos := fun k i => D.price_pos k (Sum.inr i)

/-- The data `{((x₁ k, V k), (p₁ k, 1 / mu k))}` of statement (II) of Theorem 4.4, in which the
subutility `V k` is a good with price `1 / mu k`. -/
noncomputable def macroData (D : Dataset κ (productSpace X₁ X₂)) (V mu : κ → ℝ)
    (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k) :
    Dataset κ {z : Option ι₁ → ℝ | (fun i => z (some i)) ∈ X₁ ∧ 0 ≤ z none} where
  x := fun k o => o.elim (V k) (firstGoods (D.x k))
  p := fun k o => o.elim (1 / mu k) (firstGoods (D.p k))
  mem := fun k => ⟨(D.mem k).1, (hV k).le⟩
  price_pos := by
    rintro k (- | i)
    exacts [one_div_pos.2 (hmu k), D.price_pos k (Sum.inl i)]

variable [Fintype ι₁] [Fintype ι₂]

/-- Statement (I) of Theorem 4.4: the inequalities (4.1) and (4.2). -/
structure SeparableNumbers (D : Dataset κ (productSpace X₁ X₂)) (U V lam mu : κ → ℝ) : Prop where
  value_pos : ∀ k, 0 < U k
  sub_pos : ∀ k, 0 < V k
  mult_pos : ∀ k, 0 < lam k
  sub_mult_pos : ∀ k, 0 < mu k
  ineq_4_1 : ∀ k l, U k ≤ U l +
    lam l * (firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l))) +
      lam l / mu l * (V k - V l)
  ineq_4_2 : ∀ k l, V k ≤ V l +
    mu l * (secondGoods (D.p l) ⬝ᵥ (secondGoods (D.x k) - secondGoods (D.x l)))

variable (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ)

/-- Statement (III) of Theorem 4.4, corrected: the utility `u (x₁, x₂) = g x₁ (f x₂)`, separable in
`X₂`, with concave subutility `f` and concave aggregator `g`, is continuous and monotonic and
rationalizes the data. -/
structure SeparableRationalizes (D : Dataset κ (productSpace X₁ X₂)) : Prop where
  sub_continuous : ContinuousOn f X₂
  sub_concave : ConcaveOn ℝ X₂ f
  agg_concave : ConcaveOn ℝ (X₁ ×ˢ (f '' X₂)) fun q => g q.1 q.2
  agg_strictMono : ∀ x₁ ∈ X₁, StrictMonoOn (g x₁) (f '' X₂)
  continuous : ContinuousOn (fun z => g (firstGoods z) (f (secondGoods z))) (productSpace X₁ X₂)
  monotonic : ∀ x ∈ productSpace X₁ X₂, ∀ y ∈ productSpace X₁ X₂, StrongLT y x →
    g (firstGoods y) (f (secondGoods y)) < g (firstGoods x) (f (secondGoods x))
  rationalizes : D.UtilityRationalizes fun z => g (firstGoods z) (f (secondGoods z))

/-- The utility `g x₁ (f x₂)` is then concave. -/
theorem SeparableRationalizes.concave {f : (ι₂ → ℝ) → ℝ} {g : (ι₁ → ℝ) → ℝ → ℝ}
    {D : Dataset κ (productSpace X₁ X₂)} (h : SeparableRationalizes f g D) (h₁ : Convex ℝ X₁) :
    ConcaveOn ℝ (productSpace X₁ X₂) fun z => g (firstGoods z) (f (secondGoods z)) := by
  refine ⟨fun x hx y hy a b ha hb hab => ⟨h₁ hx.1 hy.1 ha hb hab,
    h.sub_concave.1 hx.2 hy.2 ha hb hab⟩, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := h.agg_concave.2 (x := (firstGoods x, f (secondGoods x))) ⟨hx.1, _, hx.2, rfl⟩
    (y := (firstGoods y, f (secondGoods y))) ⟨hy.1, _, hy.2, rfl⟩ ha hb hab
  have hm := h.agg_concave.1 (x := (firstGoods x, f (secondGoods x))) ⟨hx.1, _, hx.2, rfl⟩
    (y := (firstGoods y, f (secondGoods y))) ⟨hy.1, _, hy.2, rfl⟩ ha hb hab
  refine h1.trans ((h.agg_strictMono _ hm.1).monotoneOn hm.2
    ⟨_, h.sub_concave.1 hx.2 hy.2 ha hb hab, rfl⟩ ?_)
  exact h.sub_concave.2 hx.2 hy.2 ha hb hab

/-! ### (I) iff (II) -/

omit [Fintype ι₂] in
theorem macroData_excess (D : Dataset κ (productSpace X₁ X₂)) {V mu : κ → ℝ}
    (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k) (k l : κ) :
    (macroData D V mu hV hmu).excess l k =
      firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l)) +
        1 / mu l * (V k - V l) := by
  simp only [Dataset.excess, macroData, dotProduct, Fintype.sum_option, Pi.sub_apply,
    Option.elim_none, Option.elim_some]
  ring

omit [Fintype ι₂] in
/-- For given `V` and `mu` the inequalities (4.1) are the Afriat inequalities of `macroData`. -/
theorem macroData_garp_iff [Finite κ] (D : Dataset κ (productSpace X₁ X₂)) {V mu : κ → ℝ}
    (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k) :
    (macroData D V mu hV hmu).GARP ↔ ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      ∀ k l, U k ≤ U l +
        lam l * (firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l))) +
          lam l / mu l * (V k - V l) := by
  rw [Dataset.garp_iff_matrixGARP, matrixGARP_iff_afriatNumbers]
  have e : ∀ (U lam : κ → ℝ) k l, U l + lam l * (macroData D V mu hV hmu).excess l k =
      U l + lam l * (firstGoods (D.p l) ⬝ᵥ (firstGoods (D.x k) - firstGoods (D.x l))) +
          lam l / mu l * (V k - V l) := fun U lam k l => by
    rw [macroData_excess]
    ring
  exact ⟨fun ⟨U, lam, h⟩ => ⟨U, lam, h.value_pos, h.mult_pos, fun k l => e U lam k l ▸ h.ineq l k⟩,
    fun ⟨U, lam, h1, h2, h⟩ => ⟨U, lam, h1, h2, fun l k => (e U lam k l).symm ▸ h k l⟩⟩

/-! ### (I) implies (III) -/

/-- The utility built from the numbers in (I): `f` is Afriat's utility for the second group, `g`
Afriat's utility for the data `macroData`. Both are defined, continuous, concave and strictly
increasing on the whole space. -/
theorem SeparableNumbers.exists_utility [Finite κ] [Nonempty κ] [Nonempty (ι₁ ⊕ ι₂)]
    {D : Dataset κ (productSpace X₁ X₂)} {U V lam mu : κ → ℝ} (h : SeparableNumbers D U V lam mu)
    (h₁ : Convex ℝ X₁) (h₂ : Convex ℝ X₂) :
    ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ), Continuous f ∧ ConcaveOn ℝ Set.univ f ∧
      StrictMono f ∧ Continuous (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
      ConcaveOn ℝ Set.univ (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
      StrictMono (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
      StrictMono (fun z : ι₁ ⊕ ι₂ → ℝ => g (firstGoods z) (f (secondGoods z))) ∧
      SeparableRationalizes f g D := by
  have := Fintype.ofFinite κ
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := afriatUtility_spec (secondData D) (U := V) (lam := mu)
    h.sub_mult_pos h.ineq_4_2
  set f := afriatUtility (secondData D) V mu
  let M := macroData D V mu h.sub_pos h.sub_mult_pos
  obtain ⟨G1, G2, G3, G4, -, G6⟩ := afriatUtility_spec M (U := U) (lam := lam)
    h.mult_pos fun k l => by
      have h1 := h.ineq_4_1 k l
      have h2 := macroData_excess D h.sub_pos h.sub_mult_pos k l
      rw [Dataset.excess] at h2
      rw [h2]
      calc U k ≤ _ := h1
        _ = _ := by ring
  set G := afriatUtility M U lam
  let E : (ι₁ → ℝ) × ℝ → Option ι₁ → ℝ := fun q o => o.elim q.2 q.1
  have hE1 : Continuous E := by
    refine continuous_pi fun o => ?_
    rcases o with - | i
    · exact continuous_snd
    · exact (continuous_apply i).comp continuous_fst
  have hE2 : ∀ (a b : ℝ) (q r : (ι₁ → ℝ) × ℝ), E (a • q + b • r) = a • E q + b • E r := by
    intro a b q r
    funext o
    rcases o with - | i <;> rfl
  have hEle : ∀ q r, E q ≤ E r ↔ q ≤ r := fun q r =>
    ⟨fun h => ⟨fun i => h (some i), h none⟩, fun h o => by
      rcases o with - | i
      exacts [h.2, h.1 i]⟩
  have hE3 : StrictMono E := fun q r hqr => by
    rw [lt_iff_le_not_ge] at hqr ⊢
    rwa [hEle, hEle]
  have g1 : Continuous fun q : (ι₁ → ℝ) × ℝ => G (E q) := G1.comp hE1
  have g2 : ConcaveOn ℝ Set.univ fun q : (ι₁ → ℝ) × ℝ => G (E q) :=
    ⟨convex_univ, fun q _ r _ a b ha hb hab => by
      simp only [hE2]
      exact G2.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have g3 : StrictMono fun q : (ι₁ → ℝ) × ℝ => G (E q) := G3.comp hE3
  have hJ : Convex ℝ (f '' X₂) :=
    (h₂.isPreconnected.image f f1.continuousOn).ordConnected.convex
  have g4 : StrictMono fun z : ι₁ ⊕ ι₂ → ℝ => G (E (firstGoods z, f (secondGoods z))) := by
    intro y x hxy
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
    have h1 : (firstGoods y, f (secondGoods y)) ≤ (firstGoods x, f (secondGoods x)) :=
      ⟨fun i => hle (Sum.inl i), f3.monotone fun i => hle (Sum.inr i)⟩
    refine g3 (lt_of_le_of_ne h1 fun he => ?_)
    rw [Prod.mk.injEq] at he
    rcases i with i | i
    · exact hi.ne (congrFun he.1 i)
    · have : secondGoods y < secondGoods x :=
        Pi.lt_def.2 ⟨fun i => hle (Sum.inr i), i, hi⟩
      exact (f3 this).ne he.2
  refine ⟨f, fun x v => G (E (x, v)), f1, f2, f3, g1, g2, g3, g4, ⟨f1.continuousOn,
    f2.subset (Set.subset_univ _) h₂, g2.subset (Set.subset_univ _) (h₁.prod hJ),
    fun x _ v _ w _ hvw => g3 (Prod.mk_lt_mk_iff_right.2 hvw), ?_,
    fun x _ y _ hxy => g4 (gt_of_strongLT hxy), fun k y _ hp => ?_⟩⟩
  · exact (g1.comp (Continuous.prodMk (continuous_pi fun i => continuous_apply _)
      (f1.comp (continuous_pi fun i => continuous_apply _)))).continuousOn
  · have hk : E (firstGoods (D.x k), f (secondGoods (D.x k))) = M.x k := by
      funext o
      rcases o with - | i
      exacts [f4 k, rfl]
    have h1 := G6 k (E (firstGoods y, f (secondGoods y))) (Set.mem_univ _)
    have h2 := f6 k (secondGoods y) (Set.mem_univ _)
    have h3 : f ((secondData D).x k) = V k := f4 k
    have h4 : M.p k ⬝ᵥ (E (firstGoods y, f (secondGoods y)) - M.x k) =
        firstGoods (D.p k) ⬝ᵥ (firstGoods y - firstGoods (D.x k)) +
          (f (secondGoods y) - V k) / mu k := by
      simp only [M, macroData, E, dotProduct, Fintype.sum_option, Pi.sub_apply,
        Option.elim_none, Option.elim_some]
      ring
    rw [h3, smul_dotProduct, smul_eq_mul] at h2
    have h5 : (f (secondGoods y) - V k) / mu k ≤
        secondGoods (D.p k) ⬝ᵥ (secondGoods y - secondGoods (D.x k)) := by
      rw [div_le_iff₀' (h.sub_mult_pos k)]
      exact sub_le_iff_le_add'.2 h2
    rw [dotProduct_groups, dotProduct_groups (D.p k) (D.x k)] at hp
    rw [smul_dotProduct, smul_eq_mul, h4] at h1
    rw [dotProduct_sub] at h1 h5
    simp only [hk]
    refine h1.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (h.mult_pos k).le ?_))
    linarith

/-! ### (III) implies (I) -/

/-- The theorem of the alternative for one observation: multipliers `lam, th > 0` with
`dU ≤ lam a + th c` and `th c ≤ lam b` exist if no weights satisfy the opposite inequalities with
one of them strict. Weights with sum at most one are enough. -/
theorem separable_multipliers [Fintype κ] {dU a b c : κ → ℝ}
    (h : ∀ w w' : κ → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ w' j) → ∑ j, w j ≤ 1 → ∑ j, w' j ≤ 1 →
      0 ≤ ∑ j, w j * dU j → ∑ j, w j * a j + ∑ j, w' j * b j ≤ 0 →
      ∑ j, w j * c j ≤ ∑ j, w' j * c j →
      ∑ j, w j * dU j = 0 ∧ ∑ j, w j * a j + ∑ j, w' j * b j = 0 ∧
        ∑ j, w j * c j = ∑ j, w' j * c j) :
    ∃ lam th : ℝ, 0 < lam ∧ 0 < th ∧ (∀ j, dU j ≤ lam * a j + th * c j) ∧
      ∀ j, th * c j ≤ lam * b j := by
  have H := motzkin_strict_weak (fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ))
    (Sum.elim (fun j => ![-dU j, a j, c j]) fun j => ![0, b j, -c j])
  obtain ⟨θ, h1, h2⟩ := H.2 (by
    rintro ⟨η, m, hη, hm, ⟨i, hi⟩, h0⟩
    have e : ∀ i : Fin 3, ∑ j, η j * (Pi.single j 1 : Fin 3 → ℝ) i = η i := fun i => by
      simp [Pi.single_apply]
    simp only [e, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h0
    have h00 := h0 0
    have h01 := h0 1
    have h02 := h0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_neg, mul_zero, Finset.sum_neg_distrib, Finset.sum_const_zero,
      add_zero] at h00 h01 h02
    have s1 : 0 ≤ ∑ j, m (Sum.inl j) := Finset.sum_nonneg fun j _ => hm _
    have s2 : 0 ≤ ∑ j, m (Sum.inr j) := Finset.sum_nonneg fun j _ => hm _
    set N := 1 + ∑ j, m (Sum.inl j) + ∑ j, m (Sum.inr j) with hN
    have hN0 : 0 < N := by linarith
    have hNi := inv_pos.2 hN0
    have e2 : ∀ (v d : κ → ℝ), ∑ j, N⁻¹ * v j * d j = N⁻¹ * ∑ j, v j * d j := fun v d => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    have := h (fun j => N⁻¹ * m (Sum.inl j)) (fun j => N⁻¹ * m (Sum.inr j))
      (fun j => mul_nonneg hNi.le (hm _)) (fun j => mul_nonneg hNi.le (hm _))
      (by rw [← Finset.mul_sum, inv_mul_le_iff₀ hN0]; linarith)
      (by rw [← Finset.mul_sum, inv_mul_le_iff₀ hN0]; linarith)
      (by rw [e2]; exact mul_nonneg hNi.le (by linarith [hη 0]))
      (by
        rw [e2, e2, ← mul_add]
        exact mul_nonpos_of_nonneg_of_nonpos hNi.le (by linarith [hη 1]))
      (by rw [e2, e2]; exact mul_le_mul_of_nonneg_left (by linarith [hη 2]) hNi.le)
    rw [e2, e2, e2, e2, e2, ← mul_add] at this
    obtain ⟨t1, t2, t3⟩ := this
    have t1' := (mul_eq_zero.1 t1).resolve_left hNi.ne'
    have t2' := (mul_eq_zero.1 t2).resolve_left hNi.ne'
    have t3' := mul_left_cancel₀ hNi.ne' t3
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      linarith
    · simp only [Fin.mk_one] at hi
      linarith
    · simp only [Fin.reduceFinMk] at hi
      linarith)
  have p0 := h1 0
  have p1 := h1 1
  have p2 := h1 2
  simp only [single_dotProduct, one_mul] at p0 p1 p2
  have q1 := fun j => h2 (Sum.inl j)
  have q2 := fun j => h2 (Sum.inr j)
  simp only [Sum.elim_inl, Sum.elim_inr, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at q1 q2
  refine ⟨θ 1 / θ 0, θ 2 / θ 0, div_pos p1 p0, div_pos p2 p0, fun j => ?_, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ p0]
    linarith [q1 j]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right p0]
    linarith [q2 j]

/-- In a convex set, if a constant increase of all goods by `d` is possible, so is a smaller one. -/
theorem convex_add_const_mem {σ : Type*} {X : Set (σ → ℝ)} (hX : Convex ℝ X) {x : σ → ℝ}
    {d e : ℝ} (hx : x ∈ X) (he : 0 < e) (hed : e ≤ d) (hd : (x + fun _ => d) ∈ X) :
    (x + fun _ => e) ∈ X := by
  have hd0 := he.trans_le hed
  have := hX hx hd (sub_nonneg.2 ((div_le_one hd0).2 hed)) (div_pos he hd0).le
    (sub_add_cancel 1 (e / d))
  convert this using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

omit [Fintype ι₁] [Fintype ι₂] in
/-- The product of two convex consumption spaces is a consumption space. -/
theorem isConsumptionSpace_productSpace (h₁ : IsConsumptionSpace X₁) (h₂ : IsConsumptionSpace X₂)
    (c₁ : Convex ℝ X₁) (c₂ : Convex ℝ X₂) : IsConsumptionSpace (productSpace X₁ X₂) := by
  refine ⟨fun x hx => ?_, fun x hx ε hε => ?_⟩
  · rintro (i | i)
    exacts [h₁.nonneg _ hx.1 i, h₂.nonneg _ hx.2 i]
  · obtain ⟨d, hd, hdε, hd'⟩ := h₁.add_mem _ hx.1 ε hε
    obtain ⟨e, he, -, he'⟩ := h₂.add_mem _ hx.2 ε hε
    have hm := lt_min hd he
    exact ⟨min d e, hm, (min_le_left _ _).trans_lt hdε,
      convex_add_const_mem c₁ hx.1 hm (min_le_left _ _) hd',
      convex_add_const_mem c₂ hx.2 hm (min_le_right _ _) he'⟩

/-- **(III) implies (I)**, for one base observation `k`: the multipliers. -/
theorem SeparableRationalizes.exists_multipliers [Finite κ]
    (hX : IsConsumptionSpace (productSpace X₁ X₂)) {f : (ι₂ → ℝ) → ℝ} {g : (ι₁ → ℝ) → ℝ → ℝ}
    {D : Dataset κ (productSpace X₁ X₂)} (h : SeparableRationalizes f g D) (k : κ) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ j, g (firstGoods (D.x j)) (f (secondGoods (D.x j))) ≤
        g (firstGoods (D.x k)) (f (secondGoods (D.x k))) +
          lam * (firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k))) +
          lam / mu * (f (secondGoods (D.x j)) - f (secondGoods (D.x k)))) ∧
      ∀ j, f (secondGoods (D.x j)) ≤ f (secondGoods (D.x k)) +
        mu * (secondGoods (D.p k) ⬝ᵥ (secondGoods (D.x j) - secondGoods (D.x k))) := by
  have := Fintype.ofFinite κ
  let q : κ → (ι₁ → ℝ) × ℝ := fun j => (firstGoods (D.x j), f (secondGoods (D.x j)))
  let u : (ι₁ ⊕ ι₂ → ℝ) → ℝ := fun z => g (firstGoods z) (f (secondGoods z))
  have hq : ∀ j, q j ∈ X₁ ×ˢ (f '' X₂) := fun j => ⟨(D.mem j).1, _, (D.mem j).2, rfl⟩
  obtain ⟨lam, th, hlam, hth, h1, h2⟩ := separable_multipliers
    (dU := fun j => u (D.x j) - u (D.x k))
    (a := fun j => firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k)))
    (b := fun j => secondGoods (D.p k) ⬝ᵥ (secondGoods (D.x j) - secondGoods (D.x k)))
    (c := fun j => f (secondGoods (D.x j)) - f (secondGoods (D.x k))) (by
      intro w w' hw hw' hs hs' hU hcost hV
      obtain ⟨m1, k1⟩ := concave_perturbation h.agg_concave (hq k) hq hw hs
      obtain ⟨m2, k2⟩ := concave_perturbation h.sub_concave (D.mem k).2
        (fun j => (D.mem j).2) hw' hs'
      set r := q k + ∑ j, w j • (q j - q k) with hr
      set y₂ := secondGoods (D.x k) + ∑ j, w' j • (secondGoods (D.x j) - secondGoods (D.x k))
      have hr2 : r.2 = f (secondGoods (D.x k)) +
          ∑ j, w j * (f (secondGoods (D.x j)) - f (secondGoods (D.x k))) := by
        rw [hr, Prod.snd_add, Prod.snd_sum]
        rfl
      have hr1 : r.1 = firstGoods (D.x k) +
          ∑ j, w j • (firstGoods (D.x j) - firstGoods (D.x k)) := by
        rw [hr, Prod.fst_add, Prod.fst_sum]
        rfl
      have hle : r.2 ≤ f y₂ := by
        rw [hr2]
        exact (add_le_add le_rfl hV).trans k2
      have hy : Sum.elim r.1 y₂ ∈ productSpace X₁ X₂ := ⟨m1.1, m2⟩
      have hfy : f y₂ ∈ f '' X₂ := ⟨_, m2, rfl⟩
      have hp : D.p k ⬝ᵥ Sum.elim r.1 y₂ = D.p k ⬝ᵥ D.x k +
          (∑ j, w j * (firstGoods (D.p k) ⬝ᵥ (firstGoods (D.x j) - firstGoods (D.x k))) +
            ∑ j, w' j * (secondGoods (D.p k) ⬝ᵥ
              (secondGoods (D.x j) - secondGoods (D.x k)))) := by
        rw [dotProduct_groups, dotProduct_groups (D.p k) (D.x k)]
        change firstGoods (D.p k) ⬝ᵥ r.1 + secondGoods (D.p k) ⬝ᵥ y₂ = _
        simp only [hr1, y₂, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        ring
      have hlow : u (D.x k) + ∑ j, w j * (u (D.x j) - u (D.x k)) ≤ g r.1 r.2 := k1
      have hmono : g r.1 r.2 ≤ g r.1 (f y₂) :=
        (h.agg_strictMono _ m1.1).monotoneOn m1.2 hfy hle
      have hopt : g r.1 (f y₂) ≤ u (D.x k) := h.rationalizes k _ hy (by linarith)
      refine ⟨by linarith, le_antisymm hcost (not_lt.1 fun hlt => ?_),
        le_antisymm hV (not_lt.1 fun hlt => ?_)⟩
      · obtain ⟨z, hz, hyz, hzp⟩ := exists_affordable_gt hX hy
          (show D.p k ⬝ᵥ Sum.elim r.1 y₂ < D.p k ⬝ᵥ D.x k by linarith)
        have h3 := h.monotonic z hz _ hy hyz
        have h4 : u z ≤ u (D.x k) := h.rationalizes k z hz hzp.le
        change g r.1 (f y₂) < u z at h3
        linarith
      · have h3 : g r.1 r.2 < g r.1 (f y₂) := h.agg_strictMono _ m1.1 m1.2 hfy (by linarith)
        linarith)
  refine ⟨lam, lam / th, hlam, div_pos hlam hth, fun j => ?_, fun j => ?_⟩
  · have := h1 j
    rw [div_div_cancel₀ hlam.ne']
    simp only [u] at this
    linarith
  · have := h2 j
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hth, mul_comm]
    exact this

/-- Finitely many numbers become positive after adding a constant. -/
theorem exists_shift_pos [Finite κ] (v : κ → ℝ) : ∃ c, ∀ k, 0 < v k + c := by
  obtain ⟨b, hb⟩ := (Set.finite_range v).bddBelow
  exact ⟨1 - b, fun k => by linarith [hb ⟨k, rfl⟩]⟩

/-- (III) implies (I) in Theorem 4.4. -/
theorem SeparableRationalizes.exists_numbers [Finite κ]
    (hX : IsConsumptionSpace (productSpace X₁ X₂)) {f : (ι₂ → ℝ) → ℝ} {g : (ι₁ → ℝ) → ℝ → ℝ}
    {D : Dataset κ (productSpace X₁ X₂)} (h : SeparableRationalizes f g D) :
    ∃ U V lam mu, SeparableNumbers D U V lam mu := by
  choose lam mu hlam hmu h1 h2 using fun k => h.exists_multipliers hX k
  obtain ⟨c, hc⟩ := exists_shift_pos fun k => g (firstGoods (D.x k)) (f (secondGoods (D.x k)))
  obtain ⟨e, he⟩ := exists_shift_pos fun k => f (secondGoods (D.x k))
  refine ⟨_, _, lam, mu, hc, he, hlam, hmu, fun k l => ?_, fun k l => ?_⟩
  · rw [add_sub_add_right_eq_sub]
    linarith [h1 l k]
  · linarith [h2 l k]

/-! ### Theorem 4.4 -/

/-- **Theorem 4.4, corrected** (Varian; Chambers-Echenique, p. 64). Let `X = X₁ × X₂` be the product
of two convex consumption spaces, with at least one good, and `D` a finite dataset with at least
one observation. The following are equivalent:
(I) there are strictly positive `U`, `V`, `lam`, `mu` satisfying (4.1) and (4.2);
(II) the data on the second group satisfy GARP, and (4.2) has a strictly positive solution
`(V, mu)` such that the data `((p₁ k, 1 / mu k), (x₁ k, V k))` satisfy GARP;
(III) `D` has a continuous and monotonic rationalization `u (x₁, x₂) = g x₁ (f x₂)`, separable in
`X₂`, with concave `f` and `g`, and so concave;
(III') there is such a `u` for which `f`, `g` and `u` are moreover continuous, concave and strictly
increasing on the whole space. -/
theorem theorem_4_4 [Finite κ] [Nonempty κ] [Nonempty (ι₁ ⊕ ι₂)] (h₁ : IsConsumptionSpace X₁)
    (h₂ : IsConsumptionSpace X₂) (c₁ : Convex ℝ X₁) (c₂ : Convex ℝ X₂)
    (D : Dataset κ (productSpace X₁ X₂)) :
    [∃ U V lam mu, SeparableNumbers D U V lam mu,
      (secondData D).GARP ∧ ∃ (V mu : κ → ℝ) (hV : ∀ k, 0 < V k) (hmu : ∀ k, 0 < mu k),
        (∀ k l, V k ≤ V l +
          mu l * (secondGoods (D.p l) ⬝ᵥ (secondGoods (D.x k) - secondGoods (D.x l)))) ∧
        (macroData D V mu hV hmu).GARP,
      ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ), SeparableRationalizes f g D,
      ∃ (f : (ι₂ → ℝ) → ℝ) (g : (ι₁ → ℝ) → ℝ → ℝ), Continuous f ∧ ConcaveOn ℝ Set.univ f ∧
        StrictMono f ∧ Continuous (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
        ConcaveOn ℝ Set.univ (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
        StrictMono (fun q : (ι₁ → ℝ) × ℝ => g q.1 q.2) ∧
        StrictMono (fun z : ι₁ ⊕ ι₂ → ℝ => g (firstGoods z) (f (secondGoods z))) ∧
        SeparableRationalizes f g D].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨U, V, lam, mu, h⟩
    refine ⟨?_, V, mu, h.sub_pos, h.sub_mult_pos, h.ineq_4_2,
      (macroData_garp_iff D _ _).2 ⟨U, lam, h.value_pos, h.mult_pos, h.ineq_4_1⟩⟩
    rw [Dataset.garp_iff_matrixGARP]
    exact AfriatNumbers.matrixGARP ((afriatNumbers_excess_iff (secondData D) V mu).2
      ⟨h.sub_pos, h.sub_mult_pos, h.ineq_4_2⟩)
  tfae_have 2 → 1 := by
    rintro ⟨-, V, mu, hV, hmu, h, hG⟩
    obtain ⟨U, lam, h1, h2, h3⟩ := (macroData_garp_iff D hV hmu).1 hG
    exact ⟨U, V, lam, mu, h1, hV, h2, hmu, h3, h⟩
  tfae_have 1 → 4 := fun ⟨_, _, _, _, h⟩ => h.exists_utility c₁ c₂
  tfae_have 4 → 3 := fun ⟨f, g, _, _, _, _, _, _, _, h⟩ => ⟨f, g, h⟩
  tfae_have 3 → 1 := fun ⟨_, _, h⟩ =>
    h.exists_numbers (isConsumptionSpace_productSpace h₁ h₂ c₁ c₂)
  tfae_finish

end CE.DemandProduction
