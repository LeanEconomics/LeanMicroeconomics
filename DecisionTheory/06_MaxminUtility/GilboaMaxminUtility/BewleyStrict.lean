/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaMaxminUtility.BewleyTheorem

/-!
# Bewley's representation for strict preference

Gilboa, *Theory of Decision under Uncertainty*, Section 18.6 (pp. 232-233): act `f` is preferred to
act `g` if and only if, according to each prior `p ∈ C`, the expected utility of `f` is higher than
that of `g`. Footnote 130 stresses that Bewley (2002) represents strict preference by strict
inequalities; the version for weak preference is in `BewleyTheorem`.

* `StrictObjectiveAxioms`: a strict partial order that on constant acts is the strict part of a
  weak order, with open sets of mixtures, Independence, and Monotonicity for acts that are
  strictly better in every state.
* `claim_18_6_bewley_strict` and `claim_18_6_strict_unique`: the representation and its uniqueness.

Acts with the same expected utilities in all states can be exchanged. This is not an axiom but a
consequence of openness and Independence (`StrictObjectiveAxioms.exchange`).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-- **Openness**: the sets of weights `a` with `a f + (1 - a) g ≻ h` and with `h ≻ a f + (1 - a) g`
are open. -/
def OpenMixtures (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h : Act S X, IsOpen {a : Weight | R (Mix a f g) h} ∧ IsOpen {a : Weight | R h (Mix a f g)}

/-- The axioms of Bewley's representation of a strict preference (Gilboa, p. 232). -/
structure StrictObjectiveAxioms (R : Act S X → Act S X → Prop) : Prop where
  irrefl : IrreflexiveRel R
  trans : TransitiveRel R
  constantOrder : ∀ P Q T : SimpleLottery X, R (constAct S P) (constAct S T) →
    R (constAct S P) (constAct S Q) ∨ R (constAct S Q) (constAct S T)
  openMixtures : OpenMixtures R
  independence : ActIndependence R
  strictMonotonicity : ∀ f g : Act S X, (∀ s, R (constAct S (f s)) (constAct S (g s))) → R f g
  nontrivial : ∃ P Q : SimpleLottery X, R (constAct S P) (constAct S Q)

variable [Fintype S]

/-- **Bewley's representation** (Gilboa, p. 232): `C` is a nonempty closed convex set of
probabilities, `u` is not constant, and `f ≻ g` iff `∫ E_{f(s)} u dp > ∫ E_{g(s)} u dp` for all
`p ∈ C`. -/
structure IsBewleyRep (C : Set (S → ℝ)) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  priors : IsPriorSet C
  convex : Convex ℝ C
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔
    ∀ p ∈ C, priorMean p (utilityOf u g) < priorMean p (utilityOf u f)

variable {R : Act S X → Act S X → Prop} {u : X → ℝ} {C : Set (S → ℝ)}

/-! ### The axioms are necessary -/

/-- A closed set of priors gives only positive expected values iff the minimum is positive. -/
theorem minExp_pos_iff (hC : IsPriorSet C) (φ : S → ℝ) :
    0 < minExp C φ ↔ ∀ p ∈ C, 0 < priorMean p φ := by
  constructor
  · exact fun h p hp => h.trans_le (minExp_le hC.prob φ hp)
  · intro h
    obtain ⟨p, hp, e⟩ := hC.exists_minimizer φ
    rw [← e]
    exact h p hp

theorem IsBewleyRep.iff_minExp (h : IsBewleyRep C u R) (f g : Act S X) :
    R f g ↔ 0 < minExp C fun s => utilityOf u f s - utilityOf u g s := by
  rw [h.represents, minExp_pos_iff h.priors]
  refine forall₂_congr fun p _ => ?_
  rw [priorMean_sub, sub_pos]

theorem IsBewleyRep.const_iff (h : IsBewleyRep C u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P := by
  rw [h.represents]
  constructor
  · intro h1
    obtain ⟨p, hp⟩ := h.priors.nonempty
    have := h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)] at this
  · intro h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)]

/-- **Necessity of the axioms** for Bewley's representation; in particular the relation is a strict
partial order (Gilboa, p. 232). -/
theorem IsBewleyRep.axioms (h : IsBewleyRep C u R) : StrictObjectiveAxioms R := by
  obtain ⟨p₀, hp₀⟩ := h.priors.nonempty
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨fun f hf => lt_irrefl _ ((h.represents f f).1 hf p₀ hp₀), fun f g k h1 h2 => ?_,
    fun P Q T h1 => ?_, fun f g k => ⟨?_, ?_⟩, fun f g k a h0 _ => ?_, fun f g hs => ?_,
    ⟨PureLottery x, PureLottery y, ?_⟩⟩
  · rw [h.represents] at h1 h2 ⊢
    exact fun p hp => (h2 p hp).trans (h1 p hp)
  · rw [h.const_iff] at h1 ⊢
    rw [h.const_iff]
    exact (lt_or_ge (ExpectedUtility u Q) (ExpectedUtility u P)).imp_right h1.trans_le
  · simp only [h.iff_minExp, utilityOf_mix]
    refine isOpen_lt continuous_const ((minExp_continuous h.priors).comp
      (continuous_pi fun s => ?_))
    exact ((continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)).sub continuous_const
  · simp only [h.iff_minExp, utilityOf_mix]
    refine isOpen_lt continuous_const ((minExp_continuous h.priors).comp
      (continuous_pi fun s => ?_))
    exact continuous_const.sub ((continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const))
  · rw [h.represents, h.represents]
    refine forall₂_congr fun p _ => ?_
    rw [priorMean_mix, priorMean_mix, add_lt_add_iff_right]
    exact (mul_lt_mul_iff_right₀ h0).symm
  · rw [h.represents]
    intro p hp
    have hp' := h.priors.prob p hp
    have h1 : ∀ s, utilityOf u g s < utilityOf u f s := fun s => (h.const_iff _ _).1 (hs s)
    have h2 : ∃ s, 0 < p s := by
      by_contra hn
      push Not at hn
      have h3 := Finset.sum_nonpos fun s (_ : s ∈ Finset.univ) => hn s
      rw [hp'.total] at h3
      linarith
    obtain ⟨s, hs'⟩ := h2
    exact Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (h1 t).le (hp'.nonneg t))
      ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left (h1 s) hs'⟩
  · rw [h.const_iff, expectedUtility_pure, expectedUtility_pure]
    exact hxy

/-! ### The axioms are sufficient -/

omit [Fintype S] in
/-- Constant acts are ranked by expected utility. -/
theorem StrictObjectiveAxioms.exists_utility (h : StrictObjectiveAxioms R) : ∃ u : X → ℝ,
    ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P := by
  have hs : ∀ P Q : SimpleLottery X, R (constAct S P) (constAct S Q) →
      StrictPart (fun P Q => ¬ R (constAct S Q) (constAct S P)) P Q := fun P Q hR =>
    ⟨fun h' => h.irrefl _ (h.trans _ _ _ hR h'), not_not.2 hR⟩
  suffices hex : ∃ u : X → ℝ, ∀ P Q, ¬ R (constAct S Q) (constAct S P) ↔
      ExpectedUtility u Q ≤ ExpectedUtility u P by
    obtain ⟨u, hu⟩ := hex
    exact ⟨u, fun P Q => by rw [← not_le, ← hu, not_not]⟩
  refine exists_lottery_index (r := fun P Q => ¬ R (constAct S Q) (constAct S P))
    ⟨fun P Q => ?_, fun P Q T h1 h2 h3 => (h.constantOrder T Q P h3).elim h2 h1⟩
    (fun P Q T hPQ hQT => ?_) fun P Q T a h0 ha => ?_
  · by_contra hn
    push Not at hn
    exact h.irrefl _ (h.trans _ _ _ hn.1 hn.2)
  · have hPQ' := not_not.1 hPQ.2
    have hQT' := not_not.1 hQT.2
    obtain ⟨a, ha, ha'⟩ := exists_weight_near_one
      (h.openMixtures (constAct S P) (constAct S T) (constAct S Q)).1 (by
        change R (Mix 1 (constAct S P) (constAct S T)) (constAct S Q)
        rwa [mix_one])
    obtain ⟨b, hb, hb'⟩ := exists_weight_near_zero
      (h.openMixtures (constAct S P) (constAct S T) (constAct S Q)).2 (by
        change R (constAct S Q) (Mix 0 (constAct S P) (constAct S T))
        rwa [mix_zero])
    change R (Mix a (constAct S P) (constAct S T)) (constAct S Q) at ha
    change R (constAct S Q) (Mix b (constAct S P) (constAct S T)) at hb
    rw [mix_constAct] at ha hb
    exact ⟨a, b, ha', hb', hs _ _ ha, hs _ _ hb⟩
  · rw [← mix_constAct, ← mix_constAct]
    exact not_congr (h.independence _ _ _ a h0 ha)

omit [Fintype S] in
/-- A mixture of two mixtures with the same act and the same weight. -/
theorem mix_mix_common (a b : Weight) (f : Act S X) (P Q : SimpleLottery X) :
    Mix b (Mix a f (constAct S P)) (Mix a f (constAct S Q)) =
      Mix a f (constAct S (Mix b P Q)) := by
  funext s
  rw [mix_act_apply, mix_act_apply, mix_act_apply, mix_act_apply]
  ext x
  rw [lottery_mix_weight, lottery_mix_weight, lottery_mix_weight, lottery_mix_weight,
    lottery_mix_weight]
  ring

omit [Fintype S] in
/-- **Acts with the same utility vectors can be exchanged.** -/
theorem StrictObjectiveAxioms.exchange (h : StrictObjectiveAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P)
    {x y : X} (hxy : u y < u x) (f f' g g' : Act S X) (e1 : utilityOf u f = utilityOf u f')
    (e2 : utilityOf u g = utilityOf u g') (hR : R f g) : R f' g' := by
  have hmono : ∀ f g : Act S X, (∀ s, utilityOf u g s < utilityOf u f s) → R f g :=
    fun f g hs => h.strictMonotonicity f g fun s => (hu _ _).2 (hs s)
  have hI := fun f g k => h.independence f g k halfWeight halfWeight_pos.1 halfWeight_pos.2
  have hEU : ∀ (b : Weight) (z w : X), ExpectedUtility u (Mix b (PureLottery z) (PureLottery w)) =
      b.val * u z + (1 - b.val) * u w := fun b z w => by
    rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
  have hU : ∀ (f : Act S X) (P : SimpleLottery X) (s : S),
      utilityOf u (Mix halfWeight f (constAct S P)) s =
        1 / 2 * utilityOf u f s + 1 / 2 * ExpectedUtility u P := fun f P s => by
    rw [utilityOf_mix]
    change 1 / 2 * utilityOf u f s + (1 - 1 / 2) * ExpectedUtility u P = _
    ring
  -- first exchange the better act
  have h1 : R f' g := by
    obtain ⟨b, hb, hb0, -⟩ := exists_weight_near_zero
      (h.openMixtures (Mix halfWeight g (constAct S (PureLottery x)))
        (Mix halfWeight g (constAct S (PureLottery y)))
        (Mix halfWeight f (constAct S (PureLottery y)))).2 (by
          change R _ (Mix 0 _ _)
          rw [mix_zero]
          exact (hI f g _).1 hR)
    change R _ (Mix b _ _) at hb
    rw [mix_mix_common] at hb
    refine (hI f' g (constAct S (Mix b (PureLottery x) (PureLottery y)))).2
      (h.trans _ _ _ (hmono _ _ fun s => ?_) hb)
    rw [hU, hU, e1, hEU, expectedUtility_pure]
    nlinarith [mul_pos hb0 (sub_pos.2 hxy)]
  -- then the worse act
  obtain ⟨b, hb, hb0, -⟩ := exists_weight_near_zero
    (h.openMixtures (Mix halfWeight f' (constAct S (PureLottery y)))
      (Mix halfWeight f' (constAct S (PureLottery x)))
      (Mix halfWeight g (constAct S (PureLottery x)))).1 (by
        change R (Mix 0 _ _) _
        rw [mix_zero]
        exact (hI f' g _).1 h1)
  change R (Mix b _ _) _ at hb
  rw [mix_mix_common] at hb
  refine (hI f' g' (constAct S (Mix b (PureLottery y) (PureLottery x)))).2
    (h.trans _ _ _ hb (hmono _ _ fun s => ?_))
  rw [hU, hU, e2, hEU, expectedUtility_pure]
  nlinarith [mul_pos hb0 (sub_pos.2 hxy)]

/-- **Bewley's representation of strict preference, sufficiency** for a given utility of constant
acts. -/
theorem StrictObjectiveAxioms.exists_priors (h : StrictObjectiveAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q < ExpectedUtility u P) :
    IsBewleyRep (dualPriors (prefCone u R)) u R := by
  have hn : ∃ x y, u x ≠ u y := by
    obtain ⟨P, Q, hPQ⟩ := h.nontrivial
    by_contra hc
    have hS : Nonempty S := by
      by_contra hS
      have := not_nonempty_iff.1 hS
      exact h.irrefl (constAct S P) (h.strictMonotonicity _ _ fun s => isEmptyElim s)
    refine (nonconstant_of_not_weak (S := S)
      (R := fun f g : Act S X => ∀ s, utilityOf u g s ≤ utilityOf u f s) (u := u)
      (fun f g hs s => hs s s) (fun P Q => ⟨fun h => h hS.some, fun h _ => h⟩)
      (f := constAct S Q) (g := constAct S P) fun hs => ?_) |> hc
    exact absurd ((hu P Q).1 hPQ) (not_lt.2 (hs hS.some))
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hn
  have hmono : ∀ f g : Act S X, (∀ s, utilityOf u g s < utilityOf u f s) → R f g :=
    fun f g hs => h.strictMonotonicity f g fun s => (hu _ _).2 (hs s)
  have hE := h.exchange hu hxy
  let K := prefCone u R
  have hopen : ∀ φ ∈ K, ∃ e > 0, (fun s => φ s - e) ∈ K := by
    intro φ hφ
    obtain ⟨k, f, -, P, hk, hf, -, hP, -⟩ := exists_act_difference (S := S) hxy φ φ
    have hR := (prefCone_mem_iff_const h.independence hE hk hf).1 hφ
    obtain ⟨a, ha, h0, h1⟩ := exists_weight_near_one
      (h.openMixtures f (constAct S (PureLottery y)) (constAct S P)).1 (by
        change R (Mix 1 _ _) _
        rwa [mix_one])
    refine ⟨(1 - a.val) * (ExpectedUtility u P - u y) / (a.val * k),
      div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 hP)) (mul_pos h0 hk),
      (prefCone_mem_iff_const h.independence hE (mul_pos h0 hk) fun s => ?_).2 ha⟩
    rw [utilityOf_mix]
    change a.val * utilityOf u f s + (1 - a.val) * ExpectedUtility u (PureLottery y) = _
    rw [hf, expectedUtility_pure]
    field_simp
    ring
  have hup : ∀ φ ∈ K, ∀ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → ψ ∈ K := by
    intro φ hφ ψ hψ
    obtain ⟨e, he, h1⟩ := hopen φ hφ
    obtain ⟨k, f, g, P, hk, hf, hg, -⟩ :=
      exists_act_difference (S := S) hxy (fun s => φ s - e) ψ
    refine (prefCone_mem_iff_const h.independence hE hk hg).2 (h.trans _ _ _ (hmono _ _ fun s => ?_)
      ((prefCone_mem_iff_const h.independence hE hk hf).1 h1))
    rw [hf, hg, add_lt_add_iff_right]
    exact mul_lt_mul_of_pos_left (by linarith [hψ s]) hk
  have hone : (fun _ => 1 : S → ℝ) ∈ K := by
    obtain ⟨k, f, -, P, hk, hf, -⟩ :=
      exists_act_difference (S := S) hxy (fun _ => 1) fun _ => 1
    refine (prefCone_mem_iff_const h.independence hE hk hf).2 (hmono _ _ fun s => ?_)
    rw [hf]
    exact lt_add_of_pos_left _ (mul_pos hk one_pos)
  have hzero : (0 : S → ℝ) ∉ K := by
    intro h0
    obtain ⟨P, -, -⟩ := h.nontrivial
    refine h.irrefl (constAct S P) ((prefCone_mem_iff h.independence hE _ _).1 ?_)
    have e : (fun s => utilityOf u (constAct S P) s - utilityOf u (constAct S P) s) = 0 :=
      funext fun s => sub_self _
    rwa [e]
  obtain ⟨h1, h2⟩ := open_cone_priors
    (fun φ h1 ψ h2 => prefCone_add h.independence h.trans h1 h2)
    (fun a ha φ hφ => prefCone_smul hφ ha) hup hone hzero hopen
  refine ⟨h1, (dualPriors_closed_convex _).2, hn, fun f g => ?_⟩
  rw [← prefCone_mem_iff h.independence hE, h2]
  refine forall₂_congr fun p _ => ?_
  rw [priorMean_sub, sub_pos]

/-- **Bewley's representation** (Gilboa, p. 232), for strict preference: a relation on acts
satisfies the axioms `StrictObjectiveAxioms` if and only if there are a nonempty closed convex set
`C` of probabilities and a non-constant `u` such that `f ≻ g` iff the expected utility of `f` is
higher than the one of `g` for every prior in `C`. -/
theorem claim_18_6_bewley_strict : StrictObjectiveAxioms R ↔
    ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsBewleyRep C u R := by
  refine ⟨fun h => ?_, fun ⟨C, u, h⟩ => h.axioms⟩
  obtain ⟨u, hu⟩ := h.exists_utility
  exact ⟨_, u, h.exists_priors hu⟩

/-- **An instance**: every closed convex set of priors and every non-constant utility define a
strict unanimity relation that satisfies the axioms. -/
theorem claim_18_6_strict_instance (hC : IsPriorSet C) (hC' : Convex ℝ C)
    (hu : ∃ x y, u x ≠ u y) : StrictObjectiveAxioms (fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) < priorMean p (utilityOf u f)) :=
  IsBewleyRep.axioms ⟨hC, hC', hu, fun _ _ => Iff.rfl⟩

/-! ### Uniqueness -/

/-- **Bewley's representation of strict preference, uniqueness**: the closed convex set `C` is
unique, and `u` is unique up to positive affine transformations; every such transformation is again
a representation. -/
theorem claim_18_6_strict_unique (h : IsBewleyRep C u R) (C' : Set (S → ℝ)) (u' : X → ℝ) :
    IsBewleyRep C' u' R ↔ C' = C ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  have haff : ∀ {a : ℝ}, 0 < a → ∀ b : ℝ, IsBewleyRep C (fun x => a * u x + b) R := by
    intro a ha b
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    refine ⟨h.priors, h.convex, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
      fun f g => ?_⟩
    have e : ∀ f : Act S X, utilityOf (fun x => a * u x + b) f =
        fun s => a * utilityOf u f s + b :=
      fun f => funext fun s => expectedUtility_affine_transform u a b (f s)
    rw [h.represents]
    refine forall₂_congr fun p hp => ?_
    rw [e, e, priorMean_affine (h.priors.prob p hp), priorMean_affine (h.priors.prob p hp),
      add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => ¬ R (constAct S Q) (constAct S P)) (U := u) (V := u')
      (fun P Q => by dsimp only; rw [h.const_iff, not_lt])
      (fun P Q => by dsimp only; rw [h'.const_iff, not_lt])
    obtain rfl : u' = fun x => a * u x + b := funext hab
    refine ⟨?_, a, ha, b, hab⟩
    have h1 := haff ha b
    have key : ∀ φ, 0 < minExp C φ ↔ 0 < minExp C' φ := by
      intro φ
      obtain ⟨x, y, hxy⟩ := exists_better_outcome h1.nonconstant
      obtain ⟨k, f, -, P, hk, hf, -⟩ :=
        exists_act_difference (S := S) (u := fun x => a * u x + b) hxy φ φ
      have e : (fun s => utilityOf (fun x => a * u x + b) f s -
          utilityOf (fun x => a * u x + b) (constAct S P) s) = fun s => k * φ s := by
        funext s
        rw [hf]
        exact add_sub_cancel_right _ _
      have h2 := h'.iff_minExp f (constAct S P)
      rwa [h1.iff_minExp, e, minExp_smul h.priors _ hk.le, minExp_smul h'.priors _ hk.le,
        mul_pos_iff_of_pos_left hk, mul_pos_iff_of_pos_left hk] at h2
    refine eq_of_nonneg_iff h'.priors h'.convex h.priors h.convex fun φ => ?_
    -- a value is nonnegative iff all values after an increase by a positive constant are positive
    have h3 : ∀ {D : Set (S → ℝ)}, IsPriorSet D →
        (0 ≤ minExp D φ ↔ ∀ e : ℝ, 0 < e → 0 < minExp D fun s => φ s + e) := fun hD => by
      simp only [minExp_add_const hD]
      refine ⟨fun h e he => by linarith, fun h => ?_⟩
      by_contra hn
      have := h _ (neg_pos.2 (not_le.1 hn))
      linarith
    rw [h3 h'.priors, h3 h.priors]
    exact forall₂_congr fun e _ => (key _).symm
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact haff ha b

end Gilboa.MaxminUtility
