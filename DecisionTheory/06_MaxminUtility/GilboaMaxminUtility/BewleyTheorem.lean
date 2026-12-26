/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaMaxminUtility.PreferenceCones

/-!
# Bewley's representation: unanimity over a set of priors

Gilboa, *Theory of Decision under Uncertainty*, Sections 18.6 and 18.7 (pp. 232-235), formula
(26). The book describes the decision rule of Bewley (2002) and cites the axioms; this module
proves the characterization for weak preference in the form of Gilboa, Maccheroni, Marinacci and
Schmeidler (footnote 130): `f ≽ g` iff the expected utility of `f` is at least that of `g` for
every prior in `C`. The strict version is in `BewleyStrict`.

* The axioms (`ObjectiveAxioms`): a preorder that is complete on constant acts, continuous,
  independent, monotone and nontrivial.
* `claim_18_6_bewley`: they hold iff there is a unanimity representation; `claim_18_6_unique`: the
  closed convex set of priors is unique and the utility is unique up to positive affine
  transformations.
* The relation is complete iff `C` is a single prior (p. 232).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-! ### Axioms and representation -/

/-- **Completeness on constant acts**: the decision maker can compare lotteries. -/
def ConstantCompleteness (R : Act S X → Act S X → Prop) : Prop :=
  ∀ P Q : SimpleLottery X, R (constAct S P) (constAct S Q) ∨ R (constAct S Q) (constAct S P)

/-- **Continuity** for incomplete relations: the sets of weights `a` with `a f + (1 - a) g ≽ h` and
with `h ≽ a f + (1 - a) g` are closed. -/
def ClosedMixtures (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h : Act S X, IsClosed {a : Weight | R (Mix a f g) h} ∧
    IsClosed {a : Weight | R h (Mix a f g)}

/-- The axioms of the unanimity representation (Gilboa, pp. 232-235): AA1 without completeness,
completeness on constant acts, continuity, Independence, Monotonicity and AA5. -/
structure ObjectiveAxioms (R : Act S X → Act S X → Prop) : Prop where
  refl : ReflexiveRel R
  trans : TransitiveRel R
  constantCompleteness : ConstantCompleteness R
  continuity : ClosedMixtures R
  independence : ActIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R

variable [Fintype S]

/-- **The unanimity representation (26)** (Gilboa, p. 235): `C` is a nonempty closed convex set of
probabilities, `u` is not constant, and `f ≽ g` iff `∫ E_{f(s)} u dp ≥ ∫ E_{g(s)} u dp` for all
`p ∈ C`. -/
structure IsUnanimityRep (C : Set (S → ℝ)) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  priors : IsPriorSet C
  convex : Convex ℝ C
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔
    ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f)

variable {R : Act S X → Act S X → Prop} {u : X → ℝ} {C : Set (S → ℝ)}

theorem priorMean_constAct {p : S → ℝ} (hp : IsProbVector p) (u : X → ℝ) (P : SimpleLottery X) :
    priorMean p (utilityOf u (constAct S P)) = ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [e, priorMean_const hp]

/-- Expected utility for a prior is affine in mixtures of acts. -/
theorem priorMean_mix (p : S → ℝ) (u : X → ℝ) (a : Weight) (f g : Act S X) :
    priorMean p (utilityOf u (Mix a f g)) =
      a.val * priorMean p (utilityOf u f) + (1 - a.val) * priorMean p (utilityOf u g) := by
  rw [utilityOf_mix, priorMean_add p (fun s => a.val * utilityOf u f s)
    fun s => (1 - a.val) * utilityOf u g s, priorMean_smul, priorMean_smul]

/-! ### The axioms are necessary -/

theorem IsUnanimityRep.const_iff (h : IsUnanimityRep C u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  rw [h.represents]
  constructor
  · intro h1
    obtain ⟨p, hp⟩ := h.priors.nonempty
    have := h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)] at this
  · intro h1 p hp
    rwa [priorMean_constAct (h.priors.prob p hp), priorMean_constAct (h.priors.prob p hp)]

/-- The representation in terms of the minimal expected difference. -/
theorem IsUnanimityRep.iff_minExp (h : IsUnanimityRep C u R) (f g : Act S X) :
    R f g ↔ 0 ≤ minExp C fun s => utilityOf u f s - utilityOf u g s := by
  rw [h.represents]
  constructor
  · intro h1
    refine le_minExp h.priors.nonempty fun p hp => ?_
    rw [priorMean_sub]
    exact sub_nonneg.2 (h1 p hp)
  · intro h1 p hp
    have h2 := h1.trans (minExp_le h.priors.prob _ hp)
    rw [priorMean_sub] at h2
    exact sub_nonneg.1 h2

/-- **Necessity of the axioms** for the unanimity representation. -/
theorem IsUnanimityRep.axioms (h : IsUnanimityRep C u R) : ObjectiveAxioms R := by
  have hc1 : ∀ (p : S → ℝ) (f g : Act S X),
      Continuous fun a : Weight => priorMean p (utilityOf u (Mix a f g)) := fun p f g => by
    simp only [priorMean_mix]
    exact (continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨fun f => (h.represents f f).2 fun _ _ => le_rfl, fun f g k h1 h2 => ?_,
    fun P Q => ?_, fun f g k => ⟨?_, ?_⟩, fun f g k a h0 _ => ?_, fun f g hs => ?_,
    ⟨constAct S (PureLottery x), constAct S (PureLottery y), ?_, ?_⟩⟩
  · rw [h.represents] at h1 h2 ⊢
    exact fun p hp => (h2 p hp).trans (h1 p hp)
  · rw [h.const_iff, h.const_iff]
    exact le_total _ _
  · simp only [h.represents, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hc1 p f g)
  · simp only [h.represents, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (hc1 p f g) continuous_const
  · rw [h.represents, h.represents]
    refine forall₂_congr fun p _ => ?_
    rw [priorMean_mix, priorMean_mix, add_le_add_iff_right]
    exact (mul_le_mul_iff_right₀ h0).symm
  · rw [h.represents]
    exact fun p hp => priorMean_mono (h.priors.prob p hp) fun s => (h.const_iff _ _).1 (hs s)
  · rw [h.const_iff, expectedUtility_pure, expectedUtility_pure]
    exact hxy.le
  · rw [h.const_iff, expectedUtility_pure, expectedUtility_pure]
    exact not_le.2 hxy

/-! ### The axioms are sufficient -/

omit [Fintype S] in
/-- Constant acts are ranked by expected utility. -/
theorem ObjectiveAxioms.exists_utility (h : ObjectiveAxioms R) : ∃ u : X → ℝ,
    ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  have hstrict : ∀ P Q : SimpleLottery X, ¬ R (constAct S P) (constAct S Q) →
      StrictPart (fun P Q => R (constAct S P) (constAct S Q)) Q P := fun P Q hn =>
    ⟨(h.constantCompleteness P Q).resolve_left hn, hn⟩
  refine exists_lottery_index (r := fun P Q => R (constAct S P) (constAct S Q))
    ⟨h.constantCompleteness, fun P Q T => h.trans _ _ _⟩ (fun P Q T hPQ hQT => ?_)
    fun P Q T a h0 ha => ?_
  · have h1 := (h.continuity (constAct S P) (constAct S T) (constAct S Q)).2.isOpen_compl
    have h2 := (h.continuity (constAct S P) (constAct S T) (constAct S Q)).1.isOpen_compl
    obtain ⟨a, ha, ha'⟩ := exists_weight_near_one h1 fun hn => hPQ.2 (by
      have : R (constAct S Q) (Mix 1 (constAct S P) (constAct S T)) := hn
      rwa [mix_one] at this)
    obtain ⟨b, hb, hb'⟩ := exists_weight_near_zero h2 fun hn => hQT.2 (by
      have : R (Mix 0 (constAct S P) (constAct S T)) (constAct S Q) := hn
      rwa [mix_zero] at this)
    refine ⟨a, b, ha', hb', hstrict _ _ fun hn => ha ?_, hstrict _ _ fun hn => hb ?_⟩
    · change R (constAct S Q) (Mix a (constAct S P) (constAct S T))
      rwa [mix_constAct]
    · change R (Mix b (constAct S P) (constAct S T)) (constAct S Q)
      rwa [mix_constAct]
  · rw [← mix_constAct, ← mix_constAct]
    exact h.independence _ _ _ a h0 ha

/-- **Bewley's representation, sufficiency** for a given utility of constant acts. -/
theorem ObjectiveAxioms.exists_priors (h : ObjectiveAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    IsUnanimityRep (dualPriors (prefCone u R)) u R := by
  obtain ⟨f₁, g₁, hfg⟩ := h.nontrivial
  have hn := nonconstant_of_not_weak h.monotonicity hu hfg.2
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hn
  have hS := h.nontrivial.nonempty
  have hE : ∀ f f' g g' : Act S X, utilityOf u f = utilityOf u f' →
      utilityOf u g = utilityOf u g' → R f g → R f' g' := fun f f' g g' e1 e2 hR =>
    h.trans _ _ _ (weak_of_utility_le h.monotonicity hu fun s => (congrFun e1 s).le)
      (h.trans _ _ _ hR (weak_of_utility_le h.monotonicity hu fun s => (congrFun e2 s).ge))
  let K := prefCone u R
  have hpos : ∀ φ : S → ℝ, (∀ s, 0 ≤ φ s) → φ ∈ K := by
    intro φ hφ
    obtain ⟨k, f, -, P, hk, hf, -⟩ := exists_act_difference (S := S) hxy φ φ
    refine (prefCone_mem_iff_const h.independence hE hk hf).2
      (weak_of_utility_le h.monotonicity hu fun s => ?_)
    rw [hf]
    exact le_add_of_nonneg_left (mul_nonneg hk.le (hφ s))
  have hadd : ∀ φ ∈ K, ∀ ψ ∈ K, φ + ψ ∈ K := fun φ h1 ψ h2 =>
    prefCone_add h.independence h.trans h1 h2
  -- a function is in the cone if all uniformly larger functions are
  have hlim : ∀ φ : S → ℝ, (∀ e : ℝ, 0 < e → (fun s => φ s + e) ∈ K) → φ ∈ K := by
    intro φ hφ
    obtain ⟨k, f, -, P, hk, hf, -, -, hP⟩ := exists_act_difference (S := S) hxy φ φ
    refine (prefCone_mem_iff_const h.independence hE hk hf).2 ?_
    by_contra hR
    have h1 := (h.continuity f (constAct S (PureLottery x)) (constAct S P)).1.isOpen_compl
    obtain ⟨a, ha, h0, h1⟩ := exists_weight_near_one h1 fun hn => hR (by
      have : R (Mix 1 f (constAct S (PureLottery x))) (constAct S P) := hn
      rwa [mix_one] at this)
    refine ha ?_
    have he : 0 < (1 - a.val) * (u x - ExpectedUtility u P) / (a.val * k) :=
      div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 hP)) (mul_pos h0 hk)
    refine (prefCone_mem_iff_const h.independence hE (mul_pos h0 hk) fun s => ?_).1 (hφ _ he)
    rw [utilityOf_mix]
    change a.val * utilityOf u f s + (1 - a.val) * ExpectedUtility u (PureLottery x) = _
    rw [hf, expectedUtility_pure]
    field_simp
    ring
  have hcl : IsClosed K := by
    refine isClosed_of_closure_subset fun φ hφ => hlim φ fun e he => ?_
    obtain ⟨ψ, hψ, hd⟩ := Metric.mem_closure_iff.1 hφ e he
    have h1 := hadd ψ hψ (fun s => φ s + e - ψ s) (hpos _ fun s => by
      have h2 := (dist_le_pi_dist φ ψ s).trans_lt hd
      rw [Real.dist_eq, abs_lt] at h2
      linarith [h2.1])
    have e1 : ψ + (fun s => φ s + e - ψ s) = fun s => φ s + e := by
      funext s
      rw [Pi.add_apply]
      ring
    rwa [e1] at h1
  have hne : (fun _ => -1 : S → ℝ) ∉ K := by
    intro hm
    have h1 := prefCone_smul hm (sub_pos.2 hxy)
    have e : (u x - u y) • (fun _ => -1 : S → ℝ) = fun s =>
        utilityOf u (constAct S (PureLottery y)) s -
          utilityOf u (constAct S (PureLottery x)) s := by
      funext s
      change (u x - u y) * -1 =
        ExpectedUtility u (PureLottery y) - ExpectedUtility u (PureLottery x)
      rw [expectedUtility_pure, expectedUtility_pure]
      ring
    rw [e] at h1
    have h2 := (hu _ _).1 ((prefCone_mem_iff h.independence hE _ _).1 h1)
    rw [expectedUtility_pure, expectedUtility_pure] at h2
    exact absurd hxy (not_lt.2 h2)
  obtain ⟨h1, h2⟩ := closed_cone_priors hadd (fun a ha φ hφ => prefCone_smul hφ ha) hpos hcl hne
  refine ⟨h1, (dualPriors_closed_convex _).2, hn, fun f g => ?_⟩
  rw [← prefCone_mem_iff h.independence hE, h2]
  refine forall₂_congr fun p _ => ?_
  rw [priorMean_sub, sub_nonneg]

/-- **Bewley's representation** (Gilboa, pp. 232-235, formula (26)), for weak preference: a
relation on acts satisfies the axioms `ObjectiveAxioms` if and only if there are a nonempty closed
convex set `C` of probabilities and a non-constant `u` such that `f ≽ g` iff the expected utility
of `f` is at least the one of `g` for every prior in `C`. -/
theorem claim_18_6_bewley : ObjectiveAxioms R ↔
    ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsUnanimityRep C u R := by
  refine ⟨fun h => ?_, fun ⟨C, u, h⟩ => h.axioms⟩
  obtain ⟨u, hu⟩ := h.exists_utility
  exact ⟨_, u, h.exists_priors hu⟩

/-- **An instance**: every closed convex set of priors and every non-constant utility define a
unanimity relation that satisfies the axioms. -/
theorem claim_18_6_instance (hC : IsPriorSet C) (hC' : Convex ℝ C) (hu : ∃ x y, u x ≠ u y) :
    IsUnanimityRep C u (fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f)) ∧
    ObjectiveAxioms (fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f)) := by
  have h : IsUnanimityRep C u fun f g : Act S X =>
      ∀ p ∈ C, priorMean p (utilityOf u g) ≤ priorMean p (utilityOf u f) :=
    ⟨hC, hC', hu, fun _ _ => Iff.rfl⟩
  exact ⟨h, h.axioms⟩

/-! ### Uniqueness -/

/-- Closed convex sets of priors for which the same functions have nonnegative expected values
are equal. -/
theorem eq_of_nonneg_iff {C D : Set (S → ℝ)} (hC : IsPriorSet C) (hC' : Convex ℝ C)
    (hD : IsPriorSet D) (hD' : Convex ℝ D) (h : ∀ φ, 0 ≤ minExp C φ ↔ 0 ≤ minExp D φ) : C = D := by
  refine eq_of_minExp_eq hC hC' hD hD' fun φ => ?_
  have h1 := h fun s => φ s + -minExp C φ
  have h2 := h fun s => φ s + -minExp D φ
  rw [minExp_add_const hC, minExp_add_const hD] at h1 h2
  have h3 := h1.1 (by linarith)
  have h4 := h2.2 (by linarith)
  linarith

theorem IsUnanimityRep.affine (h : IsUnanimityRep C u R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsUnanimityRep C (fun x => a * u x + b) R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨h.priors, h.convex, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
    fun f g => ?_⟩
  have e : ∀ f : Act S X, utilityOf (fun x => a * u x + b) f = fun s => a * utilityOf u f s + b :=
    fun f => funext fun s => expectedUtility_affine_transform u a b (f s)
  rw [h.represents]
  refine forall₂_congr fun p hp => ?_
  rw [e, e, priorMean_affine (h.priors.prob p hp), priorMean_affine (h.priors.prob p hp),
    add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Bewley's representation, uniqueness**: the closed convex set `C` is unique, and `u` is unique
up to positive affine transformations; every such transformation is again a representation. -/
theorem claim_18_6_unique (h : IsUnanimityRep C u R) (C' : Set (S → ℝ)) (u' : X → ℝ) :
    IsUnanimityRep C' u' R ↔ C' = C ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u) (V := u') h.const_iff h'.const_iff
    obtain rfl : u' = fun x => a * u x + b := funext hab
    refine ⟨?_, a, ha, b, hab⟩
    have h1 := h.affine ha b
    refine eq_of_nonneg_iff h'.priors h'.convex h.priors h.convex fun φ => ?_
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h1.nonconstant
    obtain ⟨k, f, -, P, hk, hf, -⟩ :=
      exists_act_difference (S := S) (u := fun x => a * u x + b) hxy φ φ
    have e : (fun s => utilityOf (fun x => a * u x + b) f s -
        utilityOf (fun x => a * u x + b) (constAct S P) s) = fun s => k * φ s := by
      funext s
      rw [hf]
      exact add_sub_cancel_right _ _
    have h2 := h'.iff_minExp f (constAct S P)
    rw [h1.iff_minExp, e, minExp_smul h.priors _ hk.le, minExp_smul h'.priors _ hk.le,
      mul_nonneg_iff_of_pos_left hk, mul_nonneg_iff_of_pos_left hk] at h2
    exact h2.symm
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact h.affine ha b

/-! ### Incompleteness -/

/-- **The relation is incomplete unless `C` is a singleton** (Gilboa, p. 232): the unanimity
relation is complete if and only if `C` consists of a single prior. -/
theorem claim_18_6_complete_iff (h : IsUnanimityRep C u R) :
    CompleteRel R ↔ ∃ p, C = {p} := by
  constructor
  · intro hc
    obtain ⟨p, hp⟩ := h.priors.nonempty
    refine ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq => ?_⟩⟩
    by_contra hne
    -- the function `q - p`, shifted so that its expected values have opposite signs
    let m : ℝ := (priorMean p (fun s => q s - p s) + priorMean q fun s => q s - p s) / 2
    have hlt : priorMean p (fun s => q s - p s) < priorMean q fun s => q s - p s := by
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
      rw [← sub_pos]
      have e : priorMean q (fun s => q s - p s) - priorMean p (fun s => q s - p s) =
          ∑ s, (q s - p s) ^ 2 := by
        rw [priorMean, priorMean, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e]
      exact Finset.sum_pos' (fun s _ => sq_nonneg _)
        ⟨s, Finset.mem_univ s, by have := sub_ne_zero.2 hs; positivity⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    obtain ⟨k, f, -, P, hk, hf, -⟩ :=
      exists_act_difference (S := S) hxy (fun s => q s - p s + -m) (fun s => q s - p s + -m)
    have hv : ∀ r ∈ C, priorMean r (utilityOf u f) =
        k * (priorMean r (fun s => q s - p s) - m) + ExpectedUtility u P := by
      intro r hr
      have h1 := h.priors.prob r hr
      rw [show utilityOf u f = _ from funext hf, priorMean_affine h1]
      have h2 := priorMean_affine h1 (fun s => q s - p s) 1 (-m)
      simp only [one_mul] at h2
      rw [h2]
      ring
    rcases hc f (constAct S P) with h1 | h1
    · have h2 := (h.represents _ _).1 h1 p hp
      rw [priorMean_constAct (h.priors.prob p hp), hv p hp] at h2
      have h3 : 0 ≤ k * (priorMean p (fun s => q s - p s) - m) := by linarith
      have h4 := (mul_nonneg_iff_of_pos_left hk).1 h3
      simp only [m] at h4
      linarith
    · have h2 := (h.represents _ _).1 h1 q hq
      rw [priorMean_constAct (h.priors.prob q hq), hv q hq] at h2
      have h3 : 0 ≤ k * (m - priorMean q (fun s => q s - p s)) := by linarith
      have h4 := (mul_nonneg_iff_of_pos_left hk).1 h3
      simp only [m] at h4
      linarith
  · rintro ⟨p, rfl⟩ f g
    rw [h.represents, h.represents]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact le_total _ _

end Gilboa.MaxminUtility
