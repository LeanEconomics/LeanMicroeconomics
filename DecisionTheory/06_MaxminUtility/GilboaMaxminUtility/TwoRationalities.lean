/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaMaxminUtility.BewleyTheorem
import GilboaMaxminUtility.MaxminApplications

/-!
# Objective and subjective rationality

Gilboa, *Theory of Decision under Uncertainty*, Section 18.7 (pp. 233-236), after Gilboa,
Maccheroni, Marinacci and Schmeidler. The objectively rational relation `≽*` has the unanimity
representation (26) with priors `C_obj`, the subjectively rational relation `≽` has the maxmin
representation with priors `C_sub`.

* Consistency (`f ≽* g` implies `f ≽ g`) is equivalent to `C_sub ⊆ C_obj`, and Caution (if not
  `f ≽* c` for a constant act `c`, then `c ≽ f`) is equivalent to `C_obj ⊆ C_sub`. The text uses one
  utility function for both relations. The general versions show that each axiom implies that the
  two utility functions are positive affine transformations of each other.
* Together the axioms give a single set of priors. `C_sub` can be a proper subset of `C_obj`.
* The subjective relation may violate Independence, while the objective one satisfies it (p. 234).
* Choices among acts that `≽*` does not rank can be cyclic (p. 234).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*}

/-- **Consistency** (Gilboa, p. 236): `f ≽* g` implies `f ≽ g`. -/
def Consistency (Ro Rs : Act S X → Act S X → Prop) : Prop := ∀ f g, Ro f g → Rs f g

/-- **Caution** (Gilboa, p. 236): if `f ≽* c` does not hold for the constant act `c`, then
`c ≽ f`. -/
def Caution (Ro Rs : Act S X → Act S X → Prop) : Prop :=
  ∀ (f : Act S X) (P : SimpleLottery X), ¬ Ro f (constAct S P) → Rs (constAct S P) f

/-! ### The two axioms for a common utility -/

/-- An act and a constant act whose utilities are, up to a common scale and shift, a given function
and a given number. -/
theorem exists_act_and_constant [Finite S] [Nonempty S] {u : X → ℝ} (hu : ∃ x y, u x ≠ u y)
    (φ : S → ℝ) (t : ℝ) : ∃ (k c : ℝ) (f : Act S X) (P : SimpleLottery X), 0 < k ∧
      utilityOf u f = (fun s => k * φ s + c) ∧ ExpectedUtility u P = k * t + c := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hu
  obtain ⟨k, f, g, P, hk, hf, hg, -⟩ := exists_act_difference (S := S) hxy φ fun _ => t
  exact ⟨k, _, f, g (Classical.arbitrary S), hk, funext hf, hg _⟩

variable [Fintype S] {Ro Rs : Act S X → Act S X → Prop} {u : X → ℝ} {Co Cs : Set (S → ℝ)}

/-- **Consistency is `C_sub ⊆ C_obj`** (Gilboa, p. 236). -/
theorem claim_18_7_consistency (ho : IsUnanimityRep Co u Ro) (hs : IsMaxminRep Cs u Rs) :
    Consistency Ro Rs ↔ Cs ⊆ Co := by
  have hS := hs.axioms.nontrivial.nonempty
  constructor
  · intro h
    rw [subset_iff_minExp_le hs.priors ho.priors ho.convex]
    intro φ
    obtain ⟨k, c, f, P, hk, hf, hP⟩ := exists_act_and_constant (S := S) hs.nonconstant φ
      (minExp Co φ)
    have h1 : Ro f (constAct S P) := (ho.represents _ _).2 fun p hp => by
      have hp' := ho.priors.prob p hp
      rw [priorMean_constAct hp', hf, priorMean_affine hp', hP, add_le_add_iff_right]
      exact mul_le_mul_of_nonneg_left (minExp_le ho.priors.prob φ hp) hk.le
    have h2 := (hs.represents _ _).1 (h _ _ h1)
    rw [maxminValue_const hs.priors, maxminValue, hf, minExp_affine hs.priors _ hk.le, hP,
      add_le_add_iff_right] at h2
    exact (mul_le_mul_iff_right₀ hk).1 h2
  · intro h f g hfg
    rw [hs.represents]
    exact le_minExp hs.priors.nonempty fun p hp =>
      (minExp_le hs.priors.prob _ hp).trans ((ho.represents _ _).1 hfg p (h hp))

/-- **Caution is `C_obj ⊆ C_sub`** (Gilboa, p. 236). -/
theorem claim_18_7_caution (ho : IsUnanimityRep Co u Ro) (hs : IsMaxminRep Cs u Rs) :
    Caution Ro Rs ↔ Co ⊆ Cs := by
  have hS := hs.axioms.nontrivial.nonempty
  constructor
  · intro h
    rw [subset_iff_minExp_le ho.priors hs.priors hs.convex]
    intro φ
    by_contra hn
    obtain ⟨t, h1, h2⟩ := exists_between (not_le.1 hn)
    obtain ⟨k, c, f, P, hk, hf, hP⟩ := exists_act_and_constant (S := S) hs.nonconstant φ t
    have h3 : ¬ Ro f (constAct S P) := fun h3 => by
      obtain ⟨p, hp, e⟩ := ho.priors.exists_minimizer φ
      have hp' := ho.priors.prob p hp
      have h4 := (ho.represents _ _).1 h3 p hp
      rw [priorMean_constAct hp', hf, priorMean_affine hp', hP, add_le_add_iff_right, e] at h4
      exact absurd ((mul_le_mul_iff_right₀ hk).1 h4) (not_le.2 h1)
    have h4 := (hs.represents _ _).1 (h _ _ h3)
    rw [maxminValue_const hs.priors, maxminValue, hf, minExp_affine hs.priors _ hk.le, hP,
      add_le_add_iff_right] at h4
    exact absurd ((mul_le_mul_iff_right₀ hk).1 h4) (not_le.2 h2)
  · intro h f P hn
    rw [ho.represents] at hn
    push Not at hn
    obtain ⟨p, hp, h1⟩ := hn
    rw [priorMean_constAct (ho.priors.prob p hp)] at h1
    rw [hs.represents, maxminValue_const hs.priors]
    exact (minExp_le hs.priors.prob _ (h hp)).trans h1.le

/-- **The two axioms together give one set of probabilities** (Gilboa, p. 236). -/
theorem claim_18_7_both (ho : IsUnanimityRep Co u Ro) (hs : IsMaxminRep Cs u Rs) :
    Consistency Ro Rs ∧ Caution Ro Rs ↔ Co = Cs := by
  rw [claim_18_7_consistency ho hs, claim_18_7_caution ho hs, and_comm,
    Set.Subset.antisymm_iff]

/-! ### The utility functions need not be assumed equal -/

omit [Fintype S] in
/-- If a strict preference between lotteries for `u` is a weak preference for `v`, and neither is
constant, then `v` is a positive affine transformation of `u`. -/
theorem affine_of_strict_imp {u v : X → ℝ} (hu : ∃ x y, u x ≠ u y) (hv : ∃ x y, v x ≠ v y)
    (h : ∀ P Q : SimpleLottery X, ExpectedUtility u Q < ExpectedUtility u P →
      ExpectedUtility v Q ≤ ExpectedUtility v P) :
    ∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b := by
  have hmix : ∀ (w : X → ℝ) (a : Weight) (x : X) (P : SimpleLottery X),
      ExpectedUtility w (Mix a (PureLottery x) P) =
        a.val * w x + (1 - a.val) * ExpectedUtility w P := fun w a x P => by
    rw [expectedUtility_affine, expectedUtility_pure]
  have h1 : ∀ P Q : SimpleLottery X, ExpectedUtility u Q ≤ ExpectedUtility u P →
      ExpectedUtility v Q ≤ ExpectedUtility v P := by
    intro P Q hPQ
    by_contra hn
    obtain ⟨x, y, hxy⟩ := exists_better_outcome hu
    have hd := sub_pos.2 (not_le.1 hn)
    set d := ExpectedUtility v Q - ExpectedUtility v P with hd'
    have hD := abs_nonneg (v x - v y)
    set D := |v x - v y| with hD'
    have hs : 0 < 2 * (d + D) := by linarith
    let a : Weight := ⟨d / (2 * (d + D)), by positivity, (div_le_one hs).2 (by linarith)⟩
    have ha : 0 < a.val := div_pos hd hs
    have ha1 : a.val < 1 := (div_lt_one hs).2 (by linarith)
    have ha2 : a.val * (2 * (d + D)) = d := div_mul_cancel₀ _ hs.ne'
    have h2 := h (Mix a (PureLottery x) P) (Mix a (PureLottery y) Q) (by
      rw [hmix, hmix]
      have h3 := mul_lt_mul_of_pos_left hxy ha
      have h4 := mul_le_mul_of_nonneg_left hPQ (sub_pos.2 ha1).le
      linarith)
    rw [hmix, hmix] at h2
    have h3 : (1 - a.val) * d ≤ a.val * (v x - v y) := by
      rw [hd']
      linarith
    have h4 : a.val * (v x - v y) ≤ a.val * D :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
    nlinarith [mul_pos ha hd]
  refine proposition_5_3_unique (X := X)
    (r := fun P Q => ExpectedUtility u Q ≤ ExpectedUtility u P) (fun _ _ => Iff.rfl)
    fun P Q => ⟨h1 P Q, fun hPQ => ?_⟩
  by_contra hn
  have hlt := not_le.1 hn
  -- a strict preference for `u` that is an indifference for `v` makes `v` constant
  have key : ∀ z w, v w ≤ v z := by
    intro z w
    have hd := sub_pos.2 hlt
    set d := ExpectedUtility u Q - ExpectedUtility u P with hd'
    have hD := abs_nonneg (u w - u z)
    set D := |u w - u z| with hD'
    have hs : 0 < d + D := by linarith
    let a : Weight := ⟨d / (d + D), by positivity, (div_le_one hs).2 (by linarith)⟩
    have ha : 0 < a.val := div_pos hd hs
    have ha2 : a.val * (d + D) = d := div_mul_cancel₀ _ hs.ne'
    have h2 := h1 (Mix a (PureLottery z) Q) (Mix a (PureLottery w) P) (by
      rw [hmix, hmix]
      have h3 : a.val * (u w - u z) ≤ a.val * D :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
      have h4 : (1 - a.val) * d = a.val * D := by linarith
      rw [hd'] at h4
      linarith)
    rw [hmix, hmix] at h2
    have h3 : a.val * v w ≤ a.val * v z := by
      have h4 := mul_le_mul_of_nonneg_left hPQ (sub_nonneg.2 a.2.2)
      linarith
    exact (mul_le_mul_iff_right₀ ha).1 h3
  obtain ⟨x, y, hxy⟩ := hv
  exact hxy (le_antisymm (key y x) (key x y))

/-- **Consistency without a common utility**: for representations with utilities `u` and `v`,
Consistency holds iff `C_sub ⊆ C_obj` and `v` is a positive affine transformation of `u`. -/
theorem claim_18_7_consistency_general {v : X → ℝ} (ho : IsUnanimityRep Co u Ro)
    (hs : IsMaxminRep Cs v Rs) : Consistency Ro Rs ↔
      Cs ⊆ Co ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b := by
  have key : (∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b) → IsUnanimityRep Co v Ro := by
    rintro ⟨a, ha, b, hab⟩
    obtain rfl : v = fun x => a * u x + b := funext hab
    exact ho.affine ha b
  constructor
  · intro h
    have h1 := affine_of_strict_imp ho.nonconstant hs.nonconstant fun P Q hPQ =>
      (hs.const_iff P Q).1 (h _ _ ((ho.const_iff P Q).2 hPQ.le))
    exact ⟨(claim_18_7_consistency (key h1) hs).1 h, h1⟩
  · rintro ⟨h, h1⟩
    exact (claim_18_7_consistency (key h1) hs).2 h

/-- **Caution without a common utility**: for representations with utilities `u` and `v`, Caution
holds iff `C_obj ⊆ C_sub` and `v` is a positive affine transformation of `u`. -/
theorem claim_18_7_caution_general {v : X → ℝ} (ho : IsUnanimityRep Co u Ro)
    (hs : IsMaxminRep Cs v Rs) : Caution Ro Rs ↔
      Co ⊆ Cs ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b := by
  have key : (∃ a > 0, ∃ b : ℝ, ∀ x, v x = a * u x + b) → IsUnanimityRep Co v Ro := by
    rintro ⟨a, ha, b, hab⟩
    obtain rfl : v = fun x => a * u x + b := funext hab
    exact ho.affine ha b
  constructor
  · intro h
    have h1 := affine_of_strict_imp ho.nonconstant hs.nonconstant fun P Q hPQ =>
      (hs.const_iff P Q).1 (h _ _ fun hn => absurd ((ho.const_iff Q P).1 hn) (not_le.2 hPQ))
    exact ⟨(claim_18_7_caution (key h1) hs).1 h, h1⟩
  · rintro ⟨h, h1⟩
    exact (claim_18_7_caution (key h1) hs).2 h

/-- **Two rationalities with one utility** (Gilboa, pp. 235-236): if `≽*` satisfies the axioms of
the unanimity representation, `≽` those of Theorem 9, and Consistency holds, then the two relations
have representations with the same utility function and `C_sub ⊆ C_obj`. -/
theorem claim_18_7_representation (ho : ObjectiveAxioms Ro) (hs : MaxminAxioms Rs)
    (h : Consistency Ro Rs) : ∃ (Co Cs : Set (S → ℝ)) (u : X → ℝ),
      IsUnanimityRep Co u Ro ∧ IsMaxminRep Cs u Rs ∧ Cs ⊆ Co := by
  obtain ⟨Co, u, h1⟩ := claim_18_6_bewley.1 ho
  obtain ⟨Cs, v, h2⟩ := theorem_9.1 hs
  obtain ⟨h3, a, ha, b, hab⟩ := (claim_18_7_consistency_general h1 h2).1 h
  obtain rfl : v = fun x => a * u x + b := funext hab
  exact ⟨Co, Cs, _, h1.affine ha b, h2, h3⟩

/-- **One set of probabilities for both rules** (Gilboa, p. 236): under the axioms of the two
representations, Consistency and Caution hold if and only if one set `C` and one utility `u`
describe objective rationality by unanimity and subjective rationality by the maxmin rule. -/
theorem claim_18_7_single_set (ho : ObjectiveAxioms Ro) (hs : MaxminAxioms Rs) :
    Consistency Ro Rs ∧ Caution Ro Rs ↔
      ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsUnanimityRep C u Ro ∧ IsMaxminRep C u Rs := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨Co, Cs, u, h3, h4, -⟩ := claim_18_7_representation ho hs h1
    obtain rfl := (claim_18_7_both h3 h4).1 ⟨h1, h2⟩
    exact ⟨Co, u, h3, h4⟩
  · rintro ⟨C, u, h1, h2⟩
    exact (claim_18_7_both h1 h2).2 rfl

/-! ### Examples -/

/-- The unanimity relation on two states for the priors `[a, b]`, with the prize utility. -/
def intervalUnanimity (a b : ℝ) (f g : Act (Fin 2) Bool) : Prop :=
  ∀ p ∈ intervalPriors a b,
    priorMean p (utilityOf prizeUtility g) ≤ priorMean p (utilityOf prizeUtility f)

/-- The maxmin preference on two states for the priors `[a, b]`, with the prize utility. -/
def intervalMaxmin (a b : ℝ) (f g : Act (Fin 2) Bool) : Prop :=
  maxminValue (intervalPriors a b) prizeUtility g ≤ maxminValue (intervalPriors a b) prizeUtility f

theorem interval_reps {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    IsUnanimityRep (intervalPriors a b) prizeUtility (intervalUnanimity a b) ∧
      IsMaxminRep (intervalPriors a b) prizeUtility (intervalMaxmin a b) := by
  obtain ⟨h2, h3⟩ := intervalPriors_isPriorSet h0 hab h1
  have h4 : ∃ x y, prizeUtility x ≠ prizeUtility y := ⟨true, false, by norm_num [prizeUtility]⟩
  exact ⟨⟨h2, h3, h4, fun _ _ => Iff.rfl⟩, ⟨h2, h3, h4, fun _ _ => Iff.rfl⟩⟩

/-- **`C_sub` may be a proper subset of `C_obj`** (Gilboa, p. 236): all probabilities are
objectively possible and the decision maker uses `[.4, .6]`. Consistency holds and Caution does
not. -/
theorem claim_18_7_proper_subset :
    intervalPriors (2 / 5) (3 / 5) ⊂ intervalPriors 0 1 ∧
      Consistency (intervalUnanimity 0 1) (intervalMaxmin (2 / 5) (3 / 5)) ∧
      ¬ Caution (intervalUnanimity 0 1) (intervalMaxmin (2 / 5) (3 / 5)) := by
  have h1 := (interval_reps le_rfl zero_le_one le_rfl).1
  have h2 := (interval_reps (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num)).2
  have h3 : intervalPriors (2 / 5) (3 / 5) ⊆ intervalPriors 0 1 := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have h4 : ¬ intervalPriors 0 1 ⊆ intervalPriors (2 / 5) (3 / 5) := fun h => by
    have h5 := (h (a := ![0, 1 - 0]) ⟨isProbVector_two le_rfl zero_le_one, le_rfl, zero_le_one⟩).2.1
    change (2 : ℝ) / 5 ≤ 0 at h5
    norm_num at h5
  exact ⟨⟨h3, h4⟩, (claim_18_7_consistency h1 h2).2 h3,
    fun h => h4 ((claim_18_7_caution h1 h2).1 h)⟩

/-- **Independence is a rule of inference for `≽*` but not for `≽`** (Gilboa, pp. 234-235): in the
unknown urn with the priors `[.4, .6]` the bets `f` on red and `g` on black are equivalent for `≽`
and not ranked by `≽*`. The mixture of `f` with `h = g` is risky, it pays `50` for every
probability; the mixture of `g` with `h` is the uncertain act `g`. So `≽` prefers the first
mixture and violates Independence, while `≽*` satisfies it. -/
theorem claim_18_7_independence :
    let Rs := intervalMaxmin (2 / 5) (3 / 5)
    let Ro := intervalUnanimity (2 / 5) (3 / 5)
    IndiffPart Rs (coinBet 0) (coinBet 1) ∧ Unordered Ro (coinBet 0) (coinBet 1) ∧
      utilityOf prizeUtility (Mix halfWeight (coinBet 0) (coinBet 1)) = (fun _ => 50) ∧
      Mix halfWeight (coinBet 1) (coinBet 1) = coinBet 1 ∧
      StrictPart Rs (Mix halfWeight (coinBet 0) (coinBet 1))
        (Mix halfWeight (coinBet 1) (coinBet 1)) ∧
      ¬ ActIndependence Rs ∧ ActIndependence Ro := by
  intro Rs Ro
  obtain ⟨ho, hs⟩ := interval_reps (a := 2 / 5) (b := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  have h1 : IndiffPart Rs (coinBet 0) (coinBet 1) := by
    rw [hs.indiff_iff, (claim_18_4_smaller_set 0).1, (claim_18_4_smaller_set 1).1]
  have h2 : utilityOf prizeUtility (Mix halfWeight (coinBet 0) (coinBet 1)) = fun _ => 50 := by
    rw [utilityOf_mix, e0, e1]
    funext s
    fin_cases s <;> norm_num [halfWeight]
  have h3 : StrictPart Rs (Mix halfWeight (coinBet 0) (coinBet 1))
      (Mix halfWeight (coinBet 1) (coinBet 1)) := by
    rw [hs.strict_iff, mix_self, (claim_18_4_smaller_set 1).1, maxminValue, h2,
      minExp_const hs.priors]
    norm_num
  have hp1 : ![2 / 5, 1 - 2 / 5] ∈ intervalPriors (2 / 5) (3 / 5) :=
    ⟨isProbVector_two (by norm_num) (by norm_num), le_rfl, by norm_num [Matrix.cons_val_zero]⟩
  have hp2 : ![3 / 5, 1 - 3 / 5] ∈ intervalPriors (2 / 5) (3 / 5) :=
    ⟨isProbVector_two (by norm_num) (by norm_num), by norm_num [Matrix.cons_val_zero], le_rfl⟩
  refine ⟨h1, ⟨fun h => ?_, fun h => ?_⟩, h2, mix_self _ _, h3, fun h => h3.2 ?_,
    ho.axioms.independence⟩
  · have h4 := h _ hp1
    rw [e0, e1, priorMean_two hp1.1, priorMean_two hp1.1] at h4
    norm_num at h4
  · have h4 := h _ hp2
    rw [e0, e1, priorMean_two hp2.1, priorMean_two hp2.1] at h4
    norm_num at h4
  · exact (h _ _ (coinBet 1) halfWeight halfWeight_pos.1 halfWeight_pos.2).1 h1.2

omit [Fintype S] in
/-- **Unmodelled choices may be cyclic** (Gilboa, p. 234): if `≽*` is reflexive and leaves three
acts pairwise unranked, there is a complete relation that agrees with every ranking of `≽*`, weak
or strict, and still has a strict cycle among the three acts. -/
theorem claim_18_7_cycle (hr : ReflexiveRel Ro) {f g h : Act S X} (h1 : Unordered Ro f g)
    (h2 : Unordered Ro g h) (h3 : Unordered Ro h f) :
    ∃ T : Act S X → Act S X → Prop, CompleteRel T ∧ IsExtension T Ro ∧
      StrictPart T f g ∧ StrictPart T g h ∧ StrictPart T h f ∧ ¬ TransitiveRel T := by
  have n1 : f ≠ g := fun e => h1.1 (e ▸ hr f)
  have n2 : g ≠ h := fun e => h2.1 (e ▸ hr g)
  have n3 : h ≠ f := fun e => h3.1 (e ▸ hr h)
  -- pairs that go against the cycle
  let B : Act S X → Act S X → Prop := fun a b =>
    (a = g ∧ b = f) ∨ (a = h ∧ b = g) ∨ (a = f ∧ b = h)
  let T : Act S X → Act S X → Prop := fun a b => Ro a b ∨ (¬ Ro b a ∧ ¬ B a b)
  have hB : ∀ a b, B a b → ¬ B b a := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)
    all_goals first
      | exact n1 e1
      | exact n2 e1
      | exact n3 e1
      | exact n1 e1.symm
      | exact n2 e1.symm
      | exact n3 e1.symm
      | exact n1 e2
      | exact n2 e2
      | exact n3 e2
  have hT : ∀ a b, Unordered Ro a b → B b a → StrictPart T a b := fun a b hu hb =>
    ⟨Or.inr ⟨hu.2, hB _ _ hb⟩, fun h => h.elim hu.2 fun h => h.2 hb⟩
  have c1 := hT f g h1 (Or.inl ⟨rfl, rfl⟩)
  have c2 := hT g h h2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have c3 := hT h f h3 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine ⟨T, fun a b => ?_, ⟨fun a b hab => Or.inl hab, fun a b hab =>
    ⟨Or.inl hab.1, fun h => h.elim hab.2 fun h => h.1 hab.1⟩⟩, c1, c2, c3,
    fun ht => c3.2 (ht _ _ _ c1.1 c2.1)⟩
  by_cases h4 : Ro a b
  · exact Or.inl (Or.inl h4)
  by_cases h5 : Ro b a
  · exact Or.inr (Or.inl h5)
  by_cases h6 : B a b
  · exact Or.inr (Or.inr ⟨h4, hB _ _ h6⟩)
  · exact Or.inl (Or.inr ⟨h5, h6⟩)

/-- An instance of `claim_18_7_cycle`: with all probabilities possible, the bets on the two states
and the fair lottery are pairwise unranked by unanimity. -/
theorem claim_18_7_cycle_instance :
    Unordered (intervalUnanimity 0 1) (coinBet 0) (coinBet 1) ∧
    Unordered (intervalUnanimity 0 1) (coinBet 1) (constAct (Fin 2) fairLottery) ∧
    Unordered (intervalUnanimity 0 1) (constAct (Fin 2) fairLottery) (coinBet 0) := by
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  have hp1 : ![0, 1 - 0] ∈ intervalPriors 0 1 :=
    ⟨isProbVector_two le_rfl zero_le_one, le_rfl, zero_le_one⟩
  have hp2 : ![1, 1 - 1] ∈ intervalPriors 0 1 :=
    ⟨isProbVector_two zero_le_one le_rfl, zero_le_one, le_rfl⟩
  have a1 : priorMean ![(0 : ℝ), 1 - 0] ![100, 0] = 0 := by
    rw [priorMean_two hp1.1]
    norm_num
  have a2 : priorMean ![(0 : ℝ), 1 - 0] ![0, 100] = 100 := by
    rw [priorMean_two hp1.1]
    norm_num
  have a3 : priorMean ![(1 : ℝ), 1 - 1] ![100, 0] = 100 := by
    rw [priorMean_two hp2.1]
    norm_num
  have a4 : priorMean ![(1 : ℝ), 1 - 1] ![0, 100] = 0 := by
    rw [priorMean_two hp2.1]
    norm_num
  have key : ∀ f g : Act (Fin 2) Bool, ∀ p ∈ intervalPriors 0 1,
      priorMean p (utilityOf prizeUtility f) < priorMean p (utilityOf prizeUtility g) →
        ¬ intervalUnanimity 0 1 f g := fun f g p hp hlt h => absurd (h p hp) (not_le.2 hlt)
  refine ⟨⟨key _ _ _ hp1 ?_, key _ _ _ hp2 ?_⟩, ⟨key _ _ _ hp2 ?_, key _ _ _ hp1 ?_⟩,
    ⟨key _ _ _ hp2 ?_, key _ _ _ hp1 ?_⟩⟩
  · rw [e0, e1, a1, a2]
    norm_num
  · rw [e0, e1, a3, a4]
    norm_num
  · rw [e1, priorMean_constAct hp2.1, fairLottery_utility, a4]
    norm_num
  · rw [e1, priorMean_constAct hp1.1, fairLottery_utility, a2]
    norm_num
  · rw [e0, priorMean_constAct hp2.1, fairLottery_utility, a3]
    norm_num
  · rw [e0, priorMean_constAct hp1.1, fairLottery_utility, a1]
    norm_num

end Gilboa.MaxminUtility
