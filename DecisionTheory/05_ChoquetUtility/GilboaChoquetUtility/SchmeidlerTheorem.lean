/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.CertaintyEquivalents
import GilboaChoquetUtility.ComonotonicFunctionals
import ChoiceUnderUncertainty.SubjectiveLotteries

/-!
# Schmeidler's theorem: Choquet expected utility

Gilboa, *Theory of Decision under Uncertainty*, Theorem 8 (p. 215). `S` is finite and `X` is
arbitrary.

* `IsChoquetRep v u R`: `v` is a capacity, `u` is not constant, and `f ≽ g` if and only if the
  Choquet integral of `s ↦ E_{f(s)} u` is at least that of `s ↦ E_{g(s)} u`.
* `theorem_8`: the axioms hold if and only if there is such a representation.
* `theorem_8_unique`: the representations of `R` are exactly `(v, a u + b)` with `a > 0`.
* `theorem_8_outcomes`: AA5 may be read with outcomes, as it is printed.
* `claim_16_4_cone_representation`: on the acts whose utility is non-increasing along a
  permutation `π` the representation is an expected utility with the vector `p_π`.

The book sketches a proof. The proof here is complete: certainty equivalents give a functional on
acts that is affine for comonotonic acts, and `choquet_of_comonotonic_affine` identifies it.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Topkis.ConvexGames

variable {S X : Type*} [Fintype S] {R : Act S X → Act S X → Prop}

/-- **Choquet expected utility** `∫ E_{f(s)} u dv` of an act (Gilboa, p. 215). -/
noncomputable def choquetValue (v : Finset S → ℝ) (u : X → ℝ) (f : Act S X) : ℝ :=
  choquet v (utilityOf u f)

/-- `(v, u)` is a **Choquet expected utility representation** of `R` (Gilboa, p. 215): `v` is a
non-additive probability, `u` is not constant, and `f ≽ g` iff `∫ E_f u dv ≥ ∫ E_g u dv`. -/
structure IsChoquetRep (v : Finset S → ℝ) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  capacity : IsCapacity v
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔ choquetValue v u g ≤ choquetValue v u f

variable {v : Finset S → ℝ} {u : X → ℝ}

theorem choquetValue_const (hv : IsCapacity v) (P : SimpleLottery X) :
    choquetValue v u (constAct S P) = ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [choquetValue, e, choquet_const hv.empty hv.univ]

/-- A positive affine transformation of the utility transforms Choquet expected utility. -/
theorem choquetValue_affine (hv : IsCapacity v) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (f : Act S X) :
    choquetValue v (fun x => a * u x + b) f = a * choquetValue v u f + b := by
  have e : utilityOf (fun x => a * u x + b) f = fun s => a * utilityOf u f s + b :=
    funext fun s => expectedUtility_affine_transform u a b (f s)
  rw [choquetValue, e, choquet_affine hv.empty hv.univ _ ha, choquetValue]

/-- The act that pays the outcome `x` on the event `A` and the outcome `y` elsewhere. -/
noncomputable def betAct [DecidableEq S] (x y : X) (A : Finset S) : Act S X :=
  fun s => if s ∈ A then PureLottery x else PureLottery y

omit [Fintype S] in
theorem utilityOf_betAct [DecidableEq S] (u : X → ℝ) (x y : X) (A : Finset S) :
    utilityOf u (betAct x y A) = fun s => if s ∈ A then u x else u y := by
  funext s
  rw [utilityOf, betAct]
  split_ifs <;> exact expectedUtility_pure _ _

theorem choquetValue_betAct [DecidableEq S] (hv : IsCapacity v) {x y : X} (hxy : u y ≤ u x)
    (A : Finset S) : choquetValue v u (betAct x y A) = u y + (u x - u y) * v A := by
  rw [choquetValue, utilityOf_betAct, choquet_bet hv.empty hv.univ A hxy]

/-! ### The axioms are necessary -/

theorem IsChoquetRep.const_iff (h : IsChoquetRep v u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  rw [h.represents, choquetValue_const h.capacity, choquetValue_const h.capacity]

theorem IsChoquetRep.strict_iff (h : IsChoquetRep v u R) (f g : Act S X) :
    StrictPart R f g ↔ choquetValue v u g < choquetValue v u f := by
  rw [StrictPart, h.represents, h.represents, not_le]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

/-- A utility that is not constant has a pair of outcomes in decreasing order. -/
theorem exists_better_outcome {u : X → ℝ} (h : ∃ x y, u x ≠ u y) : ∃ x y, u y < u x := by
  obtain ⟨x, y, hxy⟩ := h
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨y, x, h⟩
  · exact ⟨x, y, h⟩

theorem IsChoquetRep.weakOrder (h : IsChoquetRep v u R) : ActWeakOrder R :=
  ⟨fun f g => by rw [h.represents, h.represents]; exact le_total _ _, fun f g k h1 h2 => by
    rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem IsChoquetRep.monotonicity (h : IsChoquetRep v u R) : ActMonotonicity R := by
  intro f g hs
  rw [h.represents]
  exact claim_16_3_monotone h.capacity.empty h.capacity.mono fun s => (h.const_iff _ _).1 (hs s)

theorem IsChoquetRep.outcomeNontrivial (h : IsChoquetRep v u R) : OutcomeNontrivial R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨x, y, (h.strict_iff _ _).2 ?_⟩
  rwa [choquetValue_const h.capacity, choquetValue_const h.capacity, expectedUtility_pure,
    expectedUtility_pure]

/-- Choquet expected utility is affine in mixtures of acts with comonotonic utilities. -/
theorem choquetValue_mix (hv : IsCapacity v) {f g : Act S X}
    (h : Comonotonic (utilityOf u f) (utilityOf u g)) (a : Weight) :
    choquetValue v u (Mix a f g) =
      a.val * choquetValue v u f + (1 - a.val) * choquetValue v u g := by
  rw [choquetValue, utilityOf_mix]
  exact choquet_mix hv.empty h a.2.1 (sub_nonneg.2 a.2.2)

theorem IsChoquetRep.comonotonic_iff (h : IsChoquetRep v u R) (f g : Act S X) :
    ActComonotonic R f g ↔ Comonotonic (utilityOf u f) (utilityOf u g) :=
  actComonotonic_iff h.const_iff f g

theorem IsChoquetRep.comonotonicIndependence (h : IsChoquetRep v u R) :
    ComonotonicIndependence R := by
  intro f g k _ hfk hgk a h0 _
  rw [h.represents, h.represents, choquetValue_mix h.capacity ((h.comonotonic_iff _ _).1 hfk),
    choquetValue_mix h.capacity ((h.comonotonic_iff _ _).1 hgk), add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

/-- A continuous function that is above `c` at `1` and below `c` at `0` is so at interior points
near them. -/
theorem exists_interior_weights {F : ℝ → ℝ} (hF : Continuous F) {c : ℝ} (h1 : c < F 1)
    (h0 : F 0 < c) : ∃ a b : Weight, (0 < a.val ∧ a.val < 1) ∧ (0 < b.val ∧ b.val < 1) ∧
      c < F a.val ∧ F b.val < c := by
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (hF.continuousAt.eventually (lt_mem_nhds h1))
  obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 (hF.continuousAt.eventually (gt_mem_nhds h0))
  have hd1 : 0 < min d 1 := lt_min hd one_pos
  have he1 : 0 < min e 1 := lt_min he one_pos
  have hd2 := min_le_right d 1
  have he2 := min_le_right e 1
  refine ⟨⟨1 - min d 1 / 2, by linarith, by linarith⟩, ⟨min e 1 / 2, by linarith, by linarith⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, hd' ?_, he' ?_⟩
  · dsimp only
    linarith
  · dsimp only
    linarith
  · dsimp only
    linarith
  · dsimp only
    linarith
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left d 1]
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left e 1]

theorem IsChoquetRep.continuity (h : IsChoquetRep v u R) : ActContinuity R := by
  intro f g k hfg hgk
  rw [h.strict_iff] at hfg hgk
  let F : ℝ → ℝ := fun x => choquet v fun s => x * utilityOf u f s + (1 - x) * utilityOf u k s
  have hF : Continuous F := (claim_16_3_continuous h.capacity).comp
    (continuous_pi fun s => by fun_prop)
  have hF1 : F 1 = choquetValue v u f := by
    simp only [F, choquetValue, one_mul, sub_self, zero_mul, add_zero]
  have hF0 : F 0 = choquetValue v u k := by
    simp only [F, choquetValue, zero_mul, sub_zero, one_mul, zero_add]
  have hFa : ∀ a : Weight, F a.val = choquetValue v u (Mix a f k) := fun a => by
    rw [choquetValue, utilityOf_mix]
  rw [← hF1] at hfg
  rw [← hF0] at hgk
  obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_interior_weights hF hfg hgk
  rw [hFa] at h1 h2
  exact ⟨a, b, ha, hb, (h.strict_iff _ _).2 h1, (h.strict_iff _ _).2 h2⟩

/-- **Theorem 8, necessity of the axioms** (Gilboa, p. 215). -/
theorem IsChoquetRep.axioms (h : IsChoquetRep v u R) : SchmeidlerAxioms R := by
  obtain ⟨x, y, hxy⟩ := h.outcomeNontrivial
  exact ⟨h.weakOrder, h.continuity, h.comonotonicIndependence, h.monotonicity, _, _, hxy⟩

/-! ### The axioms are sufficient -/

omit [Fintype S] in
/-- The utility of a nontrivial preference is not constant. -/
theorem nonconstant_of_nontrivial (h : SchmeidlerAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    ∃ x y, u x ≠ u y := by
  by_contra hc
  push Not at hc
  obtain ⟨f, g, hfg⟩ := h.nontrivial
  refine hfg.2 (weak_of_utility_le h.monotonicity hu fun s => le_of_eq ?_)
  have key : ∀ P Q : SimpleLottery X, ExpectedUtility u P = ExpectedUtility u Q := by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · intro P Q
      have : P = Q := by
        ext x
        exact isEmptyElim x
      rw [this]
    · have e : u = fun y => 0 * u y + u x := funext fun y => by rw [hc y x]; ring
      intro P Q
      rw [e, expectedUtility_affine_transform, expectedUtility_affine_transform]
      ring
  exact key _ _

/-- **Theorem 8, sufficiency of the axioms** (Gilboa, p. 215), for a given utility `u` of constant
acts with `u x = 1` and `u y = 0` for some outcomes. -/
theorem exists_capacity_of_normalized (h : SchmeidlerAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {x y : X} (hx : u x = 1) (hy : u y = 0) : ∃ v : Finset S → ℝ, IsChoquetRep v u R := by
  classical
  have hS := h.nontrivial.nonempty
  obtain ⟨I, hI, hIc, hIe⟩ :=
    exists_act_functional h.weakOrder h.continuity h.monotonicity hu
  have hIeq : ∀ {f g : Act S X}, utilityOf u f = utilityOf u g → I f = I g := fun {f g} e =>
    le_antisymm ((hI _ _).1 (weak_of_utility_le h.monotonicity hu fun s => (congrFun e s).le))
      ((hI _ _).1 (weak_of_utility_le h.monotonicity hu fun s => (congrFun e s).ge))
  -- the functional is affine for comonotonic acts
  have hmix1 : ∀ (f k : Act S X) (P : SimpleLottery X), IndiffPart R f (constAct S P) →
      ActComonotonic R f k → ∀ a : Weight, 0 < a.val → a.val < 1 →
        I (Mix a f k) = I (Mix a (constAct S P) k) := by
    intro f k P hP hfk a h0 h1
    have c1 := claim_16_4_const_comonotonic R P f
    have c2 := claim_16_4_const_comonotonic R P k
    exact le_antisymm
      ((hI _ _).1 ((h.comonotonicIndependence _ _ k c1 c2 hfk a h0 h1).1 hP.2))
      ((hI _ _).1 ((h.comonotonicIndependence _ _ k c1.symm hfk c2 a h0 h1).1 hP.1))
  have hswap : ∀ (a : Weight) (f k : Act S X), Mix a f k = Mix (Complement a) k f := mix_swap
  have hIaff : ∀ f k : Act S X, ActComonotonic R f k → ∀ a : Weight, 0 < a.val → a.val < 1 →
      I (Mix a f k) = a.val * I f + (1 - a.val) * I k := by
    intro f k hfk a h0 h1
    obtain ⟨P, hP, hP'⟩ := hIe f
    obtain ⟨Q, hQ, hQ'⟩ := hIe k
    rw [hmix1 f k P hP hfk a h0 h1, hswap, hmix1 k (constAct S P) Q hQ
      (claim_16_4_const_comonotonic R P k).symm (Complement a) (sub_pos.2 h1)
      (sub_lt_self _ h0), ← hswap, mix_constAct, hIc, expectedUtility_affine, hP', hQ']
  -- the functional on functions with values in `[0, 1]`
  let G : (S → ℝ) → Act S X := fun f s =>
    Mix (Set.projIcc 0 1 zero_le_one (f s)) (PureLottery x) (PureLottery y)
  have hG : ∀ f : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) → utilityOf u (G f) = f := by
    intro f hf
    funext s
    simp only [utilityOf, G]
    rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure, hx, hy,
      Set.projIcc_of_mem _ (hf s)]
    ring
  let J : (S → ℝ) → ℝ := fun f => I (G f)
  have hJ0 : J (fun _ => 0) = 0 := by
    have e : utilityOf u (G fun _ => 0) = utilityOf u (constAct S (PureLottery y)) := by
      rw [hG _ fun _ => ⟨le_rfl, zero_le_one⟩]
      funext s
      exact (hy.symm.trans (expectedUtility_pure u y).symm)
    change I (G fun _ => 0) = 0
    rw [hIeq e, hIc, expectedUtility_pure, hy]
  have hJ1 : J (fun _ => 1) = 1 := by
    have e : utilityOf u (G fun _ => 1) = utilityOf u (constAct S (PureLottery x)) := by
      rw [hG _ fun _ => ⟨zero_le_one, le_rfl⟩]
      funext s
      exact (hx.symm.trans (expectedUtility_pure u x).symm)
    change I (G fun _ => 1) = 1
    rw [hIeq e, hIc, expectedUtility_pure, hx]
  have hJmono : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) → (∀ s, f s ≤ g s) → J f ≤ J g := by
    intro f g hf hg hfg
    refine (hI _ _).1 (weak_of_utility_le h.monotonicity hu fun s => ?_)
    rw [hG f hf, hG g hg]
    exact hfg s
  have hconv : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s, a * f s + (1 - a) * g s ∈ Set.Icc (0 : ℝ) 1 := by
    intro f g hf hg a ha s
    have h1 := sub_pos.2 ha.2
    constructor
    · exact add_nonneg (mul_nonneg ha.1.le (hf s).1) (mul_nonneg h1.le (hg s).1)
    · have h2 := mul_le_mul_of_nonneg_left (hf s).2 ha.1.le
      have h3 := mul_le_mul_of_nonneg_left (hg s).2 h1.le
      linarith
  have hJaff : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) → Comonotonic f g → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        J (fun s => a * f s + (1 - a) * g s) = a * J f + (1 - a) * J g := by
    intro f g hf hg hc a ha
    have h1 : ActComonotonic R (G f) (G g) := by
      rw [actComonotonic_iff hu, hG f hf, hG g hg]
      exact hc
    have h2 := hIaff (G f) (G g) h1 ⟨a, ha.1.le, ha.2.le⟩ ha.1 ha.2
    rw [← h2]
    refine hIeq ?_
    rw [hG _ (hconv f g hf hg a ha), utilityOf_mix, hG f hf, hG g hg]
  let v : Finset S → ℝ := fun A => J fun s => if s ∈ A then 1 else 0
  have hind : ∀ (A : Finset S) (s : S), (if s ∈ A then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    intro A s
    split_ifs <;> simp
  have hv : IsCapacity v := by
    refine ⟨by simpa [v] using hJ0, fun A B hAB => hJmono _ _ (hind A) (hind B) fun s => ?_,
      by simpa [v] using hJ1⟩
    by_cases hA : s ∈ A
    · simp [hA, hAB hA]
    · simp only [hA, ↓reduceIte]
      exact (hind B s).1
  have hJv : ∀ f : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) → J f = choquet v f :=
    choquet_of_comonotonic_affine hJ0 hJaff
  -- general acts are shrunk towards the constant act with utility one half
  have hIv : ∀ f, I f = choquetValue v u f := by
    intro f
    obtain ⟨m, M, hmM, hb, -⟩ := exists_bounds (utilityOf u f) (utilityOf u f)
    let K : ℝ := |m| + |M| + 1
    have hK : 1 ≤ K := by
      have := abs_nonneg m
      have := abs_nonneg M
      simp only [K]
      linarith
    have hK0 : 0 < 2 * K := by linarith
    let e : ℝ := 1 / (2 * K)
    have he0 : 0 < e := one_div_pos.2 hK0
    have he1 : e < 1 := (div_lt_one hK0).2 (by linarith)
    have heK : e * (2 * K) = 1 := one_div_mul_cancel hK0.ne'
    let w : Weight := ⟨e, he0.le, he1.le⟩
    let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
    let C : SimpleLottery X := Mix half (PureLottery x) (PureLottery y)
    have hC : ExpectedUtility u C = 1 / 2 := by
      rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure, hx, hy]
      change 1 / 2 * 1 + _ * 0 = (1 / 2 : ℝ)
      ring
    have hr : ∀ s, e * utilityOf u f s + (1 - e) * (1 / 2) ∈ Set.Icc (0 : ℝ) 1 := by
      intro s
      have h1 : utilityOf u f s ≤ K := by
        simp only [K]
        linarith [(hb s).2, le_abs_self M, abs_nonneg m]
      have h2 : -(K - 1) ≤ utilityOf u f s := by
        simp only [K]
        linarith [(hb s).1, neg_abs_le m, abs_nonneg M]
      have h3 := mul_le_mul_of_nonneg_left h1 he0.le
      have h4 := mul_le_mul_of_nonneg_left h2 he0.le
      constructor <;> linarith
    have h1 := hIaff f (constAct S C) (claim_16_4_const_comonotonic R C f).symm w he0 he1
    have h2 : I (Mix w f (constAct S C)) =
        J fun s => e * utilityOf u f s + (1 - e) * (1 / 2) := by
      refine hIeq ?_
      rw [hG _ hr, utilityOf_mix]
      funext s
      change e * _ + (1 - e) * ExpectedUtility u C = _
      rw [hC]
    rw [h2, hJv _ hr, choquet_affine hv.empty hv.univ _ he0.le, hIc, hC] at h1
    exact (mul_left_cancel₀ he0.ne' (add_right_cancel h1)).symm
  exact ⟨v, hv, ⟨x, y, by rw [hx, hy]; exact one_ne_zero⟩, fun f g => by
    rw [hI, hIv, hIv]⟩

/-- **Theorem 8, Schmeidler** (Gilboa, p. 215): a preference over acts satisfies AA1, AA2,
Comonotonic Independence, AA4 and AA5 if and only if there are a capacity `v` on `S` and a
non-constant `u : X → ℝ` such that `f ≽ g` iff the Choquet integral of `E_{f(s)} u` is at least
the one of `E_{g(s)} u`. -/
theorem theorem_8 : SchmeidlerAxioms R ↔ ∃ (v : Finset S → ℝ) (u : X → ℝ), IsChoquetRep v u R := by
  refine ⟨fun h => ?_, fun ⟨v, u, h⟩ => h.axioms⟩
  obtain ⟨w, hw⟩ := claim_16_4_constant_acts h.weakOrder h.continuity h.comonotonicIndependence
  have hw' : ∀ P Q, R (constAct S P) (constAct S Q) ↔
      ExpectedUtility w Q ≤ ExpectedUtility w P := hw
  obtain ⟨x, y, hxy⟩ := exists_better_outcome (nonconstant_of_nontrivial h hw')
  have hd := sub_pos.2 hxy
  let u : X → ℝ := fun z => 1 / (w x - w y) * w z + -(w y / (w x - w y))
  have hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔
      ExpectedUtility u Q ≤ ExpectedUtility u P := by
    intro P Q
    rw [hw', expectedUtility_affine_transform, expectedUtility_affine_transform,
      add_le_add_iff_right, mul_le_mul_iff_right₀ (one_div_pos.2 hd)]
  obtain ⟨v, hv⟩ := exists_capacity_of_normalized h hu (x := x) (y := y)
    (by simp only [u]; field_simp; ring) (by simp only [u]; field_simp; ring)
  exact ⟨v, u, hv⟩

/-! ### Uniqueness -/

/-- **Theorem 8, uniqueness** (Gilboa, p. 215): `v` is unique, and `u` is unique up to positive
affine transformations; every such transformation is again a representation. -/
theorem theorem_8_unique (h : IsChoquetRep v u R) (v' : Finset S → ℝ) (u' : X → ℝ) :
    IsChoquetRep v' u' R ↔ v' = v ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  classical
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u) (V := u') h.const_iff h'.const_iff
    refine ⟨funext fun A => ?_, a, ha, b, hab⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    have hd := sub_pos.2 hxy
    have hxy' : u' y < u' x := by
      rw [hab, hab, add_lt_add_iff_right]
      exact mul_lt_mul_of_pos_left hxy ha
    -- the bet on `A` is indifferent to the lottery that pays `x` with probability `v A`
    let P : SimpleLottery X := Mix ⟨v A, h.capacity.mem_Icc A⟩ (PureLottery x) (PureLottery y)
    have hP : ∀ w : X → ℝ, ExpectedUtility w P = w y + (w x - w y) * v A := fun w => by
      rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
      change v A * w x + (1 - v A) * w y = _
      ring
    have e1 : choquetValue v u (betAct x y A) = choquetValue v u (constAct S P) := by
      rw [choquetValue_betAct h.capacity hxy.le, choquetValue_const h.capacity, hP]
    have e2 : choquetValue v' u' (betAct x y A) = choquetValue v' u' (constAct S P) :=
      le_antisymm ((h'.represents _ _).1 ((h.represents _ _).2 e1.le))
        ((h'.represents _ _).1 ((h.represents _ _).2 e1.ge))
    rw [choquetValue_betAct h'.capacity hxy'.le, choquetValue_const h'.capacity, hP] at e2
    exact mul_left_cancel₀ (sub_pos.2 hxy').ne' (add_left_cancel e2)
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    refine ⟨h.capacity, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
      fun f g => ?_⟩
    rw [h.represents, choquetValue_affine h.capacity ha.le, choquetValue_affine h.capacity ha.le,
      add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-! ### Variants and remarks -/

/-- **AA5 as printed** (Gilboa, p. 205): in Theorem 8 the non-triviality axiom may ask for two
outcomes instead of two acts. -/
theorem theorem_8_outcomes :
    (ActWeakOrder R ∧ ActContinuity R ∧ ComonotonicIndependence R ∧ ActMonotonicity R ∧
      OutcomeNontrivial R) ↔ ∃ (v : Finset S → ℝ) (u : X → ℝ), IsChoquetRep v u R := by
  constructor
  · rintro ⟨h1, h2, h3, h4, x, y, h5⟩
    exact theorem_8.1 ⟨h1, h2, h3, h4, _, _, h5⟩
  · rintro ⟨v, u, h⟩
    exact ⟨h.weakOrder, h.continuity, h.comonotonicIndependence, h.monotonicity,
      h.outcomeNontrivial⟩

/-- **The representation on a cone** (Gilboa, p. 216): between acts whose utilities are
non-increasing along the same permutation `π`, the preference is expected utility with the
probability vector `p_π`; all these vectors come from the single capacity `v`. -/
theorem claim_16_4_cone_representation (h : IsChoquetRep v u R) (π : Fin (Fintype.card S) ≃ S) :
    IsProbVector (greedy v π) ∧
    (∀ j ≤ Fintype.card S, probSet (greedy v π) (ahead π j) = v (ahead π j)) ∧
    ∀ f g : Act S X, IsDecreasingPerm π (utilityOf u f) → IsDecreasingPerm π (utilityOf u g) →
      (R f g ↔ ∑ s, greedy v π s * utilityOf u g s ≤ ∑ s, greedy v π s * utilityOf u f s) := by
  refine ⟨(claim_16_3_perm_prob h.capacity π).1, (claim_16_3_perm_prob h.capacity π).2,
    fun f g hf hg => ?_⟩
  rw [h.represents, choquetValue, choquetValue, choquet_eq_greedy h.capacity.empty hf,
    choquet_eq_greedy h.capacity.empty hg]

/-- **An instance**: every capacity and every non-constant utility define a preference that
satisfies the axioms of Theorem 8. -/
theorem theorem_8_instance (hv : IsCapacity v) (hu : ∃ x y, u x ≠ u y) :
    IsChoquetRep v u (fun f g : Act S X => choquetValue v u g ≤ choquetValue v u f) ∧
    SchmeidlerAxioms (fun f g : Act S X => choquetValue v u g ≤ choquetValue v u f) := by
  have h : IsChoquetRep v u fun f g : Act S X => choquetValue v u g ≤ choquetValue v u f :=
    ⟨hv, hu, fun _ _ => Iff.rfl⟩
  exact ⟨h, h.axioms⟩

end Gilboa.ChoquetUtility
