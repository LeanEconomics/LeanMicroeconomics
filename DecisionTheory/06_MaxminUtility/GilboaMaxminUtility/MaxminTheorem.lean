/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.CertaintyEquivalents
import GilboaMaxminUtility.MaxminAxioms
import GilboaMaxminUtility.SuperlinearFunctionals

/-!
# Theorem 9: maxmin expected utility

Gilboa, *Theory of Decision under Uncertainty*, Section 18.3 (p. 229): the theorem of Gilboa and
Schmeidler (1989), with the uniqueness of the set of priors and of the utility. The book cites
the proof; here it is complete.

* By C-Independence the constant acts satisfy the vNM axioms, which gives `u`.
* Certainty equivalents give a functional `I` on acts. By C-Independence it only depends on the
  utility vector and extends to a functional `J` on all functions on `S` that is positively
  homogeneous and additive for constants.
* Uncertainty Aversion for `a = 1/2` makes `J` superadditive, so `J` is a minimal expected value
  (`SuperlinearFunctionals`). This also proves footnote 124.
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

variable {S X : Type*} {R : Act S X → Act S X → Prop} {u : X → ℝ}

/-! ### Preparations -/

/-- The theorem of von Neumann and Morgenstern (Theorem 3 of the book) with the axioms in the form
of AA1, AA2 and AA3, from the Kreps project. -/
theorem exists_lottery_index {r : SimpleLottery X → SimpleLottery X → Prop} (h1 : IsPreference r)
    (h2 : ∀ P Q T, StrictPart r P Q → StrictPart r Q T → ∃ a b : Weight,
      (0 < a.val ∧ a.val < 1) ∧ (0 < b.val ∧ b.val < 1) ∧
        StrictPart r (Mix a P T) Q ∧ StrictPart r Q (Mix b P T))
    (h3 : ∀ (P Q T : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
      (r P Q ↔ r (Mix a P T) (Mix a Q T))) :
    ∃ u : X → ℝ, ∀ P Q : SimpleLottery X, r P Q ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  have hr : Rational r := ⟨fun P Q => h1.complete _ _, fun P Q T => h1.trans _ _ _⟩
  have h4 := (proposition_5_11 hr).2 ⟨fun P Q hPQ a h0 ha T =>
    ⟨(h3 P Q T a h0 ha).1 hPQ.1, fun hn => hPQ.2 ((h3 Q P T a h0 ha).2 hn)⟩, h2⟩
  exact proposition_5_3.1 ⟨hr, h4.1, h4.2⟩

/-- Under AA1, AA2 and C-Independence constant acts are ranked by expected utility. -/
theorem exists_constant_utility (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : CIndependence R) : ∃ u : X → ℝ, ∀ P Q : SimpleLottery X,
      R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  refine exists_lottery_index (r := fun P Q => R (constAct S P) (constAct S Q))
    ⟨fun P Q => h1.complete _ _, fun P Q T => h1.trans _ _ _⟩ (fun P Q T hPQ hQT => ?_)
    fun P Q T a h0 ha => ?_
  · obtain ⟨a, b, ha, hb, h5, h6⟩ := h2 (constAct S P) (constAct S Q) (constAct S T) hPQ hQT
    rw [mix_constAct] at h5 h6
    exact ⟨a, b, ha, hb, h5, h6⟩
  · rw [← mix_constAct, ← mix_constAct]
    exact h3 _ _ T a h0 ha

/-- If some act is not weakly better than another one, the utility of constant acts is not
constant. -/
theorem nonconstant_of_not_weak (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {f g : Act S X} (hfg : ¬ R f g) : ∃ x y, u x ≠ u y := by
  by_contra hc
  push Not at hc
  refine hfg (weak_of_utility_le h4 hu fun s => le_of_eq ?_)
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

/-- Lotteries with prescribed expected utility between two outcomes. The number `t` with
`|t| ≤ M` is mapped to the utility `(u x - u y) / (2 M) * t + (u x + u y) / 2`. -/
theorem exists_lottery_utility (u : X → ℝ) (x y : X) {M t : ℝ} (hM : 0 < M) (ht : |t| ≤ M) :
    ∃ P : SimpleLottery X,
      ExpectedUtility u P = (u x - u y) / (2 * M) * t + (u x + u y) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have h3 : -1 ≤ t / M := by rw [le_div_iff₀ hM]; linarith
  have h4 : t / M ≤ 1 := by rw [div_le_iff₀ hM]; linarith
  refine ⟨Mix ⟨1 / 2 + t / M / 2, by linarith, by linarith⟩ (PureLottery x) (PureLottery y), ?_⟩
  rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
  field_simp
  ring

/-- **Acts with prescribed utility up to scale**: for every function `φ` on a finite set and every
bound `M` of `|φ|`, some act has the utility vector `k φ + c` with `k = (u x - u y) / (2 M)` and
`c = (u x + u y) / 2`. -/
theorem exists_act_utility (u : X → ℝ) (x y : X) {M : ℝ} (hM : 0 < M) {φ : S → ℝ}
    (hφ : ∀ s, |φ s| ≤ M) : ∃ f : Act S X, ∀ s,
      utilityOf u f s = (u x - u y) / (2 * M) * φ s + (u x + u y) / 2 := by
  choose f hf using fun s => exists_lottery_utility u x y hM (hφ s)
  exact ⟨f, hf⟩

/-- A common bound of the absolute values of two functions and a number. -/
theorem exists_common_bound [Finite S] (φ ψ : S → ℝ) (b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ (∀ s, |φ s| ≤ M) ∧ (∀ s, |ψ s| ≤ M) ∧ |b| ≤ M := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun s => |φ s|).bddAbove
  obtain ⟨n, hn⟩ := (Set.finite_range fun s => |ψ s|).bddAbove
  refine ⟨max (max m n) (|b| + 1), lt_max_of_lt_right (by positivity), fun s => ?_, fun s => ?_,
    le_max_of_le_right (by linarith)⟩
  · exact le_max_of_le_left (le_max_of_le_left (hm ⟨s, rfl⟩))
  · exact le_max_of_le_left (le_max_of_le_right (hn ⟨s, rfl⟩))

/-! ### The functional on utility vectors -/

/-- **The functional on utility vectors**: under AA1, AA2, AA4, C-Independence and Uncertainty
Aversion for `a = 1/2`, a preference with expected utility `u` on constant acts is represented by
a normalized superlinear functional of the utility vector. -/
theorem exists_superlinear [Finite S] (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : CIndependence R) (h4 : ActMonotonicity R) (h6 : HalfUncertaintyAversion R) [Nonempty S]
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {x y : X} (hxy : u y < u x) : ∃ J : (S → ℝ) → ℝ, IsSuperlinear J ∧
      ∀ f g, R f g ↔ J (utilityOf u g) ≤ J (utilityOf u f) := by
  classical
  obtain ⟨I, hI, hIc, hIe⟩ := exists_act_functional h1 h2 h4 hu
  have hd : 0 < u x - u y := sub_pos.2 hxy
  let c : ℝ := (u x + u y) / 2
  have hImono : ∀ {f g : Act S X}, (∀ s, utilityOf u f s ≤ utilityOf u g s) → I f ≤ I g :=
    fun {f g} e => (hI _ _).1 (weak_of_utility_le h4 hu e)
  -- mixtures with constant acts
  have hmix : ∀ (f : Act S X) (P : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
      I (Mix a f (constAct S P)) = a.val * I f + (1 - a.val) * ExpectedUtility u P := by
    intro f P a h0 ha
    obtain ⟨Q, hQ, hQ'⟩ := hIe f
    have e : I (Mix a f (constAct S P)) = I (Mix a (constAct S Q) (constAct S P)) :=
      le_antisymm ((hI _ _).1 ((h3 _ _ P a h0 ha).1 hQ.2)) ((hI _ _).1 ((h3 _ _ P a h0 ha).1 hQ.1))
    rw [e, mix_constAct, hIc, expectedUtility_affine, hQ']
  obtain ⟨P₀, hP₀⟩ : ∃ P : SimpleLottery X, ExpectedUtility u P = c := by
    obtain ⟨P, hP⟩ := exists_lottery_utility u x y (M := 1) (t := 0) one_pos (by simp)
    exact ⟨P, by rw [hP]; ring⟩
  -- the value of an act with utility vector `k φ + c` is affine in `k`
  have hscale : ∀ (φ : S → ℝ) (f g : Act S X) (k l : ℝ), 0 < k → k < l →
      (∀ s, utilityOf u f s = k * φ s + c) → (∀ s, utilityOf u g s = l * φ s + c) →
      I f = k / l * I g + (1 - k / l) * c := by
    intro φ f g k l hk hkl hf hg
    have hl : 0 < l := hk.trans hkl
    have h0 : 0 < k / l := div_pos hk hl
    have h1' : k / l < 1 := (div_lt_one hl).2 hkl
    have e := hmix g P₀ ⟨k / l, h0.le, h1'.le⟩ h0 h1'
    rw [hP₀] at e
    rw [← e]
    have e' : ∀ s, utilityOf u f s =
        utilityOf u (Mix ⟨k / l, h0.le, h1'.le⟩ g (constAct S P₀)) s := fun s => by
      rw [utilityOf_mix, hf]
      change _ = k / l * utilityOf u g s + (1 - k / l) * ExpectedUtility u P₀
      rw [hg, hP₀]
      field_simp
      ring
    exact le_antisymm (hImono fun s => (e' s).le) (hImono fun s => (e' s).ge)
  have hscale' : ∀ (φ : S → ℝ) (f g : Act S X) (k l : ℝ), 0 < k → 0 < l →
      (∀ s, utilityOf u f s = k * φ s + c) → (∀ s, utilityOf u g s = l * φ s + c) →
      (I f - c) / k = (I g - c) / l := by
    intro φ f g k l hk hl hf hg
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · rw [hscale φ f g k l hk hkl hf hg]
      field_simp
      ring
    · have e : ∀ s, utilityOf u f s = utilityOf u g s := fun s => by rw [hf, hg]
      rw [le_antisymm (hImono fun s => (e s).le) (hImono fun s => (e s).ge)]
    · rw [hscale φ g f l k hl hkl hg hf]
      field_simp
      ring
  have hact : ∀ (φ : S → ℝ) (M : ℝ), 0 < M → (∀ s, |φ s| ≤ M) → ∃ f : Act S X, ∀ s,
      utilityOf u f s = (u x - u y) / (2 * M) * φ s + c :=
    fun φ M hM hφ => exists_act_utility u x y hM hφ
  have hk : ∀ {M : ℝ}, 0 < M → 0 < (u x - u y) / (2 * M) := fun hM => by positivity
  have hex : ∀ φ : S → ℝ, ∃ (k : ℝ) (f : Act S X), 0 < k ∧ ∀ s,
      utilityOf u f s = k * φ s + c := fun φ => by
    obtain ⟨M, hM, h, -⟩ := exists_common_bound φ φ 0
    obtain ⟨f, hf⟩ := hact φ M hM h
    exact ⟨_, f, hk hM, hf⟩
  choose K F hK hF using hex
  let J : (S → ℝ) → ℝ := fun φ => (I (F φ) - c) / K φ
  have hJ : ∀ (φ : S → ℝ) (f : Act S X) (k : ℝ), 0 < k →
      (∀ s, utilityOf u f s = k * φ s + c) → I f = k * J φ + c := by
    intro φ f k hk0 hf
    have := hscale' φ f (F φ) k (K φ) hk0 (hK φ) hf (hF φ)
    simp only [J]
    rw [← this]
    field_simp
    ring
  -- properties of the functional
  have hJmono : ∀ φ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → J φ ≤ J ψ := by
    intro φ ψ h
    obtain ⟨M, hM, hφ, hψ, -⟩ := exists_common_bound φ ψ 0
    obtain ⟨f, hf⟩ := hact φ M hM hφ
    obtain ⟨g, hg⟩ := hact ψ M hM hψ
    have h5 : I f ≤ I g := hImono fun s => by
      rw [hf, hg]
      exact add_le_add (mul_le_mul_of_nonneg_left (h s) (hk hM).le) le_rfl
    rw [hJ φ f _ (hk hM) hf, hJ ψ g _ (hk hM) hg, add_le_add_iff_right] at h5
    exact (mul_le_mul_iff_right₀ (hk hM)).1 h5
  have hJsmul : ∀ (a : ℝ) (φ : S → ℝ), 0 < a → J (a • φ) = a * J φ := by
    intro a φ ha
    have h5 := hJ (a • φ) (F (a • φ)) _ (hK _) (hF _)
    have h6 := hJ φ (F (a • φ)) (K (a • φ) * a) (mul_pos (hK _) ha) fun s => by
      rw [hF, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h5, mul_assoc] at h6
    exact mul_left_cancel₀ (hK _).ne' (add_right_cancel h6)
  have hJconst : ∀ (φ : S → ℝ) (b : ℝ), J (fun s => φ s + b) = J φ + b := by
    intro φ b
    obtain ⟨M, hM, hφ, -, hb⟩ := exists_common_bound φ φ b
    obtain ⟨f, hf⟩ := hact φ M hM hφ
    obtain ⟨P, hP⟩ := exists_lottery_utility u x y hM hb
    have h5 := hmix f P halfWeight halfWeight_pos.1 halfWeight_pos.2
    have h7 := hk hM
    rw [hP, hJ φ f _ h7 hf, hJ (fun s => φ s + b) (Mix halfWeight f (constAct S P))
      ((u x - u y) / (2 * M) / 2) (by linarith) fun s => by
        rw [utilityOf_mix]
        change 1 / 2 * utilityOf u f s + (1 - 1 / 2) * ExpectedUtility u P = _
        rw [hf, hP]
        simp only [c]
        ring] at h5
    change _ = 1 / 2 * _ + (1 - 1 / 2) * _ at h5
    have h8 : (u x - u y) / (2 * M) * J (fun s => φ s + b) =
        (u x - u y) / (2 * M) * (J φ + b) := by
      simp only [c] at h5
      linarith
    exact mul_left_cancel₀ h7.ne' h8
  have hJ0 : J 0 = 0 := by
    have h5 := hJ 0 (constAct S P₀) 1 one_pos fun s => by
      rw [Pi.zero_apply, mul_zero, zero_add]
      exact hP₀
    rw [hIc, hP₀] at h5
    linarith
  have hJc : ∀ b : ℝ, J (fun _ => b) = b := fun b => by
    have h5 := hJconst 0 b
    simpa [hJ0] using h5
  have hJhalf : ∀ φ ψ : S → ℝ, J φ = J ψ → J φ ≤ J fun s => (φ s + ψ s) / 2 := by
    intro φ ψ h
    obtain ⟨M, hM, hφ, hψ, -⟩ := exists_common_bound φ ψ 0
    obtain ⟨f, hf⟩ := hact φ M hM hφ
    obtain ⟨g, hg⟩ := hact ψ M hM hψ
    have e : I f = I g := by rw [hJ φ f _ (hk hM) hf, hJ ψ g _ (hk hM) hg, h]
    have h5 := (hI _ _).1 (h6 f g ⟨(hI _ _).2 e.ge, (hI _ _).2 e.le⟩)
    rw [hJ φ f _ (hk hM) hf, hJ (fun s => (φ s + ψ s) / 2) (Mix halfWeight f g) _ (hk hM)
      fun s => by
        rw [utilityOf_mix]
        change 1 / 2 * utilityOf u f s + (1 - 1 / 2) * utilityOf u g s = _
        rw [hf, hg]
        ring, add_le_add_iff_right] at h5
    exact (mul_le_mul_iff_right₀ (hk hM)).1 h5
  have hJadd : ∀ φ ψ : S → ℝ, J φ + J ψ ≤ J (φ + ψ) := by
    intro φ ψ
    have h5 := hJhalf φ (fun s => ψ s + (J φ - J ψ)) (by rw [hJconst]; ring)
    have e : (fun s => (φ s + (ψ s + (J φ - J ψ))) / 2) =
        fun s => ((1 / 2 : ℝ) • (φ + ψ)) s + (J φ - J ψ) / 2 := by
      funext s
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [e, hJconst, hJsmul _ _ (by norm_num)] at h5
    linarith
  refine ⟨J, ⟨hJmono, hJsmul, hJadd, hJc 1, hJc (-1)⟩, fun f g => ?_⟩
  have hIJ : ∀ f, I f = J (utilityOf u f) := fun f => by
    have h5 := hJ (fun s => utilityOf u f s + -c) f 1 one_pos fun s => by ring
    rw [h5, hJconst]
    ring
  rw [hI, hIJ, hIJ]

/-! ### Theorem 9 -/

variable [Fintype S]

/-- The sufficiency part of Theorem 9 for a given utility of constant acts, with Uncertainty
Aversion for `a = 1/2` only. -/
theorem exists_priors_of_axioms (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : CIndependence R) (h4 : ActMonotonicity R) (h5 : ActNontrivial R)
    (h6 : HalfUncertaintyAversion R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    ∃ C : Set (S → ℝ), IsMaxminRep C u R := by
  have hS := h5.nonempty
  obtain ⟨f, g, hfg⟩ := h5
  have hn := nonconstant_of_not_weak h4 hu hfg.2
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hn
  obtain ⟨J, hJ, hR⟩ := exists_superlinear h1 h2 h3 h4 h6 hu hxy
  obtain ⟨c1, c2, c3⟩ := hJ.eq_minExp
  exact ⟨_, c1, c2, hn, fun f g => by rw [hR, c3, c3]; rfl⟩

/-- **Theorem 9, Gilboa and Schmeidler** (Gilboa, p. 229): a preference over acts satisfies AA1,
AA2, C-Independence, AA4, AA5 and Uncertainty Aversion if and only if there are a (nonempty)
closed convex set `C` of probabilities on `S` and a non-constant `u : X → ℝ` such that `f ≽ g` iff
`min_{p ∈ C} ∫ E_{f(s)} u dp ≥ min_{p ∈ C} ∫ E_{g(s)} u dp`. -/
theorem theorem_9 : MaxminAxioms R ↔ ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsMaxminRep C u R := by
  refine ⟨fun h => ?_, fun ⟨C, u, h⟩ => h.axioms⟩
  obtain ⟨u, hu⟩ := exists_constant_utility h.weakOrder h.continuity h.cIndependence
  obtain ⟨C, hC⟩ := exists_priors_of_axioms h.weakOrder h.continuity h.cIndependence
    h.monotonicity h.nontrivial h.uncertaintyAversion.half hu
  exact ⟨C, u, hC⟩

omit [Fintype S] in
/-- **Footnote 124** (Gilboa, p. 229): in Theorem 9 it is enough to require Uncertainty Aversion
for `a = 1/2`. -/
theorem footnote_124 [Finite S] (h1 : ActWeakOrder R) (h2 : ActContinuity R) (h3 : CIndependence R)
    (h4 : ActMonotonicity R) (h5 : ActNontrivial R) :
    HalfUncertaintyAversion R ↔ UncertaintyAversion R := by
  have := Fintype.ofFinite S
  refine ⟨fun h6 => ?_, UncertaintyAversion.half⟩
  obtain ⟨u, hu⟩ := exists_constant_utility h1 h2 h3
  obtain ⟨C, hC⟩ := exists_priors_of_axioms h1 h2 h3 h4 h5 h6 hu
  exact hC.axioms.uncertaintyAversion

/-- Theorem 9 with AA5 read with outcomes, as it is printed on p. 205. -/
theorem theorem_9_outcomes : (ActWeakOrder R ∧ ActContinuity R ∧ CIndependence R ∧
    ActMonotonicity R ∧ OutcomeNontrivial R ∧ UncertaintyAversion R) ↔
      ∃ (C : Set (S → ℝ)) (u : X → ℝ), IsMaxminRep C u R := by
  constructor
  · rintro ⟨h1, h2, h3, h4, ⟨x, y, h5⟩, h6⟩
    exact theorem_9.1 ⟨h1, h2, h3, h4, ⟨_, _, h5⟩, h6⟩
  · rintro ⟨C, u, h⟩
    have h' := h.axioms
    exact ⟨h'.weakOrder, h'.continuity, h'.cIndependence, h'.monotonicity, h.outcomeNontrivial,
      h'.uncertaintyAversion⟩

/-! ### Uniqueness -/

omit [Fintype S] in
/-- Two functionals on functions that are compatible with positive affine transformations agree if
they agree on the utility vectors of acts. -/
theorem eq_of_eq_on_acts [Finite S] {V W : (S → ℝ) → ℝ} (hu : ∃ x y, u x ≠ u y)
    (hV : ∀ (φ : S → ℝ) (a b : ℝ), 0 < a → V (fun s => a * φ s + b) = a * V φ + b)
    (hW : ∀ (φ : S → ℝ) (a b : ℝ), 0 < a → W (fun s => a * φ s + b) = a * W φ + b)
    (h : ∀ f : Act S X, V (utilityOf u f) = W (utilityOf u f)) (φ : S → ℝ) : V φ = W φ := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome hu
  obtain ⟨M, hM, hφ, -⟩ := exists_common_bound φ φ 0
  obtain ⟨f, hf⟩ := exists_act_utility u x y hM hφ
  have hk : 0 < (u x - u y) / (2 * M) := div_pos (sub_pos.2 hxy) (by linarith)
  have h1 := h f
  rw [show utilityOf u f = _ from funext hf, hV _ _ _ hk, hW _ _ _ hk] at h1
  exact mul_left_cancel₀ hk.ne' (add_right_cancel h1)

/-- Two representations with the same utility have the same set of priors. -/
theorem IsMaxminRep.priors_unique {C D : Set (S → ℝ)} (h : IsMaxminRep C u R)
    (h' : IsMaxminRep D u R) : D = C := by
  refine eq_of_minExp_eq h'.priors h'.convex h.priors h.convex
    (eq_of_eq_on_acts h.nonconstant (fun φ a b ha => minExp_affine h'.priors φ ha.le b)
      (fun φ a b ha => minExp_affine h.priors φ ha.le b) fun f => ?_)
  have ha := h.axioms
  have hS := ha.nontrivial.nonempty
  obtain ⟨P, hP⟩ := exists_certainty_equivalent ha.weakOrder ha.continuity ha.monotonicity
    h.const_iff f
  have e1 := (h.indiff_iff _ _).1 hP
  have e2 := (h'.indiff_iff _ _).1 hP
  rw [maxminValue_const h.priors] at e1
  rw [maxminValue_const h'.priors] at e2
  exact e2.trans e1.symm

/-- A positive affine transformation of the utility gives a representation of the same
preference. -/
theorem IsMaxminRep.affine {C : Set (S → ℝ)} (h : IsMaxminRep C u R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsMaxminRep C (fun x => a * u x + b) R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨h.priors, h.convex, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
    fun f g => ?_⟩
  rw [h.represents, maxminValue_affine h.priors ha.le, maxminValue_affine h.priors ha.le,
    add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Theorem 9, uniqueness** (Gilboa, p. 229): the closed convex set `C` is unique, and `u` is
unique up to positive affine transformations; every such transformation is again a
representation. -/
theorem theorem_9_unique {C : Set (S → ℝ)} (h : IsMaxminRep C u R) (C' : Set (S → ℝ))
    (u' : X → ℝ) : IsMaxminRep C' u' R ↔
      C' = C ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u) (V := u') h.const_iff h'.const_iff
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact ⟨(h.affine ha b).priors_unique h', a, ha, b, hab⟩
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    exact h.affine ha b

end Gilboa.MaxminUtility
