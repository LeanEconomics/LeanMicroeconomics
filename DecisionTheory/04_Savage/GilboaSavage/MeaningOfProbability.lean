/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.StateDependent
import GilboaSavage.SavageTheorem

/-!
# What the probability of Savage's theorem measures

Gilboa, Section 13.2.4, pp. 183-185: the probability is unique relative to a utility that does not
depend on the state, so it need not be the belief of the decision maker.

* `tilt μ D a b` multiplies a probability by `a` on the event `D` and by `b` off it.
* `claim_13_2_jones`: the preferences of Mr. Jones satisfy P1-P7. His belief that his wife dies is
  one half, but the unique probability of Savage's theorem gives one third.
* `claim_13_2_uniqueness_lost`: for every relation as in Savage's theorem and every event `D` of
  probability in `(0, 1)`, any number in `(0, 1)` is the probability of `D` in some representation
  with a state-dependent utility.
* `claim_13_2_casualties`: with outcomes of which some have a state-dependent and some a
  state-independent value, P4 fails.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- The probability `μ` multiplied by `a` on `D` and by `b` off `D`. -/
def tilt (μ : Set S → ℝ) (D : Set S) (a b : ℝ) (A : Set S) : ℝ := a * μ (A ∩ D) + b * μ (A ∩ Dᶜ)

theorem tilt_isFiniteProb (h : IsFiniteProb Set.univ μ) {D : Set S} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * μ D + b * μ Dᶜ = 1) : IsFiniteProb Set.univ (tilt μ D a b) := by
  refine ⟨fun A _ => add_nonneg (mul_nonneg ha (prob_nonneg h _)) (mul_nonneg hb (prob_nonneg h _)),
    fun A _ B _ hd => ?_, ?_⟩
  · unfold tilt
    rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right,
      prob_add h (hd.mono Set.inter_subset_left Set.inter_subset_left),
      prob_add h (hd.mono Set.inter_subset_left Set.inter_subset_left)]
    ring
  · unfold tilt
    rw [Set.univ_inter, Set.univ_inter, hab]

theorem tilt_isNonAtomic (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) {D : Set S}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * μ D + b * μ Dᶜ = 1) :
    IsNonAtomic Set.univ (tilt μ D a b) := by
  refine (nonAtomic_iff_smallPartitions (tilt_isFiniteProb h ha hb hab) isSigmaAlgebra_univ).2 ?_
  intro ε hε
  obtain ⟨n, P, hP1, hP, hs⟩ := hn.smallPartitions h isSetAlgebra_univ (ε / (a + b + 1))
    (by positivity)
  refine ⟨n, P, hP1, hP, fun i => ?_⟩
  have h1 := (lt_div_iff₀ (by positivity)).1 (hs i)
  have h2 := mul_le_mul_of_nonneg_left (prob_mono h (Set.inter_subset_left (s := P i) (t := D))) ha
  have h3 := mul_le_mul_of_nonneg_left (prob_mono h (Set.inter_subset_left (s := P i) (t := Dᶜ))) hb
  have h4 := prob_nonneg h (P i)
  unfold tilt
  nlinarith

theorem tilt_event (h : IsFiniteProb Set.univ μ) (D : Set S) (a b : ℝ) :
    tilt μ D a b D = a * μ D := by
  unfold tilt
  rw [Set.inter_self, Set.inter_compl_self, prob_empty h, mul_zero, add_zero]

/-- The integral for the tilted probability. -/
theorem faIntegral_tilt (h : IsFiniteProb Set.univ μ) {D : Set S} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * μ D + b * μ Dᶜ = 1) {k : S → ℝ} (hk : IsBoundedFn k) :
    faIntegral (tilt μ D a b) k = a * evInt μ k D + b * evInt μ k Dᶜ := by
  have h' := tilt_isFiniteProb h ha hb hab
  rw [← evInt_compl h' hk D, evInt_scale h h' (c := b) (fun B hB => ?_) hk,
    evInt_scale h h' (c := a) (fun B hB => ?_) hk, add_comm]
  · unfold tilt
    have e : B ∩ Dᶜ = ∅ := Set.eq_empty_of_forall_notMem fun s hs => hs.2 (hB hs.1)
    rw [Set.inter_eq_self_of_subset_left hB, e, prob_empty h, mul_zero, add_zero]
  · unfold tilt
    have e : B ∩ D = ∅ := Set.eq_empty_of_forall_notMem fun s hs => hB hs.1 hs.2
    rw [Set.inter_eq_self_of_subset_left hB, e, prob_empty h, mul_zero, zero_add]

/-! ### Mr. Jones -/

/-- The utility of money for Mr. Jones: half of it if his wife dies, the event `D`. -/
noncomputable def jonesUtility (D : Set S) (x : ℝ) (s : S) : ℝ := by
  classical exact if s ∈ D then x / 2 else x

theorem jonesUtility_mem {D : Set S} {s : S} (hs : s ∈ D) (x : ℝ) : jonesUtility D x s = x / 2 := by
  simp [jonesUtility, hs]

theorem jonesUtility_notMem {D : Set S} {s : S} (hs : s ∉ D) (x : ℝ) : jonesUtility D x s = x := by
  simp [jonesUtility, hs]

/-- **Mr. Jones satisfies all axioms** (Gilboa, pp. 184-185): let his belief `μ` be non-atomic with
probability one half for the death of his wife, `D`, and let him maximise his state-dependent
expected utility of the amounts between 0 and 3000 dollars. His preferences satisfy P1-P7. There is
exactly one probability that represents them with a utility that does not depend on the state, and
it gives `D` the probability one third. -/
theorem claim_13_2_jones (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) {D : Set S}
    (hD : μ D = 1 / 2) {r : (S → Set.Icc (0 : ℝ) 3000) → (S → Set.Icc (0 : ℝ) 3000) → Prop}
    (hr : ∀ f g, r f g ↔ faIntegral μ (fun s => jonesUtility D (g s) s) ≤
      faIntegral μ fun s => jonesUtility D (f s) s) :
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r ∧ AxiomP7 r) ∧
      ∃ ν : Set S → ℝ, IsFiniteProb Set.univ ν ∧
        RepresentsEU ν (fun x : Set.Icc (0 : ℝ) 3000 => (x : ℝ)) r ∧
        ν D = 1 / 3 ∧ ∀ (ν' : Set S → ℝ) (v : Set.Icc (0 : ℝ) 3000 → ℝ),
          IsFiniteProb Set.univ ν' → RepresentsEU ν' v r → ν' = ν := by
  have hDc : μ Dᶜ = 1 / 2 := by rw [prob_compl h, hD]; norm_num
  have hab : (2 / 3 : ℝ) * μ D + 4 / 3 * μ Dᶜ = 1 := by rw [hD, hDc]; norm_num
  have ha : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hb : (0 : ℝ) ≤ 4 / 3 := by norm_num
  have hbd : IsBoundedFn fun x : Set.Icc (0 : ℝ) 3000 => (x : ℝ) :=
    ⟨3000, fun x => abs_le.2 ⟨by linarith [x.2.1], x.2.2⟩⟩
  have key : ∀ f : S → Set.Icc (0 : ℝ) 3000, faIntegral μ (fun s => jonesUtility D (f s) s) =
      3 / 4 * faIntegral (tilt μ D (2 / 3) (4 / 3)) fun s => (f s : ℝ) := by
    intro f
    have hf := bounded_act hbd f
    have hj : IsBoundedFn fun s => jonesUtility D (f s) s := by
      refine ⟨3000, fun s => ?_⟩
      change |jonesUtility D (f s) s| ≤ 3000
      have h1 := (f s).2.1
      have h2 := (f s).2.2
      by_cases hs : s ∈ D
      · rw [jonesUtility_mem hs, abs_le]
        constructor <;> linarith
      · rw [jonesUtility_notMem hs, abs_le]
        constructor <;> linarith
    have e1 : evInt μ (fun s => jonesUtility D (f s) s) D =
        1 / 2 * evInt μ (fun s => (f s : ℝ)) D := by
      unfold evInt
      rw [← faIntegral_mul h (bounded_indicator hf D)]
      congr 1
      funext s
      by_cases hs : s ∈ D
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, jonesUtility_mem hs]
        ring
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
    have e2 : evInt μ (fun s => jonesUtility D (f s) s) Dᶜ = evInt μ (fun s => (f s : ℝ)) Dᶜ :=
      evInt_congr fun s hs => jonesUtility_notMem hs _
    rw [← evInt_compl h hj D, e1, e2, faIntegral_tilt h ha hb hab hf]
    ring
  have hrep : RepresentsEU (tilt μ D (2 / 3) (4 / 3))
      (fun x : Set.Icc (0 : ℝ) 3000 => (x : ℝ)) r := by
    intro f g
    rw [hr, key, key]
    constructor <;> intro h <;> linarith
  have hν := tilt_isFiniteProb h ha hb hab
  have hνn := tilt_isNonAtomic h hn ha hb hab
  have hc : ∃ x y : Set.Icc (0 : ℝ) 3000, (x : ℝ) ≠ y :=
    ⟨⟨3000, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
  refine ⟨theorem_6.2 ⟨_, _, hν, hνn, hc, hbd, hrep⟩, _, hν, hrep, ?_, fun ν' v h1 h2 =>
    ((theorem_6_unique hν hνn hbd hc hrep ν' v).1 ⟨h1, h2⟩).1⟩
  rw [tilt_event h, hD]
  norm_num

/-- An instance of the last theorem on every infinite set of states. -/
theorem jones_instance [Infinite S] : ∃ (μ : Set S → ℝ) (D : Set S), IsFiniteProb Set.univ μ ∧
    IsNonAtomic Set.univ μ ∧ μ D = 1 / 2 := by
  obtain ⟨μ, h, hn⟩ := exists_nonAtomic_iff_infinite.2 (inferInstance : Infinite S)
  obtain ⟨D, -, hD⟩ := prob_part hn h Set.univ (t := 1 / 2) (by norm_num)
    (by rw [h.univ_eq]; norm_num)
  exact ⟨μ, D, h, hn, hD⟩

/-! ### Uniqueness is lost in the more general framework -/

/-- **Uniqueness is relative to the representation** (Gilboa, p. 185): if a probability `μ` and a
bounded utility `u` represent the relation, then for every event `D` with `0 < μ D < 1` and every
`q` in `(0, 1)` there are a probability `ν` with `ν D = q` and a state-dependent utility, a positive
multiple of `u` in every state, that represent the same relation as in (22). -/
theorem claim_13_2_uniqueness_lost (h : IsFiniteProb Set.univ μ) (hb : IsBoundedFn u)
    (hr : RepresentsEU μ u r) {D : Set S} (h0 : 0 < μ D) (h1 : μ D < 1) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : ∃ (ν : Set S → ℝ) (c : S → ℝ), IsFiniteProb Set.univ ν ∧ ν D = q ∧
      (∀ s, 0 < c s) ∧ (IsNonAtomic Set.univ μ → IsNonAtomic Set.univ ν) ∧
      ∀ f g, r f g ↔ faIntegral ν (fun s => c s * u (g s)) ≤
        faIntegral ν fun s => c s * u (f s) := by
  classical
  have hDc := prob_compl h D
  have h2 : 0 < 1 - μ D := by linarith
  have h3 : 0 < 1 - q := by linarith
  have ha : 0 < q / μ D := div_pos hq0 h0
  have hb' : 0 < (1 - q) / (1 - μ D) := div_pos h3 h2
  have hab : q / μ D * μ D + (1 - q) / (1 - μ D) * μ Dᶜ = 1 := by
    rw [hDc, div_mul_cancel₀ _ h0.ne', div_mul_cancel₀ _ h2.ne']
    ring
  let c : S → ℝ := fun s => if s ∈ D then μ D / q else (1 - μ D) / (1 - q)
  have hν := tilt_isFiniteProb h ha.le hb'.le hab
  refine ⟨_, c, hν, ?_, fun s => ?_, fun hn => tilt_isNonAtomic h hn ha.le hb'.le hab,
    fun f g => ?_⟩
  · rw [tilt_event h, div_mul_cancel₀ _ h0.ne']
  · by_cases hs : s ∈ D
    · simp only [c, hs, ↓reduceIte]
      positivity
    · simp only [c, hs, ↓reduceIte]
      positivity
  · have key : ∀ f : S → X, faIntegral (tilt μ D (q / μ D) ((1 - q) / (1 - μ D)))
        (fun s => c s * u (f s)) = faIntegral μ fun s => u (f s) := by
      intro f
      have hf := bounded_act hb f
      have hcf : IsBoundedFn fun s => c s * u (f s) := by
        obtain ⟨C, hC⟩ := hf
        refine ⟨max (μ D / q) ((1 - μ D) / (1 - q)) * |C|, fun s => ?_⟩
        rw [abs_mul]
        refine mul_le_mul ?_ ((hC s).trans (le_abs_self C)) (abs_nonneg _) (by positivity)
        by_cases hs : s ∈ D
        · simp only [c, hs, ↓reduceIte]
          rw [abs_of_pos (by positivity)]
          exact le_max_left _ _
        · simp only [c, hs, ↓reduceIte]
          rw [abs_of_pos (by positivity)]
          exact le_max_right _ _
      have key : ∀ (E : Set S) (d : ℝ), (∀ s ∈ E, c s = d) →
          evInt μ (fun s => c s * u (f s)) E = d * evInt μ (fun s => u (f s)) E := by
        intro E d hd
        unfold evInt
        rw [← faIntegral_mul h (bounded_indicator hf E)]
        congr 1
        funext s
        by_cases hs : s ∈ E
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, hd s hs]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
      rw [faIntegral_tilt h ha.le hb'.le hab hcf, key D (μ D / q) fun s hs => by simp [c, hs],
        key Dᶜ ((1 - μ D) / (1 - q)) fun s hs => by simp [c, show s ∉ D from hs],
        ← evInt_compl h hf D]
      field_simp
      ring
    rw [hr, key, key]

/-! ### A richer set of outcomes -/

/-- Personal well-being `m`, multiplied by `t` on the event `D`, less the casualties `c`. -/
noncomputable def casualtyUtility (D : Set S) (t : ℝ) (m c : X → ℝ) (x : X) (s : S) : ℝ := by
  classical exact (if s ∈ D then t else 1) * m x - c x

/-- **A richer model reveals the state dependence** (Gilboa, p. 185): let the well-being `m` count
`t ≠ 1` times as much on `D` as off `D`, and let the casualties `c` of an earthquake count the same
in all states. If there are outcomes `x`, `x'` that differ only in well-being and outcomes `y`, `y'`
that differ only in casualties, then the preferences violate P4. -/
theorem claim_13_2_casualties (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    {D : Set S} (h0 : 0 < μ D) (h1 : μ D < 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) {m c : X → ℝ}
    {x x' y y' : X} (hx : m x' < m x) (hxc : c x = c x') (hy : c y < c y') (hym : m y = m y')
    {r : (S → X) → (S → X) → Prop}
    (hr : ∀ f g, r f g ↔ faIntegral μ (fun s => casualtyUtility D t m c (g s) s) ≤
      faIntegral μ fun s => casualtyUtility D t m c (f s) s) : ¬ AxiomP4 r := by
  classical
  have hDc := prob_compl h D
  set w := casualtyUtility D t m c with hw
  have win : ∀ z s, s ∈ D → w z s = t * m z - c z := fun z s hs => by simp [w, casualtyUtility, hs]
  have wout : ∀ z s, s ∉ D → w z s = m z - c z := fun z s hs => by simp [w, casualtyUtility, hs]
  -- the utility of bets is bounded
  have hbz : ∀ z, IsBoundedFn (w z) := fun z => by
    refine ⟨max |t * m z - c z| |m z - c z|, fun s => ?_⟩
    by_cases hs : s ∈ D
    · rw [win z s hs]
      exact le_max_left _ _
    · rw [wout z s hs]
      exact le_max_right _ _
  have hbb : ∀ z z' A, IsBoundedFn fun s => w (bet z z' A s) s := fun z z' A => by
    obtain ⟨C, hC⟩ := hbz z
    obtain ⟨C', hC'⟩ := hbz z'
    refine ⟨max C C', fun s => ?_⟩
    change |w (bet z z' A s) s| ≤ _
    by_cases hs : s ∈ A
    · rw [bet_mem hs]
      exact (hC s).trans (le_max_left _ _)
    · rw [bet_notMem hs]
      exact (hC' s).trans (le_max_right _ _)
  have hconst : ∀ z, faIntegral μ (fun s => w (constAct S z s) s) =
      (m z - c z) * μ Dᶜ + (t * m z - c z) * μ D := by
    intro z
    change faIntegral μ (w z) = _
    rw [← evInt_compl h (hbz z) D, ← evInt_const h, ← evInt_const h]
    exact congrArg₂ _ (evInt_congr fun s hs => wout z s hs) (evInt_congr fun s hs => win z s hs)
  -- the value of a bet on an event on which the utilities are constant
  have hbet : ∀ z z' A d d', (∀ s ∈ A, w z s = d) → (∀ s ∈ A, w z' s = d') →
      faIntegral μ (fun s => w (bet z z' A s) s) = faIntegral μ (w z') + (d - d') * μ A := by
    intro z z' A d d' hd hd'
    rw [← evInt_compl h (hbb z z' A) A, ← evInt_compl h (hbz z') A,
      evInt_congr (A := Aᶜ) (l := w z') fun s hs => by rw [bet_notMem hs],
      evInt_congr (A := A) (l := fun _ => d) fun s hs => by rw [bet_mem hs, hd s hs],
      evInt_congr (k := w z') (A := A) (l := fun _ => d') hd', evInt_const h, evInt_const h]
    ring
  -- two events of the same probability, one in `D` and one off `D`
  obtain ⟨p, hp0, hpD, hpDc⟩ : ∃ p, 0 < p ∧ p ≤ μ D ∧ p ≤ μ Dᶜ :=
    ⟨min (μ D) (μ Dᶜ), lt_min h0 (by rw [hDc]; linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨A, hA, hAp⟩ := prob_part hn h D hp0.le hpD
  obtain ⟨B, hB, hBp⟩ := prob_part hn h Dᶜ hp0.le hpDc
  have hstrict : ∀ z z', (m z' - c z') * μ Dᶜ + (t * m z' - c z') * μ D <
      (m z - c z) * μ Dᶜ + (t * m z - c z) * μ D → StrictPart r (constAct S z) (constAct S z') := by
    intro z z' hlt
    unfold StrictPart
    rw [hr, hr, hconst, hconst, not_le]
    exact ⟨hlt.le, hlt⟩
  have hsx : StrictPart r (constAct S x) (constAct S x') := by
    refine hstrict x x' ?_
    rw [hxc]
    have e1 : 0 < (m x - m x') * μ Dᶜ := mul_pos (sub_pos.2 hx) (by rw [hDc]; linarith)
    have e2 : 0 < t * (m x - m x') * μ D := mul_pos (mul_pos ht (sub_pos.2 hx)) h0
    linarith
  have hsy : StrictPart r (constAct S y) (constAct S y') := by
    refine hstrict y y' ?_
    rw [hym, hDc]
    linarith
  have xA := hbet x x' A _ _ (fun s hs => win x s (hA hs)) fun s hs => win x' s (hA hs)
  have xB := hbet x x' B _ _ (fun s hs => wout x s (hB hs)) fun s hs => wout x' s (hB hs)
  have yA := hbet y y' A _ _ (fun s hs => win y s (hA hs)) fun s hs => win y' s (hA hs)
  have yB := hbet y y' B _ _ (fun s hs => wout y s (hB hs)) fun s hs => wout y' s (hB hs)
  rw [hAp, hxc] at xA
  rw [hBp, hxc] at xB
  rw [hAp, hym] at yA
  rw [hBp, hym] at yB
  have hpos : 0 < (m x - m x') * p := mul_pos (sub_pos.2 hx) hp0
  intro h4
  have e1 := (h4 A B x x' y y' hsx hsy).2 ((hr _ _).2 (by
    change faIntegral μ (fun s => w (bet y y' B s) s) ≤ faIntegral μ fun s => w (bet y y' A s) s
    rw [yA, yB]
    linarith))
  have e2 := (h4 B A x x' y y' hsx hsy).2 ((hr _ _).2 (by
    change faIntegral μ (fun s => w (bet y y' A s) s) ≤ faIntegral μ fun s => w (bet y y' B s) s
    rw [yA, yB]
    linarith))
  have e3 : faIntegral μ (fun s => w (bet x x' B s) s) ≤
      faIntegral μ fun s => w (bet x x' A s) s := (hr _ _).1 e1
  have e4 : faIntegral μ (fun s => w (bet x x' A s) s) ≤
      faIntegral μ fun s => w (bet x x' B s) s := (hr _ _).1 e2
  rw [xA, xB] at e3 e4
  have e5 : (t - 1) * ((m x - m x') * p) = 0 := by linarith
  rcases mul_eq_zero.1 e5 with e6 | e6
  · exact ht1 (sub_eq_zero.1 e6)
  · exact hpos.ne' e6

/-- An instance of the last theorem on every infinite set of states: an outcome is a level of
well-being and a number of casualties, each `0` or `1`, and well-being counts half on `D`. -/
theorem casualties_instance [Infinite S] : ∃ (μ : Set S → ℝ) (D : Set S)
    (m c : Bool × Bool → ℝ) (x x' y y' : Bool × Bool), IsFiniteProb Set.univ μ ∧
      IsNonAtomic Set.univ μ ∧ 0 < μ D ∧ μ D < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧
      m x' < m x ∧ c x = c x' ∧ c y < c y' ∧ m y = m y' := by
  obtain ⟨μ, D, h, hn, hD⟩ := jones_instance (S := S)
  exact ⟨μ, D, fun x => if x.1 then 1 else 0, fun x => if x.2 then 1 else 0, (true, false),
    (false, false), (true, false), (true, true), h, hn, by rw [hD]; norm_num,
    by rw [hD]; norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num, rfl⟩

end Gilboa.Savage
