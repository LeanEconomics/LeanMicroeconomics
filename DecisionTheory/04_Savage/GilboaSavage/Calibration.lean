/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.EventIntegral

/-!
# Calibrating outcomes and acts by bets

First half of the proof of Theorems 5 and 6 (Gilboa, pp. 155-161). Fix outcomes `x ≻ y` and the
non-atomic probability `μ` that represents the ranking of events by bets.

* `calibrate`: by P6 every act between `y` and a bet on `E` is equivalent to a bet on a part of `E`.
* `exists_calibration`: for an outcome `z` between `y` and `x` there is a number `κ` such that, on
  every event `E`, getting `z` on `E` is worth the same as getting `x` on a part of `E` of
  probability `κ * μ E` and `y` on the rest of `E`. P4 makes the number depend only on `μ E`, P2
  makes it additive, and an additive nonnegative function on `[0, 1]` is linear.
* `simple_act_bet`: an act with finitely many values between `y` and `x` is equivalent to a bet
  whose event has the expected calibration as its probability.

The book's outline goes through lotteries and the theorem of von Neumann and Morgenstern; the
calibration above is shorter, and the statements about lotteries follow from it.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {r : (S → X) → (S → X) → Prop}

/-- The relation on outcomes: outcomes are compared as constant acts (Gilboa, p. 138). -/
def OutPref (r : (S → X) → (S → X) → Prop) (x y : X) : Prop := r (constAct S x) (constAct S y)

/-! ### Weak orders -/

theorem pref_refl (h1 : AxiomP1 r) (f : S → X) : r f f := (h1.complete f f).elim id id

theorem strict_of_not (h1 : AxiomP1 r) {f g : S → X} (h : ¬ r g f) : StrictPart r f g :=
  ⟨(h1.complete f g).resolve_right h, h⟩

theorem strict_pref_trans (h1 : AxiomP1 r) {f g k : S → X} (h : StrictPart r f g) (h' : r g k) :
    StrictPart r f k := ⟨h1.trans _ _ _ h.1 h', fun hc => h.2 (h1.trans _ _ _ h' hc)⟩

theorem pref_strict_trans (h1 : AxiomP1 r) {f g k : S → X} (h : r f g) (h' : StrictPart r g k) :
    StrictPart r f k := ⟨h1.trans _ _ _ h h'.1, fun hc => h'.2 (h1.trans _ _ _ hc h)⟩

theorem indiff_refl (h1 : AxiomP1 r) (f : S → X) : IndiffPart r f f :=
  ⟨pref_refl h1 f, pref_refl h1 f⟩

theorem indiff_trans (h1 : AxiomP1 r) {f g k : S → X} (h : IndiffPart r f g)
    (h' : IndiffPart r g k) : IndiffPart r f k :=
  ⟨h1.trans _ _ _ h.1 h'.1, h1.trans _ _ _ h'.2 h.2⟩

/-- Equivalent acts can replace each other in a comparison. -/
theorem indiff_iff (h1 : AxiomP1 r) {f f' g g' : S → X} (h : IndiffPart r f f')
    (h' : IndiffPart r g g') : r f g ↔ r f' g' :=
  ⟨fun hr => h1.trans _ _ _ h.2 (h1.trans _ _ _ hr h'.1),
    fun hr => h1.trans _ _ _ h.1 (h1.trans _ _ _ hr h'.2)⟩

/-! ### Consequences of P2 and P3 -/

/-- P2 for two pairs of acts: the pairs agree on `T`, and the acts of each pair agree off `T`. -/
theorem sure_thing (h2 : AxiomP2 r) (T : Set S) {a a' b b' : S → X}
    (hin : ∀ s ∈ T, a s = a' s ∧ b s = b' s) (hout : ∀ s ∉ T, a s = b s ∧ a' s = b' s) :
    r a b ↔ r a' b' := axiomP2_iff_sureThing.1 h2 T a a' b b' hin hout

/-- Under P2 one common act decides a conditional preference (Gilboa, p. 140). -/
theorem condPref_iff_splice (h2 : AxiomP2 r) (A : Set S) (f g k : S → X) :
    CondPref r A f g ↔ r (splice k f A) (splice k g A) := by
  refine ⟨fun h => h k, fun h k' => (sure_thing h2 A (fun s hs => ?_) fun s hs => ?_).1 h⟩
  · simp [splice_mem _ _ hs]
  · simp [splice_notMem _ _ hs]

theorem indiff_combine (h1 : AxiomP1 r) (h2 : AxiomP2 r) {k f f' g g' : S → X} {D E : Set S}
    (hd : Disjoint D E) (hf : IndiffPart r (splice k f D) (splice k f' D))
    (hg : IndiffPart r (splice k g E) (splice k g' E)) :
    IndiffPart r (splice (splice k f D) g E) (splice (splice k f' D) g' E) := by
  have hDE : ∀ s ∈ D, s ∉ E := fun s hs hs' => Set.disjoint_left.1 hd hs hs'
  have s1 : ∀ f f' : S → X, r (splice k f D) (splice k f' D) →
      r (splice (splice k f D) g E) (splice (splice k f' D) g E) := by
    intro f f' h
    refine (sure_thing h2 D (fun s hs => ?_) fun s hs => ?_).1 h
    · simp [splice_notMem _ _ (hDE s hs)]
    · by_cases hE : s ∈ E
      · simp [splice_notMem _ _ hs, splice_mem _ _ hE]
      · simp [splice_notMem _ _ hs, splice_notMem _ _ hE]
  have s2 : ∀ g g' : S → X, r (splice k g E) (splice k g' E) →
      r (splice (splice k f' D) g E) (splice (splice k f' D) g' E) := by
    intro g g' h
    refine (sure_thing h2 E (fun s hs => ?_) fun s hs => ?_).1 h
    · simp [splice_mem _ _ hs]
    · simp [splice_notMem _ _ hs]
  exact indiff_trans h1 ⟨s1 _ _ hf.1, s1 _ _ hf.2⟩ ⟨s2 _ _ hg.1, s2 _ _ hg.2⟩

/-- Replacing an outcome by a weakly better one on any event weakly improves the act; for null
events this is part of the definition, for the others it is P3. -/
theorem splice_const_mono (h3 : AxiomP3 r) {a b : X} (hab : OutPref r a b) (f : S → X)
    (E : Set S) : r (splice f (constAct S a) E) (splice f (constAct S b) E) := by
  by_cases hE : IsNullEvent r E
  · exact (hE (constAct S a) (constAct S b)).1 f
  · exact (h3 f E hE a b).1 hab

theorem bet_self (y : X) (E : Set S) : bet y y E = constAct S y := by
  funext s
  by_cases hs : s ∈ E
  · rw [bet_mem hs]
    rfl
  · rw [bet_notMem hs]
    rfl

theorem splice_bet_subset (x y : X) {A D : Set S} (h : A ⊆ D) :
    splice (constAct S y) (bet x y A) D = bet x y A := by
  funext s
  by_cases hs : s ∈ D
  · rw [splice_mem _ _ hs]
  · rw [splice_notMem _ _ hs, bet_notMem fun hA => hs (h hA)]
    rfl

theorem splice_bet_bet (x y : X) {A A' D E : Set S} (hd : Disjoint D E) (hA : A ⊆ D)
    (hA' : A' ⊆ E) : splice (bet x y A) (bet x y A') E = bet x y (A ∪ A') := by
  funext s
  by_cases hs : s ∈ E
  · have : s ∉ A := fun h => Set.disjoint_left.1 hd (hA h) hs
    rw [splice_mem _ _ hs]
    by_cases h' : s ∈ A'
    · rw [bet_mem h', bet_mem (show s ∈ A ∪ A' from Or.inr h')]
    · rw [bet_notMem h', bet_notMem (show s ∉ A ∪ A' from fun h => h.elim this h')]
  · have : s ∉ A' := fun h => hs (hA' h)
    rw [splice_notMem _ _ hs]
    by_cases h' : s ∈ A
    · rw [bet_mem h', bet_mem (show s ∈ A ∪ A' from Or.inl h')]
    · rw [bet_notMem h', bet_notMem (show s ∉ A ∪ A' from fun h => h.elim h' this)]

/-! ### Calibration by bets -/

/-- **Continuity from P6**: an act between `y` and the bet on `E` is equivalent to the bet on some
part of `E`. -/
theorem calibrate (h1 : AxiomP1 r) (h6 : AxiomP6 r) (h : IsFiniteProb Set.univ μ)
    (hn : IsNonAtomic Set.univ μ) {x y : X}
    (hb : ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A) {E : Set S} {p : S → X}
    (hu : r (bet x y E) p) (hl : r p (constAct S y)) :
    ∃ A ⊆ E, IndiffPart r p (bet x y A) := by
  let T : Set ℝ := {t | ∃ A ⊆ E, μ A = t ∧ r p (bet x y A)}
  have h0 : (0 : ℝ) ∈ T := ⟨∅, Set.empty_subset _, prob_empty h, by rwa [bet_empty]⟩
  have hT : ∀ t ∈ T, t ≤ μ E := by
    rintro _ ⟨A, hA, rfl, -⟩
    exact prob_mono h hA
  have hbdd : BddAbove T := ⟨_, hT⟩
  obtain ⟨A, hA, hAt⟩ := prob_part hn h E (le_csSup hbdd h0) (csSup_le ⟨0, h0⟩ hT)
  refine ⟨A, hA, ?_⟩
  by_contra hc
  by_cases hp : r p (bet x y A)
  · -- then `p` is strictly better
    have hs : StrictPart r p (bet x y A) := ⟨hp, fun h' => hc ⟨hp, h'⟩⟩
    have hlt : μ A < μ E := by
      by_contra hle
      exact hs.2 (h1.trans _ _ _ ((hb A E).2 (not_lt.1 hle)) hu)
    have hpos : 0 < μ (E \ A) := by
      have := prob_split h E A
      rw [Set.inter_eq_self_of_subset_right hA] at this
      linarith
    obtain ⟨n, P, hP, hi⟩ := h6 _ _ (constAct S x) hs
    obtain ⟨i, hi'⟩ := exists_cell_pos h hP hpos
    have h3 := (hi i).2.1
    rw [splice_bet_good] at h3
    have hd : Disjoint A ((E \ A) ∩ P i) :=
      Set.disjoint_left.2 fun s hs hs' => hs'.1.2 hs
    have h4 : μ (A ∪ (E \ A) ∩ P i) ∈ T := by
      refine ⟨_, Set.union_subset hA fun s hs => hs.1.1, rfl, h1.trans _ _ _ h3 ((hb _ _).2 ?_)⟩
      exact prob_mono h (Set.union_subset_union_right A Set.inter_subset_right)
    have := le_csSup hbdd h4
    rw [prob_add h hd] at this
    linarith
  · have hs : StrictPart r (bet x y A) p := strict_of_not h1 hp
    have hpos : 0 < μ A := by
      refine (prob_nonneg h A).lt_of_ne fun h0 => hs.2 (h1.trans _ _ _ hl ?_)
      rw [← bet_empty x y, hb, ← h0, prob_empty h]
    obtain ⟨n, P, hP, hi⟩ := h6 _ _ (constAct S y) hs
    obtain ⟨i, hi'⟩ := exists_cell_pos h hP hpos
    have h3 := (hi i).1
    rw [splice_bet_bad] at h3
    have h4 := prob_split h A (P i)
    obtain ⟨_, ⟨B, -, rfl, hB⟩, hlt⟩ := exists_lt_of_lt_csSup (s := T) ⟨0, h0⟩
      (show μ (A \ P i) < sSup T by linarith)
    exact h3.2 (h1.trans _ _ _ hB ((hb _ _).2 hlt.le))

/-- An additive nonnegative function on `[0, 1]` is linear. -/
theorem additive_linear {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ φ t)
    (ha : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → φ (s + t) = φ s + φ t) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : φ t = t * φ 1 := by
  have hmul : ∀ (k : ℕ) (s : ℝ), 0 ≤ s → k * s ≤ 1 → φ (k * s) = k * φ s := by
    intro k
    induction k with
    | zero =>
      intro s _ _
      have := ha 0 0 le_rfl le_rfl (by norm_num)
      simp only [add_zero] at this
      simp only [Nat.cast_zero, zero_mul]
      linarith
    | succ k ih =>
      intro s hs hk
      push_cast at hk ⊢
      have hk' : (k : ℝ) * s + s ≤ 1 := by linarith
      rw [add_mul, one_mul, ha _ _ (by positivity) hs hk', ih s hs (by linarith)]
      ring
  refine eq_of_forall_abs_le (C := φ 1) fun n => ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e1 := hmul (n + 1) (1 / (n + 1)) (by positivity) (by
    push_cast
    rw [mul_one_div_cancel hn.ne'])
  push_cast at e1
  rw [mul_one_div_cancel hn.ne'] at e1
  set d : ℝ := 1 / (n + 1) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : ((n : ℝ) + 1) * d = 1 := mul_one_div_cancel hn.ne'
  set k := ⌊t * (n + 1)⌋₊ with hk
  have k1 : (k : ℝ) ≤ t * (n + 1) := Nat.floor_le (by positivity)
  have k2 : t * (n + 1) < k + 1 := Nat.lt_floor_add_one _
  have k3 : (k : ℝ) * d ≤ t := by nlinarith
  have k4 : t - k * d ≤ d := by nlinarith
  have e2 := hmul k d hd0.le (k3.trans ht1)
  have e3 := ha (k * d) (t - k * d) (by positivity) (by linarith) (by linarith)
  rw [add_sub_cancel, e2] at e3
  have hdle : d ≤ 1 := by nlinarith
  have e4 := ha (t - k * d) (d - (t - k * d)) (by linarith) (by linarith) (by linarith)
  rw [add_sub_cancel] at e4
  have p1 := h0 (t - k * d) (by linarith) (by linarith)
  have p2 := h0 (d - (t - k * d)) (by linarith) (by linarith)
  have p3 : φ d = d * φ 1 := by
    rw [e1, ← mul_assoc, mul_comm d, hd1, one_mul]
  have p4 : 0 ≤ φ 1 := h0 1 zero_le_one le_rfl
  have p5 : t * φ 1 - k * d * φ 1 ≤ d * φ 1 := by nlinarith
  have p6 : 0 ≤ t * φ 1 - k * d * φ 1 := by nlinarith
  rw [p3] at e3 e4
  rw [abs_le]
  constructor <;> nlinarith

/-- **Calibration of an outcome** `z` between `y` and `x`: on every event `E`, the outcome `z` is
worth as much as `x` on a part of `E` of probability `κ * μ E` and `y` on the rest. -/
theorem exists_calibration (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h3 : AxiomP3 r) (h6 : AxiomP6 r)
    (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : ∀ x y, StrictPart r (constAct S x) (constAct S y) →
      ∀ A B : Set S, r (bet x y A) (bet x y B) ↔ μ B ≤ μ A)
    {x y z : X} (hxy : StrictPart r (constAct S x) (constAct S y)) (hxz : OutPref r x z)
    (hzy : OutPref r z y) :
    ∃ κ : ℝ, ∀ E : Set S, ∃ A ⊆ E, IndiffPart r (bet z y E) (bet x y A) ∧ μ A = κ * μ E := by
  have hbx := hb x y hxy
  have hex : ∀ E : Set S, ∃ A ⊆ E, IndiffPart r (bet z y E) (bet x y A) := by
    intro E
    refine calibrate h1 h6 h hn hbx (splice_const_mono h3 hxz _ E) ?_
    have := splice_const_mono h3 hzy (constAct S y) E
    rwa [show splice (constAct S y) (constAct S y) E = constAct S y from bet_self y E] at this
  choose c hcs hci using hex
  -- the probability of `c E` depends only on the probability of `E`
  have hsame : ∀ E F : Set S, μ E = μ F → IndiffPart r (bet z y E) (bet z y F) := by
    intro E F hEF
    by_cases hyz : r (constAct S y) (constAct S z)
    · have key : ∀ E : Set S, IndiffPart r (bet z y E) (constAct S y) := by
        intro E
        rw [← bet_self y E]
        exact ⟨splice_const_mono h3 hzy _ E, splice_const_mono h3 hyz _ E⟩
      exact indiff_trans h1 (key E) ⟨(key F).2, (key F).1⟩
    · have := hb z y ⟨hzy, hyz⟩
      exact ⟨(this _ _).2 hEF.ge, (this _ _).2 hEF.le⟩
  have hprob : ∀ {A B : Set S}, IndiffPart r (bet x y A) (bet x y B) → μ A = μ B := fun hAB =>
    le_antisymm ((hbx _ _).1 hAB.2) ((hbx _ _).1 hAB.1)
  have hc : ∀ E F : Set S, μ E = μ F → μ (c E) = μ (c F) := fun E F hEF =>
    hprob (indiff_trans h1 ⟨(hci E).2, (hci E).1⟩ (indiff_trans h1 (hsame E F hEF) (hci F)))
  have hadd : ∀ E F : Set S, Disjoint E F → μ (c (E ∪ F)) = μ (c E) + μ (c F) := by
    intro E F hd
    have h4 := indiff_combine h1 h2 (k := constAct S y) (f := constAct S z) (g := constAct S z)
      (f' := bet x y (c E)) (g' := bet x y (c F)) hd
      (by rw [splice_bet_subset x y (hcs E)]; exact hci E)
      (by rw [splice_bet_subset x y (hcs F)]; exact hci F)
    rw [splice_bet_subset x y (hcs E), splice_bet_bet x y hd (hcs E) (hcs F)] at h4
    have h5 : splice (splice (constAct S y) (constAct S z) E) (constAct S z) F = bet z y (E ∪ F) :=
      splice_bet_good z y E F
    rw [h5] at h4
    rw [← prob_add h (hd.mono (hcs E) (hcs F))]
    exact hprob (indiff_trans h1 ⟨(hci _).2, (hci _).1⟩ h4)
  have hpart : ∀ t : ℝ, ∃ E : Set S, 0 ≤ t → t ≤ 1 → μ E = t := by
    intro t
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · obtain ⟨E, -, hE⟩ := prob_part hn h Set.univ ht.1 (by rw [h.univ_eq]; exact ht.2)
      exact ⟨E, fun _ _ => hE⟩
    · exact ⟨∅, fun h0 h1 => (ht ⟨h0, h1⟩).elim⟩
  choose e he using hpart
  have hφ : ∀ E : Set S, μ (c E) = μ (c (e (μ E))) := fun E =>
    hc _ _ (he _ (prob_nonneg h E) (prob_le_one h E)).symm
  have hlin : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → μ (c (e t)) = t * μ (c (e 1)) := additive_linear
    (φ := fun t => μ (c (e t))) (fun _ _ _ => prob_nonneg h _) (by
    intro s t hs ht hst
    obtain ⟨E, -, hE⟩ := prob_part hn h Set.univ (add_nonneg hs ht) (by rw [h.univ_eq]; exact hst)
    obtain ⟨F, hF, hFs⟩ := prob_part hn h E hs (by linarith)
    have h5 := prob_split h E F
    rw [Set.inter_eq_self_of_subset_right hF] at h5
    have h6 := hadd F (E \ F) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel hF, hφ E, hφ F, hφ (E \ F), hE, hFs,
      show μ (E \ F) = t by linarith] at h6
    exact h6)
  refine ⟨μ (c (e 1)), fun E => ⟨c E, hcs E, hci E, ?_⟩⟩
  rw [hφ E, hlin (prob_nonneg h E) (prob_le_one h E), mul_comm]

/-- **Acts with finitely many values are worth a bet**: with calibrations `κ`, the act that equals
`f` where `f` takes values in `F`, and `y` elsewhere, is equivalent to a bet on an event with
probability `∑ κ v * μ (f = v)`. -/
theorem simple_act_bet (h1 : AxiomP1 r) (h2 : AxiomP2 r) (h : IsFiniteProb Set.univ μ) {x y : X}
    {κ : X → ℝ} (f : S → X) (F : Finset X)
    (hκ : ∀ v ∈ F, ∀ E : Set S, ∃ A ⊆ E, IndiffPart r (bet v y E) (bet x y A) ∧ μ A = κ v * μ E) :
    ∃ A ⊆ f ⁻¹' F, IndiffPart r (splice (constAct S y) f (f ⁻¹' F)) (bet x y A) ∧
      μ A = ∑ v ∈ F, κ v * μ (f ⁻¹' {v}) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, Set.empty_subset _, ?_, by simp [prob_empty h]⟩
    have e : splice (constAct S y) f (f ⁻¹' (∅ : Finset X)) = bet x y ∅ := by
      funext s
      rw [bet_empty, splice_notMem _ _ (by simp)]
    rw [e]
    exact indiff_refl h1 _
  | insert a F ha ih =>
    obtain ⟨A, hA, hiA, hmA⟩ := ih fun v hv => hκ v (Finset.mem_insert_of_mem hv)
    obtain ⟨B, hB, hiB, hmB⟩ := hκ a (Finset.mem_insert_self a F) (f ⁻¹' {a})
    have hd : Disjoint (f ⁻¹' (F : Set X)) (f ⁻¹' {a}) := by
      refine Set.disjoint_left.2 fun s hs ht => ha ?_
      have h1 : f s = a := ht
      exact Finset.mem_coe.1 (h1 ▸ hs)
    have h4 := indiff_combine h1 h2 (k := constAct S y) (f := f) (g := constAct S a)
      (f' := bet x y A) (g' := bet x y B) hd
      (by rw [splice_bet_subset x y hA]; exact hiA)
      (by rw [splice_bet_subset x y hB]; exact hiB)
    rw [splice_bet_subset x y hA, splice_bet_bet x y hd hA hB] at h4
    have e : splice (splice (constAct S y) f (f ⁻¹' F)) (constAct S a) (f ⁻¹' {a}) =
        splice (constAct S y) f (f ⁻¹' (insert a F : Finset X)) := by
      funext s
      by_cases hs : s ∈ f ⁻¹' {a}
      · have hs' : f s = a := hs
        rw [splice_mem _ _ hs, splice_mem _ _ (by simp [hs']), hs']
        rfl
      · have hs' : f s ≠ a := hs
        rw [splice_notMem _ _ hs]
        by_cases hF : f s ∈ F
        · rw [splice_mem _ _ (show s ∈ f ⁻¹' (F : Set X) from hF), splice_mem _ _ (by simp [hF])]
        · rw [splice_notMem _ _ (show s ∉ f ⁻¹' (F : Set X) from hF),
            splice_notMem _ _ (by simp [hF, hs'])]
    rw [e] at h4
    refine ⟨A ∪ B, ?_, h4, ?_⟩
    · refine Set.union_subset (fun s hs => ?_) fun s hs => ?_
      · have : f s ∈ F := hA hs
        simp [this]
      · have : f s = a := hB hs
        simp [this]
    · rw [prob_add h (hd.mono hA hB), Finset.sum_insert ha, hmA, hmB, add_comm]

end Gilboa.Savage
