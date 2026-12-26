/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.ExpectedUtilityAxioms
import GilboaSavage.SimpleActs

/-!
# From acts with finitely many values to all acts

Last part of the proof of Theorem 6 (Gilboa, pp. 155-161). `SimpleModel μ u r` collects what is
known after `simple_acts_utility`: `μ` and `u` represent the relation on acts with finitely many
values, and P1, P2, P6 and P7 hold. The reversed relation with utility `-u` is again such a model,
so every statement about upper bounds gives one about lower bounds.

* `SimpleModel.not_big`: by P7, an act that has a value that can be improved on an event of positive
  probability is not weakly better, given a larger event, than every outcome.
* `SimpleModel.bounded`: so the utility is bounded. With an unbounded utility there would be an act
  as in the St. Petersburg paradox that is weakly better than every outcome.
* `SimpleModel.represents`: the expected utility represents the relation on all acts.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {r : (S → X) → (S → X) → Prop}

/-- A relation with P1, P2, P6 and P7 whose restriction to acts with finitely many values is given
by expected utility. -/
structure SimpleModel (μ : Set S → ℝ) (u : X → ℝ) (r : (S → X) → (S → X) → Prop) : Prop where
  prob : IsFiniteProb Set.univ μ
  nonAtomic : IsNonAtomic Set.univ μ
  p1 : AxiomP1 r
  p2 : AxiomP2 r
  p6 : AxiomP6 r
  p7 : AxiomP7 r
  rep : SimpleRep μ u r

theorem faIntegral_neg (h : IsFiniteProb Set.univ μ) {k : S → ℝ} (hk : IsBoundedFn k) :
    faIntegral μ (fun s => -k s) = -faIntegral μ k := by
  have := faIntegral_mul h hk (-1)
  simpa only [neg_one_mul] using this

theorem splice_self (f : S → X) (A : Set S) : splice f f A = f := by
  funext s
  by_cases hs : s ∈ A
  · rw [splice_mem _ _ hs]
  · rw [splice_notMem _ _ hs]

theorem splice_univ (f g : S → X) : splice f g Set.univ = g :=
  funext fun _ => splice_mem _ _ trivial

/-- Two conditional preferences on disjoint events combine: the sure-thing principle for a common
background. -/
theorem condPref_union (h1 : AxiomP1 r) {f g : S → X} {A B : Set S} (hd : Disjoint A B)
    (hA : CondPref r A f g) (hB : CondPref r B f g) : CondPref r (A ∪ B) f g := by
  intro k
  have e1 : splice (splice k f B) f A = splice k f (A ∪ B) := by
    funext s
    by_cases ha : s ∈ A <;> by_cases hb : s ∈ B <;> simp [splice, ha, hb]
  have e2 : splice (splice k g A) f B = splice (splice k f B) g A := by
    funext s
    by_cases ha : s ∈ A
    · have hb : s ∉ B := Set.disjoint_left.1 hd ha
      simp [splice, ha, hb]
    · by_cases hb : s ∈ B <;> simp [splice, ha, hb]
  have e3 : splice (splice k g A) g B = splice k g (A ∪ B) := by
    funext s
    by_cases ha : s ∈ A <;> by_cases hb : s ∈ B <;> simp [splice, ha, hb]
  have h3 := hA (splice k f B)
  have h4 := hB (splice k g A)
  rw [e1] at h3
  rw [e2, e3] at h4
  exact h1.trans _ _ _ h3 h4

theorem condPref_empty (h1 : AxiomP1 r) (f g : S → X) : CondPref r ∅ f g := by
  intro k
  have e : ∀ f : S → X, splice k f ∅ = k := fun f =>
    funext fun s => splice_notMem _ _ (Set.notMem_empty s)
  rw [e, e]
  exact pref_refl h1 k

theorem condPref_cover (h1 : AxiomP1 r) {f g : S → X} {T : Type*} (v : S → T) (F : Finset T)
    (hF : ∀ s, v s ∈ F) (hc : ∀ t ∈ F, CondPref r (v ⁻¹' {t}) f g) : r f g := by
  classical
  have key : ∀ G : Finset T, G ⊆ F → CondPref r (v ⁻¹' G) f g := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      simpa using condPref_empty h1 f g
    | insert a G ha ih =>
      intro hG
      have e : v ⁻¹' (insert a G : Finset T) = v ⁻¹' {a} ∪ v ⁻¹' G := by
        ext s
        simp
      rw [e]
      refine condPref_union h1 (Set.disjoint_left.2 fun s hs ht => ha ?_)
        (hc a (hG (Finset.mem_insert_self a G)))
        (ih fun t ht => hG (Finset.mem_insert_of_mem ht))
      have h1 : v s = a := hs
      exact Finset.mem_coe.1 (h1 ▸ ht)
  have h2 := key F subset_rfl f
  rwa [show v ⁻¹' (F : Set T) = Set.univ from Set.eq_univ_of_forall fun s => hF s, splice_univ,
    splice_univ] at h2

/-- **An act as in the St. Petersburg paradox**: for a non-atomic probability and any sequence of
outcomes there is an act that gives the `n`-th outcome with probability `(1 / 2) ^ (n + 1)`. -/
theorem exists_petersburg_act (hn : IsNonAtomic Set.univ μ) (h : IsFiniteProb Set.univ μ)
    (z : ℕ → X) : ∃ (f : S → X) (D : ℕ → Set S), (∀ n, μ (D n) = (1 / 2) ^ (n + 1)) ∧
      (∀ m n, m < n → Disjoint (D m) (D n)) ∧ (∀ n, ∀ s ∈ D n, f s = z n) ∧
      ∀ s, ∃ m, f s = z m := by
  classical
  obtain ⟨R, hR0, hR⟩ := exists_seq_of_step (α := ℕ × Set S)
    (p := fun p => μ p.2 = (1 / 2) ^ p.1)
    (q := fun p p' => p'.1 = p.1 + 1 ∧ p'.2 ⊆ p.2) (0, Set.univ) (by simp [h.univ_eq]) (by
      rintro ⟨n, A⟩ hA
      obtain ⟨B, hB, hm⟩ := prob_part hn h A (t := (1 / 2) ^ (n + 1)) (by positivity) (by
        change μ A = _ at hA
        rw [hA]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))
      exact ⟨(n + 1, B), hm, rfl, hB⟩)
  have hR1 : ∀ n, (R n).1 = n := by
    intro n
    induction n with
    | zero => rw [hR0]
    | succ n ih => rw [(hR n).2.1, ih]
  have hRm : ∀ n, μ (R n).2 = (1 / 2) ^ n := fun n => by rw [(hR n).1, hR1]
  have hRs : Antitone fun n => (R n).2 := antitone_nat_of_succ_le fun n => (hR n).2.2
  let f : S → X := fun s => if h : ∃ n, s ∉ (R n).2 then z (Nat.find h - 1) else z 0
  refine ⟨f, fun n => (R n).2 \ (R (n + 1)).2, fun n => ?_, fun m n hmn => ?_, fun n s hs => ?_,
    fun s => ?_⟩
  · have := prob_split h (R n).2 (R (n + 1)).2
    rw [Set.inter_eq_self_of_subset_right (hR n).2.2, hRm, hRm] at this
    rw [pow_succ] at this ⊢
    linarith
  · exact Set.disjoint_left.2 fun s hs hs' => hs.2 (hRs hmn hs'.1)
  · have hex : ∃ n, s ∉ (R n).2 := ⟨n + 1, hs.2⟩
    have : Nat.find hex = n + 1 := by
      rw [Nat.find_eq_iff]
      exact ⟨hs.2, fun m hm => not_not.2 (hRs (Nat.lt_succ_iff.1 hm) hs.1)⟩
    simp only [f, hex, ↓reduceDIte, this, Nat.add_sub_cancel]
  · by_cases hs : ∃ n, s ∉ (R n).2
    · exact ⟨_, by simp only [f, hs, ↓reduceDIte]; rfl⟩
    · exact ⟨0, by simp only [f, hs, ↓reduceDIte]⟩

namespace SimpleModel

/-- The reversed relation is a model with the negative utility. -/
theorem dual (M : SimpleModel μ u r) : SimpleModel μ (fun x => -u x) (fun f g => r g f) where
  prob := M.prob
  nonAtomic := M.nonAtomic
  p1 := ⟨fun f g => (M.p1.complete f g).symm, fun f g k h1 h2 => M.p1.trans _ _ _ h2 h1⟩
  p2 := fun f g k k' A => M.p2 g f k k' A
  p6 := by
    intro f g k hfg
    obtain ⟨n, P, hP, hi⟩ := M.p6 g f k hfg
    exact ⟨n, P, hP, fun i => ⟨(hi i).2, (hi i).1⟩⟩
  p7 := fun f g A => ⟨(M.p7 f g A).2, (M.p7 f g A).1⟩
  rep := by
    intro f g hf hg
    have hbf := bounded_of_finite_range u hf
    have hbg := bounded_of_finite_range u hg
    change r g f ↔ faIntegral μ (fun s => -u (g s)) ≤ faIntegral μ (fun s => -u (f s))
    rw [M.rep g f hg hf, faIntegral_neg M.prob hbf, faIntegral_neg M.prob hbg, neg_le_neg_iff]

theorem cond_iff (M : SimpleModel μ u r) {f g : S → X} (hf : (Set.range f).Finite)
    (hg : (Set.range g).Finite) (A : Set S) : CondPref r A f g ↔
      evInt μ (fun s => u (g s)) A ≤ evInt μ (fun s => u (f s)) A := by
  have hbf := bounded_of_finite_range u hf
  have hbg := bounded_of_finite_range u hg
  rw [condPref_iff_splice M.p2 A f g f, M.rep _ _ (finite_range_splice hf hf A)
    (finite_range_splice hf hg A), faIntegral_splice M.prob u hbf hbf,
    faIntegral_splice M.prob u hbf hbg, add_le_add_iff_left]

theorem cond_const (M : SimpleModel μ u r) {f : S → X} (hf : (Set.range f).Finite) (x : X)
    (A : Set S) : (CondPref r A f (constAct S x) ↔ u x * μ A ≤ evInt μ (fun s => u (f s)) A) ∧
      (CondPref r A (constAct S x) f ↔ evInt μ (fun s => u (f s)) A ≤ u x * μ A) := by
  have e : evInt μ (fun s => u (constAct S x s)) A = u x * μ A := evInt_const M.prob (u x) A
  rw [M.cond_iff hf (finite_range_const x), M.cond_iff (finite_range_const x) hf, e]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem const_cond_const (M : SimpleModel μ u r) (x y : X) (A : Set S) :
    CondPref r A (constAct S x) (constAct S y) ↔ u y * μ A ≤ u x * μ A := by
  have e : evInt μ (fun s => u (constAct S x s)) A = u x * μ A := evInt_const M.prob (u x) A
  rw [(M.cond_const (finite_range_const x) y A).1, e]

theorem cond_total (M : SimpleModel μ u r) {A : Set S} {f g : S → X} (h : ¬ CondPref r A f g) :
    CondPref r A g f := by
  rw [condPref_iff_splice M.p2 A f g f] at h
  rw [condPref_iff_splice M.p2 A g f f]
  exact (M.p1.complete _ _).resolve_right h

/-- Events of probability zero are null, for all acts. -/
theorem null (M : SimpleModel μ u r) {A : Set S} (hA : μ A = 0) : IsNullEvent r A := by
  have key : ∀ f g, CondPref r A f g := by
    refine fun f g => (M.p7 f g A).1 fun s _ => (M.p7 (constAct S (g s)) f A).2 fun t _ => ?_
    rw [M.const_cond_const, hA, mul_zero, mul_zero]
  exact fun f g => ⟨key f g, key g f⟩

/-- **P7 rules out unbeatable acts**: if `f` has the value `y` on a part `W` of `T` with positive
probability and some outcome is better than `y`, then `f` is not weakly better given `T` than all
outcomes. -/
theorem not_big (M : SimpleModel μ u r) {T W : Set S} (hW : W ⊆ T) (hp : 0 < μ W) {f : S → X}
    {y x : X} (hf : ∀ s ∈ W, f s = y) (hlt : u y < u x) :
    ∃ z, ¬ CondPref r T f (constAct S z) := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have h1 := (M.p7 f (splice f (constAct S x) W) T).1 fun s _ => hc _
  have h2 := h1 f
  have e : splice f (splice f (constAct S x) W) T = splice f (constAct S x) W := by
    funext s
    by_cases hs : s ∈ T
    · rw [splice_mem _ _ hs]
    · rw [splice_notMem _ _ hs, splice_notMem _ _ fun h => hs (hW h)]
  rw [splice_self, e] at h2
  have h3 : r (constAct S y) (bet x y W) := by
    refine (sure_thing M.p2 W (fun s hs => ⟨hf s hs, ?_⟩) fun s hs => ⟨?_, ?_⟩).1 h2
    · rw [splice_mem _ _ hs, bet_mem hs]
      rfl
    · rw [splice_notMem _ _ hs]
    · rw [bet_notMem hs]
  have h4 := (M.rep _ _ (finite_range_const y) (finite_range_bet x y W)).1 h3
  have e2 : faIntegral μ (fun s => u (constAct S y s)) = u y := faIntegral_const M.prob (u y)
  rw [faIntegral_bet M.prob, e2] at h4
  nlinarith [mul_pos (sub_pos.2 hlt) hp]

/-- **The utility is bounded above** (Gilboa, p. 156). Otherwise some act, built as in the
St. Petersburg paradox, is weakly better than every outcome although it can still be improved on an
event of positive probability, and this contradicts P7. -/
theorem bddAbove (M : SimpleModel μ u r) : ∃ C, ∀ x, u x ≤ C := by
  classical
  by_contra hc
  simp only [not_exists, not_forall, not_le] at hc
  have h := M.prob
  obtain ⟨w, -⟩ := hc 0
  choose z hz using fun m : ℕ => hc (u w + m * 2 ^ (m + 1))
  obtain ⟨f, D, hD, -, hfD, hfz⟩ := exists_petersburg_act M.nonAtomic h z
  have hge : ∀ s, u w ≤ u (f s) := by
    intro s
    obtain ⟨m, hm⟩ := hfz s
    rw [hm]
    have : (0 : ℝ) ≤ m * 2 ^ (m + 1) := by positivity
    linarith [hz m]
  -- `f` is weakly better than every outcome
  have hbig : ∀ x, CondPref r Set.univ f (constAct S x) := by
    intro x k
    rw [splice_univ, splice_univ]
    obtain ⟨n, hn⟩ := exists_nat_ge (u x - u w)
    have h1 := (M.p7 (constAct S w) f (D n)ᶜ).2 fun s _ =>
      (M.const_cond_const _ _ _).2 (mul_le_mul_of_nonneg_right (hge s) (prob_nonneg h _))
    have h2 := h1 f
    have e : splice f (constAct S w) (D n)ᶜ = bet (z n) w (D n) := by
      funext s
      by_cases hs : s ∈ D n
      · rw [splice_notMem _ _ (show s ∉ (D n)ᶜ from fun h => h hs), bet_mem hs, hfD n s hs]
      · rw [splice_mem _ _ (show s ∈ (D n)ᶜ from hs), bet_notMem hs]
        rfl
    rw [splice_self, e] at h2
    refine M.p1.trans _ _ _ h2
      ((M.rep _ _ (finite_range_bet _ _ _) (finite_range_const x)).2 ?_)
    have e2 : faIntegral μ (fun s => u (constAct S x s)) = u x := faIntegral_const h (u x)
    rw [e2, faIntegral_bet h, hD]
    have h3 := hz n
    have h4 : (n : ℝ) ≤ (u (z n) - u w) * (1 / 2) ^ (n + 1) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨x, hx⟩ := hc (u (z 0))
  obtain ⟨y, hy⟩ := M.not_big (Set.subset_univ (D 0)) (by rw [hD]; positivity) (hfD 0) hx
  exact hy (hbig y)

/-- **The utility is bounded** (Gilboa, p. 156): this uses P7, for the act and for the reversed
relation. -/
theorem bounded (M : SimpleModel μ u r) : IsBoundedFn u := by
  obtain ⟨C, hC⟩ := M.bddAbove
  obtain ⟨D, hD⟩ := M.dual.bddAbove
  refine ⟨max C D, fun x => abs_le.2 ⟨?_, (hC x).trans (le_max_left _ _)⟩⟩
  have h1 := hD x
  have h2 := le_max_right C D
  linarith

/-- An act whose values are at most `x` is weakly worse than some act with two values and nearly
the same expected utility. -/
theorem upper_approx (M : SimpleModel μ u r) {f : S → X} {x y : X} (hlt : u y < u x)
    (hx : ∀ s, u (f s) ≤ u x) {δ : ℝ} (hδ : 0 < δ) (hy : ∀ s, u y ≤ u (f s) + δ) :
    ∃ q : S → X, (Set.range q).Finite ∧ r q f ∧
      faIntegral μ (fun s => u (q s)) ≤ faIntegral μ (fun s => u (f s)) + δ := by
  classical
  have h := M.prob
  have hb : IsBoundedFn fun s => u (f s) := bounded_act M.bounded f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let φ : ℝ → ℝ := fun c => min (u x) (max (u y) (c + 1 / (n + 1)))
  let v : S → ℝ := fun s => φ (staircase n (fun s => u (f s)) s)
  have hvfin : (Set.range v).Finite := ((staircase_finite n hb).image φ).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, rfl⟩)
  have hv1 : ∀ s, u (f s) ≤ v s := fun s =>
    le_min (hx s) ((le_staircase n (fun s => u (f s)) s).trans (le_max_right _ _))
  have hv2 : ∀ s, v s ≤ u (f s) + δ := fun s =>
    (min_le_right _ _).trans (max_le (hy s) (by
      have := staircase_le n (fun s => u (f s)) s
      linarith))
  have hv3 : ∀ s, u y ≤ v s ∧ v s ≤ u x := fun s =>
    ⟨le_min hlt.le (le_max_left _ _), min_le_left _ _⟩
  have hD : 0 < u x - u y := sub_pos.2 hlt
  have hex : ∀ c : ℝ, ∃ E ⊆ v ⁻¹' {c}, (u x - u y) * μ E = (c - u y) * μ (v ⁻¹' {c}) := by
    intro c
    rcases Set.eq_empty_or_nonempty (v ⁻¹' {c}) with he | ⟨s, hs⟩
    · exact ⟨∅, Set.empty_subset _, by rw [he, prob_empty h, mul_zero, mul_zero]⟩
    · have hc : v s = c := hs
      have h3 := hv3 s
      rw [hc] at h3
      have hp := prob_nonneg h (v ⁻¹' {c})
      obtain ⟨E, hE, hm⟩ := prob_part M.nonAtomic h (v ⁻¹' {c})
        (t := (c - u y) / (u x - u y) * μ (v ⁻¹' {c}))
        (mul_nonneg (div_nonneg (by linarith) hD.le) hp)
        (mul_le_of_le_one_left hp ((div_le_one hD).2 (by linarith)))
      exact ⟨E, hE, by rw [hm, ← mul_assoc, mul_div_cancel₀ _ hD.ne']⟩
  choose E hE hEm using hex
  let A : Set S := {s | s ∈ E (v s)}
  have hA : ∀ c, v ⁻¹' {c} ∩ A = E c := by
    intro c
    ext s
    constructor
    · rintro ⟨hs, hs'⟩
      have hc : v s = c := hs
      exact hc ▸ hs'
    · intro hs
      have hc : v s = c := hE c hs
      exact ⟨hc, show s ∈ E (v s) from hc.symm ▸ hs⟩
  have hcell : ∀ c, evInt μ (fun s => u (bet x y A s)) (v ⁻¹' {c}) = c * μ (v ⁻¹' {c}) := by
    intro c
    rw [evInt_bet h, hA, hEm]
    ring
  have hqf := finite_range_bet (S := S) x y A
  have hmem : ∀ s, v s ∈ hvfin.toFinset := fun s => by simp
  refine ⟨bet x y A, hqf, ?_, ?_⟩
  · refine condPref_cover M.p1 v hvfin.toFinset hmem fun c _ => (M.p7 _ _ _).1 fun s hs => ?_
    rw [(M.cond_const hqf _ _).1, hcell]
    have hc : v s = c := hs
    exact mul_le_mul_of_nonneg_right (hc ▸ hv1 s) (prob_nonneg h _)
  · have hvb : IsBoundedFn v := IsBoundedFn.of_finite hvfin
    have hsum : ∀ k : S → ℝ, IsBoundedFn k →
        faIntegral μ k = ∑ c ∈ hvfin.toFinset, evInt μ k (v ⁻¹' {c}) := by
      intro k hk
      have := evInt_fibers h hk v Set.univ hvfin.toFinset
      simp only [Set.univ_inter] at this
      rw [← this, ← evInt_univ,
        show v ⁻¹' (hvfin.toFinset : Set ℝ) = Set.univ from
          Set.eq_univ_of_forall fun s => hmem s]
    have e : faIntegral μ (fun s => u (bet x y A s)) = faIntegral μ v := by
      rw [hsum _ (bounded_of_finite_range u hqf), hsum v hvb]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hcell, ← evInt_const h]
      exact (evInt_congr fun s hs => hs).symm
    rw [e]
    have := faIntegral_mono h hvb (hb.add (bounded_const δ)) hv2
    rwa [faIntegral_add h hb (bounded_const δ), faIntegral_const h] at this

/-- An act with finitely many values and larger expected utility is weakly better. -/
theorem upper (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f p : S → X}
    (hp : (Set.range p).Finite)
    (hlt : faIntegral μ (fun s => u (f s)) < faIntegral μ (fun s => u (p s))) : r p f := by
  classical
  have h := M.prob
  have hbu := M.bounded
  have hbf := bounded_act hbu f
  obtain ⟨x₀, y₀, h0⟩ := hc
  set ε := (faIntegral μ (fun s => u (p s)) - faIntegral μ (fun s => u (f s))) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  -- outcomes close to the best and to the worst
  obtain ⟨x, hx0, hx⟩ : ∃ x, u x₀ ≤ u x ∧ ∀ z, u z ≤ u x + ε := by
    obtain ⟨C, hC⟩ := hbu
    have hbd : BddAbove (Set.range u) := ⟨C, by rintro _ ⟨z, rfl⟩; exact (abs_le.1 (hC z)).2⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (s := Set.range u) ⟨u x₀, x₀, rfl⟩
      (sub_lt_self (sSup (Set.range u)) hε0)
    rcases le_total (u x₀) (u x) with hle | hle
    · exact ⟨x, hle, fun z => by linarith [le_csSup hbd (Set.mem_range_self z)]⟩
    · exact ⟨x₀, le_rfl, fun z => by linarith [le_csSup hbd (Set.mem_range_self z)]⟩
  obtain ⟨y, hy0, hy⟩ : ∃ y, u y ≤ u y₀ ∧ ∀ z, u y ≤ u z + ε := by
    obtain ⟨C, hC⟩ := hbu
    have hbd : BddBelow (Set.range u) := ⟨-C, by rintro _ ⟨z, rfl⟩; exact (abs_le.1 (hC z)).1⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (s := Set.range u) ⟨u y₀, y₀, rfl⟩
      (lt_add_of_pos_right (sInf (Set.range u)) hε0)
    rcases le_total (u y) (u y₀) with hle | hle
    · exact ⟨y, hle, fun z => by linarith [csInf_le hbd (Set.mem_range_self z)]⟩
    · exact ⟨y₀, le_rfl, fun z => by linarith [csInf_le hbd (Set.mem_range_self z)]⟩
  -- it is enough to find an act that is better than `f`, has a best value and is not much better
  have finish : ∀ (g : S → X) (x' : X), u x ≤ u x' → (∀ s, u (g s) ≤ u x') →
      (∀ s, u (g s) ≤ u (f s) + ε) → StrictPart r p g := by
    intro g x' hx' hg hgf
    obtain ⟨q, hq, hqg, hqi⟩ := M.upper_approx (by linarith : u y < u x') hg hε0 fun s => hy _
    have h1 := faIntegral_mono h (bounded_act hbu g) (hbf.add (bounded_const ε)) hgf
    rw [faIntegral_add h hbf (bounded_const ε), faIntegral_const h] at h1
    have h2 : faIntegral μ (fun s => u (q s)) < faIntegral μ (fun s => u (p s)) := by
      rw [hε] at h1 hqi
      linarith
    exact strict_pref_trans M.p1 ⟨(M.rep p q hp hq).2 h2.le, fun h' =>
      absurd ((M.rep q p hq hp).1 h') (not_le.2 h2)⟩ hqg
  by_contra hn
  have hs : StrictPart r f p := strict_of_not M.p1 hn
  let T : Set S := {s | u x < u (f s)}
  rcases (prob_nonneg h T).eq_or_lt with hT | hT
  · have h1 := (M.null hT.symm f (constAct S x)).2 f
    rw [splice_self] at h1
    refine (finish (splice f (constAct S x) T) x le_rfl (fun s => ?_) fun s => ?_).2
      (M.p1.trans _ _ _ h1 hs.1)
    · by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        exact le_rfl
      · rw [splice_notMem _ _ hsT]
        exact not_lt.1 hsT
    · by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        have : u x < u (f s) := hsT
        change u x ≤ _
        linarith
      · rw [splice_notMem _ _ hsT]
        linarith
  · obtain ⟨n, P, hP, hi⟩ := M.p6 _ _ (constAct S y) hs
    obtain ⟨i, hi'⟩ := exists_cell_pos h hP hT
    set f' := splice f (constAct S y) (P i) with hf'
    obtain ⟨z, hz⟩ := M.not_big (T := T) (W := T ∩ P i) Set.inter_subset_left hi' (f := f')
      (y := y) (x := x) (fun s hs => splice_mem _ _ hs.2) (by linarith)
    have h1 := M.cond_total hz f'
    rw [splice_self] at h1
    refine (finish (splice f' (constAct S z) T) (if u x ≤ u z then z else x) ?_ (fun s => ?_)
      fun s => ?_).2 (M.p1.trans _ _ _ h1 (hi i).1.1)
    · split_ifs with hc
      exacts [hc, le_rfl]
    · have h2 : u x ≤ u (if u x ≤ u z then z else x) := by
        split_ifs with hc
        exacts [hc, le_rfl]
      by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        change u z ≤ _
        split_ifs with hc
        exacts [le_rfl, (not_le.1 hc).le]
      · rw [splice_notMem _ _ hsT]
        refine le_trans ?_ h2
        by_cases hsP : s ∈ P i
        · rw [hf', splice_mem _ _ hsP]
          change u y ≤ _
          linarith
        · rw [hf', splice_notMem _ _ hsP]
          exact not_lt.1 hsT
    · by_cases hsT : s ∈ T
      · rw [splice_mem _ _ hsT]
        have h3 : u x < u (f s) := hsT
        change u z ≤ _
        linarith [hx z]
      · rw [splice_notMem _ _ hsT]
        by_cases hsP : s ∈ P i
        · rw [hf', splice_mem _ _ hsP]
          exact hy _
        · rw [hf', splice_notMem _ _ hsP]
          linarith

/-- An act with finitely many values and smaller expected utility is weakly worse. -/
theorem lower (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f p : S → X}
    (hp : (Set.range p).Finite)
    (hlt : faIntegral μ (fun s => u (p s)) < faIntegral μ (fun s => u (f s))) : r f p := by
  obtain ⟨x, y, hxy⟩ := hc
  refine M.dual.upper ⟨y, x, neg_lt_neg hxy⟩ hp ?_
  rw [faIntegral_neg M.prob (bounded_act M.bounded f),
    faIntegral_neg M.prob (bounded_act M.bounded p)]
  exact neg_lt_neg hlt

/-- Larger expected utility means strict preference. -/
theorem strict (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f g : S → X}
    (hlt : faIntegral μ (fun s => u (g s)) < faIntegral μ (fun s => u (f s))) :
    StrictPart r f g := by
  have h := M.prob
  have hb := M.bounded
  obtain ⟨t₂, ht₂, ht₂'⟩ := exists_between hlt
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_between ht₂
  obtain ⟨lo, hlo⟩ : ∃ lo, u lo < t₁ := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have := faIntegral_mono h (bounded_const t₁) (bounded_act hb g) fun s => hn (g s)
    rw [faIntegral_const h] at this
    linarith
  obtain ⟨hi, hhi⟩ : ∃ hi, t₂ < u hi := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have := faIntegral_mono h (bounded_act hb f) (bounded_const t₂) fun s => hn (f s)
    rw [faIntegral_const h] at this
    linarith
  have hD : 0 < u hi - u lo := by linarith
  have hval : ∀ t, u lo < t → t < u hi → ∃ p : S → X, (Set.range p).Finite ∧
      faIntegral μ (fun s => u (p s)) = t := by
    intro t h1 h2
    obtain ⟨A, -, hA⟩ := prob_part M.nonAtomic h Set.univ (t := (t - u lo) / (u hi - u lo))
      (div_nonneg (by linarith) hD.le) (by
        rw [h.univ_eq, div_le_one hD]
        linarith)
    refine ⟨bet hi lo A, finite_range_bet _ _ _, ?_⟩
    rw [faIntegral_bet h, hA, mul_div_cancel₀ _ hD.ne']
    ring
  obtain ⟨p, hp, hpt⟩ := hval t₁ hlo (by linarith)
  obtain ⟨q, hq, hqt⟩ := hval t₂ (by linarith) hhi
  have h1 := M.upper hc (f := g) hp (by rw [hpt]; exact ht₁)
  have h2 := M.lower hc (f := f) hq (by rw [hqt]; exact ht₂')
  have h3 : StrictPart r q p := by
    unfold StrictPart
    rw [M.rep q p hq hp, M.rep p q hp hq, hpt, hqt]
    exact ⟨ht₁'.le, not_le.2 ht₁'⟩
  exact pref_strict_trans M.p1 h2 (strict_pref_trans M.p1 h3 h1)

/-- Equal expected utility means weak preference, in both directions; P6 breaks a tie otherwise. -/
theorem tie (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) {f g : S → X}
    (he : faIntegral μ (fun s => u (f s)) = faIntegral μ (fun s => u (g s))) : r f g := by
  have h := M.prob
  have hb := M.bounded
  by_contra hn
  have hs : StrictPart r g f := strict_of_not M.p1 hn
  obtain ⟨x₀, y₀, h0⟩ := id hc
  have hconst : ∀ (z : X) {n : ℕ} {P : Fin n → Set S}, IsEventPartition P →
      ∑ i, evInt μ (fun s => u (constAct S z s)) (P i) = u z := fun z n P hP =>
    (evInt_partition h (bounded_const (u z)) hP).trans (faIntegral_const h (u z))
  rcases lt_or_ge (u y₀) (faIntegral μ fun s => u (g s)) with hV | hV
  · obtain ⟨n, P, hP, hi⟩ := M.p6 _ _ (constAct S y₀) hs
    obtain ⟨i, -, hlt⟩ : ∃ i ∈ Finset.univ, evInt μ (fun s => u (constAct S y₀ s)) (P i) <
        evInt μ (fun s => u (g s)) (P i) := by
      refine Finset.exists_lt_of_sum_lt ?_
      rwa [hconst y₀ hP, evInt_partition h (bounded_act hb g) hP]
    refine (hi i).1.2 (M.strict hc ?_).1
    rw [he, faIntegral_splice h u (bounded_act hb _) (bounded_act hb _),
      ← evInt_compl h (bounded_act hb g) (P i)]
    linarith
  · obtain ⟨n, P, hP, hi⟩ := M.p6 _ _ (constAct S x₀) hs
    obtain ⟨i, -, hlt⟩ : ∃ i ∈ Finset.univ, evInt μ (fun s => u (f s)) (P i) <
        evInt μ (fun s => u (constAct S x₀ s)) (P i) := by
      refine Finset.exists_lt_of_sum_lt ?_
      rw [hconst x₀ hP, evInt_partition h (bounded_act hb f) hP]
      linarith
    refine (hi i).2.2 (M.strict hc ?_).1
    rw [← he, faIntegral_splice h u (bounded_act hb _) (bounded_act hb _),
      ← evInt_compl h (bounded_act hb f) (P i)]
    linarith

/-- **Expected utility for all acts** (Gilboa, p. 161): under P7 the representation extends from the
acts with finitely many values to all acts. -/
theorem represents (M : SimpleModel μ u r) (hc : ∃ x y, u y < u x) : RepresentsEU μ u r := by
  intro f g
  constructor
  · intro hr
    by_contra hn
    exact (M.strict hc (not_le.1 hn)).2 hr
  · intro hle
    rcases hle.eq_or_lt with he | hlt
    · exact M.tie hc he.symm
    · exact (M.strict hc hlt).1

end SimpleModel

end Gilboa.Savage
