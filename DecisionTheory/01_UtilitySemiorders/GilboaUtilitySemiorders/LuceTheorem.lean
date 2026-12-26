/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaUtilitySemiorders.Semiorders
import GilboaUtilitySemiorders.UtilityClaims

/-!
# Luce's theorem and interval relations

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1, pp. 97-99.
Theorem 2: on a finite set the semi-orders are exactly the relations represented by a utility with
the constant just noticeable difference one. The book gives no proof. The stronger statement of
comment 3 (p. 98), that the same utility also ranks the indirect preference `Q`, is proved here
directly: alternatives are added in increasing order of the weak order associated with `Q`, and
every new utility is placed strictly between the finitely many lower and upper bounds that the
earlier ones impose. No two utilities differ by exactly one at any stage.

The file also has the representation of interval relations on finite sets (comment 2) and the
obstacles on infinite sets (comment 4).
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop}

/-- Alternatives not separated by `Q` in either direction have the same strict comparisons. -/
theorem luce_same_trace (h : IsSemiorder P) {a b : X} (hab : ¬ IndirectPref P a b)
    (hba : ¬ IndirectPref P b a) (x : X) : (P a x ↔ P b x) ∧ (P x a ↔ P x b) := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  have h1 := (not_indirectPref_iff h.l1 ht b a).mp hab
  have h2 := (not_indirectPref_iff h.l1 ht a b).mp hba
  exact ⟨⟨h1.1 x, h2.1 x⟩, ⟨h2.2 x, h1.2 x⟩⟩

/-- The inductive construction for Theorem 2. On every finite set of alternatives there is a
utility that represents `P` with threshold one, never with a difference of exactly one, and that
also represents `Q`. The function `f` is a utility for the weak order associated with `Q`. -/
theorem luce_finset (h : IsSemiorder P) {f : X → ℝ}
    (hf : ∀ x y, IndirectPref P x y ↔ f y < f x) (s : Finset X) :
    ∃ u : X → ℝ, ∀ x ∈ s, ∀ y ∈ s, (P x y → u y + 1 < u x) ∧ (¬ P x y → u x < u y + 1) ∧
      (f y < f x → u y < u x) ∧ (f y = f x → u y = u x) := by
  classical
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  have hup : ∀ {x y : X}, f y ≤ f x → (∀ z, P y z → P x z) ∧ ∀ z, P z x → P z y := fun hxy =>
    (not_indirectPref_iff h.l1 ht _ _).mp fun hq => absurd ((hf _ _).mp hq) (not_lt.mpr hxy)
  have hPf : ∀ {x y : X}, P x y → f y < f x := fun hxy =>
    (hf _ _).mp (indirectPref_of_pref h.l1 hxy)
  induction s using Finset.induction_on_max_value f with
  | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha hmax ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨t, h1, h2, h3, h4⟩ : ∃ t : ℝ, (∀ x ∈ s, P a x → u x + 1 < t) ∧
        (∀ x ∈ s, ¬ P a x → t < u x + 1) ∧ (∀ x ∈ s, f x < f a → u x < t) ∧
        ∀ x ∈ s, f x = f a → u x = t := by
      by_cases hb : ∃ b ∈ s, f b = f a
      · obtain ⟨b, hb, he⟩ := hb
        have hP : ∀ x, P a x ↔ P b x := fun x => ⟨(hup he.ge).1 x, (hup he.le).1 x⟩
        exact ⟨u b, fun x hx hax => (hu b hb x hx).1 ((hP x).mp hax),
          fun x hx hax => (hu b hb x hx).2.1 fun h' => hax ((hP x).mpr h'),
          fun x hx hlt => (hu b hb x hx).2.2.1 (he ▸ hlt),
          fun x hx heq => (hu b hb x hx).2.2.2 (heq.trans he.symm)⟩
      · push Not at hb
        obtain ⟨t, hlo, hhi⟩ := Finset.exists_between'
          (s.image u ∪ (s.filter fun x => P a x).image fun x => u x + 1)
          ((s.filter fun x => ¬ P a x).image fun x => u x + 1) (by
            intro p hp q hq
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_filter] at hy
            rcases Finset.mem_union.mp hp with hp | hp
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
              exact (hu x hx y hy.1).2.1 fun hxy => hy.2 ((hup (hmax x hx)).1 y hxy)
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
              rw [Finset.mem_filter] at hx
              have hlt : f x < f y := lt_of_not_ge fun hle => hy.2 ((hup hle).2 a hx.2)
              linarith [(hu y hy.1 x hx.1).2.2.1 hlt])
        exact ⟨t, fun x hx hax => hlo _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hax⟩, rfl⟩)),
          fun x hx hax => hhi _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hax⟩, rfl⟩),
          fun x hx _ => hlo _ (Finset.mem_union_left _ (Finset.mem_image_of_mem u hx)),
          fun x hx he => absurd he (hb x hx)⟩
    have hne : ∀ x ∈ s, x ≠ a := fun x hx he => ha (he ▸ hx)
    refine ⟨Function.update u a t, fun x hx y hy => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs <;>
      rcases Finset.mem_insert.mp hy with rfl | hys
    · exact ⟨fun hp => absurd hp (h.l1 _), fun _ => by linarith,
        fun hlt => absurd hlt (lt_irrefl _), fun _ => rfl⟩
    · rw [Function.update_self, Function.update_of_ne (hne y hys)]
      exact ⟨h1 y hys, h2 y hys, h3 y hys, h4 y hys⟩
    · rw [Function.update_self, Function.update_of_ne (hne x hxs)]
      have hle : u x ≤ t := (hmax x hxs).lt_or_eq.elim (fun h' => (h3 x hxs h').le)
        fun h' => (h4 x hxs h').le
      exact ⟨fun hp => absurd (hPf hp) (not_lt.mpr (hmax x hxs)), fun _ => by linarith,
        fun hlt => absurd hlt (not_lt.mpr (hmax x hxs)), fun he => (h4 x hxs he.symm).symm⟩
    · rw [Function.update_of_ne (hne x hxs), Function.update_of_ne (hne y hys)]
      exact hu x hxs y hys

/-- **Theorem 2 with indirect preference** (Gilboa, comment 3, pp. 98-99). A semi-order on a
finite set has an L-representation by a function that simultaneously represents `Q`. Moreover no
two utilities need differ by exactly the just noticeable difference. -/
theorem theorem_2_indirect [Finite X] (h : IsSemiorder P) :
    ∃ u : X → ℝ, (∀ x y, P x y ↔ 1 < u x - u y) ∧
      (∀ x y, IndirectPref P x y ↔ 0 < u x - u y) ∧ ∀ x y, u x - u y ≠ 1 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨hr, hs, _⟩ := claim_7_4_Q_weak_order h
  obtain ⟨f, hf⟩ := claim_7_2_finite hr
  have hf' : ∀ x y, IndirectPref P x y ↔ f y < f x := fun x y => by
    rw [← strict_iff_utility_lt hf x y, hs]
  obtain ⟨u, hu⟩ := luce_finset h hf' Finset.univ
  have hu := fun x y => hu x (Finset.mem_univ x) y (Finset.mem_univ y)
  refine ⟨u, fun x y => ⟨fun hp => ?_, fun hlt => ?_⟩, fun x y => ⟨fun hq => ?_, fun hlt => ?_⟩,
    fun x y he => ?_⟩
  · linarith [(hu x y).1 hp]
  · by_contra hp
    linarith [(hu x y).2.1 hp]
  · linarith [(hu x y).2.2.1 ((hf' x y).mp hq)]
  · refine (hf' x y).mpr (lt_of_not_ge fun hle => ?_)
    rcases hle.lt_or_eq with h' | h'
    · linarith [(hu y x).2.2.1 h']
    · linarith [(hu y x).2.2.2 h']
  · by_cases hp : P x y
    · linarith [(hu x y).1 hp]
    · linarith [(hu x y).2.1 hp]

/-- **Theorem 2** (Luce; Gilboa, p. 97). On a finite set a relation is a semi-order if and only if
some real-valued function L-represents it. -/
theorem theorem_2 [Finite X] (P : X → X → Prop) :
    IsSemiorder P ↔ ∃ u : X → ℝ, LRepresents u P :=
  ⟨fun h => (theorem_2_indirect h).imp fun _ hu => hu.1,
    fun ⟨_, hu⟩ => semiorder_of_jnd zero_le_one hu⟩

/-- Every L-representation, on any set, respects indirect preference in one direction: `x Q y`
implies `u x > u y`. -/
theorem claim_7_4_Q_sound {u : X → ℝ} (hu : LRepresents u P) {x y : X}
    (h : IndirectPref P x y) : 0 < u x - u y := by
  rcases h with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · have h3 := (hu _ _).mp h1
    have h4 := not_lt.mp fun h' => h2.2 ((hu _ _).mpr h')
    linarith
  · have h3 := (hu _ _).mp h2
    have h4 := not_lt.mp fun h' => h1.2 ((hu _ _).mpr h')
    linarith

/-- The converse can fail, so the simultaneous representation of `Q` is a property of a suitable
choice of `u` and not of every L-representation. -/
theorem claim_7_4_Q_not_automatic :
    ∃ (P : Bool → Bool → Prop) (u : Bool → ℝ), LRepresents u P ∧
      ¬ ∀ x y, IndirectPref P x y ↔ 0 < u x - u y := by
  refine ⟨fun _ _ => False, fun b => if b then 1 / 2 else 0, ?_, fun h => ?_⟩
  · intro x y
    cases x <;> cases y <;> norm_num
  · have := (h true false).mpr (by norm_num)
    rcases this with ⟨_, h1, _⟩ | ⟨_, _, h1⟩ <;> exact h1

/-- `b` and `e` represent `P` by intervals `[b x, e x]`: strict preference means that the whole
interval of `x` lies above that of `y` (Gilboa, p. 98). -/
def IntervalRepresents (b e : X → ℝ) (P : X → X → Prop) : Prop :=
  (∀ x, b x ≤ e x) ∧ ∀ x y, P x y ↔ e y < b x

/-- The comparison of end points says that every point of the interval of `x` exceeds every point
of the interval of `y` (Gilboa, p. 98). -/
theorem claim_7_4_interval_meaning {b e : X → ℝ} (h : IntervalRepresents b e P) (x y : X) :
    P x y ↔ ∀ s ∈ Set.Icc (b x) (e x), ∀ t ∈ Set.Icc (b y) (e y), t < s := by
  rw [h.2]
  exact ⟨fun hlt s hs t ht => ht.2.trans_lt (hlt.trans_le hs.1),
    fun hall => hall _ ⟨le_rfl, h.1 x⟩ _ ⟨h.1 y, le_rfl⟩⟩

/-- A relation represented by intervals is an interval relation, on any set. -/
theorem intervalOrder_of_represents {b e : X → ℝ} (h : IntervalRepresents b e P) :
    IsIntervalOrder P := by
  refine ⟨fun x hx => absurd ((h.2 x x).mp hx) (not_lt.mpr (h.1 x)), ?_⟩
  rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
  have h1 := (h.2 _ _).mp h1
  have h3 := (h.2 _ _).mp h3
  have h2 := not_lt.mp fun h' => h2.2 ((h.2 _ _).mpr h')
  exact (h.2 _ _).mpr (h3.trans_le (h2.trans h1.le))

/-- **Fishburn's theorem** (Gilboa, comment 2, p. 98): on a finite set a relation is an interval
relation if and only if it is represented by intervals. -/
theorem claim_7_4_fishburn [Finite X] (P : X → X → Prop) :
    IsIntervalOrder P ↔ ∃ b e : X → ℝ, IntervalRepresents b e P := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => intervalOrder_of_represents h⟩
  let b : X → ℝ := fun x => ({y | P x y}.ncard : ℝ)
  have hmax : ∀ y, ∃ m, ¬ P m y ∧ ∀ z, ¬ P z y → b z ≤ b m := fun y =>
    Set.exists_max_image {z | ¬ P z y} b (Set.toFinite _) ⟨y, h.l1 y⟩
  choose m hm hb using hmax
  refine ⟨b, fun y => b (m y), fun y => hb y y (h.l1 y), fun x y => ⟨fun hp => ?_, fun hlt => ?_⟩⟩
  · have hss : {z | P (m y) z} ⊂ {z | P x z} :=
      ⟨fun z hz => h.nested hp (hm y) hz, fun hsub => hm y (hsub hp)⟩
    exact Nat.cast_lt.mpr (Set.ncard_lt_ncard hss)
  · by_contra hp
    exact absurd (hb y x hp) (not_le.mpr hlt)

/-- **Formula (14)** (Gilboa, p. 98): `u` represents `P` with a just noticeable difference that
varies with the lower alternative. -/
def VariableJndRepresents (u δ : X → ℝ) (P : X → X → Prop) : Prop :=
  (∀ x, 0 ≤ δ x) ∧ ∀ x y, P x y ↔ δ y < u x - u y

/-- Interval representations and formula (14) are equivalent (Gilboa, p. 98), by `u = b` and
`δ = e - b`; conversely `b = u` and `e = u + δ`. -/
theorem claim_7_4_formula_14 (P : X → X → Prop) :
    (∀ b e : X → ℝ, IntervalRepresents b e P → VariableJndRepresents b (fun x => e x - b x) P) ∧
      ∀ u δ : X → ℝ, VariableJndRepresents u δ P →
        IntervalRepresents u (fun x => u x + δ x) P := by
  refine ⟨fun b e h => ⟨fun x => sub_nonneg.mpr (h.1 x), fun x y => (h.2 x y).trans ?_⟩,
    fun u δ h => ⟨fun x => le_add_of_nonneg_right (h.1 x), fun x y => (h.2 x y).trans ?_⟩⟩
  · exact (sub_lt_sub_iff_right _).symm
  · constructor <;> intro h' <;> linarith

/-- On a finite set the interval relations are the relations with a variable just noticeable
difference, as the semi-orders are those with a constant one (Gilboa, p. 98). -/
theorem claim_7_4_variable_and_constant [Finite X] (P : X → X → Prop) :
    (IsIntervalOrder P ↔ ∃ u δ : X → ℝ, VariableJndRepresents u δ P) ∧
      (IsSemiorder P ↔ ∃ u : X → ℝ, VariableJndRepresents u (fun _ => 1) P) := by
  constructor
  · rw [claim_7_4_fishburn]
    exact ⟨fun ⟨b, e, h⟩ => ⟨_, _, (claim_7_4_formula_14 P).1 b e h⟩,
      fun ⟨u, δ, h⟩ => ⟨_, _, (claim_7_4_formula_14 P).2 u δ h⟩⟩
  · rw [theorem_2]
    exact ⟨fun ⟨u, h⟩ => ⟨u, fun _ => zero_le_one, h⟩, fun ⟨u, h⟩ => ⟨u, h.2⟩⟩

/-- The strict part of a weak order is a semi-order, its absence of preference is the original
indifference, and its indirect preference is the strict preference itself. -/
theorem semiorder_of_rational {r : X → X → Prop} (hr : Rational r) :
    IsSemiorder (Strict r) ∧ IndirectPref (Strict r) = Strict r := by
  have hI : ∀ {x y}, Indiff (Strict r) x y → r x y ∧ r y x := fun {x y} h => by
    have h1 := h.1
    have h2 := h.2
    rw [proposition_1_9a hr.1] at h1 h2
    exact ⟨not_not.mp h2, not_not.mp h1⟩
  refine ⟨⟨fun x h => h.2 h.1, ?_, ?_⟩, ?_⟩
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    exact strict_weak_trans hr.2 (strict_weak_trans hr.2 h1 (hI h2).1) h3.1
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    exact strict_weak_trans hr.2 (strict_weak_trans hr.2 h1 h2.1) (hI h3).1
  · funext x y
    refine propext ⟨?_, fun h => indirectPref_of_pref (fun x h => h.2 h.1) h⟩
    rintro (⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
    · exact strict_weak_trans hr.2 h1 (hI h2).1
    · exact weak_strict_trans hr.2 (hI h1).1 h2

/-- **The first difficulty on infinite sets** (Gilboa, p. 99): without separability the indirect
preference of a semi-order need not have any numerical representation. The strict lexicographic
order of the unit square is an example. -/
theorem claim_7_4_first_difficulty :
    IsSemiorder (Strict LexicographicPreference) ∧
      ¬ ∃ u : UnitSegment × UnitSegment → ℝ,
        ∀ x y, IndirectPref (Strict LexicographicPreference) x y ↔ 0 < u x - u y := by
  obtain ⟨h1, h2⟩ := semiorder_of_rational lexicographic_rational
  refine ⟨h1, fun ⟨u, hu⟩ => claim_7_1_debreu_not_representable ⟨u, fun x y => ?_⟩⟩
  have h := hu y x
  rw [h2, proposition_1_9a lexicographic_rational.1, sub_pos] at h
  rw [← not_lt, ← h, not_not]

/-- An infinite sequence of strict preferences lowers an L-representation by more than one at
each step. -/
theorem lRepresents_chain {u : X → ℝ} (hu : LRepresents u P) {x : ℕ → X}
    (hx : ∀ n, P (x n) (x (n + 1))) (n : ℕ) : u (x n) ≤ u (x 0) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (hu _ _).mp (hx n)
    push_cast
    linarith

/-- **The second difficulty on infinite sets** (Gilboa, p. 99): an infinite sequence
`x 0 P x 1 P ...` whose members are all strictly preferred to one alternative excludes an
L-representation. -/
theorem claim_7_4_second_difficulty {x : ℕ → X} {y : X} (hx : ∀ n, P (x n) (x (n + 1)))
    (hy : ∀ n, P (x n) y) : ¬ ∃ u : X → ℝ, LRepresents u P := by
  rintro ⟨u, hu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (u (x 0) - u y)
  linarith [lRepresents_chain hu hx n, (hu _ _).mp (hy n)]

/-- The second difficulty occurs on a countable set, where the first one is absent: for the natural
numbers with a last element, smaller numbers being better, the relation is a semi-order, its
indirect preference has a utility, and it has no L-representation. -/
theorem claim_7_4_second_difficulty_example :
    IsSemiorder (fun x y : WithTop ℕ => x < y) ∧
      (∃ u : WithTop ℕ → ℝ,
        ∀ x y, IndirectPref (fun x y : WithTop ℕ => x < y) x y ↔ 0 < u x - u y) ∧
      ¬ ∃ u : WithTop ℕ → ℝ, LRepresents u fun x y : WithTop ℕ => x < y := by
  have hr : Rational fun x y : WithTop ℕ => x ≤ y :=
    ⟨fun x y => le_total x y, fun _ _ _ => le_trans⟩
  have hs : (Strict fun x y : WithTop ℕ => x ≤ y) = fun x y => x < y := by
    funext x y
    exact propext lt_iff_le_not_ge.symm
  have h := semiorder_of_rational hr
  rw [hs] at h
  refine ⟨h.1, ?_, claim_7_4_second_difficulty (x := fun n : ℕ => (n : WithTop ℕ)) (y := ⊤)
    (fun n => WithTop.coe_lt_coe.mpr n.lt_succ_self) fun n => WithTop.coe_lt_top n⟩
  have : Countable (WithTop ℕ) := inferInstanceAs (Countable (Option ℕ))
  obtain ⟨u, hu⟩ := claim_7_2_countable hr
  refine ⟨u, fun x y => ?_⟩
  rw [h.2, sub_pos, ← strict_iff_utility_lt hu x y, hs]

end Gilboa.UtilitySemiorders
