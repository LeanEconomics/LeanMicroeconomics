/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Lattice
import StrzaleckiFechnerTransitivity.StochasticTransitivity

/-!
# Moderate utility

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (pp. 40-41): Axiom 3.31 and Proposition 3.32
(He and Natenzon). The book cites the result without a proof; the proof here is our own.

* `ModerateUtilityRep v d F ρ`: `ρ(x, y) = F((v(x) - v(y)) / d(x, y))` for `x ≠ y`, where `d` is a
  metric and `F` is strictly increasing with `F(-t) = 1 - F(t)` on the set `D` of all ratios with
  `x ≠ y`. The book does not say what `0/0` means for `x = y`; we ask for the formula only for
  `x ≠ y`. With `0/0 = 0` it can be had for all `x, y`.
* Necessity of MST⁺ holds for every set `X`. For sufficiency let `v(x)` be the number of
  alternatives `z` with `x ≽* z`, let `q(x, y) = max (ρ(x, y), ρ(y, x))` and take
  `d(x, y) = |v(x) - v(y)| (1 + exp(-M q(x, y)))` if `v(x) ≠ v(y)`, and `d(x, y) = 1` if `x ≠ y` but
  `v(x) = v(y)`. For large `M` all distances are so close to `|v(x) - v(y)|` that only the triangle
  inequalities along `x ≽* y ≽* z` matter, and these reduce to
  `(v(x) - v(z)) exp(-M q(x, z)) ≤ max (exp(-M q(x, y)), exp(-M q(y, z)))`, which is MST⁺.
* If all binary choice probabilities are positive, `F` can be a continuous strictly increasing
  function from `ℝ` to `(0, 1)`. If some binary probability is one, `F` cannot be strictly
  increasing on `ℝ` with values in `[0, 1]`, so the "appropriate domain" of the book is needed.
* The representation of weak transitivity with a semimetric (p. 41) is proved as well, and an
  example shows that Proposition 3.32 fails for some infinite `X`.
-/

namespace Strzalecki.FechnerTransitivity

open Filter Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST)

variable {X : Type*}

/-! ### Definitions -/

/-- A **semimetric**: a distance that need not satisfy the triangle inequality (Strzalecki,
p. 41). -/
structure IsDistanceSemimetric (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x

/-- A **distance metric** `d : X × X → ℝ₊` (Strzalecki, p. 40). -/
structure IsDistanceMetric (d : X → X → ℝ) : Prop where
  semimetric : IsDistanceSemimetric d
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- The distance of a metric space is a distance metric. -/
theorem isDistanceMetric_dist (Y : Type*) [MetricSpace Y] :
    IsDistanceMetric (fun x y : Y => dist x y) :=
  ⟨⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm⟩, dist_triangle⟩

theorem IsDistanceSemimetric.pos {d : X → X → ℝ} (h : IsDistanceSemimetric d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (h.nonneg x y) fun he => hxy ((h.eq_zero_iff x y).1 he.symm)

/-- The domain `D` of `F`: all ratios `(v(x) - v(y)) / d(x, y)` with `x ≠ y`. -/
def utilityRatios (v : X → ℝ) (d : X → X → ℝ) : Set ℝ :=
  {t | ∃ x y, x ≠ y ∧ (v x - v y) / d x y = t}

/-- The formula of the moderate utility model: `ρ(x, y) = F((v(x) - v(y)) / d(x, y))` for `x ≠ y`,
with `F` strictly increasing and `F(-t) = 1 - F(t)` on the set of all ratios. -/
structure RatioRep (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, x ≠ y → ρ.binary x y = F ((v x - v y) / d x y)
  strictMonoOn : StrictMonoOn F (utilityRatios v d)
  symm : ∀ t ∈ utilityRatios v d, F (-t) = 1 - F t

/-- **Moderate utility** (Strzalecki, p. 40): `ρ(x, y) = F((v(x) - v(y)) / d(x, y))` with a distance
metric `d`. -/
structure ModerateUtilityRep (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  metric : IsDistanceMetric d
  ratio : RatioRep v d F ρ

/-- `ρ` has a **moderate utility representation** (Strzalecki, p. 40). -/
def HasModerateUtilityRep (ρ : SCF X) : Prop :=
  ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ), ModerateUtilityRep v d F ρ

/-! ### Necessity -/

/-- In a ratio representation, `ρ(x, y) ≥ 1/2` iff `v(x) ≥ v(y)`. -/
theorem RatioRep.half_le_iff {v : X → ℝ} {d : X → X → ℝ} {F : ℝ → ℝ} {ρ : SCF X}
    (h : RatioRep v d F ρ) (hd : IsDistanceSemimetric d) {x y : X} :
    1 / 2 ≤ ρ.binary x y ↔ v y ≤ v x := by
  by_cases hxy : x = y
  · subst hxy
    simp only [ρ.binary_self, le_refl]
  have h1 : ∀ a b : X, a ≠ b → v a < v b → ρ.binary a b < 1 / 2 := by
    intro a b hab hlt
    have hr : (v a - v b) / d a b < (v b - v a) / d b a := by
      rw [hd.symm b a]
      exact div_lt_div_of_pos_right (by linarith) (hd.pos hab)
    have h2 := h.strictMonoOn ⟨a, b, hab, rfl⟩ ⟨b, a, Ne.symm hab, rfl⟩ hr
    rw [← h.binary_eq a b hab, ← h.binary_eq b a (Ne.symm hab)] at h2
    linarith [ρ.binary_add a b]
  constructor
  · intro h2
    by_contra! h3
    linarith [h1 x y hxy h3]
  · intro h2
    rcases h2.lt_or_eq with h3 | h3
    · linarith [h1 y x (Ne.symm hxy) h3, ρ.binary_add x y]
    · have h4 := h.symm _ ⟨x, y, hxy, rfl⟩
      rw [h.binary_eq x y hxy]
      rw [h3, sub_self, zero_div, neg_zero] at h4
      rw [h3, sub_self, zero_div]
      linarith

/-- The mediant inequality: if `a/p, b/q ≥ 0` and `r ≤ p + q`, then `(a + b)/r` is strictly above
the smaller one of `a/p` and `b/q`, or all three are equal. -/
theorem moderate_mediant {a b p q r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hrpq : r ≤ p + q) : a / p < (a + b) / r ∨ b / q < (a + b) / r ∨
      (a / p = (a + b) / r ∧ b / q = (a + b) / r) := by
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : 0 ≤ (a + b) / r := by positivity
  have e : (a + b) / r * r = a + b := div_mul_cancel₀ _ hr.ne'
  have e1 : (a + b) / r * p ≤ a := (le_div_iff₀ hp).1 h1
  have e2 : (a + b) / r * q ≤ b := (le_div_iff₀ hq).1 h2
  have e3 : (a + b) / r * r ≤ (a + b) / r * (p + q) := mul_le_mul_of_nonneg_left hrpq hs
  refine h3 ?_ ?_
  · rw [div_eq_iff hp.ne']
    linarith
  · rw [div_eq_iff hq.ne']
    linarith

/-- **Proposition 3.32, necessity** (Strzalecki, p. 41), for every set `X`: a moderate utility model
satisfies MST⁺. -/
theorem proposition_3_32_necessary {ρ : SCF X} (h : HasModerateUtilityRep ρ) : MSTPlus ρ := by
  obtain ⟨v, d, F, hd, h⟩ := h
  have hd' := hd.semimetric
  intro x y z hxy hyz
  have a := (h.half_le_iff hd').1 hxy
  have b := (h.half_le_iff hd').1 hyz
  unfold StochPref at hxy hyz
  by_cases e1 : x = y
  · subst e1
    rw [ρ.binary_self, min_eq_left hyz]
    rcases hyz.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h1⟩
  by_cases e2 : y = z
  · subst e2
    rw [ρ.binary_self, min_eq_right hxy]
    rcases hxy.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1.symm⟩
  by_cases e3 : x = z
  · subst e3
    have h1 := ρ.binary_add x y
    right
    rw [ρ.binary_self]
    constructor <;> linarith
  have hD : ∀ a b, a ≠ b → (v a - v b) / d a b ∈ utilityRatios v d := fun a b hab =>
    ⟨a, b, hab, rfl⟩
  have e : v x - v z = (v x - v y) + (v y - v z) := by ring
  rw [h.binary_eq x y e1, h.binary_eq y z e2, h.binary_eq x z e3]
  have hm := moderate_mediant (sub_nonneg.2 a) (sub_nonneg.2 b) (hd'.pos e1) (hd'.pos e2)
    (hd'.pos e3) (hd.triangle x y z)
  rw [← e] at hm
  rcases hm with h1 | h1 | ⟨h1, h2⟩
  · exact Or.inl ((min_le_left _ _).trans_lt (h.strictMonoOn (hD x y e1) (hD x z e3) h1))
  · exact Or.inl ((min_le_right _ _).trans_lt (h.strictMonoOn (hD y z e2) (hD x z e3) h1))
  · exact Or.inr ⟨by rw [h1], by rw [h1, h2]⟩

/-! ### Tools for sufficiency -/

/-- **A utility for the stochastic preference** on a finite set: under weak stochastic transitivity
let `v(x)` be the number of `z` with `x ≽* z`. Differences of `v` are whole numbers. -/
theorem exists_stochPref_utility [Finite X] {ρ : SCF X} (h : WST ρ) :
    ∃ (v : X → ℝ) (N : ℝ), 1 ≤ N ∧ (∀ x y, StochPref ρ x y ↔ v y ≤ v x) ∧
      (∀ x y, v y < v x → v y + 1 ≤ v x) ∧ ∀ x y, v x - v y ≤ N := by
  classical
  have := Fintype.ofFinite X
  let c : X → ℕ := fun x => (Finset.univ.filter fun z => StochPref ρ x z).card
  have h1 : ∀ x y, StochPref ρ x y → c y ≤ c x := fun x y hxy =>
    Finset.card_le_card fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact h x y z hxy hz
  have h2 : ∀ x y, ¬ StochPref ρ x y → c x < c y := fun x y hxy => by
    have hyx := (stochPref_total ρ x y).resolve_left hxy
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨y, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact h y x z hyx hz
    · simpa using stochPref_refl ρ y
    · simpa using hxy
  refine ⟨fun x => c x, Fintype.card X + 1, by simp, fun x y => ?_, fun x y hlt => ?_,
    fun x y => ?_⟩
  · rw [Nat.cast_le]
    exact ⟨h1 x y, fun hle => by_contra fun hn => absurd (h2 x y hn) (not_lt.2 hle)⟩
  · change (c y : ℝ) < c x at hlt
    change (c y : ℝ) + 1 ≤ c x
    exact_mod_cast hlt
  · have h3 : (c x : ℝ) ≤ Fintype.card X := by exact_mod_cast Finset.card_le_univ _
    have h4 : (0 : ℝ) ≤ c y := Nat.cast_nonneg _
    linarith

/-- Given finitely many positive numbers `c`, all numbers `N exp(-M c)` are at most one for some
large `M`. -/
theorem exists_exp_scale {ι : Type*} [Finite ι] (N : ℝ) (c : ι → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, 0 < c i → N * Real.exp (-M * c i) ≤ 1 := by
  have h1 : ∀ i, ∀ᶠ M : ℝ in atTop, 0 < c i → N * Real.exp (-M * c i) ≤ 1 := by
    intro i
    by_cases hc : 0 < c i
    · have h2 : Tendsto (fun M : ℝ => N * Real.exp (-M * c i)) atTop (nhds (N * 0)) := by
        refine Tendsto.const_mul N (Real.tendsto_exp_atBot.comp ?_)
        simp only [neg_mul]
        exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hc)
      rw [mul_zero] at h2
      exact (h2.eventually_lt_const one_pos).mono fun _ h _ => h.le
    · exact Eventually.of_forall fun _ h => absurd h hc
  obtain ⟨M, h2, h3⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 h1)).exists
  exact ⟨M, h2, h3⟩

/-- **From ordinal data to `F`**: if `q` orders the pairs as `ρ` does and `q(y, x) = -q(x, y)`, then
`ρ(x, y) = F(q(x, y))` for all `x, y`, with `F` strictly increasing and symmetric on the values
of `q`. -/
theorem exists_ratio_transform {ρ : SCF X} {q : X → X → ℝ}
    (h : ∀ x y z w, ρ.binary z w ≤ ρ.binary x y ↔ q z w ≤ q x y) (hs : ∀ x y, q y x = -q x y) :
    ∃ F : ℝ → ℝ, (∀ x y, ρ.binary x y = F (q x y)) ∧ StrictMonoOn F {t | ∃ x y, q x y = t} ∧
      ∀ t ∈ {t | ∃ x y, q x y = t}, F (-t) = 1 - F t := by
  classical
  let F : ℝ → ℝ := fun t => if ht : ∃ x y, q x y = t then ρ.binary ht.choose ht.choose_spec.choose
    else 0
  have hF : ∀ x y, F (q x y) = ρ.binary x y := fun x y => by
    have ht : ∃ a b, q a b = q x y := ⟨x, y, rfl⟩
    have h1 : F (q x y) = ρ.binary ht.choose ht.choose_spec.choose := dite_eq_left ht
    have h2 := ht.choose_spec.choose_spec
    rw [h1]
    exact le_antisymm ((h _ _ _ _).2 h2.le) ((h _ _ _ _).2 h2.ge)
  refine ⟨F, fun x y => (hF x y).symm, ?_, ?_⟩
  · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
    rw [hF, hF, ← not_le, h, not_le]
    exact hlt
  · rintro _ ⟨x, y, rfl⟩
    rw [← hs, hF, hF, binary_swap]

/-- The scale of the ratios: `s(p) = 1/(1 + exp(-M p))` for `p > 1/2`, `s(1/2) = 0` and
`s(1 - p) = -s(p)`. -/
noncomputable def moderateScale (M p : ℝ) : ℝ :=
  if 1 / 2 < p then 1 / (1 + Real.exp (-M * p)) else
    if p = 1 / 2 then 0 else -(1 / (1 + Real.exp (-M * (1 - p))))

theorem moderateScale_strictMono {M : ℝ} (hM : 0 < M) : StrictMono (moderateScale M) := by
  have hpos : ∀ t : ℝ, 0 < 1 / (1 + Real.exp t) := fun t => by positivity
  have hanti : ∀ s t : ℝ, s < t → 1 / (1 + Real.exp (-M * s)) < 1 / (1 + Real.exp (-M * t)) := by
    intro s t hst
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have : Real.exp (-M * t) < Real.exp (-M * s) := Real.exp_lt_exp.2 (by nlinarith)
    linarith
  intro p r hpr
  unfold moderateScale
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact hanti p r hpr
    | linarith [hpos (-M * p), hpos (-M * r), hpos (-M * (1 - p)), hpos (-M * (1 - r))]
    | exact absurd (lt_of_le_of_ne (not_lt.1 ‹¬ 1 / 2 < r›) ‹¬ r = 1 / 2›) (by linarith)
    | exact neg_lt_neg (hanti _ _ (by linarith))

/-! ### Sufficiency -/

variable {v : X → ℝ} {N : ℝ} {e : X → X → ℝ}

variable (v e) in
open Classical in
/-- The distance of the proof: `|v(x) - v(y)| (1 + e(x, y))`, replaced by one for `x ≠ y` with
`v(x) = v(y)`. -/
noncomputable def moderateDist (x y : X) : ℝ :=
  if x = y then 0 else if v x = v y then 1 else |v x - v y| * (1 + e x y)

theorem moderateDist_symm (he : ∀ x y, e x y = e y x) (x y : X) :
    moderateDist v e x y = moderateDist v e y x := by
  by_cases hxy : x = y
  · rw [hxy]
  by_cases hv : v x = v y
  · simp only [moderateDist, hxy, Ne.symm hxy, hv, ↓reduceIte]
  · simp only [moderateDist, hxy, Ne.symm hxy, hv, Ne.symm hv, ↓reduceIte, he x y,
      abs_sub_comm (v x) (v y)]

/-- `d(x, y)` lies between `max (1, |v(x) - v(y)|)` and `|v(x) - v(y)| + 1`. -/
theorem moderateDist_bounds (hv : ∀ x y, v y < v x → v y + 1 ≤ v x) (hN : ∀ x y, v x - v y ≤ N)
    (he : ∀ x y, 0 < e x y) (heN : ∀ x y, N * e x y ≤ 1) {x y : X} (hxy : x ≠ y) :
    1 ≤ moderateDist v e x y ∧ |v x - v y| ≤ moderateDist v e x y ∧
      moderateDist v e x y ≤ |v x - v y| + 1 := by
  have h1 := he x y
  have h2 := heN x y
  simp only [moderateDist, hxy, ↓reduceIte]
  split_ifs with h
  · rw [h, sub_self, abs_zero]
    norm_num
  · have h3 : 1 ≤ |v x - v y| := by
      rcases lt_or_gt_of_ne h with h4 | h4
      · rw [abs_of_neg (by linarith)]
        linarith [hv y x h4]
      · rw [abs_of_pos (by linarith)]
        linarith [hv x y h4]
    have h4 : |v x - v y| ≤ N := abs_le.2 ⟨by linarith [hN y x], hN x y⟩
    have h5 : |v x - v y| * e x y ≤ N * e x y := mul_le_mul_of_nonneg_right h4 h1.le
    have h6 : 0 ≤ |v x - v y| * e x y := by positivity
    rw [mul_add, mul_one]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The triangle inequality along `v(x) ≥ v(y) ≥ v(z)`; here MST⁺ is needed. -/
theorem moderateDist_between (hv : ∀ x y, v y < v x → v y + 1 ≤ v x) (hN : ∀ x y, v x - v y ≤ N)
    (he : ∀ x y, 0 < e x y) (heN : ∀ x y, N * e x y ≤ 1)
    (hm : ∀ x y z, v y ≤ v x → v z ≤ v y → N * e x z ≤ max (e x y) (e y z) ∨
      (e x z = e x y ∧ e x y = e y z)) {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : v y ≤ v x) (h2 : v z ≤ v y) :
    moderateDist v e x z ≤ moderateDist v e x y + moderateDist v e y z := by
  have b1 := moderateDist_bounds hv hN he heN hxy
  have b2 := moderateDist_bounds hv hN he heN hyz
  have b3 := moderateDist_bounds hv hN he heN hxz
  rw [abs_of_nonneg (by linarith)] at b1 b2 b3
  rcases h1.lt_or_eq with h3 | h3
  · rcases h2.lt_or_eq with h4 | h4
    · have e1 : moderateDist v e x y = (v x - v y) * (1 + e x y) := by
        simp only [moderateDist, hxy, h3.ne', ↓reduceIte, abs_of_pos (sub_pos.2 h3)]
      have e2 : moderateDist v e y z = (v y - v z) * (1 + e y z) := by
        simp only [moderateDist, hyz, h4.ne', ↓reduceIte, abs_of_pos (sub_pos.2 h4)]
      have e3 : moderateDist v e x z = (v x - v z) * (1 + e x z) := by
        simp only [moderateDist, hxz, (h4.trans h3).ne', ↓reduceIte,
          abs_of_pos (sub_pos.2 (h4.trans h3))]
      rw [e1, e2, e3]
      have p1 := he x y
      have p2 := he y z
      have p3 := he x z
      have g1 := hv x y h3
      have g2 := hv y z h4
      have key : (v x - v z) * e x z ≤ (v x - v y) * e x y + (v y - v z) * e y z := by
        rcases hm x y z h1 h2 with h5 | ⟨h5, h6⟩
        · have q0 : (v x - v z) * e x z ≤ N * e x z := mul_le_mul_of_nonneg_right (hN x z) p3.le
          have q1 : 1 * e x y ≤ (v x - v y) * e x y :=
            mul_le_mul_of_nonneg_right (by linarith) p1.le
          have q2 : 1 * e y z ≤ (v y - v z) * e y z :=
            mul_le_mul_of_nonneg_right (by linarith) p2.le
          rcases le_max_iff.1 h5 with h6 | h6 <;> linarith
        · rw [h5, ← h6]
          exact le_of_eq (by ring)
      linarith
    · linarith
  · linarith

/-- The distance of the proof is a metric. -/
theorem isDistanceMetric_moderateDist (hv : ∀ x y, v y < v x → v y + 1 ≤ v x)
    (hN : ∀ x y, v x - v y ≤ N) (he : ∀ x y, 0 < e x y) (hes : ∀ x y, e x y = e y x)
    (heN : ∀ x y, N * e x y ≤ 1)
    (hm : ∀ x y z, v y ≤ v x → v z ≤ v y → N * e x z ≤ max (e x y) (e y z) ∨
      (e x z = e x y ∧ e x y = e y z)) : IsDistanceMetric (moderateDist v e) := by
  have h0 : ∀ x, moderateDist v e x x = 0 := fun x => by simp [moderateDist]
  have hs := moderateDist_symm (v := v) hes
  have hb : ∀ {x y}, x ≠ y → 1 ≤ moderateDist v e x y ∧ |v x - v y| ≤ moderateDist v e x y ∧
      moderateDist v e x y ≤ |v x - v y| + 1 := fun h => moderateDist_bounds hv hN he heN h
  have hn : ∀ x y, 0 ≤ moderateDist v e x y := fun x y => by
    by_cases h : x = y
    · rw [h, h0]
    · linarith [(hb h).1]
  refine ⟨⟨hn, fun x y => ⟨fun h => ?_, fun h => h ▸ h0 x⟩, hs⟩, fun x y z => ?_⟩
  · by_contra hxy
    linarith [(hb hxy).1]
  by_cases hxy : x = y
  · rw [hxy, h0, zero_add]
  by_cases hyz : y = z
  · rw [hyz, h0, add_zero]
  by_cases hxz : x = z
  · rw [hxz, h0]
    exact add_nonneg (hn _ _) (hn _ _)
  rcases le_total (v y) (v x) with h1 | h1 <;> rcases le_total (v z) (v y) with h2 | h2
  · exact moderateDist_between hv hN he heN hm hxy hyz hxz h1 h2
  · have b1 := hb hxy
    have b2 := hb hyz
    have b3 := hb hxz
    rw [abs_of_nonneg (by linarith)] at b1
    rw [abs_of_nonpos (by linarith)] at b2
    rcases abs_cases (v x - v z) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at b3
    · rcases h2.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
    · rcases h1.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
  · have b1 := hb hxy
    have b2 := hb hyz
    have b3 := hb hxz
    rw [abs_of_nonpos (by linarith)] at b1
    rw [abs_of_nonneg (by linarith)] at b2
    rcases abs_cases (v x - v z) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at b3
    · rcases h1.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
    · rcases h2.lt_or_eq with h3 | h3 <;> [have := hv _ _ h3; skip] <;> linarith
  · rw [hs x z, hs x y, hs y z, add_comm]
    exact moderateDist_between hv hN he heN hm (Ne.symm hyz) (Ne.symm hxy) (Ne.symm hxz) h2 h1

/-- **The construction behind Proposition 3.32**: for a finite `X` and `ρ` with MST⁺ there are `v`,
a metric `d` and a strictly increasing `s` with `(v(x) - v(y)) / d(x, y) = s(ρ(x, y))` for all
`x, y` (with `0/0 = 0`). -/
theorem exists_moderate_scale [Finite X] {ρ : SCF X} (h : MSTPlus ρ) :
    ∃ (v : X → ℝ) (d : X → X → ℝ) (s : ℝ → ℝ), IsDistanceMetric d ∧ StrictMono s ∧
      ∀ x y, (v x - v y) / d x y = s (ρ.binary x y) := by
  obtain ⟨v, N, hN1, hpref, hv, hN⟩ :=
    exists_stochPref_utility (claim_3_7_mst_wst (claim_3_7_mstPlus_mst h))
  let q : X → X → ℝ := fun x y => max (ρ.binary x y) (ρ.binary y x)
  have hq : ∀ x y, 1 / 2 ≤ q x y := fun x y => by
    rcases stochPref_total ρ x y with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  have hqv : ∀ x y, v y ≤ v x → q x y = ρ.binary x y := fun x y hxy => by
    have h1 : 1 / 2 ≤ ρ.binary x y := (hpref x y).2 hxy
    exact max_eq_left (by linarith [ρ.binary_add x y])
  obtain ⟨M, hM, hscale⟩ := exists_exp_scale N fun i : Option ((X × X) × (X × X)) =>
    i.elim (1 / 2) fun i => q i.1.1 i.1.2 - q i.2.1 i.2.2
  let e : X → X → ℝ := fun x y => Real.exp (-M * q x y)
  have he : ∀ x y, 0 < e x y := fun x y => Real.exp_pos _
  have hes : ∀ x y, e x y = e y x := fun x y => by simp only [e, q, max_comm]
  have heN : ∀ x y, N * e x y ≤ 1 := fun x y => by
    refine le_trans ?_ (hscale none (by norm_num))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    exact mul_le_mul_of_nonpos_left (hq x y) (by linarith)
  have hdrop : ∀ x y z w, q z w < q x y → N * e x y ≤ e z w := fun x y z w hlt => by
    have h1 : N * Real.exp (-M * (q x y - q z w)) ≤ 1 :=
      hscale (some ((x, y), (z, w))) (sub_pos.2 hlt)
    have h2 : e x y = Real.exp (-M * (q x y - q z w)) * e z w := by
      change Real.exp _ = _ * Real.exp _
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2, ← mul_assoc]
    exact mul_le_of_le_one_left (he z w).le h1
  have hm : ∀ x y z, v y ≤ v x → v z ≤ v y → N * e x z ≤ max (e x y) (e y z) ∨
      (e x z = e x y ∧ e x y = e y z) := by
    intro x y z h1 h2
    have h3 := h x y z ((hpref x y).2 h1) ((hpref y z).2 h2)
    rw [← hqv x y h1, ← hqv y z h2, ← hqv x z (h2.trans h1)] at h3
    rcases h3 with h3 | ⟨h3, h4⟩
    · rcases min_lt_iff.1 h3 with h4 | h4
      · exact Or.inl ((hdrop _ _ _ _ h4).trans (le_max_left _ _))
      · exact Or.inl ((hdrop _ _ _ _ h4).trans (le_max_right _ _))
    · exact Or.inr ⟨by simp only [e, h3], by simp only [e, h4]⟩
  refine ⟨v, moderateDist v e, moderateScale M,
    isDistanceMetric_moderateDist hv hN he hes heN hm, moderateScale_strictMono hM, ?_⟩
  have hhalf : ∀ x y, v x = v y → ρ.binary x y = 1 / 2 := fun x y hxy => by
    have h1 : 1 / 2 ≤ ρ.binary x y := (hpref x y).2 hxy.ge
    have h2 : 1 / 2 ≤ ρ.binary y x := (hpref y x).2 hxy.le
    linarith [ρ.binary_add x y]
  have hgt : ∀ x y, v y < v x →
      (v x - v y) / moderateDist v e x y = 1 / (1 + Real.exp (-M * ρ.binary x y)) ∧
        1 / 2 < ρ.binary x y := by
    intro x y hlt
    have hne : x ≠ y := fun h => hlt.ne' (h ▸ rfl)
    have h1 : v x - v y ≠ 0 := (sub_pos.2 hlt).ne'
    constructor
    · simp only [moderateDist, hne, hlt.ne', ↓reduceIte, abs_of_pos (sub_pos.2 hlt), e,
        hqv x y hlt.le]
      rw [div_mul_eq_div_div, div_self h1]
    · rw [← not_stochPref_iff, hpref, not_le]
      exact hlt
  intro x y
  rcases lt_trichotomy (v x) (v y) with h1 | h1 | h1
  · obtain ⟨h2, h3⟩ := hgt y x h1
    have h4 := ρ.binary_add x y
    have h5 : ¬ 1 / 2 < ρ.binary x y := by linarith
    have h6 : ρ.binary x y ≠ 1 / 2 := by
      intro h7
      linarith
    have h7 : 1 - ρ.binary x y = ρ.binary y x := by linarith
    simp only [moderateScale, h5, h6, ↓reduceIte, h7]
    rw [← h2, moderateDist_symm hes x y]
    ring
  · rw [hhalf x y h1, h1, sub_self, zero_div]
    simp [moderateScale]
  · obtain ⟨h2, h3⟩ := hgt x y h1
    simp only [moderateScale, h3, ↓reduceIte]
    exact h2

/-- The ratios of a scale representation are antisymmetric. -/
theorem ratio_antisymm {d : X → X → ℝ} (hd : IsDistanceSemimetric d) (v : X → ℝ) (x y : X) :
    (v y - v x) / d y x = -((v x - v y) / d x y) := by
  rw [hd.symm y x]
  ring

/-- **Proposition 3.32, sufficiency** (Strzalecki, p. 41): if `X` is finite and `ρ` satisfies MST⁺,
then there are `v`, a metric `d` and `F` with `ρ(x, y) = F((v(x) - v(y)) / d(x, y))`; with the
convention `0/0 = 0` the formula holds also for `x = y`. -/
theorem proposition_3_32_sufficient [Finite X] {ρ : SCF X} (h : MSTPlus ρ) :
    ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ), ModerateUtilityRep v d F ρ ∧
      ∀ x y, ρ.binary x y = F ((v x - v y) / d x y) := by
  obtain ⟨v, d, s, hd, hs, hr⟩ := exists_moderate_scale h
  obtain ⟨F, h1, h2, h3⟩ := exists_ratio_transform (ρ := ρ) (q := fun x y => (v x - v y) / d x y)
    (fun x y z w => by rw [hr, hr, hs.le_iff_le]) (ratio_antisymm hd.semimetric v)
  have hsub : utilityRatios v d ⊆ {t | ∃ x y, (v x - v y) / d x y = t} :=
    fun t ⟨x, y, _, ht⟩ => ⟨x, y, ht⟩
  exact ⟨v, d, F, ⟨hd, fun x y _ => h1 x y, h2.mono hsub, fun t ht => h3 t (hsub ht)⟩, h1⟩

/-- **Proposition 3.32** (Strzalecki, p. 41; He and Natenzon): if `X` is finite, then `ρ` satisfies
MST⁺ if and only if it has a moderate utility representation. -/
theorem proposition_3_32 [Finite X] (ρ : SCF X) : MSTPlus ρ ↔ HasModerateUtilityRep ρ := by
  refine ⟨fun h => ?_, proposition_3_32_necessary⟩
  obtain ⟨v, d, F, h1, -⟩ := proposition_3_32_sufficient h
  exact ⟨v, d, F, h1⟩

/-! ### The domain of `F` -/

/-- A strictly increasing function on a finite set of real numbers extends to a continuous strictly
increasing function on `ℝ`. -/
theorem exists_strictMono_extension {D : Set ℝ} (hD : D.Finite) {f : ℝ → ℝ}
    (hf : StrictMonoOn f D) :
    ∃ H : ℝ → ℝ, StrictMono H ∧ Continuous H ∧ ∀ t ∈ D, H t = f t := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, strictMono_id, continuous_id, fun _ h => h.elim⟩
  have hsmall : ∀ c δ : ℝ, 0 < δ → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε * c ≤ δ := by
    intro c δ hδ
    have h1 : Tendsto (fun ε : ℝ => ε * c) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * c)) :=
      (tendsto_id.mul_const c).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h1
    exact (h1.eventually_lt_const hδ).mono fun _ h => h.le
  have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s ∈ D, ∀ t ∈ D, s < t →
      ε * (t - s) ≤ f t - f s ∧ ε * (f t - f s) ≤ t - s := by
    refine (eventually_all_finite hD).2 fun s hs => (eventually_all_finite hD).2 fun t ht => ?_
    by_cases hst : s < t
    · filter_upwards [hsmall (t - s) _ (sub_pos.2 (hf hs ht hst)),
        hsmall (f t - f s) _ (sub_pos.2 hst)] with ε h1 h2 _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h => absurd h hst
  obtain ⟨ε, h1, h2, hε⟩ := (hall.and ((hsmall 1 1 one_pos).and self_mem_nhdsWithin)).exists
  have hε0 : 0 < ε := hε
  let S := hD.toFinset
  have hS : S.Nonempty := hD.toFinset_nonempty.2 hne
  let g : ℝ → ℝ → ℝ := fun d t => f d + max (ε * (t - d)) ((t - d) / ε)
  have hg : ∀ d, StrictMono (g d) := fun d s t hst => by
    have a1 : ε * (s - d) < ε * (t - d) := mul_lt_mul_of_pos_left (by linarith) hε0
    have a2 : (s - d) / ε < (t - d) / ε := div_lt_div_of_pos_right (by linarith) hε0
    have a3 := max_lt_max a1 a2
    change f d + _ < f d + _
    linarith
  refine ⟨fun t => S.inf' hS fun d => g d t, fun s t hst => ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨d, hd, he⟩ := S.exists_mem_eq_inf' hS fun d => g d t
    change S.inf' hS (fun d => g d s) < S.inf' hS fun d => g d t
    rw [he]
    exact (Finset.inf'_le _ hd).trans_lt (hg d hst)
  · refine Continuous.finset_inf'_apply hS fun d _ => ?_
    change Continuous fun t => f d + max (ε * (t - d)) ((t - d) / ε)
    fun_prop
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun d hd => ?_)
    · refine (Finset.inf'_le _ (hD.mem_toFinset.2 ht)).trans (le_of_eq ?_)
      simp [g]
    · have hd' : d ∈ D := hD.mem_toFinset.1 hd
      change f t ≤ f d + max (ε * (t - d)) ((t - d) / ε)
      rcases lt_trichotomy d t with h3 | h3 | h3
      · have h4 := (h1 d hd' t ht h3).2
        have h5 : f t - f d ≤ (t - d) / ε := by
          rw [le_div_iff₀ hε0]
          linarith
        linarith [le_max_right (ε * (t - d)) ((t - d) / ε)]
      · simp [h3]
      · have h4 := (h1 t ht d hd' h3).1
        linarith [le_max_left (ε * (t - d)) ((t - d) / ε)]

/-- **Proposition 3.32 with `F` defined on the whole real line**: if `X` is finite, `ρ` satisfies
MST⁺ and all binary choice probabilities are positive, then `F : ℝ → (0, 1)` can be chosen
continuous and strictly increasing with `F(-t) = 1 - F(t)` for all real `t`. -/
theorem proposition_3_32_positive [Finite X] {ρ : SCF X} (h : MSTPlus ρ)
    (hpos : ∀ x y, 0 < ρ.binary x y) :
    ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ), IsDistanceMetric d ∧ StrictMono F ∧ Continuous F ∧
      (∀ t, F (-t) = 1 - F t) ∧ (∀ t, 0 < F t ∧ F t < 1) ∧
        ∀ x y, ρ.binary x y = F ((v x - v y) / d x y) := by
  obtain ⟨v, d, s, hd, hs, hr⟩ := exists_moderate_scale h
  obtain ⟨F, h1, h2, h3⟩ := exists_ratio_transform (ρ := ρ) (q := fun x y => (v x - v y) / d x y)
    (fun x y z w => by rw [hr, hr, hs.le_iff_le]) (ratio_antisymm hd.semimetric v)
  have hfin : {t | ∃ x y, (v x - v y) / d x y = t}.Finite := by
    refine (Set.finite_range fun p : X × X => (v p.1 - v p.2) / d p.1 p.2).subset ?_
    rintro t ⟨x, y, rfl⟩
    exact ⟨(x, y), rfl⟩
  have hF1 : ∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1 := fun x y =>
    ⟨hpos x y, by linarith [hpos y x, ρ.binary_add x y]⟩
  obtain ⟨H, hH, hHc, hHe⟩ := exists_strictMono_extension hfin
    (f := fun t => Real.log (F t) - Real.log (1 - F t)) (by
      rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ hlt
      have h4 := h2 ⟨x, y, rfl⟩ ⟨z, w, rfl⟩ hlt
      have h5 := hF1 x y
      have h6 := hF1 z w
      rw [h1] at h5 h6
      have h7 := Real.log_lt_log h5.1 h4
      have h8 := Real.log_lt_log (sub_pos.2 h6.2) (sub_lt_sub_left h4 1)
      change Real.log _ - Real.log _ < Real.log _ - Real.log _
      linarith)
  let L : ℝ → ℝ := fun t => 1 / (1 + Real.exp (-t))
  have hL : StrictMono L := fun s t hst => by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    linarith [Real.exp_lt_exp.2 (neg_lt_neg hst)]
  have hLs : ∀ t, L (-t) = 1 - L t := fun t => by
    have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos t
    have h6 := Real.exp_pos (-t)
    simp only [L, neg_neg]
    field_simp
    linarith
  have hLlog : ∀ p : ℝ, 0 < p → p < 1 → L (Real.log p - Real.log (1 - p)) = p := fun p h4 h5 => by
    have h6 : 0 < 1 - p := sub_pos.2 h5
    simp only [L]
    rw [neg_sub, Real.exp_sub, Real.exp_log h4, Real.exp_log h6]
    field_simp
    ring
  let K : ℝ → ℝ := fun t => (H t - H (-t)) / 2
  have hK : StrictMono K := fun s t hst => by
    have h4 := hH hst
    have h5 := hH (neg_lt_neg hst)
    change (_ - _) / 2 < (_ - _) / 2
    linarith
  refine ⟨v, d, fun t => L (K t), hd, hL.comp hK, ?_, fun t => ?_, fun t => ⟨?_, ?_⟩, fun x y => ?_⟩
  · have hKc : Continuous K := by
      change Continuous fun t => (H t - H (-t)) / 2
      fun_prop
    have hLc : Continuous L :=
      continuous_const.div (by fun_prop) fun t => by positivity
    exact hLc.comp hKc
  · have h4 : K (-t) = -K t := by
      change (_ - H (- -t)) / 2 = _
      rw [neg_neg]
      ring
    change L (K (-t)) = _
    rw [h4, hLs]
  · positivity
  · change 1 / (1 + Real.exp (-K t)) < 1
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (-K t)]
  · have hx := hHe _ ⟨x, y, rfl⟩
    have hy := hHe _ ⟨y, x, rfl⟩
    have h4 := hF1 x y
    rw [ratio_antisymm hd.semimetric v x y] at hy
    simp only [← h1] at hx
    rw [h3 _ ⟨x, y, rfl⟩, ← h1, sub_sub_cancel] at hy
    have h5 : K ((v x - v y) / d x y) =
        Real.log (ρ.binary x y) - Real.log (1 - ρ.binary x y) := by
      change (_ - _) / 2 = _
      rw [hx, hy]
      ring
    change _ = L (K _)
    rw [h5, hLlog _ h4.1 h4.2]

/-- **`F` needs "an appropriate domain"** (Strzalecki, p. 40): if `ρ(x, y) = 1` for some `x, y`,
then no strictly increasing `F` from all of `ℝ` to `[0, 1]` gives `ρ(x, y) = F(t)` for a
real `t`. -/
theorem claim_3_7_domain_needed {ρ : SCF X} {x y : X} (h : ρ.binary x y = 1) :
    ¬ ∃ F : ℝ → ℝ, StrictMono F ∧ (∀ t, F t ≤ 1) ∧ ∃ t, ρ.binary x y = F t := by
  rintro ⟨F, h1, h2, t, h3⟩
  linarith [h1 (lt_add_one t), h2 (t + 1)]

/-! ### Finiteness -/

/-- **Proposition 3.32 needs a restriction on `X`** (Strzalecki, p. 41, assumes that `X` is finite):
on some infinite set there is a `ρ` with MST⁺ and even strong transitivity that has no moderate
utility representation. Take a strict linear order on the set of all subsets of `ℝ` and let the
better alternative be chosen for sure: `v` would embed this set in `ℝ`. -/
theorem proposition_3_32_infinite_fails :
    ∃ ρ : SCF (Set ℝ), SST ρ ∧ MSTPlus ρ ∧ ¬ HasModerateUtilityRep ρ := by
  classical
  let r : Set ℝ → Set ℝ → Prop := WellOrderingRel
  have htri : ∀ x y, r x y ∨ x = y ∨ r y x := fun x y => trichotomous_of WellOrderingRel x y
  have hirr : ∀ x, ¬ r x x := fun x => irrefl_of WellOrderingRel x
  have htr : ∀ x y z, r x y → r y z → r x z := fun x y z => trans_of WellOrderingRel
  have has : ∀ x y, r x y → ¬ r y x := fun x y h1 h2 => hirr x (htr _ _ _ h1 h2)
  obtain ⟨ρ, h⟩ := exists_scf_of_binary
    (fun x y => if x = y then 1 / 2 else if r x y then 1 else 0)
    (fun x y => by split_ifs <;> norm_num) fun x y => by
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        norm_num
      · rcases htri x y with h1 | h1 | h1
        · simp [hxy, Ne.symm hxy, h1, has _ _ h1]
        · exact absurd h1 hxy
        · simp [hxy, Ne.symm hxy, h1, has _ _ h1]
  have h1 : ∀ x y, StochPref ρ x y → x = y ∨ r x y := fun x y hxy => by
    unfold StochPref at hxy
    rw [h] at hxy
    by_contra! h2
    simp only [h2, ↓reduceIte] at hxy
    norm_num at hxy
  have h2 : ∀ x y, r x y → ρ.binary x y = 1 := fun x y hxy => by
    have h3 : x ≠ y := fun he => hirr y (he ▸ hxy)
    rw [h]
    simp only [h3, hxy, ↓reduceIte]
  have hsst : SST ρ := fun x y z hxy hyz => by
    rcases h1 x y hxy with rfl | hxy'
    · rw [ρ.binary_self]
      exact max_le hyz le_rfl
    · rcases h1 y z hyz with rfl | hyz'
      · rw [ρ.binary_self]
        exact max_le le_rfl hxy
      · rw [h2 _ _ (htr _ _ _ hxy' hyz')]
        exact max_le (binary_le_one ρ _ _) (binary_le_one ρ _ _)
  refine ⟨ρ, hsst, claim_3_7_sst_mstPlus hsst, ?_⟩
  rintro ⟨v, d, F, hd, hF⟩
  refine Function.cantor_injective v fun x y hxy => ?_
  have h3 := hF.half_le_iff hd.semimetric (x := x) (y := y)
  have h4 := hF.half_le_iff hd.semimetric (x := y) (y := x)
  rcases h1 x y (h3.2 hxy.ge) with h5 | h5
  · exact h5
  · rcases h1 y x (h4.2 hxy.le) with h6 | h6
    · exact h6.symm
    · exact absurd h6 (has _ _ h5)

/-! ### Weak transitivity and semimetrics -/

/-- **Weak transitivity and the semimetric version of moderate utility** (Strzalecki, p. 41; He and
Natenzon): if `X` is finite, then `ρ` satisfies weak stochastic transitivity iff
`ρ(x, y) = F((v(x) - v(y)) / d(x, y))` for a semimetric `d`, which need not satisfy the triangle
inequality. In the proof `F(t) = 1/2 + t`. -/
theorem claim_3_7_wst_semimetric [Finite X] (ρ : SCF X) :
    WST ρ ↔ ∃ (v : X → ℝ) (d : X → X → ℝ) (F : ℝ → ℝ),
      IsDistanceSemimetric d ∧ RatioRep v d F ρ := by
  classical
  constructor
  · intro h
    obtain ⟨v, N, -, hpref, -, -⟩ := exists_stochPref_utility h
    have hs : ∀ x y, 0 < v x - v y ↔ 0 < ρ.binary x y - 1 / 2 := fun x y => by
      rw [sub_pos, sub_pos, ← not_stochPref_iff, hpref, not_le]
    let d : X → X → ℝ := fun x y => if x = y then 0 else if v x = v y then 1 else
      (v x - v y) / (ρ.binary x y - 1 / 2)
    have hd : ∀ x y, x ≠ y → 0 < d x y ∧ (v x - v y) / d x y = ρ.binary x y - 1 / 2 := by
      intro x y hxy
      have h1 := hs x y
      have h2 := hs y x
      have h3 := ρ.binary_add x y
      simp only [d, hxy, ↓reduceIte]
      rcases lt_trichotomy (v x) (v y) with h4 | h4 | h4
      · have h5 := h2.1 (sub_pos.2 h4)
        have h6 : v x - v y < 0 := by linarith
        have h7 : ρ.binary x y - 1 / 2 < 0 := by linarith
        simp only [h4.ne, ↓reduceIte]
        exact ⟨div_pos_of_neg_of_neg h6 h7, div_div_cancel₀ h6.ne⟩
      · simp only [h4, ↓reduceIte, sub_self, lt_irrefl, false_iff, not_lt] at h1 h2 ⊢
        exact ⟨one_pos, by linarith⟩
      · have h5 := h1.1 (sub_pos.2 h4)
        simp only [h4.ne', ↓reduceIte]
        exact ⟨div_pos (sub_pos.2 h4) h5, div_div_cancel₀ (sub_pos.2 h4).ne'⟩
    refine ⟨v, d, fun t => 1 / 2 + t, ⟨fun x y => ?_, fun x y => ⟨fun h1 => ?_, fun h1 => ?_⟩,
      fun x y => ?_⟩, ⟨fun x y hxy => ?_, fun s _ t _ hst => ?_, fun t _ => by ring⟩⟩
    · by_cases hxy : x = y
      · simp [d, hxy]
      · exact (hd x y hxy).1.le
    · by_contra hxy
      exact (hd x y hxy).1.ne' h1
    · simp [d, h1]
    · have h1 : (v x - v y) / (ρ.binary x y - 1 / 2) = (v y - v x) / (ρ.binary y x - 1 / 2) := by
        rw [← neg_div_neg_eq]
        congr 1
        · ring
        · linarith [ρ.binary_add x y]
      simp only [d, h1, eq_comm]
    · rw [(hd x y hxy).2]
      ring
    · change 1 / 2 + s < 1 / 2 + t
      linarith
  · rintro ⟨v, d, F, hd, h⟩ x y z h1 h2
    exact (h.half_le_iff hd).2 (((h.half_le_iff hd).1 h2).trans ((h.half_le_iff hd).1 h1))

/-! ### A concrete model -/

/-- **A concrete moderate utility model**: on the real line with `v(x) = x`, the metric
`d(x, y) = |x - y| + 1` for `x ≠ y`, and `F(t) = (1 + t)/2`. -/
theorem moderateUtilityRep_instance : ∃ ρ : SCF ℝ, ModerateUtilityRep id
    (fun x y => if x = y then 0 else |x - y| + 1) (fun t => (1 + t) / 2) ρ := by
  have hneg : ∀ x y : ℝ, (y - x) / (if y = x then 0 else |y - x| + 1) =
      -((x - y) / (if x = y then 0 else |x - y| + 1)) := fun x y => by
    rw [abs_sub_comm y x]
    simp only [eq_comm (a := y)]
    ring
  have hbd : ∀ x y : ℝ, -1 ≤ (x - y) / (if x = y then 0 else |x - y| + 1) := fun x y => by
    split_ifs with h
    · simp
    · rw [le_div_iff₀ (by positivity)]
      linarith [neg_abs_le (x - y)]
  obtain ⟨ρ, h⟩ := exists_scf_of_binary
    (fun x y : ℝ => (1 + (x - y) / (if x = y then 0 else |x - y| + 1)) / 2)
    (fun x y => by linarith [hbd x y]) (fun x y => by rw [hneg x y]; ring)
  refine ⟨ρ, ⟨⟨fun x y => ?_, fun x y => ⟨fun h1 => ?_, fun h1 => ite_eq_left h1⟩, fun x y => ?_⟩,
    fun x y z => ?_⟩, fun x y _ => h x y, fun s _ t _ hst => ?_, fun t _ => by ring⟩
  · split_ifs <;> positivity
  · by_contra hxy
    simp only [hxy, ↓reduceIte] at h1
    linarith [abs_nonneg (x - y)]
  · rw [abs_sub_comm x y]
    simp only [eq_comm]
  · have h1 := abs_sub_le x y z
    by_cases hxy : x = y
    · subst hxy
      simp
    · by_cases hyz : y = z
      · subst hyz
        simp
      · simp only [hxy, hyz, ↓reduceIte]
        split_ifs
        · positivity
        · linarith
  · change (1 + s) / 2 < (1 + t) / 2
    linarith

end Strzalecki.FechnerTransitivity
