/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CESocialChoice.EuclideanProfiles
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# When the Euclidean model can be refuted: Theorem 11.6

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, pp. 165-168 and 173: all profiles of
preference relations on `X` are Euclidean rationalizable in dimension `d` iff
`d ≥ min (|X| - 1) |N|` (`theorem_11_6`). The refuting profile is the book's: `d + 1` agents,
`d + 2` alternatives `x₀, …, x_{d+1}`, and agent `i` likes `x_i` best and is indifferent between all
others (`topProfile`).

Preferences are weak orders, as in Chapter 1. For profiles of strict preferences the theorem is
false: `claim_11_2_strict_profiles`.

The proof of non-representability is not the book's. The book maps spheres to hyperplanes by an
inversion (`CESocialChoice.EuclideanInversion`); here an affine dependence `μ` of the `d + 2`
positions is used directly, which needs no separate case `d = 1`, and which also covers agents with
linear preferences, as claimed on p. 173 (`claim_11_3_linear_preferences`). The other remark on
p. 173, on placements that depend on the profile, is `claim_11_3_common_placement`.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {N X : Type*}

/-! ### Affine dependence -/

/-- More than `d + 1` points of `ℝᵈ` are affinely dependent. The dependence can be oriented so that
the weighted sum of squared lengths is at most zero. -/
theorem euclidean_affine_dependence [Fintype X] {d : ℕ} (h : d + 1 < Fintype.card X)
    (p : X → PolicySpace d) : ∃ μ : X → ℝ, (∃ x, μ x ≠ 0) ∧ ∑ x, μ x = 0 ∧ ∑ x, μ x • p x = 0 ∧
      ∑ x, μ x * ‖p x‖ ^ 2 ≤ 0 := by
  have hn : ¬ LinearIndependent ℝ fun x => ((p x, 1) : PolicySpace d × ℝ) := fun hl => by
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at this
    lia
  obtain ⟨g, hg, hne⟩ := Fintype.not_linearIndependent_iff.1 hn
  have h1 : ∑ x, g x = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hg
  have h2 : ∑ x, g x • p x = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hg
  rcases le_total (∑ x, g x * ‖p x‖ ^ 2) 0 with hc | hc
  · exact ⟨g, hne, h1, h2, hc⟩
  · refine ⟨fun x => -g x, ?_, ?_, ?_, ?_⟩
    · simpa using hne
    · simp [h1]
    · simp [h2]
    · simpa using hc

/-- Along an affine dependence the weighted sum of `a ‖p x‖² + ⟪q, p x⟫ + c` depends on the squared
lengths only. -/
theorem euclidean_dependence_sum [Fintype X] {d : ℕ} {p : X → PolicySpace d} {μ : X → ℝ}
    (h1 : ∑ x, μ x = 0) (h2 : ∑ x, μ x • p x = 0) (a c : ℝ) (q : PolicySpace d) :
    ∑ x, μ x * (a * ‖p x‖ ^ 2 + inner ℝ q (p x) + c) = a * ∑ x, μ x * ‖p x‖ ^ 2 := by
  have h3 : ∑ x, μ x * inner ℝ q (p x) = 0 := by
    have := congrArg (inner ℝ q) h2
    simpa [inner_sum, inner_smul_right] using this
  have : ∀ x, μ x * (a * ‖p x‖ ^ 2 + inner ℝ q (p x) + c) =
      a * (μ x * ‖p x‖ ^ 2) + μ x * inner ℝ q (p x) + μ x * c := fun x => by ring
  simp only [this, Finset.sum_add_distrib, h3, ← Finset.mul_sum, ← Finset.sum_mul, h1]
  ring

/-- Along an affine dependence the weighted sum of squared distances to a point does not depend on
the point. -/
theorem euclidean_dependence_dist [Fintype X] {d : ℕ} {p : X → PolicySpace d} {μ : X → ℝ}
    (h1 : ∑ x, μ x = 0) (h2 : ∑ x, μ x • p x = 0) (y : PolicySpace d) :
    ∑ x, μ x * ‖p x - y‖ ^ 2 = ∑ x, μ x * ‖p x‖ ^ 2 := by
  rw [← one_mul (∑ x, μ x * ‖p x‖ ^ 2),
    ← euclidean_dependence_sum h1 h2 1 (‖y‖ ^ 2) ((-2 : ℝ) • y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [euclidean_dist_sq, inner_smul_left, real_inner_comm]
  simp only [conj_trivial]
  ring

/-! ### The refuting profile -/

/-- The profile of p. 166: agent `i` ranks alternative `i + 1` strictly above all others and is
indifferent between the others. Alternative `0` is nobody's favourite. -/
def topProfile (d : ℕ) (i : Fin (d + 1)) (x z : Fin (d + 2)) : Prop := z = i.succ → x = i.succ

/-- The refuting profile consists of preference relations. -/
theorem topProfile_isPreference (d : ℕ) (i : Fin (d + 1)) : IsPreference (topProfile d i) := by
  refine ⟨fun x z => ?_, fun x y z hxy hyz hz => hxy (hyz hz)⟩
  by_cases hx : x = i.succ
  · exact Or.inl fun _ => hx
  · exact Or.inr fun h => (hx h).elim

/-- The comparisons of the refuting profile, as described on p. 166. -/
theorem topProfile_spec (d : ℕ) (i : Fin (d + 1)) :
    (∀ x, x ≠ i.succ → StrictPart (topProfile d i) i.succ x) ∧
      ∀ x z, x ≠ i.succ → z ≠ i.succ → IndiffPart (topProfile d i) x z :=
  ⟨fun _ hx => ⟨fun _ => rfl, fun h => hx (h rfl)⟩,
    fun _ _ hx hz => ⟨fun h => (hz h).elim, fun h => (hx h).elim⟩⟩

/-- Core of the proof: `d + 2` points of `ℝᵈ` and `d + 1` agents, each of whom minimises a function
`a ‖z‖² + ⟪q, z⟫` with `a ≥ 0`, cannot produce the refuting profile. -/
theorem euclidean_no_representation {d : ℕ} (p : Fin (d + 2) → PolicySpace d)
    (a : Fin (d + 1) → ℝ) (q : Fin (d + 1) → PolicySpace d) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i x z, topProfile d i x z ↔
      a i * ‖p x‖ ^ 2 + inner ℝ (q i) (p x) ≤ a i * ‖p z‖ ^ 2 + inner ℝ (q i) (p z)) : False := by
  obtain ⟨μ, hne, h1, h2, hc⟩ := euclidean_affine_dependence (d := d) (by simp) p
  let f : Fin (d + 1) → Fin (d + 2) → ℝ := fun i x => a i * ‖p x‖ ^ 2 + inner ℝ (q i) (p x)
  have hlt : ∀ i, f i i.succ < f i 0 := fun i => by
    have := (topProfile_spec d i).1 0 (Fin.succ_ne_zero i).symm
    exact not_le.1 fun hle => this.2 ((h i _ _).2 hle)
  have heq : ∀ i x, x ≠ i.succ → f i x = f i 0 := fun i x hx => by
    have := (topProfile_spec d i).2 x 0 hx (Fin.succ_ne_zero i).symm
    exact le_antisymm ((h i _ _).1 this.1) ((h i _ _).1 this.2)
  have key : ∀ i, μ i.succ * (f i i.succ - f i 0) = a i * ∑ x, μ x * ‖p x‖ ^ 2 := fun i => by
    rw [← euclidean_dependence_sum h1 h2 (a i) (-f i 0) (q i),
      Finset.sum_eq_single i.succ (fun x _ hx => ?_) (fun hx => (hx (Finset.mem_univ _)).elim)]
    · ring
    · have := heq i x hx
      simp only [f] at this ⊢
      rw [this]
      ring
  have hpos : ∀ i : Fin (d + 1), 0 ≤ μ i.succ := fun i => by
    by_contra hn
    have h3 := mul_pos_of_neg_of_neg (not_le.1 hn) (sub_neg.2 (hlt i))
    rw [key i] at h3
    exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (ha i) hc))
  have hc0 : ∑ x, μ x * ‖p x‖ ^ 2 = 0 := by
    refine le_antisymm hc ?_
    rw [← euclidean_dependence_dist h1 h2 (p 0), Fin.sum_univ_succ]
    simp only [sub_self, norm_zero]
    have := Finset.sum_nonneg fun (i : Fin (d + 1)) (_ : i ∈ Finset.univ) =>
      mul_nonneg (hpos i) (sq_nonneg ‖p i.succ - p 0‖)
    linarith
  have hz : ∀ i : Fin (d + 1), μ i.succ = 0 := fun i => by
    have h3 := key i
    rw [hc0, mul_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right (sub_neg.2 (hlt i)).ne
  obtain ⟨x, hx⟩ := hne
  refine hx ?_
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => hz i, add_zero] at h1
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · exact h1
  · exact hz i

/-- **The refutation of the Euclidean model** (p. 166): for every `d` the profile `topProfile d`,
with `d + 1` agents and `d + 2` alternatives, is not Euclidean rationalizable in dimension `d`. -/
theorem claim_11_2_topProfile_not_rationalizable (d : ℕ) :
    ¬ EuclideanRationalizable d (topProfile d) := by
  rintro ⟨ρ, y, h⟩
  refine euclidean_no_representation ρ (fun _ => 1) (fun i => (-2 : ℝ) • y i)
    (fun _ => zero_le_one) fun i x z => ?_
  rw [h i x z, euclidPref_iff_sq, euclidean_dist_sq, euclidean_dist_sq, inner_smul_left,
    inner_smul_left, real_inner_comm, real_inner_comm (y i)]
  simp only [conj_trivial]
  constructor <;> intro h <;> linarith

/-- The case `d = 1` treated first on p. 166: two agents and three alternatives on a line. -/
theorem claim_11_2_line_refutation :
    ¬ ∃ (ρ : Fin 3 → ℝ) (y : Fin 2 → ℝ), ∀ i x z,
      topProfile 1 i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z) := by
  rintro ⟨ρ, y, h⟩
  refine claim_11_2_topProfile_not_rationalizable 1
    ⟨fun x => EuclideanSpace.single 0 (ρ x), fun i => EuclideanSpace.single 0 (y i),
      fun i x z => (h i x z).trans ?_⟩
  simp only [MWG.SocialChoice.euclidPref, ← PiLp.single_sub, PiLp.norm_single]

/-- In every Euclidean rationalization of the refuting profile, in whatever dimension, the placement
is one-to-one, p. 166. -/
theorem claim_11_2_placement_injective {d D : ℕ} {ρ : Fin (d + 2) → PolicySpace D}
    {y : Fin (d + 1) → PolicySpace D}
    (h : ∀ i x z, topProfile d i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z)) :
    Function.Injective ρ := by
  have key : ∀ (i : Fin (d + 1)) x, x ≠ i.succ → ρ x ≠ ρ i.succ := fun i x hx he => by
    refine ((topProfile_spec d i).1 x hx).2 ((h i _ _).2 ?_)
    rw [he]
    exact le_refl _
  intro x z hxz
  by_contra hne
  rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
    · exact hne rfl
    · exact key i 0 (Fin.succ_ne_zero i).symm hxz.symm
  · exact key i x hne hxz

/-- One more dimension is enough for the refuting profile, so the previous statement is not void. -/
theorem claim_11_2_topProfile_rationalizable (d : ℕ) :
    EuclideanRationalizable (d + 1) (topProfile d) :=
  theorem_11_6_sufficiency (by simp) _ (topProfile_isPreference d)

/-! ### Theorem 11.6 -/

/-- The refuting profile spread over larger sets of agents and alternatives: other agents are
indifferent between everything, other alternatives are treated like `x₀`. -/
def spreadProfile {d : ℕ} (g : Fin (d + 1) → N) (f : Fin (d + 2) → X) (n : N) (x z : X) : Prop :=
  ∀ i, g i = n → z = f i.succ → x = f i.succ

/-- The spread profile consists of preference relations. -/
theorem spreadProfile_isPreference {d : ℕ} {g : Fin (d + 1) → N} (hg : Function.Injective g)
    (f : Fin (d + 2) → X) (n : N) : IsPreference (spreadProfile g f n) := by
  refine ⟨fun x z => ?_, fun x y z hxy hyz i hi hz => hxy i hi (hyz i hi hz)⟩
  by_cases h : ∃ i, g i = n ∧ x = f i.succ
  · obtain ⟨i, hi, hx⟩ := h
    refine Or.inl fun j hj _ => ?_
    rw [hg (hj.trans hi.symm)]
    exact hx
  · exact Or.inr fun i hi hx => (h ⟨i, hi, hx⟩).elim

/-- The spread profile restricts to the refuting profile. -/
theorem spreadProfile_comp {d : ℕ} {g : Fin (d + 1) → N} (hg : Function.Injective g)
    {f : Fin (d + 2) → X} (hf : Function.Injective f) :
    (fun i x z => spreadProfile g f (g i) (f x) (f z)) = topProfile d := by
  funext i x z
  refine propext ⟨fun h hz => hf (h i rfl (congrArg f hz)), fun h j hj hz => ?_⟩
  obtain rfl := hg hj
  exact congrArg f (h (hf hz))

/-- **Theorem 11.6** (Chambers-Echenique, p. 165; Bogomolnaia and Laslier). For finite sets `X` of
alternatives and `N` of agents, all profiles of preference relations are Euclidean rationalizable in
dimension `d` iff `d ≥ min (|X| - 1) |N|`. The cases `d = 0`, `N = ∅` and `X = ∅` are included. -/
theorem theorem_11_6 [Fintype X] [Fintype N] (d : ℕ) :
    (∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) → EuclideanRationalizable d R) ↔
      min (Fintype.card X - 1) (Fintype.card N) ≤ d := by
  refine ⟨fun h => ?_, fun h R hR => theorem_11_6_sufficiency h R hR⟩
  by_contra hn
  rw [not_le, lt_min_iff] at hn
  obtain ⟨g⟩ : Nonempty (Fin (d + 1) ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn.2)
  obtain ⟨f⟩ : Nonempty (Fin (d + 2) ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; lia)
  refine claim_11_2_topProfile_not_rationalizable d ?_
  rw [← spreadProfile_comp g.injective f.injective]
  exact (h _ (spreadProfile_isPreference g.injective f)).comp g f

/-- "Rationalization by Euclidean preferences may require many dimensions", p. 168: no dimension is
enough for all finite profiles. -/
theorem claim_11_2_many_dimensions (d : ℕ) : ∃ (n m : ℕ) (R : Fin n → Fin m → Fin m → Prop),
    (∀ i, IsPreference (R i)) ∧ ¬ EuclideanRationalizable d R :=
  ⟨d + 1, d + 2, topProfile d, topProfile_isPreference d,
    claim_11_2_topProfile_not_rationalizable d⟩

/-! ### Linear preferences, p. 173 -/

/-- A profile is rationalizable by Euclidean or linear preferences, p. 173: each agent has either an
ideal point `y` or a linear utility `⟪q, ·⟫`. -/
def EuclideanOrLinearRationalizable (d : ℕ) (R : N → X → X → Prop) : Prop :=
  ∃ ρ : X → PolicySpace d, ∀ i,
    (∃ y, ∀ x z, R i x z ↔ MWG.SocialChoice.euclidPref y (ρ x) (ρ z)) ∨
      ∃ q : PolicySpace d, Represents (fun x => inner ℝ q (ρ x)) (R i)

/-- Euclidean rationalizable profiles are rationalizable in the larger class. -/
theorem EuclideanRationalizable.orLinear {d : ℕ} {R : N → X → X → Prop}
    (h : EuclideanRationalizable d R) : EuclideanOrLinearRationalizable d R :=
  let ⟨ρ, y, h⟩ := h
  ⟨ρ, fun i => Or.inl ⟨y i, h i⟩⟩

/-- **The remark of p. 173 on Theorem 11.6** (Bogomolnaia and Laslier): the result does not change
when agents may also have linear preferences. -/
theorem claim_11_3_linear_preferences [Fintype X] [Fintype N] (d : ℕ) :
    (∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) → EuclideanOrLinearRationalizable d R) ↔
      min (Fintype.card X - 1) (Fintype.card N) ≤ d := by
  refine ⟨fun h => ?_, fun h R hR => (theorem_11_6_sufficiency h R hR).orLinear⟩
  by_contra hn
  rw [not_le, lt_min_iff] at hn
  obtain ⟨g⟩ : Nonempty (Fin (d + 1) ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn.2)
  obtain ⟨f⟩ : Nonempty (Fin (d + 2) ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; lia)
  obtain ⟨ρ, hρ⟩ := h _ (spreadProfile_isPreference g.injective f)
  have key : ∀ i, ∃ (a : ℝ) (q : PolicySpace d), 0 ≤ a ∧ ∀ x z, topProfile d i x z ↔
      a * ‖ρ (f x)‖ ^ 2 + inner ℝ q (ρ (f x)) ≤ a * ‖ρ (f z)‖ ^ 2 + inner ℝ q (ρ (f z)) := by
    intro i
    have hs : ∀ x z, topProfile d i x z ↔ spreadProfile g f (g i) (f x) (f z) := fun x z =>
      iff_of_eq (congrFun (congrFun (congrFun (spreadProfile_comp g.injective f.injective) i) x)
        z).symm
    rcases hρ (g i) with ⟨y, hy⟩ | ⟨q, hq⟩
    · refine ⟨1, (-2 : ℝ) • y, zero_le_one, fun x z => ?_⟩
      rw [hs, hy, euclidPref_iff_sq, euclidean_dist_sq, euclidean_dist_sq, inner_smul_left,
        inner_smul_left, real_inner_comm, real_inner_comm y]
      simp only [conj_trivial]
      constructor <;> intro h <;> linarith
    · refine ⟨0, -q, le_refl _, fun x z => ?_⟩
      rw [hs, hq (f x) (f z)]
      simp only [inner_neg_left]
      constructor <;> intro h <;> linarith
  choose a q ha haq using key
  exact euclidean_no_representation (fun x => ρ (f x)) a q ha haq

/-! ### Placements that do not depend on the profile, p. 173 -/

/-- Page 173 notes that the placement `ρ` in Theorem 11.6 may depend on the profile. If one
placement has to serve all profiles, the number of agents does not help: this is possible iff
`d ≥ |X| - 1`. -/
theorem claim_11_3_common_placement [Fintype X] [Nonempty N] (d : ℕ) :
    (∃ ρ : X → PolicySpace d, ∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) →
      ∃ y : N → PolicySpace d,
        ∀ i x z, R i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z)) ↔
      Fintype.card X - 1 ≤ d := by
  refine ⟨?_, rationalizable_of_card_alternatives⟩
  rintro ⟨ρ, h⟩
  by_contra hn
  obtain ⟨μ, ⟨x₀, hx₀⟩, h1, h2, hc⟩ := euclidean_affine_dependence (d := d) (by lia) ρ
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  obtain ⟨y, hy⟩ := h (fun _ x z => 0 < μ x → 0 < μ z) fun _ => ⟨fun x z => by
    by_cases hx : 0 < μ x
    · exact Or.inr fun _ => hx
    · exact Or.inl fun h => (hx h).elim, fun x y z hxy hyz hx => hyz (hxy hx)⟩
  replace hy := hy i
  simp only [euclidPref_iff_sq] at hy
  obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, 0 < μ a :=
    Finset.exists_pos_of_sum_zero_of_exists_nonzero μ h1 ⟨x₀, Finset.mem_univ _, hx₀⟩
  obtain ⟨b, hb⟩ : ∃ b, ¬ 0 < μ b := by
    by_contra hall
    push Not at hall
    exact (Finset.sum_pos (fun x _ => hall x) ⟨a, Finset.mem_univ _⟩).ne' h1
  have hab : ‖ρ b - y i‖ ^ 2 < ‖ρ a - y i‖ ^ 2 := not_le.1 fun hle => hb ((hy a b).2 hle ha)
  have hsum := euclidean_dependence_dist h1 h2 (y i)
  have hpos : 0 < ∑ x, μ x * (‖ρ x - y i‖ ^ 2 - ‖ρ b - y i‖ ^ 2) := by
    refine Finset.sum_pos' (fun x _ => ?_)
      ⟨a, Finset.mem_univ _, mul_pos ha (sub_pos.2 hab)⟩
    by_cases hx : 0 < μ x
    · exact mul_nonneg hx.le (sub_nonneg.2 ((hy b x).1 fun h => (hb h).elim))
    · have : ‖ρ x - y i‖ ^ 2 = ‖ρ b - y i‖ ^ 2 :=
        le_antisymm ((hy x b).1 fun h => (hx h).elim) ((hy b x).1 fun h => (hb h).elim)
      rw [this, sub_self, mul_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, zero_mul, sub_zero] at hpos
  rw [hsum] at hpos
  exact absurd hpos (not_lt.2 hc)

/-! ### Strict preferences -/

/-- For strict preferences the bound in Theorem 11.6 is not necessary: with three alternatives and
two agents, `min (|X| - 1) |N| = 2`, but every profile of strict preferences is Euclidean
rationalizable on a line. "Preference relation" has to mean weak order. -/
theorem claim_11_2_strict_profiles (R : Fin 2 → Fin 3 → Fin 3 → Prop)
    (hR : ∀ i, IsStrictPreference (R i)) : EuclideanRationalizable 1 R := by
  have hc : ∀ i x z, ¬ R i x z → R i z x := fun i x z h => ((hR i).complete x z).resolve_left h
  have hr : ∀ i x, R i x x := fun i x => ((hR i).complete x x).elim id id
  have ht : ∀ i x y z, R i x y → R i y z → R i x z := fun i => (hR i).trans
  have hs : ∀ i x z, x ≠ z → R i x z → ¬ R i z x := fun i => (hR i).antisymm
  obtain ⟨b, hb⟩ : ∃ b, ∀ i, ∃ w, w ≠ b ∧ R i b w := by
    by_contra hn
    push Not at hn
    choose l hl using hn
    obtain ⟨x, z, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt l (by simp)
    refine hl x z hne.symm (hc _ _ _ ?_)
    rw [he]
    exact hl z x hne
  obtain ⟨a, c, hab, hcb, hac, hall⟩ : ∃ a c : Fin 3, a ≠ b ∧ c ≠ b ∧ a ≠ c ∧
      ∀ x, x = a ∨ x = b ∨ x = c := by
    have hd : ∀ b : Fin 3, ∃ a c : Fin 3, a ≠ b ∧ c ≠ b ∧ a ≠ c ∧
        ∀ x, x = a ∨ x = b ∨ x = c := by decide
    exact hd b
  let r : Fin 3 → ℝ := fun x => if x = b then 0 else if x = a then -1 else 1
  have ra : r a = -1 := by simp [r, hab]
  have rb : r b = 0 := by simp [r]
  have rc : r c = 1 := by simp [r, hcb, hac.symm]
  have key : ∀ i, ∃ y : ℝ, ∀ x z, R i x z ↔ (r x - y) ^ 2 ≤ (r z - y) ^ 2 := by
    intro i
    obtain ⟨w, hw, hbw⟩ := hb i
    by_cases h1 : R i a c
    · have hbc : R i b c := by
        rcases hall w with rfl | rfl | rfl
        · exact ht _ _ _ _ hbw h1
        · exact (hw rfl).elim
        · exact hbw
      have n1 := hs i _ _ hac h1
      have n2 := hs i _ _ hcb.symm hbc
      by_cases h2 : R i b a
      · have n3 := hs i _ _ hab.symm h2
        refine ⟨-1 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hbc, n1, n2, n3, true_iff, false_iff] <;> norm_num
      · have n3 := hc i _ _ h2
        refine ⟨-3 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hbc, n1, n2, n3, true_iff, false_iff] <;> norm_num
    · have n1 := hc i _ _ h1
      have hba : R i b a := by
        rcases hall w with rfl | rfl | rfl
        · exact hbw
        · exact (hw rfl).elim
        · exact ht _ _ _ _ hbw n1
      have n2 := hs i _ _ hab.symm hba
      by_cases h2 : R i b c
      · have n3 := hs i _ _ hcb.symm h2
        refine ⟨1 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hba, n1, n2, n3, true_iff, false_iff] <;> norm_num
      · have n3 := hc i _ _ h2
        refine ⟨3 / 4, fun x z => ?_⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp only [ra, rb, rc, hr, h1, h2, hba, n1, n2, n3, true_iff, false_iff] <;> norm_num
  choose y hy using key
  refine ⟨fun x => EuclideanSpace.single 0 (r x), fun i => EuclideanSpace.single 0 (y i),
    fun i x z => (hy i x z).trans ?_⟩
  rw [euclidPref_iff_sq, ← PiLp.single_sub, ← PiLp.single_sub, PiLp.norm_single,
    PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

end CE.SocialChoice
