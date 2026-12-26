import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.Lattice
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import BorgersDominantDesign.PositiveAssociation
import BorgersDominantDesign.RobertsReduction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Roberts' theorem: weights from an additive set of vectors

A step in the proof of Börgers, Proposition 7.7 (p. 136), which the book cites without proof.

Let `S` be a set of vectors in `ℝ^ι` which does not contain zero, is upward closed, open and closed
under addition, and contains `ε - x` for every `x ∉ S` and `ε > 0`. Then `S` is a convex cone
(`robertsCone_smul_mem`), and a hyperplane that separates it from zero gives weights `kᵢ ≥ 0`,
not all zero, with `∑ᵢ kᵢ xᵢ > 0` on `S` (`robertsCone_exists_weights`).
-/

namespace Borgers.RobertsHylland

variable {ι : Type*}

/-- Multiples `n x` with `n ≥ 1` of a vector `x` in an additively closed set are in the set. -/
theorem robertsCone_nat_mul_mem {S : Set (ι → ℝ)} (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    {x : ι → ℝ} (hx : x ∈ S) (n : ℕ) : (fun i => ((n + 1 : ℕ) : ℝ) * x i) ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hadd _ ih x hx
    convert this using 1
    funext i
    simp only [Pi.add_apply]
    push_cast
    ring

/-- The set `S` is a cone. If `x ∈ S` and `t x ∉ S`, then `S` contains `ε - t x` for all `ε > 0`,
and a sum of multiples of `ε - t x` and of a vector slightly below `x` is negative. -/
theorem robertsCone_smul_mem [Finite ι] {S : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∉ S)
    (hup : ∀ x ∈ S, ∀ y : ι → ℝ, (∀ i, x i ≤ y i) → y ∈ S)
    (hop : ∀ x ∈ S, ∃ δ > 0, (fun i => x i - δ) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hcompl : ∀ x, x ∉ S → ∀ ε > 0, (fun i => ε - x i) ∈ S) {x : ι → ℝ} (hx : x ∈ S) {t : ℝ}
    (ht : 0 < t) : t • x ∈ S := by
  by_contra h
  obtain ⟨δ, hδ, hxδ⟩ := hop x hx
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => |x i|).bddAbove
  have hM' : ∀ i, |x i| ≤ M := fun i => hM ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / (t * δ))
  have htδ : 0 < t * δ := mul_pos ht hδ
  rw [div_lt_iff₀ htδ] at hn
  -- `N = n + 1` multiples of `1 / N - t x`, and `m + 1` multiples of `x - δ`, `m = ⌊N t⌋`
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := robertsCone_nat_mul_mem hadd (hcompl _ h (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)) n
  set m := ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ with hm
  have hm1 : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t := Nat.floor_le (by positivity)
  have hm2 : ((n + 1 : ℕ) : ℝ) * t < m + 1 := Nat.lt_floor_add_one _
  have h2 := robertsCone_nat_mul_mem hadd hxδ m
  refine h0 (hup _ (hadd _ h1 _ h2) 0 fun i => ?_)
  have e : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - (t • x) i) =
      1 - ((n + 1 : ℕ) : ℝ) * t * x i := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [e]
  push_cast at hm1 hm2 ⊢
  have hx1 := (le_abs_self (x i)).trans (hM' i)
  have hM0 := (abs_nonneg (x i)).trans (hM' i)
  have h3 : ((m : ℝ) + 1 - (n + 1) * t) * x i ≤ 1 * M :=
    (mul_le_mul_of_nonneg_left hx1 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hM0)
  have h4 : (n + 1) * t * δ ≤ ((m : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hm2.le hδ.le
  nlinarith

/-- **Weights by separation.** The set `S` is an open convex cone without zero, and the normal
vector of a hyperplane which separates it from zero is nonnegative because `S` is upward closed. -/
theorem robertsCone_exists_weights [Fintype ι] {S : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∉ S)
    (hup : ∀ x ∈ S, ∀ y : ι → ℝ, (∀ i, x i ≤ y i) → y ∈ S)
    (hop : ∀ x ∈ S, ∃ δ > 0, (fun i => x i - δ) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hcompl : ∀ x, x ∉ S → ∀ ε > 0, (fun i => ε - x i) ∈ S) :
    ∃ k : ι → ℝ, (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧ ∀ x ∈ S, 0 < ∑ i, k i * x i := by
  classical
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    exact hadd _ (robertsCone_smul_mem h0 hup hop hadd hcompl hx ha) _
      (robertsCone_smul_mem h0 hup hop hadd hcompl hy hb)
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨δ, hδ, hxδ⟩ := hop x hx
    refine Filter.mem_of_superset ((isOpen_set_pi (s := fun i => Set.Ioi (x i - δ))
      Set.finite_univ fun i _ => isOpen_Ioi).mem_nhds fun i _ => ?_) fun y hy => ?_
    · exact sub_lt_self _ hδ
    · exact hup _ hxδ y fun i => (hy i (Set.mem_univ i)).le
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen h0
  let k : ι → ℝ := fun i => -f fun j => if i = j then 1 else 0
  have hk : ∀ x, ∑ i, k i * x i = -f x := fun x => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) x
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [k]; ring
  have hpos : ∀ x ∈ S, 0 < ∑ i, k i * x i := fun x hx => by
    have := hf x hx
    rw [map_zero] at this
    rw [hk]
    linarith
  have hone : (fun _ => 1 : ι → ℝ) ∈ S := by simpa using hcompl 0 h0 1 one_pos
  have hk0 : ∀ i, 0 ≤ k i := by
    intro i
    by_contra hi
    rw [not_le] at hi
    let L : ℝ := (∑ j, k j) / (-k i)
    have hL : 0 ≤ L := div_nonneg (by simpa using (hpos _ hone).le) (by linarith)
    have h1 := hpos _ (hup _ hone (fun j => 1 + if j = i then L else 0) fun j => by
      split_ifs <;> linarith)
    simp only [mul_add, mul_one, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h1
    have h2 : k i * L = -∑ j, k j := by
      have hi' := hi.ne
      simp only [L]
      field_simp
    linarith
  refine ⟨k, hk0, ?_, hpos⟩
  by_contra hne
  have hz : ∀ i, k i = 0 := fun i =>
    le_antisymm (not_lt.1 fun hi => hne ⟨i, hi⟩) (hk0 i)
  have := hpos _ hone
  simp [hz] at this

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Roberts' theorem: utility differences at which an alternative is chosen

The first part of the proof of Börgers, Proposition 7.7 (p. 136), which the book cites without
proof. Let `q` satisfy positive association of differences (PAD) on the unrestricted domain.

* `chosenDiff u q a b` is the set of the vectors `(uᵢ(a, θᵢ) - uᵢ(b, θᵢ))ᵢ` at type vectors `θ`
  for which `a` is chosen, and `forcingDiff u q a b` is the set of the vectors that are strictly
  larger in every component than one of them.
* `forcingDiff_ne`: if the difference vector of `a` and `b` is in `forcingDiff u q a b`, then `b`
  is not chosen.
* `forcingDiff_add`: `forcingDiff a b + forcingDiff b c ⊆ forcingDiff a c`.
* `forcingDiff_compl`: a vector `β` is in `forcingDiff a b`, or all vectors above `-β` are in
  `forcingDiff b a`.
* `loopDiff u q a b = forcingDiff a b + forcingDiff b a` does not contain zero. If the range of `q`
  has a third element, it is closed under addition and does not depend on `b`.

The number of alternatives may be infinite, and alternatives outside the range of `q` are allowed.
-/

namespace Borgers.RobertsHylland

open DominantDesign (SatisfiesPAD UnrestrictedDomain)

variable {ι A : Type*} {Θ : ι → Type*}

/-- The vectors of utility differences between `a` and `b` at the type vectors for which `a` is
chosen. -/
def chosenDiff (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (a b : A) : Set (ι → ℝ) :=
  {α | ∃ θ, q θ = a ∧ ∀ i, u i a (θ i) - u i b (θ i) = α i}

/-- The vectors which are strictly larger, for every agent, than a vector of utility differences
between `a` and `b` for which `a` is chosen. -/
def forcingDiff (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (a b : A) : Set (ι → ℝ) :=
  {β | ∃ α ∈ chosenDiff u q a b, ∀ i, α i < β i}

/-- The sums of a vector in `forcingDiff u q a b` and a vector in `forcingDiff u q b a`. -/
def loopDiff (u : (i : ι) → A → Θ i → ℝ) (q : ((i : ι) → Θ i) → A) (a b : A) : Set (ι → ℝ) :=
  {x | ∃ α ∈ forcingDiff u q a b, ∃ β ∈ forcingDiff u q b a, ∀ i, x i = α i + β i}

variable {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}

theorem forcingDiff_mono {a b : A} {β γ : ι → ℝ} (h : β ∈ forcingDiff u q a b)
    (hle : ∀ i, β i ≤ γ i) : γ ∈ forcingDiff u q a b := by
  obtain ⟨α, hα, hlt⟩ := h
  exact ⟨α, hα, fun i => (hlt i).trans_le (hle i)⟩

/-- Every vector in `forcingDiff u q a b` is strictly larger than another one. -/
theorem forcingDiff_exists_lt {a b : A} {β : ι → ℝ} (h : β ∈ forcingDiff u q a b) :
    ∃ γ ∈ forcingDiff u q a b, ∀ i, γ i < β i := by
  obtain ⟨α, hα, hlt⟩ := h
  exact ⟨fun i => (α i + β i) / 2, ⟨α, hα, fun i => by linarith [hlt i]⟩,
    fun i => by linarith [hlt i]⟩

theorem forcingDiff_nonempty {a : A} (ha : a ∈ Set.range q) (b : A) :
    (forcingDiff u q a b).Nonempty := by
  obtain ⟨θ, rfl⟩ := ha
  exact ⟨fun i => u i (q θ) (θ i) - u i b (θ i) + 1, _, ⟨θ, rfl, fun _ => rfl⟩,
    fun i => lt_add_one _⟩

theorem mem_range_of_forcingDiff {a b : A} {β : ι → ℝ} (h : β ∈ forcingDiff u q a b) :
    a ∈ Set.range q := by
  obtain ⟨_, ⟨θ, h, _⟩, _⟩ := h
  exact ⟨θ, h⟩

/-- If the utility differences between `a` and `b` are in `forcingDiff u q a b`, then `b` is not
chosen. Otherwise PAD would select both `a` and `b` at a type vector with intermediate differences
between `a` and `b` and low utilities of all other alternatives. -/
theorem forcingDiff_ne (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a b : A}
    (hab : a ≠ b) {θ : (i : ι) → Θ i}
    (h : (fun i => u i a (θ i) - u i b (θ i)) ∈ forcingDiff u q a b) : q θ ≠ b := by
  classical
  intro hb
  obtain ⟨α, ⟨η, ha, hα⟩, hlt⟩ := h
  let m : ι → ℝ := fun i => (α i + (u i a (θ i) - u i b (θ i))) / 2
  have hm1 : ∀ i, α i < m i := fun i => by simp only [m]; linarith [hlt i]
  have hm2 : ∀ i, m i < u i a (θ i) - u i b (θ i) := fun i => by simp only [m]; linarith [hlt i]
  let low : ι → A → ℝ := fun i c =>
    min (m i - (u i a (η i) - u i c (η i))) (-(u i b (θ i) - u i c (θ i))) - 1
  have hl1 : ∀ i c, low i c < m i - (u i a (η i) - u i c (η i)) := fun i c =>
    (sub_one_lt _).trans_le (min_le_left _ _)
  have hl2 : ∀ i c, low i c < -(u i b (θ i) - u i c (θ i)) := fun i c =>
    (sub_one_lt _).trans_le (min_le_right _ _)
  choose z hz using fun i => hu i fun c => if c = a then m i else if c = b then 0 else low i c
  have r1 : q z = a := by
    refine hpad η z a ha fun i c hc => ?_
    simp only [hz, hc, ↓reduceIte]
    split_ifs with hcb
    · subst hcb
      linarith [hm1 i, hα i]
    · linarith [hl1 i c]
  have r2 : q z = b := by
    refine hpad θ z b hb fun i c hc => ?_
    simp only [hz, hc, hab.symm, ↓reduceIte]
    split_ifs with hca
    · subst hca
      linarith [hm2 i]
    · linarith [hl2 i c]
  exact hab (r1.symm.trans r2)

/-- The utilities of the alternatives in a set `s` which contains an element of the range of `q` can
be prescribed so that the choice is in `s`: the other alternatives get low utilities. -/
theorem exists_types_choice_mem (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a : A}
    (ha : a ∈ Set.range q) {s : Set A} (has : a ∈ s) (w : ι → A → ℝ) :
    ∃ θ, (∀ i, ∀ c ∈ s, u i c (θ i) = w i c) ∧ q θ ∈ s := by
  classical
  choose β hβ using fun c => forcingDiff_nonempty (u := u) ha c
  choose θ hθ using fun i => hu i fun c => if c ∈ s then w i c else w i a - β c i
  refine ⟨θ, fun i c hc => by simp [hθ, hc], ?_⟩
  by_contra hs
  have hne : a ≠ q θ := fun e => hs (e ▸ has)
  refine forcingDiff_ne hu hpad hne ?_ rfl
  convert hβ (q θ) using 1
  funext i
  simp [hθ, has, hs]

/-- `forcingDiff a b + forcingDiff b c ⊆ forcingDiff a c` for three different alternatives. -/
theorem forcingDiff_add (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a b c : A}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {α β γ : ι → ℝ} (hα : α ∈ forcingDiff u q a b)
    (hβ : β ∈ forcingDiff u q b c) (hγ : ∀ i, γ i = α i + β i) : γ ∈ forcingDiff u q a c := by
  classical
  obtain ⟨α', hα', hlt⟩ := forcingDiff_exists_lt hα
  obtain ⟨θ, hθ, hq⟩ := exists_types_choice_mem hu hpad (mem_range_of_forcingDiff hα)
    (s := {a, b, c}) (by simp) fun i x => if x = a then α' i else if x = b then 0 else -β i
  have ea : ∀ i, u i a (θ i) = α' i := fun i => by simp [hθ i a (by simp)]
  have eb : ∀ i, u i b (θ i) = 0 := fun i => by simp [hθ i b (by simp), hab.symm]
  have ec : ∀ i, u i c (θ i) = -β i := fun i => by
    simp [hθ i c (by simp), hac.symm, hbc.symm]
  have h1 : q θ ≠ b := forcingDiff_ne hu hpad hab (by simpa [ea, eb] using hα')
  have h2 : q θ ≠ c := forcingDiff_ne hu hpad hbc (by simpa [eb, ec] using hβ)
  have h3 : q θ = a := by
    rcases hq with h | h | h
    · exact h
    · exact absurd h h1
    · exact absurd h h2
  refine ⟨fun i => α' i + β i, ⟨θ, h3, fun i => ?_⟩, fun i => ?_⟩
  · rw [ea, ec]
    ring
  · linarith [hlt i, hγ i]

/-- A vector `β` and a vector `γ` cannot satisfy `β ∈ forcingDiff a b`, `γ ∈ forcingDiff b a` and
`β + γ = 0`. -/
theorem forcingDiff_add_ne_zero (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a b : A}
    (hab : a ≠ b) {β γ : ι → ℝ} (hβ : β ∈ forcingDiff u q a b) (hγ : γ ∈ forcingDiff u q b a) :
    ¬ ∀ i, β i + γ i = 0 := by
  classical
  intro h
  obtain ⟨θ, hθ, hq⟩ := exists_types_choice_mem hu hpad (mem_range_of_forcingDiff hβ)
    (s := {a, b}) (by simp) fun i x => if x = a then β i else 0
  have ea : ∀ i, u i a (θ i) = β i := fun i => by simp [hθ i a (by simp)]
  have eb : ∀ i, u i b (θ i) = 0 := fun i => by simp [hθ i b (by simp), hab.symm]
  rcases hq with h1 | h1
  · refine forcingDiff_ne hu hpad hab.symm ?_ h1
    convert hγ using 1
    funext i
    rw [ea, eb]
    linarith [h i]
  · exact forcingDiff_ne hu hpad hab (by simpa [ea, eb] using hβ) h1

/-- If `β` is not in `forcingDiff a b`, then every vector above `-β` is in `forcingDiff b a`. -/
theorem forcingDiff_compl (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a b : A}
    (hab : a ≠ b) (ha : a ∈ Set.range q) {β γ : ι → ℝ} (hβ : β ∉ forcingDiff u q a b)
    (hγ : ∀ i, -β i < γ i) : γ ∈ forcingDiff u q b a := by
  classical
  obtain ⟨θ, hθ, hq⟩ := exists_types_choice_mem hu hpad ha
    (s := {a, b}) (by simp) fun i x => if x = a then (β i - γ i) / 2 else 0
  have ea : ∀ i, u i a (θ i) = (β i - γ i) / 2 := fun i => by simp [hθ i a (by simp)]
  have eb : ∀ i, u i b (θ i) = 0 := fun i => by simp [hθ i b (by simp), hab.symm]
  rcases hq with h1 | h1
  · refine absurd ⟨_, ⟨θ, h1, fun _ => rfl⟩, fun i => ?_⟩ hβ
    rw [ea, eb]
    linarith [hγ i]
  · refine ⟨_, ⟨θ, h1, fun _ => rfl⟩, fun i => ?_⟩
    rw [ea, eb]
    linarith [hγ i]

/-- For two alternatives in the range of `q` there is a number `t` such that all constant vectors
above `t` are in `forcingDiff a b` and all constant vectors above `-t` are in `forcingDiff b a`. -/
theorem exists_threshold [Finite ι] (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q)
    {a b : A} (hab : a ≠ b) (ha : a ∈ Set.range q) (hb : b ∈ Set.range q) :
    ∃ t : ℝ, ∀ ε > 0, (fun _ => t + ε) ∈ forcingDiff u q a b ∧
      (fun _ => ε - t) ∈ forcingDiff u q b a := by
  have hconst : ∀ a b, a ∈ Set.range q → ∃ s : ℝ, (fun _ => s) ∈ forcingDiff u q a b := by
    intro a b ha
    obtain ⟨β, hβ⟩ := forcingDiff_nonempty (u := u) ha b
    obtain ⟨M, hM⟩ := (Set.finite_range β).bddAbove
    exact ⟨M, forcingDiff_mono hβ fun i => hM ⟨i, rfl⟩⟩
  let T : Set ℝ := {t | (fun _ => t) ∈ forcingDiff u q a b}
  have hne : T.Nonempty := hconst a b ha
  have hbdd : BddBelow T := by
    obtain ⟨s, hs⟩ := hconst b a hb
    refine ⟨-s, fun t ht => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact forcingDiff_add_ne_zero hu hpad hab ht
      (forcingDiff_mono (γ := fun _ => -t) hs fun _ => by linarith) fun _ => add_neg_cancel t
  refine ⟨sInf T, fun ε hε => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf T) hε)
    exact forcingDiff_mono ht fun _ => hlt.le
  · refine forcingDiff_compl hu hpad hab ha (β := fun _ => sInf T - ε / 2) (fun h => ?_)
      fun _ => by linarith
    have : sInf T ≤ sInf T - ε / 2 := csInf_le hbdd h
    linarith

/-! ## Sums along loops -/

theorem loopDiff_zero_notMem (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a b : A}
    (hab : a ≠ b) : (0 : ι → ℝ) ∉ loopDiff u q a b := by
  rintro ⟨α, hα, β, hβ, h⟩
  exact forcingDiff_add_ne_zero hu hpad hab hα hβ fun i => (h i).symm

theorem loopDiff_mono {a b : A} {x y : ι → ℝ} (h : x ∈ loopDiff u q a b)
    (hle : ∀ i, x i ≤ y i) : y ∈ loopDiff u q a b := by
  obtain ⟨α, hα, β, hβ, hx⟩ := h
  exact ⟨fun i => y i - β i, forcingDiff_mono hα fun i => by linarith [hle i, hx i], β, hβ,
    fun i => by ring⟩

theorem loopDiff_exists_sub [Finite ι] {a b : A} {x : ι → ℝ} (h : x ∈ loopDiff u q a b) :
    ∃ δ > 0, (fun i => x i - δ) ∈ loopDiff u q a b := by
  obtain ⟨α, hα, β, hβ, hx⟩ := h
  obtain ⟨α', hα', hlt⟩ := forcingDiff_exists_lt hα
  have hδ : ∃ δ > 0, ∀ i, δ ≤ α i - α' i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => hι.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => α i - α' i
      exact ⟨_, sub_pos.2 (hlt i₀), hi₀⟩
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  exact ⟨δ, hδ0, fun i => α i - δ, forcingDiff_mono hα' fun i => by linarith [hδ i], β, hβ,
    fun i => by linarith [hx i]⟩

/-- If `x` is not in `loopDiff a b`, then `ε - x` is, for every `ε > 0`. -/
theorem loopDiff_compl [Finite ι] (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a b : A}
    (hab : a ≠ b) (ha : a ∈ Set.range q) (hb : b ∈ Set.range q) {x : ι → ℝ}
    (hx : x ∉ loopDiff u q a b) {ε : ℝ} (hε : 0 < ε) : (fun i => ε - x i) ∈ loopDiff u q a b := by
  obtain ⟨t, ht⟩ := exists_threshold hu hpad hab ha hb
  obtain ⟨h1, h2⟩ := ht (ε / 3) (by linarith)
  have h3 : (fun i => t + x i - ε / 3) ∉ forcingDiff u q a b := fun h =>
    hx ⟨_, h, _, h2, fun i => by ring⟩
  refine ⟨_, h1, fun i => 2 * (ε / 3) - t - x i,
    forcingDiff_compl hu hpad hab ha h3 fun i => by linarith, fun i => by ring⟩

/-- `loopDiff a b + loopDiff a c ⊆ loopDiff a c` for three different alternatives. -/
theorem loopDiff_add_of_ne (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a b c : A}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {x y : ι → ℝ} (hx : x ∈ loopDiff u q a b)
    (hy : y ∈ loopDiff u q a c) : x + y ∈ loopDiff u q a c := by
  obtain ⟨α, hα, β, hβ, hx⟩ := hx
  obtain ⟨α', hα', β', hβ', hy⟩ := hy
  have h1 : (fun i => β i + α' i) ∈ forcingDiff u q b c :=
    forcingDiff_add hu hpad hab.symm hac hbc hβ hα' fun _ => rfl
  have h2 : (fun i => α i + (β i + α' i)) ∈ forcingDiff u q a c :=
    forcingDiff_add hu hpad hab hbc hac hα h1 fun _ => rfl
  exact ⟨_, h2, β', hβ', fun i => by rw [Pi.add_apply, hx, hy]; ring⟩

/-- The set `loopDiff a b` does not depend on `b`. -/
theorem loopDiff_subset [Finite ι] (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q)
    {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hc : c ∈ Set.range q) :
    loopDiff u q a b ⊆ loopDiff u q a c := by
  intro x hx
  have ha : a ∈ Set.range q := by
    obtain ⟨α, hα, _⟩ := hx
    exact mem_range_of_forcingDiff hα
  obtain ⟨δ, hδ, h1⟩ := loopDiff_exists_sub hx
  have h2 := loopDiff_compl hu hpad hac ha hc (loopDiff_zero_notMem hu hpad hac) hδ
  have h3 := loopDiff_add_of_ne hu hpad hab hbc hac h1 h2
  convert h3 using 1
  funext i
  simp

/-- If the range of `q` has a third element, then `loopDiff a b` is closed under addition. -/
theorem loopDiff_add [Finite ι] (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q)
    {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hc : c ∈ Set.range q) {x y : ι → ℝ}
    (hx : x ∈ loopDiff u q a b) (hy : y ∈ loopDiff u q a b) : x + y ∈ loopDiff u q a b :=
  loopDiff_add_of_ne hu hpad hac hbc.symm hab (loopDiff_subset hu hpad hab hbc hac hc hx) hy

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Roberts' theorem

Börgers, Propositions 7.6 and 7.7 (pp. 135-136). The book cites Proposition 7.7 (Roberts, 1979)
without proof. It is proved here in the corrected form of `BorgersDominantDesign`, in which the
weights are nonnegative and not all zero and the maximum is over the range of the rule.

* `roberts_exists_weights`: a flexible rule on the unrestricted domain which satisfies PAD
  maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over its range. The set of alternatives may be infinite, but
  the range is then still finite (`roberts_range_finite`).
* `robertsStatement`, `robertsSurjectiveStatement`: the two statements which are hypotheses in
  `BorgersDominantDesign`.
* `proposition_7_7`, `proposition_7_6`, `proposition_7_6_influential`: the corrected propositions
  without the hypothesis that Roberts' theorem holds.
* `roberts_of_weaklyMonotone`, `roberts_of_implementable`: the theorem for rules which are weakly
  monotone in every type or implementable in dominant strategies.
* `proposition_7_7_two_alternatives_false`: with two alternatives the theorem fails, also for
  implementable rules.

## Proof

For different alternatives `a`, `b` in the range let `D(a, b)` be the set `forcingDiff u q a b` of
difference vectors. The set `S = D(a, b) + D(b, a)` satisfies the assumptions of
`robertsCone_exists_weights`, and for fixed `a` it does not depend on `b`. This gives the weights.
For a fixed alternative `a₀` the bias `F(b)` is the infimum of `∑ᵢ kᵢ βᵢ` over `β ∈ D(a₀, b)`.
-/

namespace Borgers.RobertsHylland

open DominantDesign (SatisfiesPAD UnrestrictedDomain IsFlexible IsAffineMaximizerOn weightedWelfare
  RobertsStatement RobertsSurjectiveStatement IsInfluential IsDSIC DSImplementable
  WeaklyMonotoneInEach affineTransfer sectionRule valueUtility)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι]

/-! ## The bias -/

/-- If the weights `k` are positive on all loops through `a₀`, then there is a bias `F` with
`F(b) - F(a) ≤ ∑ᵢ kᵢ βᵢ` for all `β` in `forcingDiff u q a b`. -/
theorem roberts_exists_bias {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    (hu : UnrestrictedDomain u) (hpad : SatisfiesPAD u q) {a₀ : A} (ha₀ : a₀ ∈ Set.range q)
    {k : ι → ℝ} (hk : ∀ b, a₀ ≠ b → ∀ x ∈ loopDiff u q a₀ b, 0 < ∑ i, k i * x i) :
    ∃ F : A → ℝ, ∀ a b, a ≠ b → b ∈ Set.range q → ∀ β ∈ forcingDiff u q a b,
      F b - F a ≤ ∑ i, k i * β i := by
  classical
  let V : A → Set ℝ := fun b => (fun β : ι → ℝ => ∑ i, k i * β i) '' forcingDiff u q a₀ b
  have hloop : ∀ b, a₀ ≠ b → ∀ α ∈ forcingDiff u q a₀ b, ∀ β ∈ forcingDiff u q b a₀,
      -∑ i, k i * β i ≤ ∑ i, k i * α i := by
    intro b hb α hα β hβ
    have h := hk b hb _ ⟨α, hα, β, hβ, fun _ => rfl⟩
    simp only [mul_add, Finset.sum_add_distrib] at h
    linarith
  have hne : ∀ b, (V b).Nonempty := fun b => (forcingDiff_nonempty ha₀ b).image _
  have hbdd : ∀ b, a₀ ≠ b → b ∈ Set.range q → BddBelow (V b) := by
    intro b hb hbr
    obtain ⟨β, hβ⟩ := forcingDiff_nonempty (u := u) hbr a₀
    refine ⟨-∑ i, k i * β i, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    exact hloop b hb α hα β hβ
  refine ⟨fun b => if b = a₀ then 0 else sInf (V b), fun a b hab hb β hβ => ?_⟩
  by_cases ha : a = a₀
  · subst ha
    simp only [hab.symm, ↓reduceIte, sub_zero]
    exact csInf_le (hbdd b hab hb) ⟨β, hβ, rfl⟩
  · simp only [ha, ↓reduceIte]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_csInf (hne a) ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [sub_le_iff_le_add]
    split_ifs with hb0
    · subst hb0
      linarith [hloop a (Ne.symm ha) α hα β hβ]
    · refine csInf_le (hbdd b (Ne.symm hb0) hb) ⟨fun i => α i + β i,
        forcingDiff_add hu hpad (Ne.symm ha) hab (Ne.symm hb0) hα hβ fun _ => rfl, ?_⟩
      simp only [mul_add, Finset.sum_add_distrib]

/-! ## The theorem -/

/-- **Roberts' theorem** (Börgers, Proposition 7.7, p. 136), from PAD to the maximisation. Let the
domain be unrestricted and let `q` be flexible and satisfy PAD. Then there are weights `kᵢ ≥ 0`, not
all zero, and a bias `F` such that `q θ` maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over the range of `q`,
for every `θ`. The set of alternatives need not be finite. -/
theorem roberts_exists_weights {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) (hpad : SatisfiesPAD u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F := by
  obtain ⟨s, hs, hs3⟩ := Set.exists_subset_encard_eq hq
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.1 hs3
  have ha : a ∈ Set.range q := hs (by simp)
  have hb : b ∈ Set.range q := hs (by simp)
  have hc : c ∈ Set.range q := hs (by simp)
  obtain ⟨k, hk, hpos, hkS⟩ := robertsCone_exists_weights (S := loopDiff u q a b)
    (loopDiff_zero_notMem hu hpad hab) (fun _ hx _ hy => loopDiff_mono hx hy)
    (fun _ hx => loopDiff_exists_sub hx)
    (fun _ hx _ hy => loopDiff_add hu hpad hab hbc hac hc hx hy)
    fun _ hx _ hε => loopDiff_compl hu hpad hab ha hb hx hε
  obtain ⟨F, hF⟩ := roberts_exists_bias hu hpad ha (k := k) fun d hd x hx => by
    by_cases hdb : d = b
    · subst hdb
      exact hkS x hx
    · exact hkS x (loopDiff_subset hu hpad hd hdb hab hb hx)
  refine ⟨k, F, hk, hpos, fun θ d hd => ?_⟩
  by_cases hne : q θ = d
  · rw [hne]
  have hK : 0 < ∑ i, k i :=
    Finset.sum_pos' (fun i _ => hk i) (hpos.imp fun i hi => ⟨Finset.mem_univ i, hi⟩)
  have key : F d - F (q θ) ≤ ∑ i, k i * (u i (q θ) (θ i) - u i d (θ i)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hF (q θ) d hne hd (fun i => u i (q θ) (θ i) - u i d (θ i) + ε / ∑ i, k i)
      ⟨_, ⟨θ, rfl, fun _ => rfl⟩, fun i => lt_add_of_pos_right _ (div_pos hε hK)⟩
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rwa [mul_div_cancel₀ _ hK.ne'] at h
  have := DominantDesign.weightedWelfare_sub u k F θ (q θ) d
  linarith

/-- The corrected statement of Roberts' theorem, which is a hypothesis in `BorgersDominantDesign`,
holds for all utilities. -/
theorem robertsStatement (u : (i : ι) → A → Θ i → ℝ) : RobertsStatement u :=
  fun _ hu _ hq hpad => roberts_exists_weights hu hq hpad

omit [Fintype ι] in
/-- A surjective rule is flexible if there are at least three alternatives. -/
theorem isFlexible_of_surjective {q : ((i : ι) → Θ i) → A} (h3 : 3 ≤ ENat.card A)
    (hq : Function.Surjective q) : IsFlexible q := by
  unfold IsFlexible
  rwa [hq.range_eq, Set.encard_univ]

/-- **Roberts' theorem for surjective rules**: if every alternative is chosen for some types, then
the maximum is over all alternatives. The set of alternatives need not be finite. -/
theorem roberts_of_surjective {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    (h3 : 3 ≤ ENat.card A) {q : ((i : ι) → Θ i) → A} (hq : Function.Surjective q)
    (hpad : SatisfiesPAD u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q Set.univ k F := by
  have h := roberts_exists_weights hu (isFlexible_of_surjective h3 hq) hpad
  rwa [hq.range_eq] at h

/-- The classical case of Roberts' theorem, in which the types are the utility functions on `B` and
every element of `B` is chosen for some types. -/
theorem robertsSurjectiveStatement (ι : Type*) [Fintype ι] (B : Type*) :
    RobertsSurjectiveStatement ι B :=
  fun _ h3 _ hq hpad => roberts_of_surjective
    (DominantDesign.valueUtility_unrestricted ι B) h3 hq hpad

/-! ## The number of alternatives -/

omit [Fintype ι] in
/-- **Finiteness of the range.** A flexible rule on the unrestricted domain which satisfies PAD
takes only finitely many values: for an infinite range there are utilities for which the weighted
criterion is unbounded, and it has no maximum. In Roberts' theorem the finiteness of the set of
alternatives is therefore not needed as an assumption. -/
theorem roberts_range_finite [Finite ι] {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) (hpad : SatisfiesPAD u q) :
    (Set.range q).Finite := by
  have := Fintype.ofFinite ι
  by_contra hinf
  obtain ⟨k, F, hk, hpos, h⟩ := roberts_exists_weights hu hq hpad
  have hK : 0 < ∑ i, k i :=
    Finset.sum_pos' (fun i _ => hk i) (hpos.imp fun i hi => ⟨Finset.mem_univ i, hi⟩)
  let f : ℕ → A := fun n => Set.Infinite.natEmbedding _ hinf n
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding _ hinf).injective
  have hfr : ∀ n, f n ∈ Set.range q := fun n => (Set.Infinite.natEmbedding _ hinf n).2
  choose θ hθ using fun i => hu i fun a =>
    (Function.extend f (fun n => (n : ℝ)) 0 a - F a) / ∑ i, k i
  have hW : ∀ n, weightedWelfare u k F θ (f n) = n := fun n => by
    simp only [weightedWelfare, hθ, hf.extend_apply, ← Finset.sum_mul]
    rw [mul_div_cancel₀ _ hK.ne']
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt (weightedWelfare u k F θ (q θ))
  have := h θ (f n) (hfr n)
  rw [hW] at this
  linarith

omit [Fintype ι] in
/-- On the unrestricted domain over an infinite set of alternatives no surjective rule satisfies
PAD. -/
theorem roberts_infinite_not_surjective [Finite ι] [Infinite A]
    {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hpad : SatisfiesPAD u q) : ¬ Function.Surjective q := by
  intro hq
  have h3 : 3 ≤ ENat.card A := by
    rw [ENat.card_eq_top_of_infinite]
    exact le_top
  have := roberts_range_finite hu (isFlexible_of_surjective h3 hq) hpad
  rw [hq.range_eq] at this
  exact Set.infinite_univ this

/-! ## Propositions 7.7 and 7.6 -/

/-- **Proposition 7.7** (Börgers, p. 136), corrected: Roberts' theorem as an equivalence. A flexible
rule on the unrestricted domain satisfies PAD if and only if there are weights `kᵢ ≥ 0`, not all
zero, and a bias `F` such that it maximises `∑ᵢ kᵢ uᵢ(a, θᵢ) + F(a)` over its range. The book
requires `kᵢ > 0` and the maximum over all alternatives, which is false
(`Borgers.DominantDesign.proposition_7_7_printed_false`). -/
theorem proposition_7_7 {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u)
    {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) :
    SatisfiesPAD u q ↔ ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  ⟨roberts_exists_weights hu hq, fun ⟨_, _, hk, hpos, h⟩ =>
    DominantDesign.proposition_7_7_converse hk hpos h⟩

omit [Fintype ι] in
/-- **Proposition 7.6** (Börgers, p. 135), corrected. A flexible rule on the unrestricted domain is
implementable in dominant strategies if and only if it satisfies PAD and is weakly monotone in the
type of every agent who is not influential. The second condition is missing in the book, and it is
needed (`Borgers.DominantDesign.proposition_7_6_printed_false`). -/
theorem proposition_7_6 [Finite ι] [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q) :
    (∃ t, IsDSIC u q t) ↔ SatisfiesPAD u q ∧ ∀ i, ¬ IsInfluential u q i →
      ∀ θ, IncentiveCompatibility.WeaklyMonotone (u i) (sectionRule q i θ) := by
  have := Fintype.ofFinite ι
  constructor
  · intro h
    exact ⟨DominantDesign.claim_7_4_pad_necessary h,
      fun i _ => DominantDesign.DSImplementable.weaklyMonotoneInEach h i⟩
  · rintro ⟨hpad, hw⟩
    obtain ⟨k, F, hk, hpos, h⟩ := roberts_exists_weights hu hq hpad
    refine (DominantDesign.proposition_7_8_iff_unrestricted hu hk h).2 fun i hi =>
      hw i fun hinf => ?_
    exact (hinf.weight_pos hk hpos h).ne' hi

/-- **Proposition 7.6** (Börgers, p. 135) with its printed conclusion, if every agent is
influential: PAD suffices for implementability, all weights are positive, and the payments can be
taken from (7.2). -/
theorem proposition_7_6_influential [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q)
    (hpad : SatisfiesPAD u q) (hinf : ∀ i, IsInfluential u q i) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F ∧ IsDSIC u q (affineTransfer u q k F) := by
  obtain ⟨k, F, hk, hpos, h⟩ := roberts_exists_weights hu hq hpad
  have hk' : ∀ i, 0 < k i := fun i => (hinf i).weight_pos hk hpos h
  exact ⟨k, F, hk', h, DominantDesign.proposition_7_8 hk' h⟩

/-! ## Weak monotonicity and implementability in place of PAD -/

/-- Roberts' theorem for rules which are weakly monotone in the type of every agent; by Proposition
7.5 they satisfy PAD. -/
theorem roberts_of_weaklyMonotone [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q)
    (h : WeaklyMonotoneInEach u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  roberts_exists_weights hu hq (DominantDesign.proposition_7_5 h)

/-- Roberts' theorem for implementable rules: on the unrestricted domain every flexible rule which
is implementable in dominant strategies maximises a weighted utilitarian criterion with bias over
its range. -/
theorem roberts_of_implementable [DecidableEq ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} (hq : IsFlexible q)
    (h : DSImplementable u q) :
    ∃ (k : ι → ℝ) (F : A → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
      IsAffineMaximizerOn u q (Set.range q) k F :=
  roberts_exists_weights hu hq (DominantDesign.claim_7_4_pad_necessary h)

/-! ## Two alternatives -/

/-- The unanimity rule for two agents and two alternatives: alternative `0` is chosen if both agents
strictly prefer it, and otherwise alternative `1`. -/
noncomputable def unanimityRule (θ : Fin 2 → Fin 2 → ℝ) : Fin 2 :=
  open Classical in if θ 0 1 < θ 0 0 ∧ θ 1 1 < θ 1 0 then 0 else 1

theorem unanimityRule_surjective : Function.Surjective unanimityRule := by
  intro a
  fin_cases a
  · exact ⟨fun _ => ![1, 0], by simp [unanimityRule]⟩
  · exact ⟨fun _ => ![0, 0], by simp [unanimityRule]⟩

/-- The unanimity rule is weakly monotone in the type of every agent. -/
theorem unanimityRule_weaklyMonotone :
    WeaklyMonotoneInEach (valueUtility (Fin 2) (Fin 2)) unanimityRule := by
  intro i θ x y
  fin_cases i <;>
  · simp only [sectionRule, unanimityRule, valueUtility, Function.update_apply]
    by_cases hx : x 1 < x 0 <;> by_cases hy : y 1 < y 0 <;> by_cases h0 : θ 0 1 < θ 0 0 <;>
      by_cases h1 : θ 1 1 < θ 1 0 <;> simp [hx, hy, h0, h1] <;> linarith

/-- **Proposition 7.7** (Börgers, p. 136) needs three alternatives in the range of the rule. With
two agents and two alternatives, the unanimity rule is surjective, satisfies PAD and is
implementable in dominant strategies, but it maximises no weighted criterion with nonnegative
weights that are not all zero. -/
theorem proposition_7_7_two_alternatives_false :
    ∃ q : (Fin 2 → Fin 2 → ℝ) → Fin 2, Function.Surjective q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 2)) q ∧
      DSImplementable (valueUtility (Fin 2) (Fin 2)) q ∧
      ∀ (k : Fin 2 → ℝ) (F : Fin 2 → ℝ), (∀ i, 0 ≤ k i) → (∃ i, 0 < k i) →
        ¬ IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 2)) q Set.univ k F := by
  refine ⟨unanimityRule, unanimityRule_surjective,
    DominantDesign.proposition_7_5 unanimityRule_weaklyMonotone,
    (DominantDesign.dsImplementable_iff_weaklyMonotoneInEach
      (DominantDesign.valueUtility_unrestricted _ _) _).2 unanimityRule_weaklyMonotone, ?_⟩
  rintro k F hk ⟨i₀, hi₀⟩ h
  -- agent `i₀` gains `M` from alternative `0` and the other agent is indifferent
  let M : ℝ := (|F 1 - F 0| + 1) / k i₀
  have hM : k i₀ * M = |F 1 - F 0| + 1 := by simp only [M]; field_simp
  have hF := le_abs_self (F 1 - F 0)
  let θ : Fin 2 → Fin 2 → ℝ := fun i a => if i = i₀ ∧ a = 0 then M else 0
  have hq : unanimityRule θ = 1 := by
    fin_cases i₀ <;> simp [unanimityRule, θ]
  have h1 := h θ 0 (Set.mem_univ _)
  rw [hq] at h1
  have e0 : weightedWelfare (valueUtility (Fin 2) (Fin 2)) k F θ 0 = k i₀ * M + F 0 := by
    fin_cases i₀ <;> simp [weightedWelfare, valueUtility, θ]
  have e1 : weightedWelfare (valueUtility (Fin 2) (Fin 2)) k F θ 1 = F 1 := by
    simp [weightedWelfare, valueUtility, θ]
  rw [e0, e1, hM] at h1
  linarith

/-! ## An instance -/

/-- An instance of the hypotheses of Roberts' theorem and of the corrected Propositions 7.6 and 7.7,
with two agents, three alternatives and the unrestricted domain. The first rule maximises the sum of
the utilities; all agents are influential, it has a representation with positive weights and it is
implementable with the payments (7.2). The second rule is a dictatorship; it has a representation
with nonnegative weights, but it is not implementable. -/
theorem proposition_7_7_instance :
    (∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, Function.Surjective q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      ∃ (k : Fin 2 → ℝ) (F : Fin 3 → ℝ), (∀ i, 0 < k i) ∧
        IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q Set.univ k F ∧
        IsDSIC (valueUtility (Fin 2) (Fin 3)) q
          (affineTransfer (valueUtility (Fin 2) (Fin 3)) q k F)) ∧
    ∃ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, Function.Surjective q ∧
      SatisfiesPAD (valueUtility (Fin 2) (Fin 3)) q ∧
      (∃ (k : Fin 2 → ℝ) (F : Fin 3 → ℝ), (∀ i, 0 ≤ k i) ∧ (∃ i, 0 < k i) ∧
        IsAffineMaximizerOn (valueUtility (Fin 2) (Fin 3)) q Set.univ k F) ∧
      ¬ DSImplementable (valueUtility (Fin 2) (Fin 3)) q := by
  have hu := DominantDesign.valueUtility_unrestricted (Fin 2) (Fin 3)
  have hrange : ∀ q : (Fin 2 → Fin 3 → ℝ) → Fin 3, IsFlexible q → Function.Surjective q := by
    intro q hq
    rw [← Set.range_eq_univ]
    refine Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) (Set.subset_univ _) ?_
    have h3 : 3 ≤ (Set.range q).encard := hq
    rw [Set.encard_univ]
    simpa using h3
  constructor
  · obtain ⟨q, -, hq, hpad, -, hinf, -⟩ := DominantDesign.proposition_7_6_instance
    obtain ⟨k, F, hk, h, ht⟩ := proposition_7_6_influential hu hq hpad hinf
    rw [(hrange q hq).range_eq] at h
    exact ⟨q, hrange q hq, hpad, k, F, hk, h, ht⟩
  · obtain ⟨q, hq, hpad, hnot⟩ := DominantDesign.claim_7_4_pad_weaker
    have h := roberts_exists_weights hu hq hpad
    rw [(hrange q hq).range_eq] at h
    exact ⟨q, hrange q hq, hpad, h, fun hi =>
      hnot (DominantDesign.DSImplementable.weaklyMonotoneInEach hi)⟩

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem: definitions, and the converse

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 195-196), in the
form of a direct mechanism.

Finitely many agents `i : I` report von Neumann-Morgenstern utility functions on a finite set `C`
of candidates. As in the book no agent is indifferent between two candidates, and every such
utility function is possible: a report is an element of `StrictUtility C`. A `DecisionScheme`
assigns a lottery over the candidates to every profile of reports.

* `HyllandDSIC`: no agent can raise the own expected utility by a false report.
* `HyllandPositiveUnanimity`, `HyllandNegativeUnanimity`: Definition 10.17 in the direct form.
* `IsRandomDictatorship`: Definition 10.18 in the direct form, for any number of agents.
* A random dictatorship has all three properties (`hylland_converse_dsic`,
  `hylland_converse_positive`, `hylland_converse_negative`).
-/

namespace Borgers.RobertsHylland

variable {I C : Type*}

/-- A von Neumann-Morgenstern utility function on the candidates that does not assign the same
value to two different candidates (Börgers, p. 195). -/
abbrev StrictUtility (C : Type*) := {u : C → ℝ // Function.Injective u}

/-- A lottery over the candidates: an element of the book's `Δ(C)`. -/
abbrev CandidateLottery (C : Type*) [Fintype C] := {p : C → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

/-- A rule that assigns to every profile of reported utility functions a lottery over the
candidates: a reduced direct mechanism of the voting model of Section 10.11. -/
abbrev DecisionScheme (I C : Type*) [Fintype C] := (I → StrictUtility C) → CandidateLottery C

/-- The expected utility of the lottery `p`. -/
def lotteryUtility [Fintype C] (u p : C → ℝ) : ℝ := ∑ x, u x * p x

/-- The candidate `x` is most preferred. -/
def IsBestCandidate (u : C → ℝ) (x : C) : Prop := ∀ y, u y ≤ u x

/-- The candidate `x` is least preferred. -/
def IsWorstCandidate (u : C → ℝ) (x : C) : Prop := ∀ y, u x ≤ u y

/-- Dominant strategy incentive compatibility: whatever the reports of the others, the truth gives
at least the expected utility of any other report. -/
def HyllandDSIC [Fintype C] [DecidableEq I] (φ : DecisionScheme I C) : Prop :=
  ∀ (i : I) (u : I → StrictUtility C) (v : StrictUtility C),
    lotteryUtility (u i).1 (φ (Function.update u i v)).1 ≤ lotteryUtility (u i).1 (φ u).1

/-- **Definition 10.17 (i)** (Börgers, p. 196), direct form: a candidate that every agent ranks
first is chosen with probability one. -/
def HyllandPositiveUnanimity [Fintype C] (φ : DecisionScheme I C) : Prop :=
  ∀ (u : I → StrictUtility C) (x : C), (∀ i, IsBestCandidate (u i).1 x) → (φ u).1 x = 1

/-- **Definition 10.17 (ii)** (Börgers, p. 196), direct form: a candidate that every agent ranks
last is chosen with probability zero. -/
def HyllandNegativeUnanimity [Fintype C] (φ : DecisionScheme I C) : Prop :=
  ∀ (u : I → StrictUtility C) (x : C), (∀ i, IsWorstCandidate (u i).1 x) → (φ u).1 x = 0

open Classical in
/-- The probability with which `x` is chosen by the random dictatorship with weights `p`: the sum
of the weights of the agents whose best candidate is `x`; the right side of (10.11). -/
noncomputable def dictatorshipProb [Fintype I] (p : I → ℝ) (u : I → C → ℝ) (x : C) : ℝ :=
  ∑ i, if IsBestCandidate (u i) x then p i else 0

/-- **Definition 10.18** (Börgers, p. 196), direct form and any number of agents: there are fixed
weights such that the best candidate of agent `i` is chosen with probability `p i`. -/
def IsRandomDictatorship [Fintype I] [Fintype C] (φ : DecisionScheme I C) : Prop :=
  ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∀ (u : I → StrictUtility C) (x : C), (φ u).1 x = dictatorshipProb p (fun i => (u i).1) x

theorem lottery_nonneg [Fintype C] (p : CandidateLottery C) (x : C) : 0 ≤ p.1 x := p.2.1 x

theorem lottery_sum [Fintype C] (p : CandidateLottery C) : ∑ x, p.1 x = 1 := p.2.2

theorem lottery_le_one [Fintype C] (p : CandidateLottery C) (x : C) : p.1 x ≤ 1 :=
  (Finset.single_le_sum (fun y _ => lottery_nonneg p y) (Finset.mem_univ x)).trans
    (lottery_sum p).le

theorem lottery_eq_zero_of_eq_one [Fintype C] {p : CandidateLottery C} {x y : C} (h : p.1 x = 1)
    (hy : y ≠ x) : p.1 y = 0 := by
  classical
  have h1 := Finset.sum_le_univ_sum_of_nonneg (s := {x, y}) (lottery_nonneg p)
  rw [Finset.sum_pair hy.symm, lottery_sum p] at h1
  linarith [lottery_nonneg p y]

theorem bestCandidate_unique {u : C → ℝ} (hu : Function.Injective u) {x y : C}
    (hx : IsBestCandidate u x) (hy : IsBestCandidate u y) : x = y :=
  hu (le_antisymm (hy x) (hx y))

theorem exists_bestCandidate [Finite C] [Nonempty C] (u : C → ℝ) : ∃ x, IsBestCandidate u x := by
  have := Fintype.ofFinite C
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩

theorem dictatorshipProb_nonneg [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (u : I → C → ℝ)
    (x : C) : 0 ≤ dictatorshipProb p u x := by
  classical
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hp i; exact le_rfl]

/-- The expected value of `v` under a random dictatorship: the weighted sum of the values at the
best candidates `t i`. -/
theorem dictatorshipProb_utility [Fintype I] [Fintype C] (p : I → ℝ) (u : I → StrictUtility C)
    {t : I → C} (ht : ∀ i, IsBestCandidate (u i).1 (t i)) (v : C → ℝ) :
    lotteryUtility v (dictatorshipProb p fun i => (u i).1) = ∑ i, p i * v (t i) := by
  classical
  unfold lotteryUtility dictatorshipProb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (t i)]
  · simp only [ht i, ↓reduceIte]
    ring
  · intro x _ hx
    have : ¬ IsBestCandidate (u i).1 x := fun h => hx (bestCandidate_unique (u i).2 h (ht i))
    simp only [this, ↓reduceIte, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem dictatorshipProb_sum [Fintype I] [Fintype C] [Nonempty C] {p : I → ℝ}
    (hp : ∑ i, p i = 1) (u : I → StrictUtility C) :
    ∑ x, dictatorshipProb p (fun i => (u i).1) x = 1 := by
  choose t ht using fun i => exists_bestCandidate (u i).1
  have h := dictatorshipProb_utility p u ht fun _ => 1
  simpa only [lotteryUtility, one_mul, mul_one, hp] using h

/-- The random dictatorship with weights `p`, as a decision scheme. -/
noncomputable def randomDictatorship [Fintype I] [Fintype C] [Nonempty C] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : DecisionScheme I C :=
  fun u => ⟨dictatorshipProb p fun i => (u i).1, dictatorshipProb_nonneg hp _,
    dictatorshipProb_sum hs u⟩

theorem randomDictatorship_isRandomDictatorship [Fintype I] [Fintype C] [Nonempty C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    IsRandomDictatorship (randomDictatorship (C := C) p hp hs) :=
  ⟨p, hp, hs, fun _ _ => rfl⟩

/-- A random dictatorship is dominant strategy incentive-compatible: a report changes only whether
the own best candidate gets the own weight. -/
theorem hylland_converse_dsic [Fintype I] [DecidableEq I] [Fintype C] {φ : DecisionScheme I C}
    (h : IsRandomDictatorship φ) : HyllandDSIC φ := by
  obtain ⟨p, hp, -, hφ⟩ := h
  intro i u v
  rcases isEmpty_or_nonempty C with hC | hC
  · simp [lotteryUtility]
  choose t ht using fun i => exists_bestCandidate (u i).1
  choose t' ht' using fun j => exists_bestCandidate (Function.update u i v j).1
  rw [funext (hφ u), funext (hφ _), dictatorshipProb_utility p u ht,
    dictatorshipProb_utility p _ ht']
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
  rcases eq_or_ne j i with rfl | hj
  · exact ht j _
  · have h1 := ht' j
    rw [Function.update_of_ne hj] at h1
    rw [bestCandidate_unique (u j).2 h1 (ht j)]

/-- A random dictatorship satisfies positive unanimity. -/
theorem hylland_converse_positive [Fintype I] [Fintype C] {φ : DecisionScheme I C}
    (h : IsRandomDictatorship φ) : HyllandPositiveUnanimity φ := by
  obtain ⟨p, -, hs, hφ⟩ := h
  intro u x hx
  simp only [hφ, dictatorshipProb, hx, ↓reduceIte, hs]

/-- A random dictatorship satisfies negative unanimity as soon as there are two candidates. -/
theorem hylland_converse_negative [Fintype I] [Fintype C] [Nontrivial C] {φ : DecisionScheme I C}
    (h : IsRandomDictatorship φ) : HyllandNegativeUnanimity φ := by
  obtain ⟨p, -, -, hφ⟩ := h
  intro u x hx
  obtain ⟨y, hy⟩ := exists_ne x
  have h1 : ∀ i, ¬ IsBestCandidate (u i).1 x := fun i hb =>
    hy ((u i).2 (le_antisymm (hb y) (hx i y)))
  simp only [hφ, dictatorshipProb, h1, ↓reduceIte, Finset.sum_const_zero]

/-- The weights of a random dictatorship are determined by the rule if there are two candidates. -/
theorem randomDictatorship_weights_unique [Fintype I]
    {p q : I → ℝ} {w w' : StrictUtility C} {a b : C} (ha : IsBestCandidate w.1 a)
    (hb : IsBestCandidate w'.1 b) (hab : a ≠ b)
    (h : ∀ (u : I → StrictUtility C) (x : C),
      dictatorshipProb p (fun i => (u i).1) x = dictatorshipProb q (fun i => (u i).1) x) :
    p = q := by
  classical
  funext i
  have h1 := h (fun j => if j = i then w else w') a
  have h2 : ∀ r : I → ℝ,
      dictatorshipProb r (fun j => (if j = i then w else w').1) a = r i := by
    intro r
    unfold dictatorshipProb
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, ha]
    · intro j _ hj
      have : ¬ IsBestCandidate w'.1 a := fun h' => hab (bestCandidate_unique w'.2 h' hb)
      simp only [hj, ↓reduceIte, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  rwa [h2, h2] at h1

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem: lotteries and special utility functions

Tools for the proof of Hylland's theorem (Börgers, Proposition 10.12, p. 196).

* `pairLottery a b α`: candidate `a` with probability `α` and `b` with probability `1 - α`.
* `pairLottery_unique`: a lottery that gives `b` at least the probability `1 - α` and is at least
  as good as `pairLottery a b α` for a utility function with best candidate `a` equals it.
* `nearPair a b ε`: best candidate `a` with value `1 + ε`, then `b` with value `1`, all other
  candidates below `0`.
* `nearWorst t x ε`: best candidate `t`, worst candidate `x`, and all values except the one at
  `x` within `ε` of each other.
-/

namespace Borgers.RobertsHylland

variable {C : Type*}

/-- Candidate `a` with probability `α`, candidate `b` with probability `1 - α`. -/
def pairLottery [DecidableEq C] (a b : C) (α : ℝ) (x : C) : ℝ :=
  α * (if x = a then 1 else 0) + (1 - α) * (if x = b then 1 else 0)

theorem pairLottery_left [DecidableEq C] {a b : C} (h : a ≠ b) (α : ℝ) :
    pairLottery a b α a = α := by simp [pairLottery, h]

theorem pairLottery_right [DecidableEq C] {a b : C} (h : a ≠ b) (α : ℝ) :
    pairLottery a b α b = 1 - α := by simp [pairLottery, h.symm]

theorem pairLottery_other [DecidableEq C] {a b x : C} (ha : x ≠ a) (hb : x ≠ b) (α : ℝ) :
    pairLottery a b α x = 0 := by simp [pairLottery, ha, hb]

theorem pairLottery_utility [Fintype C] [DecidableEq C] (u : C → ℝ) (a b : C) (α : ℝ) :
    lotteryUtility u (pairLottery a b α) = α * u a + (1 - α) * u b := by
  simp only [lotteryUtility, pairLottery, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem lotteryUtility_sub [Fintype C] (u : C → ℝ) (p : CandidateLottery C) (M : ℝ) :
    M - lotteryUtility u p.1 = ∑ x, (M - u x) * p.1 x := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, lottery_sum, mul_one,
    lotteryUtility]

/-- If all candidates other than `b` have value at most `M`, expected utility is at most the one
of the lottery that replaces them by the value `M`. -/
theorem lotteryUtility_le [Fintype C] {u : C → ℝ} (p : CandidateLottery C) {b : C} {M : ℝ}
    (h : ∀ x, x ≠ b → u x ≤ M) :
    lotteryUtility u p.1 ≤ M * (1 - p.1 b) + u b * p.1 b := by
  classical
  have h1 := lotteryUtility_sub u p M
  have h2 : (M - u b) * p.1 b ≤ ∑ x, (M - u x) * p.1 x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x hx => ?_)
    exact mul_nonneg (sub_nonneg.2 (h x (Finset.ne_of_mem_erase hx))) (lottery_nonneg p x)
  nlinarith

/-- If all candidates other than `b` have value at least `m`, expected utility is at least that
of the lottery that replaces them by the value `m`. -/
theorem lotteryUtility_ge [Fintype C] {u : C → ℝ} (p : CandidateLottery C) {b : C} {m : ℝ}
    (h : ∀ x, x ≠ b → m ≤ u x) :
    m * (1 - p.1 b) + u b * p.1 b ≤ lotteryUtility u p.1 := by
  have h1 := lotteryUtility_le (u := fun x => - u x) p (b := b) (M := -m)
    fun x hx => neg_le_neg (h x hx)
  have h2 : lotteryUtility (fun x => - u x) p.1 = - lotteryUtility u p.1 := by
    simp only [lotteryUtility, neg_mul, Finset.sum_neg_distrib]
  rw [h2] at h1
  linarith

theorem lotteryUtility_mono [Fintype C] {u v : C → ℝ} (p : CandidateLottery C)
    (h : ∀ x, u x ≤ v x) :
    lotteryUtility u p.1 ≤ lotteryUtility v p.1 :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (lottery_nonneg p x)

theorem lotteryUtility_of_eq_one [Fintype C] {p : CandidateLottery C} {a : C} (h : p.1 a = 1)
    (u : C → ℝ) : lotteryUtility u p.1 = u a := by
  unfold lotteryUtility
  rw [Finset.sum_eq_single a, h, mul_one]
  · exact fun x _ hx => by rw [lottery_eq_zero_of_eq_one h hx, mul_zero]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- If `a` is best, `b` has at least the probability `1 - α` and the lottery is at least as good
as `pairLottery a b α`, then it is this lottery. -/
theorem pairLottery_unique [Fintype C] [DecidableEq C] {u : C → ℝ} (hu : Function.Injective u)
    {p : CandidateLottery C} {a b : C} (hab : a ≠ b) (ha : IsBestCandidate u a) {α : ℝ}
    (hb : 1 - α ≤ p.1 b) (h : α * u a + (1 - α) * u b ≤ lotteryUtility u p.1) :
    p.1 = pairLottery a b α := by
  have hlt : ∀ x, x ≠ a → 0 < u a - u x := fun x hx =>
    sub_pos.2 (lt_of_le_of_ne (ha x) fun e => hx (hu e))
  have h1 := lotteryUtility_sub u p (u a)
  have hnn : ∀ x, 0 ≤ (u a - u x) * p.1 x := fun x =>
    mul_nonneg (sub_nonneg.2 (ha x)) (lottery_nonneg p x)
  have hab' := hlt b hab.symm
  have hbb : (u a - u b) * p.1 b ≤ ∑ x, (u a - u x) * p.1 x :=
    Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ b)
  have hb' : p.1 b = 1 - α := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ hab') hb
    linarith
  have hx0 : ∀ x, x ≠ a → x ≠ b → p.1 x = 0 := by
    intro x hxa hxb
    have h2 := Finset.sum_le_univ_sum_of_nonneg (s := {b, x}) hnn
    rw [Finset.sum_pair hxb.symm, ← h1, hb'] at h2
    refine le_antisymm (le_of_mul_le_mul_left ?_ (hlt x hxa)) (lottery_nonneg p x)
    linarith
  have ha' : p.1 a = α := by
    have h2 := lottery_sum p
    rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab, hb'] at h2
    · linarith
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hx0 x hx.1 hx.2
  funext x
  rcases eq_or_ne x a with rfl | hxa
  · rw [ha', pairLottery_left hab]
  · rcases eq_or_ne x b with rfl | hxb
    · rw [hb', pairLottery_right hab]
    · rw [hx0 x hxa hxb, pairLottery_other hxa hxb]

theorem update_injective_of_ne [DecidableEq C] {u : C → ℝ} (hu : Function.Injective u) {c : C}
    {t : ℝ} (h : ∀ y, y ≠ c → u y ≠ t) : Function.Injective (Function.update u c t) := by
  intro x y hxy
  rcases eq_or_ne x c with rfl | hx <;> rcases eq_or_ne y x with rfl | hy
  · rfl
  · rw [Function.update_self, Function.update_of_ne hy] at hxy
    exact absurd hxy.symm (h y hy)
  · rfl
  · rcases eq_or_ne y c with rfl | hy'
    · rw [Function.update_self, Function.update_of_ne hx] at hxy
      exact absurd hxy (h x hx)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy'] at hxy
      exact hu hxy

/-- A fixed utility function without ties and with values in `[-1, 0)`. -/
noncomputable def baseUtility [Fintype C] (x : C) : ℝ :=
  -((((Fintype.equivFin C x : ℕ) : ℝ) + 1) / (Fintype.card C : ℝ))

theorem baseUtility_neg [Fintype C] (x : C) : baseUtility x < 0 := by
  have : Nonempty C := ⟨x⟩
  have : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  unfold baseUtility
  rw [neg_lt_zero]
  positivity

theorem neg_one_le_baseUtility [Fintype C] (x : C) : -1 ≤ baseUtility x := by
  have : Nonempty C := ⟨x⟩
  have h : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  unfold baseUtility
  rw [neg_le_neg_iff, div_le_one h]
  exact_mod_cast (Fintype.equivFin C x).2

theorem baseUtility_injective [Fintype C] : Function.Injective (baseUtility (C := C)) := by
  intro x y h
  have : Nonempty C := ⟨x⟩
  have h0 : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold baseUtility at h
  rw [neg_inj, div_left_inj' h0, add_left_inj, Nat.cast_inj] at h
  exact (Fintype.equivFin C).injective (Fin.ext h)

/-- The values of `nearPair`. -/
noncomputable def nearPairFun [Fintype C] [DecidableEq C] (a b : C) (ε : ℝ) : C → ℝ :=
  Function.update (Function.update baseUtility b 1) a (1 + ε)

theorem nearPairFun_injective [Fintype C] [DecidableEq C] (a b : C) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (nearPairFun a b ε) := by
  have h1 : ∀ y, Function.update (baseUtility (C := C)) b 1 y ≤ 1 := by
    intro y
    rcases eq_or_ne y b with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      linarith [baseUtility_neg y]
  refine update_injective_of_ne (update_injective_of_ne baseUtility_injective fun y _ => ?_)
    fun y _ => ?_
  · have h : baseUtility y < 1 := by linarith [baseUtility_neg y]
    exact h.ne
  · exact ((h1 y).trans_lt (by linarith)).ne

/-- Best candidate `a` with value `1 + ε`, second `b` with value `1`, the others negative. For
`ε ≤ 0`, where this has a tie or the wrong order, the value is that for `ε = 1`. -/
noncomputable def nearPair [Fintype C] [DecidableEq C] (a b : C) (ε : ℝ) : StrictUtility C :=
  if h : 0 < ε then ⟨nearPairFun a b ε, nearPairFun_injective a b h⟩
  else ⟨nearPairFun a b 1, nearPairFun_injective a b one_pos⟩

theorem nearPair_val [Fintype C] [DecidableEq C] (a b : C) {ε : ℝ} (hε : 0 < ε) :
    (nearPair a b ε).1 = nearPairFun a b ε := by
  unfold nearPair
  split_ifs
  rfl

theorem nearPairFun_left [Fintype C] [DecidableEq C] (a b : C) (ε : ℝ) :
    nearPairFun a b ε a = 1 + ε := Function.update_self ..

theorem nearPairFun_right [Fintype C] [DecidableEq C] {a b : C} (h : a ≠ b) (ε : ℝ) :
    nearPairFun a b ε b = 1 := by
  rw [nearPairFun, Function.update_of_ne h.symm, Function.update_self]

theorem nearPairFun_other [Fintype C] [DecidableEq C] {a b x : C} (ha : x ≠ a) (hb : x ≠ b)
    (ε : ℝ) : nearPairFun a b ε x = baseUtility x := by
  rw [nearPairFun, Function.update_of_ne ha, Function.update_of_ne hb]

theorem nearPairFun_le [Fintype C] [DecidableEq C] {a b : C} (hab : a ≠ b) {ε : ℝ} (hε : 0 < ε)
    (x : C) : nearPairFun a b ε x ≤ 1 + ε := by
  rcases eq_or_ne x a with rfl | hxa
  · rw [nearPairFun_left]
  · rcases eq_or_ne x b with rfl | hxb
    · rw [nearPairFun_right hab]
      linarith
    · rw [nearPairFun_other hxa hxb]
      linarith [baseUtility_neg x]

theorem nearPair_best [Fintype C] [DecidableEq C] {a b : C} (hab : a ≠ b) (ε : ℝ) :
    IsBestCandidate (nearPair a b ε).1 a := by
  intro x
  by_cases hε : 0 < ε
  · rw [nearPair_val a b hε, nearPairFun_left]
    exact nearPairFun_le hab hε x
  · unfold nearPair
    simp only [hε, ↓reduceDIte]
    rw [nearPairFun_left]
    exact nearPairFun_le hab one_pos x

/-- The loss of `nearPair a b ε` at candidates other than `a` and `b`, relative to the value 1. -/
noncomputable def pairLoss [Fintype C] [DecidableEq C] (a b : C) (p : C → ℝ) : ℝ :=
  ∑ x, (if x = a ∨ x = b then 0 else 1 - baseUtility x) * p x

theorem pairLoss_comm [Fintype C] [DecidableEq C] (a b : C) (p : C → ℝ) :
    pairLoss a b p = pairLoss b a p := by
  unfold pairLoss
  simp only [or_comm]

theorem nearPair_utility [Fintype C] [DecidableEq C] {a b : C} (hab : a ≠ b) (ε : ℝ)
    (p : CandidateLottery C) :
    lotteryUtility (nearPairFun a b ε) p.1 = 1 + ε * p.1 a - pairLoss a b p.1 := by
  have h1 : ∀ x, nearPairFun a b ε x = 1 + ε * (if x = a then 1 else 0) -
      (if x = a ∨ x = b then 0 else 1 - baseUtility x) := by
    intro x
    rcases eq_or_ne x a with rfl | hxa
    · simp [nearPairFun_left]
    · rcases eq_or_ne x b with rfl | hxb
      · simp [nearPairFun_right hab, hxa]
      · simp [nearPairFun_other hxa hxb, hxa, hxb]
  unfold lotteryUtility pairLoss
  simp only [h1, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, one_mul,
    lottery_sum, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- The loss is at least the probability of the candidates other than `a`, `b`, and counts one
of them, `y`, with its own weight. -/
theorem pairLoss_ge [Fintype C] [DecidableEq C] {a b y : C} (hab : a ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (p : CandidateLottery C) :
    (1 - baseUtility y) * p.1 y + (1 - p.1 a - p.1 b - p.1 y) ≤ pairLoss a b p.1 := by
  have h1 : (1 - baseUtility y) * p.1 y + (1 - p.1 a - p.1 b - p.1 y) =
      ∑ x, ((1 - (if x = a then 1 else 0) - (if x = b then 1 else 0) -
        baseUtility y * (if x = y then 1 else 0)) * p.1 x) := by
    simp only [sub_mul, Finset.sum_sub_distrib, one_mul, mul_assoc, ← Finset.mul_sum, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, lottery_sum]
    ring
  rw [h1]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (lottery_nonneg p x)
  rcases eq_or_ne x a with rfl | hxa
  · simp [hab, hya.symm]
  · rcases eq_or_ne x b with rfl | hxb
    · simp [hxa, hyb.symm]
    · rcases eq_or_ne x y with rfl | hxy
      · simp [hxa, hxb]
      · simp only [hxa, hxb, hxy, ↓reduceIte, or_self]
        linarith [baseUtility_neg x]

theorem le_pairLoss [Fintype C] [DecidableEq C] {a b x : C} (hxa : x ≠ a)
    (hxb : x ≠ b) (p : CandidateLottery C) : p.1 x ≤ pairLoss a b p.1 := by
  have h1 : (if x = a ∨ x = b then 0 else 1 - baseUtility x) * p.1 x ≤ pairLoss a b p.1 := by
    refine Finset.single_le_sum (f := fun x => (if x = a ∨ x = b then 0 else
      1 - baseUtility x) * p.1 x) (fun y _ => mul_nonneg ?_ (lottery_nonneg p y))
      (Finset.mem_univ x)
    split_ifs
    · exact le_rfl
    · linarith [baseUtility_neg y]
  simp only [hxa, hxb, or_self, ↓reduceIte] at h1
  nlinarith [baseUtility_neg x, lottery_nonneg p x]

/-- A net of lotteries whose probability of `b` tends to `β` and whose loss outside `{a, b}` tends
to zero converges to the lottery on `a` and `b`. -/
theorem tendsto_pairLottery [Fintype C] [DecidableEq C] {J : Type*} {l : Filter J}
    {P : J → CandidateLottery C} {a b : C} (hab : a ≠ b) {β : ℝ}
    (hB : Filter.Tendsto (fun j => (P j).1 b) l (nhds β))
    (hD : Filter.Tendsto (fun j => pairLoss a b (P j).1) l (nhds 0)) :
    Filter.Tendsto (fun j => (P j).1) l (nhds (pairLottery a b (1 - β))) := by
  have hx : ∀ x, x ≠ a → x ≠ b → Filter.Tendsto (fun j => (P j).1 x) l (nhds 0) :=
    fun x hxa hxb => squeeze_zero (fun j => lottery_nonneg _ x)
      (fun j => le_pairLoss hxa hxb (P j)) hD
  have hne : ∀ x, x ≠ a → Filter.Tendsto (fun j => (P j).1 x) l
      (nhds (pairLottery a b (1 - β) x)) := by
    intro x hxa
    rcases eq_or_ne x b with rfl | hxb
    · rw [pairLottery_right hab, sub_sub_cancel]
      exact hB
    · rw [pairLottery_other hxa hxb]
      exact hx x hxa hxb
  rw [tendsto_pi_nhds]
  intro x
  rcases eq_or_ne x a with rfl | hxa
  · have h1 : (fun j => (P j).1 x) =
        fun j => 1 - ∑ y ∈ Finset.univ.erase x, (P j).1 y := by
      funext j
      have := Finset.add_sum_erase Finset.univ (P j).1 (Finset.mem_univ x)
      rw [lottery_sum] at this
      linarith
    have h2 : pairLottery x b (1 - β) x =
        1 - ∑ y ∈ Finset.univ.erase x, pairLottery x b (1 - β) y := by
      have h3 := pairLottery_utility (fun _ => 1) x b (1 - β)
      simp only [lotteryUtility, one_mul] at h3
      have := Finset.add_sum_erase Finset.univ (pairLottery x b (1 - β)) (Finset.mem_univ x)
      linarith
    rw [h1, h2]
    exact tendsto_const_nhds.sub
      (tendsto_finsetSum _ fun y hy => hne y (Finset.ne_of_mem_erase hy))
  · exact hne x hxa

theorem tendsto_lotteryUtility [Fintype C] {J : Type*} {l : Filter J} {P : J → C → ℝ} {q : C → ℝ}
    (h : Filter.Tendsto P l (nhds q)) (u : C → ℝ) :
    Filter.Tendsto (fun j => lotteryUtility u (P j)) l (nhds (lotteryUtility u q)) :=
  tendsto_finsetSum _ fun x _ => ((tendsto_pi_nhds.1 h) x).const_mul (u x)

/-- Best candidate `t`, worst candidate `x`; all other values within `ε` of zero. -/
theorem exists_nearWorst [Fintype C] {t x : C} (htx : t ≠ x) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ v : StrictUtility C, IsBestCandidate v.1 t ∧
      ∀ p q : CandidateLottery C, lotteryUtility v.1 p.1 ≤ lotteryUtility v.1 q.1 →
        q.1 x ≤ p.1 x + 2 * ε := by
  classical
  have hbase : Function.Injective fun y : C => ε * baseUtility y := fun y z h =>
    baseUtility_injective (mul_left_cancel₀ hε.ne' h)
  have hlo : ∀ y : C, -ε ≤ ε * baseUtility y := fun y => by
    nlinarith [neg_one_le_baseUtility y]
  have hhi : ∀ y : C, ε * baseUtility y < 0 := fun y =>
    mul_neg_of_pos_of_neg hε (baseUtility_neg y)
  have h1 : Function.Injective (Function.update (fun y : C => ε * baseUtility y) x (-1)) :=
    update_injective_of_ne hbase fun y _ => by
      have h : -1 < ε * baseUtility y := by linarith [hlo y]
      exact h.ne'
  have h1le : ∀ y, Function.update (fun y : C => ε * baseUtility y) x (-1) y < 0 := by
    intro y
    rcases eq_or_ne y x with rfl | hy
    · rw [Function.update_self]
      norm_num
    · rw [Function.update_of_ne hy]
      exact hhi y
  refine ⟨⟨Function.update (Function.update (fun y : C => ε * baseUtility y) x (-1)) t ε,
    update_injective_of_ne h1 fun y _ => ((h1le y).trans hε).ne⟩, ?_, ?_⟩
  · intro y
    dsimp only
    rw [Function.update_self]
    rcases eq_or_ne y t with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      exact ((h1le y).trans hε).le
  · intro p q hpq
    have hx : Function.update (Function.update (fun y : C => ε * baseUtility y) x (-1)) t ε x
        = -1 := by rw [Function.update_of_ne htx.symm, Function.update_self]
    have hbd : ∀ y, y ≠ x → -ε ≤ Function.update (Function.update
        (fun y : C => ε * baseUtility y) x (-1)) t ε y ∧ Function.update (Function.update
        (fun y : C => ε * baseUtility y) x (-1)) t ε y ≤ ε := by
      intro y hy
      rcases eq_or_ne y t with rfl | hyt
      · rw [Function.update_self]
        exact ⟨by linarith, le_rfl⟩
      · rw [Function.update_of_ne hyt, Function.update_of_ne hy]
        exact ⟨hlo y, (hhi y).le.trans hε.le⟩
    have h2 := lotteryUtility_ge p fun y hy => (hbd y hy).1
    have h3 := lotteryUtility_le q fun y hy => (hbd y hy).2
    dsimp only at hpq
    rw [hx] at h2 h3
    nlinarith [lottery_nonneg p x, lottery_nonneg q x, lottery_le_one p x, lottery_le_one q x]

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem for two agents: the weights

Towards Börgers, Proposition 10.12 (p. 196). A rule for two agents is written as a function
`ψ u v` of the two reports. `IsHyllandPair ψ` says that it is dominant strategy
incentive-compatible and satisfies positive unanimity.

Fix two candidates `a ≠ b`. If agent 2 reports `nearPair b a η` and `η` tends to zero, then agent 2
is nearly indifferent between `a` and `b`, and since agent 2 can have `a` for certain when agent 1
ranks `a` first, the lottery converges to one on `{a, b}` (`exists_near_limit`). The decisive
point is that the probability of the other candidates is of smaller order than `η`. This allows
one to compare the limits for the two agents at the reports `nearPair a b ε`, `nearPair b a ε`
with the same `ε`, and gives one weight `α` for the pair `a, b` (`exists_pairCorner`): an agent can
always secure the expected utility of the lottery `pairLottery a b α`. With a third candidate the
weights of all pairs are equal (`exists_common_corner`).
-/

namespace Borgers.RobertsHylland

variable {C : Type*}

/-- A rule for two agents that is dominant strategy incentive-compatible and satisfies positive
unanimity. -/
def IsHyllandPair [Fintype C] (ψ : StrictUtility C → StrictUtility C → CandidateLottery C) :
    Prop :=
  (∀ u v u', lotteryUtility u.1 (ψ u' v).1 ≤ lotteryUtility u.1 (ψ u v).1) ∧
  (∀ u v v', lotteryUtility v.1 (ψ u v').1 ≤ lotteryUtility v.1 (ψ u v).1) ∧
  ∀ u v x, IsBestCandidate u.1 x → IsBestCandidate v.1 x → (ψ u v).1 x = 1

variable [Fintype C] {ψ : StrictUtility C → StrictUtility C → CandidateLottery C}

theorem IsHyllandPair.swap (h : IsHyllandPair ψ) : IsHyllandPair fun v u => ψ u v :=
  ⟨fun u v u' => h.2.1 v u u', fun u v v' => h.1 v u v', fun u v x hu hv => h.2.2 v u x hv hu⟩

/-- Monotone limits for the comparison of the reports `nearPair b a η` for different `η`: if
`η * B η - D η` cannot be improved by another `η'`, then `B` has a limit from the right at zero,
and `D` is of smaller order than `η`. -/
theorem near_limit_aux {B D : ℝ → ℝ} (hB : ∀ η, 0 < η → 0 ≤ B η) (hB1 : ∀ η, 0 < η → B η ≤ 1)
    (hD : ∀ η, 0 < η → 0 ≤ D η) (h1 : ∀ η, 0 < η → D η ≤ η)
    (h2 : ∀ η η', 0 < η → 0 < η' → η * B η' - D η' ≤ η * B η - D η) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (∀ η, 0 < η → β ≤ B η) ∧
      Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds β) ∧
      Filter.Tendsto (fun η => D η / η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmono : ∀ η η', 0 < η → η < η' → B η ≤ B η' := by
    intro η η' hη hlt
    have h3 := h2 η η' hη (hη.trans hlt)
    have h4 := h2 η' η (hη.trans hlt) hη
    nlinarith
  have hbdd : BddBelow (B '' Set.Ioi 0) := ⟨0, by
    rintro _ ⟨η, hη, rfl⟩
    exact hB η hη⟩
  have hne : (B '' Set.Ioi 0).Nonempty := ⟨B 1, 1, Set.mem_Ioi.2 one_pos, rfl⟩
  have hle : ∀ η, 0 < η → sInf (B '' Set.Ioi 0) ≤ B η := fun η hη =>
    csInf_le hbdd ⟨η, hη, rfl⟩
  have hT : Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds (sInf (B '' Set.Ioi 0))) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact hc.trans_le (hle η hη)
    · obtain ⟨_, ⟨η₀, hη₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc
      filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
      exact (hmono η η₀ hη.1 hη.2).trans_lt hlt
  refine ⟨_, le_csInf hne ?_, (hle 1 one_pos).trans (hB1 1 one_pos), hle, hT, ?_⟩
  · rintro _ ⟨η, hη, rfl⟩
    exact hB η hη
  · have h3 : Filter.Tendsto (fun η => B η - sInf (B '' Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      simpa only [sub_self] using
        hT.sub (tendsto_const_nhds (x := sInf (B '' Set.Ioi 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact div_nonneg (hD η hη) (le_of_lt hη)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      rw [div_le_iff₀ hη]
      refine le_of_forall_pos_le_add fun η' hη' => ?_
      have h4 := h2 η η' hη hη'
      have h5 := h1 η' hη'
      have h6 : η * sInf (B '' Set.Ioi 0) ≤ η * B η' :=
        mul_le_mul_of_nonneg_left (hle η' hη') (le_of_lt hη)
      linarith

theorem pairLoss_nonneg [DecidableEq C] (a b : C) (p : CandidateLottery C) :
    0 ≤ pairLoss a b p.1 := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (lottery_nonneg p x)
  split_ifs
  · exact le_rfl
  · linarith [baseUtility_neg x]

/-- Agent 1 ranks `a` first and agent 2 reports `nearPair b a η`. As `η` tends to zero, the lottery
converges to one on `{a, b}`, and the loss at the other candidates is of smaller order than `η`. -/
theorem exists_near_limit [DecidableEq C] (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b)
    {u : StrictUtility C} (hu : IsBestCandidate u.1 a) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (∀ η, 0 < η → β ≤ (ψ u (nearPair b a η)).1 b) ∧
      Filter.Tendsto (fun η => (ψ u (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (pairLottery a b (1 - β))) ∧
      Filter.Tendsto (fun η => pairLoss a b (ψ u (nearPair b a η)).1 / η)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hval : ∀ η, 0 < η → ∀ p : CandidateLottery C,
      lotteryUtility (nearPair b a η).1 p.1 = 1 + η * p.1 b - pairLoss a b p.1 := by
    intro η hη p
    rw [nearPair_val b a hη, nearPair_utility hab.symm, pairLoss_comm]
  have h2 : ∀ η η', 0 < η → 0 < η' →
      η * (ψ u (nearPair b a η')).1 b - pairLoss a b (ψ u (nearPair b a η')).1 ≤
        η * (ψ u (nearPair b a η)).1 b - pairLoss a b (ψ u (nearPair b a η)).1 := by
    intro η η' hη hη'
    have h := hψ.2.1 u (nearPair b a η) (nearPair b a η')
    rw [hval η hη, hval η hη] at h
    linarith
  have h1 : ∀ η, 0 < η → pairLoss a b (ψ u (nearPair b a η)).1 ≤ η := by
    intro η hη
    have h := hψ.2.1 u (nearPair b a η) u
    rw [lotteryUtility_of_eq_one (hψ.2.2 u u a hu hu), hval η hη, nearPair_val b a hη,
      nearPairFun_right hab.symm] at h
    nlinarith [lottery_le_one (ψ u (nearPair b a η)) b]
  obtain ⟨β, h0, h3, h4, h5, h6⟩ := near_limit_aux
    (B := fun η => (ψ u (nearPair b a η)).1 b)
    (D := fun η => pairLoss a b (ψ u (nearPair b a η)).1)
    (fun η _ => lottery_nonneg _ b) (fun η _ => lottery_le_one _ b)
    (fun η _ => pairLoss_nonneg a b _) h1 h2
  refine ⟨β, h0, h3, h4, tendsto_pairLottery hab h5 ?_, h6⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
  · exact Filter.Eventually.of_forall fun η => pairLoss_nonneg a b _
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact h1 η hη

/-- The limit probabilities of `exists_near_limit` for two reports of agent 1. -/
theorem near_limit_le [DecidableEq C] (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b)
    {u u₀ : StrictUtility C} (hu : IsBestCandidate u.1 a) {β β₀ : ℝ}
    (h : Filter.Tendsto (fun η => (ψ u (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery a b (1 - β))))
    (h₀ : Filter.Tendsto (fun η => (ψ u₀ (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery a b (1 - β₀)))) : β ≤ β₀ := by
  have h1 := le_of_tendsto_of_tendsto' (tendsto_lotteryUtility h₀ u.1)
    (tendsto_lotteryUtility h u.1) fun η => hψ.1 u (nearPair b a η) u₀
  rw [pairLottery_utility, pairLottery_utility] at h1
  have h2 : u.1 b < u.1 a := lt_of_le_of_ne (hu b) fun e => hab (u.2 e).symm
  nlinarith

/-- For two reports of agent 1 and agent 2 with best candidates `a` and `b`, the limit
probabilities of `b` and of `a` add up to at least one. -/
theorem near_limit_add [DecidableEq C] (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b)
    {u v : StrictUtility C} {β γ : ℝ}
    (h : Filter.Tendsto (fun η => (ψ u (nearPair b a η)).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery a b (1 - β))))
    (h' : Filter.Tendsto (fun η => pairLoss a b (ψ u (nearPair b a η)).1 / η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (k : Filter.Tendsto (fun ε => (ψ (nearPair a b ε) v).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pairLottery b a (1 - γ))))
    (k' : Filter.Tendsto (fun ε => pairLoss b a (ψ (nearPair a b ε) v).1 / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : 1 ≤ β + γ := by
  have h1 := ((tendsto_pi_nhds.1 h a).sub h').add ((tendsto_pi_nhds.1 k b).sub k')
  rw [pairLottery_left hab, pairLottery_left hab.symm] at h1
  have h2 := le_of_tendsto h1 (b := 1) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have h3 := hψ.1 (nearPair a b ε) (nearPair b a ε) u
    have h4 := hψ.2.1 (nearPair a b ε) (nearPair b a ε) v
    rw [nearPair_val a b hε0, nearPair_utility hab, nearPair_utility hab] at h3
    rw [nearPair_val b a hε0, nearPair_utility hab.symm, nearPair_utility hab.symm] at h4
    have h5 := pairLoss_nonneg a b (ψ (nearPair a b ε) (nearPair b a ε))
    have h6 := pairLoss_nonneg b a (ψ (nearPair a b ε) (nearPair b a ε))
    have h7 : (ψ u (nearPair b a ε)).1 a - pairLoss a b (ψ u (nearPair b a ε)).1 / ε ≤
        (ψ (nearPair a b ε) (nearPair b a ε)).1 a := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hε0]
      linarith
    have h8 : (ψ (nearPair a b ε) v).1 b - pairLoss b a (ψ (nearPair a b ε) v).1 / ε ≤
        (ψ (nearPair a b ε) (nearPair b a ε)).1 b := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hε0]
      linarith
    have h9 := Finset.sum_le_univ_sum_of_nonneg (s := {a, b})
      (lottery_nonneg (ψ (nearPair a b ε) (nearPair b a ε)))
    rw [Finset.sum_pair hab, lottery_sum] at h9
    linarith)
  linarith

/-- The number `α` is a weight for the pair `a, b`: when agent 2 ranks `b` first, agent 1 can
secure the expected utility of `pairLottery a b α`, and so can agent 2 when agent 1 ranks `a`
first. -/
def IsPairCorner (ψ : StrictUtility C → StrictUtility C → CandidateLottery C)
    (a b : C) (α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧
  (∀ u v : StrictUtility C, IsBestCandidate v.1 b →
    α * u.1 a + (1 - α) * u.1 b ≤ lotteryUtility u.1 (ψ u v).1) ∧
  ∀ u v : StrictUtility C, IsBestCandidate u.1 a →
    α * v.1 a + (1 - α) * v.1 b ≤ lotteryUtility v.1 (ψ u v).1

theorem IsPairCorner.swap {a b : C} {α : ℝ} (h : IsPairCorner ψ a b α) :
    IsPairCorner (fun v u => ψ u v) b a (1 - α) := by
  refine ⟨by linarith [h.2.1], by linarith [h.1], fun u v hv => ?_, fun u v hu => ?_⟩
  · have := h.2.2.2 v u hv
    linarith
  · have := h.2.2.1 v u hu
    linarith

/-- Every pair of candidates has a weight. -/
theorem exists_pairCorner (hψ : IsHyllandPair ψ) {a b : C} (hab : a ≠ b) :
    ∃ α, IsPairCorner ψ a b α := by
  classical
  obtain ⟨β, hβ0, hβ1, hβ, hβT, hβD⟩ :=
    exists_near_limit hψ hab (nearPair_best hab 1)
  obtain ⟨γ, -, -, hγ, hγT, hγD⟩ :=
    exists_near_limit hψ.swap hab.symm (nearPair_best hab.symm 1)
  have hsum : β + γ = 1 := by
    refine le_antisymm ?_ (near_limit_add hψ hab hβT hβD hγT hγD)
    have h9 := Finset.sum_le_univ_sum_of_nonneg (s := {a, b})
      (lottery_nonneg (ψ (nearPair a b 1) (nearPair b a 1)))
    rw [Finset.sum_pair hab, lottery_sum] at h9
    have h1 := hβ 1 one_pos
    have h2 := hγ 1 one_pos
    linarith
  refine ⟨1 - β, by linarith, by linarith, fun u v hv => ?_, fun u v hu => ?_⟩
  · obtain ⟨γ', -, -, -, hT, hD⟩ := exists_near_limit hψ.swap hab.symm hv
    have h1 := near_limit_add hψ hab hβT hβD hT hD
    have h2 := near_limit_le hψ.swap hab.symm hv hT hγT
    have h3 : γ' = 1 - β := by linarith
    have h4 := le_of_tendsto (tendsto_lotteryUtility hT u.1)
      (Filter.Eventually.of_forall fun ε => hψ.1 u v (nearPair a b ε))
    rw [pairLottery_utility, h3] at h4
    linarith
  · obtain ⟨β', -, -, -, hT, hD⟩ := exists_near_limit hψ hab hu
    have h1 := near_limit_add hψ hab hT hD hγT hγD
    have h2 := near_limit_le hψ hab hu hT hβT
    have h3 : β' = β := by linarith
    have h4 := le_of_tendsto (tendsto_lotteryUtility hT v.1)
      (Filter.Eventually.of_forall fun ε => hψ.2.1 u v (nearPair b a ε))
    rwa [pairLottery_utility, h3] at h4

/-- The weights of the pairs `a, b` and `c, b` are ordered; by symmetry they are equal. -/
theorem pairCorner_le {a b c : C} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) {α α' : ℝ}
    (h : IsPairCorner ψ a b α) (h' : IsPairCorner ψ c b α') : α ≤ α' := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ ε = δ + δ := ⟨ε / 2, half_pos hε, (add_halves ε).symm⟩
  have hN : 0 < 1 / δ := one_div_pos.2 hδ
  have hvi : Function.Injective (Function.update (baseUtility (C := C)) b (1 / δ)) :=
    update_injective_of_ne baseUtility_injective fun y _ => ((baseUtility_neg y).trans hN).ne
  have hvb : IsBestCandidate (Function.update (baseUtility (C := C)) b (1 / δ)) b := by
    intro y
    rw [Function.update_self]
    rcases eq_or_ne y b with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      exact ((baseUtility_neg y).trans hN).le
  set P := ψ (nearPair c a δ) ⟨_, hvi⟩ with hP
  have h1 := h.2.2.1 (nearPair c a δ) ⟨_, hvi⟩ hvb
  have h2 := h'.2.2.2 (nearPair c a δ) ⟨_, hvi⟩ (nearPair_best hac.symm δ)
  rw [← hP] at h1 h2
  have h3 : lotteryUtility (Function.update (baseUtility (C := C)) b (1 / δ)) P.1 ≤
      0 * (1 - P.1 b) + 1 / δ * P.1 b := by
    have := lotteryUtility_le (u := Function.update (baseUtility (C := C)) b (1 / δ)) P (b := b)
      (M := 0) fun x hx => by
        rw [Function.update_of_ne hx]
        exact (baseUtility_neg x).le
    rwa [Function.update_self] at this
  dsimp only at h2
  rw [Function.update_self, Function.update_of_ne hcb] at h2
  have h4 : 1 - α' - δ ≤ P.1 b := by
    have h5 : (1 - α') * (1 / δ) ≤ 1 / δ * P.1 b + 1 := by
      nlinarith [neg_one_le_baseUtility c, h'.1, h'.2.1]
    have h6 : (1 - α') * (1 / δ) = (1 - α') / δ := by ring
    have h7 : 1 / δ * P.1 b + 1 = (P.1 b + δ) / δ := by field_simp
    rw [h6, h7, div_le_div_iff_of_pos_right hδ] at h5
    linarith
  have h8 := lotteryUtility_le P (b := b) fun x _ => nearPairFun_le hac.symm hδ x
  rw [nearPair_val c a hδ] at h1
  rw [nearPairFun_right hac.symm] at h1
  rw [nearPairFun_other hcb.symm hab.symm] at h1 h8
  have hw := baseUtility_neg b
  have hB := lottery_nonneg P b
  have h9 : (1 - baseUtility b) * (P.1 b - (1 - α) - δ) ≤ 0 := by nlinarith
  have h10 : P.1 b - (1 - α) - δ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  linarith

/-- With at least three candidates one weight serves all pairs. -/
theorem exists_common_corner (hψ : IsHyllandPair ψ) (hC : 3 ≤ Fintype.card C) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ∀ a b, a ≠ b → IsPairCorner ψ a b α := by
  classical
  choose f hf using fun (a b : C) (h : a ≠ b) => exists_pairCorner hψ h
  have hthird : ∀ a b : C, ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a, b}) (t := Finset.univ) (by
        rw [Finset.card_univ]
        exact (Finset.card_le_two).trans_lt (by omega))
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc⟩
  have H1 : ∀ a c b (h : a ≠ b) (h' : c ≠ b), f a b h = f c b h' := by
    intro a c b h h'
    rcases eq_or_ne a c with rfl | hac
    · rfl
    · exact le_antisymm (pairCorner_le h h' hac (hf a b h) (hf c b h'))
        (pairCorner_le h' h hac.symm (hf c b h') (hf a b h))
  have H2 : ∀ b a c (h : b ≠ a) (h' : b ≠ c), f b a h = f b c h' := by
    intro b a c h h'
    rcases eq_or_ne a c with rfl | hac
    · rfl
    · have h1 := pairCorner_le h.symm h'.symm hac (hf b a h).swap (hf b c h').swap
      have h2 := pairCorner_le h'.symm h.symm hac.symm (hf b c h').swap (hf b a h).swap
      linarith
  have hflip : ∀ a b (h : a ≠ b), f a b h = f b a h.symm := by
    intro a b h
    obtain ⟨c, hca, hcb⟩ := hthird a b
    rw [H1 a c b h hcb, H2 c b a hcb hca, H1 c b a hca h.symm]
  obtain ⟨a₀, b₀, h₀⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
  refine ⟨f a₀ b₀ h₀, (hf a₀ b₀ h₀).1, (hf a₀ b₀ h₀).2.1, fun a b h => ?_⟩
  have h1 : f a b h = f a₀ b₀ h₀ := by
    rcases eq_or_ne a₀ b with rfl | hne
    · rw [hflip, H2 a₀ a b₀]
    · rw [H1 a a₀ b h hne, H2 a₀ b b₀]
  exact h1 ▸ hf a b h

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem for two agents

Börgers, Proposition 10.12 (p. 196), for two agents, any finite set of at least three candidates
and a rule `ψ u v` (`hylland_two_agents`): there is a weight `α` such that the lottery is
`pairLottery a b α` whenever agent 1 ranks `a` and agent 2 ranks `b` first.

By `HyllandPairWeights` each agent can secure the expected utility of this lottery. To see that
agent 1 cannot get more, let `c` be the second best candidate of agent 2, and move `c` just
above `a` in the utility function of agent 1. Then agent 2 can secure a lottery in which `b` has
probability at least `1 - α`, so agent 1 gets at most `pairLottery c b α`, which is worth the same
to agent 1 up to the small change (`pair_upper_bound`). The probability of `b` follows by lowering
the value of `b`.
-/

namespace Borgers.RobertsHylland

variable {C : Type*} [Fintype C]
  {ψ : StrictUtility C → StrictUtility C → CandidateLottery C}

/-- With best candidates `a ≠ b`, agent 1 gets at most the expected utility of the lottery with
the common weight `α`. -/
theorem pair_upper_bound (hψ : IsHyllandPair ψ) {α : ℝ}
    (h : ∀ a b, a ≠ b → IsPairCorner ψ a b α) {a b : C} (hab : a ≠ b) {u v : StrictUtility C}
    (hu : IsBestCandidate u.1 a) (hv : IsBestCandidate v.1 b) :
    lotteryUtility u.1 (ψ u v).1 ≤ α * u.1 a + (1 - α) * u.1 b := by
  classical
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image (Finset.univ.erase b) v.1
    ⟨a, Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩⟩
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hvc : v.1 c < v.1 b := lt_of_le_of_ne (hv c) fun e => hcb (v.2 e)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hinj : Function.Injective (Function.update u.1 c (u.1 a + ε)) :=
    update_injective_of_ne u.2 fun y _ => (lt_of_le_of_lt (hu y) (by linarith)).ne
  have hval : ∀ y, Function.update u.1 c (u.1 a + ε) y ≤ u.1 a + ε := by
    intro y
    rcases eq_or_ne y c with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy]
      linarith [hu y]
  have hbest : IsBestCandidate (Function.update u.1 c (u.1 a + ε)) c := by
    intro y
    rw [Function.update_self]
    exact hval y
  set P' := ψ ⟨_, hinj⟩ v with hP'
  have h1 := (h c b hcb).2.2.2 ⟨_, hinj⟩ v hbest
  rw [← hP'] at h1
  have h2 := lotteryUtility_le P' (b := b) fun x hx =>
    hcmax x (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
  have h3 : 1 - α ≤ P'.1 b := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h4 := lotteryUtility_le P' (b := b) fun x _ => hval x
  rw [Function.update_of_ne hcb.symm] at h4
  have h5 := hψ.1 ⟨_, hinj⟩ v u
  rw [← hP'] at h5
  have h6 : lotteryUtility u.1 (ψ u v).1 ≤
      lotteryUtility (Function.update u.1 c (u.1 a + ε)) (ψ u v).1 := by
    refine lotteryUtility_mono _ fun x => ?_
    rcases eq_or_ne x c with rfl | hx
    · rw [Function.update_self]
      linarith [hu x]
    · rw [Function.update_of_ne hx]
  have h7 := hu b
  have h8 : α ≤ 1 := (h a b hab).2.1
  dsimp only at h5
  nlinarith

/-- **Hylland's theorem for two agents** (Börgers, Proposition 10.12, p. 196), any finite set of
at least three candidates. There is one weight `α` such that the chosen lottery gives probability
`α` to the best candidate of agent 1 and `1 - α` to the best candidate of agent 2. -/
theorem hylland_two_agents [DecidableEq C] (hψ : IsHyllandPair ψ) (hC : 3 ≤ Fintype.card C) :
    ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ∀ (u v : StrictUtility C) (a b : C), IsBestCandidate u.1 a →
      IsBestCandidate v.1 b → (ψ u v).1 = pairLottery a b α := by
  obtain ⟨α, h0, h1, h⟩ := exists_common_corner hψ hC
  refine ⟨α, h0, h1, fun u v a b hu hv => ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · have h2 := hψ.2.2 u v a hu hv
    funext x
    rcases eq_or_ne x a with rfl | hx
    · rw [h2]
      simp [pairLottery]
    · rw [lottery_eq_zero_of_eq_one h2 hx, pairLottery_other hx hx]
  refine pairLottery_unique u.2 hab hu ?_ ((h a b hab).2.2.1 u v hv)
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, m < u.1 x := by
    have : Nonempty C := ⟨a⟩
    obtain ⟨z, -, hz⟩ := Finset.exists_min_image Finset.univ u.1 Finset.univ_nonempty
    exact ⟨u.1 z - 1, fun x => by linarith [hz x (Finset.mem_univ x)]⟩
  have hinj : Function.Injective (Function.update u.1 b m) :=
    update_injective_of_ne u.2 fun y _ => (hm y).ne'
  have hbest : IsBestCandidate (Function.update u.1 b m) a := by
    intro y
    rw [Function.update_of_ne hab]
    rcases eq_or_ne y b with rfl | hy
    · rw [Function.update_self]
      exact (hm a).le
    · rw [Function.update_of_ne hy]
      exact hu y
  have h2 := hψ.1 ⟨_, hinj⟩ v u
  have h3 := pair_upper_bound hψ h hab (u := ⟨_, hinj⟩) hbest hv
  have h4 := (h a b hab).2.2.1 u v hv
  have h5 : lotteryUtility (Function.update u.1 b m) (ψ u v).1 =
      lotteryUtility u.1 (ψ u v).1 - (u.1 b - m) * (ψ u v).1 b := by
    have h6 : ∀ x, Function.update u.1 b m x = u.1 x - (u.1 b - m) * (if x = b then 1 else 0) := by
      intro x
      rcases eq_or_ne x b with rfl | hx
      · simp
      · simp [hx]
    generalize u.1 b - m = k at h6 ⊢
    unfold lotteryUtility
    simp only [h6, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only at h2 h3
  rw [Function.update_self, Function.update_of_ne hab] at h3
  have h7 := hm b
  have h8 : (u.1 b - m) * (1 - α) ≤ (u.1 b - m) * (ψ u v).1 b := by linarith
  exact le_of_mul_le_mul_left h8 (sub_pos.2 h7)

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem for any number of agents

Börgers, Proposition 10.12 (p. 196), for a direct mechanism with finitely many agents and a finite
set of at least three candidates (`hylland_theorem`): a rule is dominant strategy
incentive-compatible and satisfies positive unanimity if and only if it is a random dictatorship.
Negative unanimity is a consequence (`hylland_negative_of_positive`).

The step from two agents to many does not use induction on the number of agents. If all members
of a group `S` report `u` and all other agents report `v`, the rule is one for two agents, so `S`
has a weight `A S` (`exists_groupWeight`). An agent who dislikes a candidate `x` much more than
all others makes `x` as unlikely as an agent can, so at every profile `x` has at least the
probability `A S` if `S` is the set of the agents who rank `x` first (`groupWeight_le`). The weights
are additive (`groupWeight_add`), so these lower bounds add up to one and are exact.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*} [DecidableEq I] [Fintype C] {φ : DecisionScheme I C}

/-- If all members of a group have the same utility function, a joint deviation of the group to
another common report does not raise their expected utility. -/
theorem group_dsic (hφ : HyllandDSIC φ) (S : Finset I) {w : I → StrictUtility C}
    {u : StrictUtility C} (hw : ∀ i ∈ S, w i = u) (u' : StrictUtility C) :
    lotteryUtility u.1 (φ fun i => if i ∈ S then u' else w i).1 ≤ lotteryUtility u.1 (φ w).1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    refine le_trans ?_ (ih fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have h1 := hφ i (fun j => if j ∈ S then u' else w j) u'
    simp only [hi, ↓reduceIte, hw i (Finset.mem_insert_self i S)] at h1
    convert h1 using 4
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]

/-- If the members of a group change to a report `v` that dislikes `x` much more than all other
candidates, the probability of `x` rises by at most a small amount. -/
theorem group_drop (hφ : HyllandDSIC φ) {v : StrictUtility C} {x : C} {ε : ℝ}
    (hv : ∀ p q : CandidateLottery C, lotteryUtility v.1 p.1 ≤ lotteryUtility v.1 q.1 →
      q.1 x ≤ p.1 x + 2 * ε) (S : Finset I) (w : I → StrictUtility C) :
    (φ fun i => if i ∈ S then v else w i).1 x ≤ (φ w).1 x + S.card * (2 * ε) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h1 := hφ i (fun j => if j ∈ insert i S then v else w j) (w i)
    have h2 : Function.update (fun j => if j ∈ insert i S then v else w j) i (w i) =
        fun j => if j ∈ S then v else w j := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · simp [hj]
    rw [h2] at h1
    simp only [Finset.mem_insert_self, ↓reduceIte] at h1
    have h3 := hv _ _ h1
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    linarith

/-- The number `A S` is the weight of the group `S` at profiles in which all members of `S` have
the same utility function, and so have all other agents. -/
def IsGroupWeight [DecidableEq C] (φ : DecisionScheme I C) (A : Finset I → ℝ) : Prop :=
  ∀ (S : Finset I) (u v : StrictUtility C) (a b : C), IsBestCandidate u.1 a →
    IsBestCandidate v.1 b → (φ fun i => if i ∈ S then u else v).1 = pairLottery a b (A S)

/-- Every group has a weight, by the theorem for two agents. -/
theorem exists_groupWeight [Finite I] [DecidableEq C] (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) (hC : 3 ≤ Fintype.card C) :
    ∃ A : Finset I → ℝ, (∀ S, 0 ≤ A S) ∧ IsGroupWeight φ A := by
  have h : ∀ S : Finset I, ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ∀ (u v : StrictUtility C) (a b : C),
      IsBestCandidate u.1 a → IsBestCandidate v.1 b →
      (φ fun i => if i ∈ S then u else v).1 = pairLottery a b α := by
    intro S
    have := Fintype.ofFinite I
    refine hylland_two_agents (ψ := fun u v => φ fun i => if i ∈ S then u else v)
      ⟨fun u v u' => ?_, fun u v v' => ?_, fun u v x hu hv => ?_⟩ hC
    · have h1 := group_dsic hφ S (w := fun i => if i ∈ S then u else v) (u := u)
        (fun i hi => by simp [hi]) u'
      convert h1 using 4
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    · have h1 := group_dsic hφ Sᶜ (w := fun i => if i ∈ S then u else v) (u := v)
        (fun i hi => by simp [Finset.mem_compl.1 hi]) v'
      convert h1 using 4
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    · refine hU _ x fun i => ?_
      by_cases hi : i ∈ S
      · simpa only [hi, ↓reduceIte] using hu
      · simpa only [hi, ↓reduceIte] using hv
  choose A h0 _ h2 using h
  exact ⟨A, h0, h2⟩

/-- If the members of `S` all rank `x` first, with possibly different utility functions, and the
other agents all report `v`, the lottery is still the one given by the weight of `S`. -/
theorem group_tops [DecidableEq C] (hφ : HyllandDSIC φ) {A : Finset I → ℝ}
    (hA : IsGroupWeight φ A) {S : Finset I} {w : I → StrictUtility C} {v : StrictUtility C}
    {x b : C} (hxb : x ≠ b) (hw : ∀ i ∈ S, IsBestCandidate (w i).1 x) (hv : IsBestCandidate v.1 b) :
    (φ fun i => if i ∈ S then w i else v).1 = pairLottery x b (A S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · have h2 := hA ∅ (nearPair x b 1) v x b (nearPair_best hxb 1) hv
    simpa using h2
  have key : ∀ T : Finset I, T ⊆ S →
      (φ fun i => if i ∈ T then w i else if i ∈ S then w i₀ else v).1 =
        pairLottery x b (A S) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa using hA S (w i₀) v x b (hw i₀ hi₀) hv
    | insert i T hi ih =>
      intro hT
      have hiS : i ∈ S := hT (Finset.mem_insert_self i T)
      have h1 := ih fun j hj => hT (Finset.mem_insert_of_mem hj)
      set Q : I → StrictUtility C :=
        fun j => if j ∈ insert i T then w j else if j ∈ S then w i₀ else v with hQ
      have hQi : Q i = w i := by simp [hQ]
      have hup : Function.update Q i (w i₀) =
          fun j => if j ∈ T then w j else if j ∈ S then w i₀ else v := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [hi, hiS]
        · simp [hQ, hj]
      refine pairLottery_unique (w i).2 hxb (hw i hiS) ?_ ?_
      · refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε, 0 < ε ∧ ε < 1 ∧ (S.card : ℝ) * (2 * ε) ≤ δ := by
          have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
          refine ⟨min (1 / 2) (δ / (2 * (S.card + 1))), lt_min (by norm_num) (by positivity),
            (min_le_left _ _).trans_lt (by norm_num), ?_⟩
          have h2 : min (1 / 2) (δ / (2 * (S.card + 1))) * (2 * ((S.card : ℝ) + 1)) ≤ δ :=
            (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
          have h3 : 0 < min (1 / 2) (δ / (2 * ((S.card : ℝ) + 1))) :=
            lt_min (by norm_num) (by positivity)
          linarith
        obtain ⟨z, hz, hzb⟩ := exists_nearWorst hxb hε hε1
        have h2 := group_drop hφ hzb S Q
        have h3 : (fun j => if j ∈ S then z else Q j) = fun j => if j ∈ S then z else v := by
          funext j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
          · have : j ∉ insert i T := fun h => hj (hT h)
            simp only [hQ, hj, this, ↓reduceIte]
        rw [h3, hA S z v x b hz hv, pairLottery_right hxb] at h2
        linarith
      · have h2 := hφ i Q (w i₀)
        rw [hup, h1, hQi, pairLottery_utility] at h2
        exact h2
  have h1 := key S subset_rfl
  convert h1 using 3
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- At every profile a candidate has at least the probability given by the weight of a group
whose members all rank it first. -/
theorem groupWeight_le [Finite I] [Nontrivial C] [DecidableEq C] (hφ : HyllandDSIC φ)
    {A : Finset I → ℝ} (hA : IsGroupWeight φ A) {S : Finset I} {w : I → StrictUtility C} {x : C}
    (hw : ∀ i ∈ S, IsBestCandidate (w i).1 x) : A S ≤ (φ w).1 x := by
  have := Fintype.ofFinite I
  obtain ⟨b, hb⟩ := exists_ne x
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε, 0 < ε ∧ ε < 1 ∧ (Sᶜ.card : ℝ) * (2 * ε) ≤ δ := by
    have hc : (0 : ℝ) ≤ Sᶜ.card := Nat.cast_nonneg _
    refine ⟨min (1 / 2) (δ / (2 * (Sᶜ.card + 1))), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h2 : min (1 / 2) (δ / (2 * (Sᶜ.card + 1))) * (2 * ((Sᶜ.card : ℝ) + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 : 0 < min (1 / 2) (δ / (2 * ((Sᶜ.card : ℝ) + 1))) :=
      lt_min (by norm_num) (by positivity)
    linarith
  obtain ⟨z, hz, hzb⟩ := exists_nearWorst hb hε hε1
  have h2 := group_drop hφ hzb Sᶜ w
  have h3 : (fun j => if j ∈ Sᶜ then z else w j) = fun j => if j ∈ S then w j else z := by
    funext j
    by_cases hj : j ∈ S <;> simp [hj]
  rw [h3, group_tops hφ hA hb.symm hw hz, pairLottery_left hb.symm] at h2
  linarith

omit [DecidableEq I] in
/-- The arithmetic of a deviation: the values `1 + ε` at `x`, `1` at `z`, the lottery
`pairLottery y z α` can be secured, and `y` has at least the probability `α`. Then all candidates
other than `x` and `z` together have at most the probability `α + ε`. -/
theorem imitation_bound [DecidableEq C] {x y z : C} (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z)
    {ε α : ℝ} (hε : 0 < ε) {P Q : CandidateLottery C} (hQ : Q.1 = pairLottery y z α)
    (hα : α ≤ P.1 y)
    (h : lotteryUtility (nearPair x z ε).1 Q.1 ≤ lotteryUtility (nearPair x z ε).1 P.1) :
    1 - P.1 x - P.1 z ≤ α + ε := by
  rw [nearPair_val x z hε, hQ, pairLottery_utility, nearPair_utility hxz, nearPairFun_right hxz,
    nearPairFun_other hyx hyz] at h
  have h1 := pairLoss_ge hxz hyx hyz P
  have h2 := baseUtility_neg y
  have h3 : ε * P.1 x ≤ ε := by nlinarith [lottery_le_one P x]
  nlinarith

/-- The weights are additive: for three groups that partition the agents they add up to one. -/
theorem groupWeight_add [Fintype I] [DecidableEq C] (hφ : HyllandDSIC φ) {A : Finset I → ℝ}
    (hA : IsGroupWeight φ A) {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {S T : Finset I} (hST : Disjoint S T) : A S + A T + A (S ∪ T)ᶜ = 1 := by
  have : Nontrivial C := ⟨x, y, hxy⟩
  have hTS : ∀ i ∈ T, i ∉ S := fun i hT hS => Finset.disjoint_left.1 hST hS hT
  have main : ∀ ε, 0 < ε → A S + A T + A (S ∪ T)ᶜ ≤ 1 ∧
      1 ≤ A S + A T + A (S ∪ T)ᶜ + 3 * ε := by
    intro ε hε
    set w : I → StrictUtility C := fun i =>
      if i ∈ S then nearPair x z ε else if i ∈ T then nearPair y x ε else nearPair z y ε with hw
    have hwS : ∀ i ∈ S, w i = nearPair x z ε := fun i hi => by simp only [hw, hi, ↓reduceIte]
    have hwT : ∀ i ∈ T, w i = nearPair y x ε := fun i hi => by
      simp only [hw, hTS i hi, hi, ↓reduceIte]
    have hwW : ∀ i ∈ (S ∪ T)ᶜ, w i = nearPair z y ε := fun i hi => by
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi
      simp only [hw, hi.1, hi.2, ↓reduceIte]
    have h1 : A S ≤ (φ w).1 x := groupWeight_le hφ hA fun i hi => by
      rw [hwS i hi]
      exact nearPair_best hxz ε
    have h2 : A T ≤ (φ w).1 y := groupWeight_le hφ hA fun i hi => by
      rw [hwT i hi]
      exact nearPair_best hxy.symm ε
    have h3 : A (S ∪ T)ᶜ ≤ (φ w).1 z := groupWeight_le hφ hA fun i hi => by
      rw [hwW i hi]
      exact nearPair_best hyz.symm ε
    have h4 : (φ w).1 x + (φ w).1 y + (φ w).1 z ≤ 1 := by
      have h5 := Finset.sum_le_univ_sum_of_nonneg (s := {x, y, z}) (lottery_nonneg (φ w))
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, lottery_sum] at h5
      linarith
    have g1 := group_dsic hφ S hwS (nearPair z y ε)
    have g2 := group_dsic hφ T hwT (nearPair x z ε)
    have g3 := group_dsic hφ (S ∪ T)ᶜ hwW (nearPair y x ε)
    have e1 : (fun i => if i ∈ S then nearPair z y ε else w i) =
        fun i => if i ∈ T then nearPair y x ε else nearPair z y ε := by
      funext i
      by_cases hi : i ∈ S
      · have : i ∉ T := fun h => hTS i h hi
        simp only [hi, this, ↓reduceIte]
      · simp only [hw, hi, ↓reduceIte]
    have e2 : (fun i => if i ∈ T then nearPair x z ε else w i) =
        fun i => if i ∈ (S ∪ T)ᶜ then nearPair z y ε else nearPair x z ε := by
      funext i
      by_cases hi : i ∈ S <;> by_cases hi' : i ∈ T <;> simp [hw, hi, hi']
    have e3 : (fun i => if i ∈ (S ∪ T)ᶜ then nearPair y x ε else w i) =
        fun i => if i ∈ S then nearPair x z ε else nearPair y x ε := by
      funext i
      by_cases hi : i ∈ S <;> by_cases hi' : i ∈ T <;> simp [hw, hi, hi']
    have k1 := imitation_bound hxz hxy.symm hyz hε
      (hA T _ _ y z (nearPair_best hxy.symm ε) (nearPair_best hyz.symm ε)) h2 (e1 ▸ g1)
    have k2 := imitation_bound hxy.symm hyz.symm hxz.symm hε
      (hA (S ∪ T)ᶜ _ _ z x (nearPair_best hyz.symm ε) (nearPair_best hxz ε)) h3 (e2 ▸ g2)
    have k3 := imitation_bound hyz.symm hxz hxy hε
      (hA S _ _ x y (nearPair_best hxz ε) (nearPair_best hxy.symm ε)) h1 (e3 ▸ g3)
    exact ⟨by linarith, by linarith⟩
  refine le_antisymm (main 1 one_pos).1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  have := (main (δ / 3) (by positivity)).2
  linarith

/-- **Hylland's theorem** (Hylland 1980; Börgers, Proposition 10.12, p. 196, and p. 151), direct
form. Finitely many agents report von Neumann-Morgenstern utility functions without ties on a
finite set of at least three candidates. A rule that is dominant strategy incentive-compatible and
satisfies positive unanimity is a random dictatorship. -/
theorem hylland_theorem [Fintype I] (hC : 3 ≤ Fintype.card C) (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) : IsRandomDictatorship φ := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_groupWeight hφ hU hC
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.1 hC
  have : Nontrivial C := ⟨x, y, hxy⟩
  have hempty : A ∅ = 0 := by
    have h1 := hA ∅ (nearPair x y 1) (nearPair y x 1) x y (nearPair_best hxy 1)
      (nearPair_best hxy.symm 1)
    have h2 := hU (fun i => if i ∈ (∅ : Finset I) then nearPair x y 1 else nearPair y x 1) y
      fun i => by simpa using nearPair_best hxy.symm 1
    rw [h1, pairLottery_right hxy] at h2
    linarith
  have hadd : ∀ S T : Finset I, Disjoint S T → A (S ∪ T) = A S + A T := by
    intro S T hST
    have h1 := groupWeight_add hφ hA hxy hxz hyz hST
    have h2 := groupWeight_add hφ hA hxy hxz hyz (Finset.disjoint_empty_right (S ∪ T))
    rw [Finset.union_empty, hempty] at h2
    linarith
  have hsum : ∀ S : Finset I, A S = ∑ i ∈ S, A {i} := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hempty
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, ← ih, Finset.insert_eq,
        hadd _ _ (Finset.disjoint_singleton_left.2 hi)]
  have huniv : ∑ i, A {i} = 1 := by
    rw [← hsum]
    have h2 := groupWeight_add hφ hA hxy hxz hyz
      (Finset.disjoint_empty_right (Finset.univ : Finset I))
    rwa [Finset.union_empty, Finset.compl_univ, hempty, add_zero, add_zero] at h2
  refine ⟨fun i => A {i}, fun i => hA0 _, huniv, fun u => ?_⟩
  have hle : ∀ c ∈ Finset.univ, dictatorshipProb (fun i => A {i}) (fun i => (u i).1) c ≤
      (φ u).1 c := by
    intro c _
    have h1 := groupWeight_le hφ hA (S := {i | IsBestCandidate (u i).1 c}) (w := u) (x := c)
      fun i hi => (Finset.mem_filter.1 hi).2
    rwa [hsum, Finset.sum_filter] at h1
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by
    rw [lottery_sum, dictatorshipProb_sum huniv])
  exact fun c => (heq c (Finset.mem_univ c)).symm

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem: equivalence, consequences and the role of the hypotheses

Börgers, Proposition 10.12 (p. 196), in the direct form.

* `hylland_iff`: with at least three candidates the rules with dominant strategy incentive
  compatibility and positive unanimity are exactly the random dictatorships.
* `hylland_iff_both`: the same with the book's pair of conditions; negative unanimity follows from
  the other two (`hylland_negative_of_positive`).
* `hylland_negative_not_sufficient`: negative unanimity cannot replace positive unanimity.
* `hylland_two_candidates_false`: with two candidates the theorem fails.
* `hylland_book_direct`: the case of the book, two agents and three candidates, with one number `p`.
* `hylland_payoff_types`: the theorem for a reduced direct mechanism in which agents report payoff
  types, several of which may have the same utility function.
* `hylland_deterministic`: a rule without randomisation has a dictator.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*}

/-- With at least three candidates, a rule is dominant strategy incentive-compatible and
satisfies positive unanimity if and only if it is a random dictatorship. -/
theorem hylland_iff [Fintype I] [DecidableEq I] [Fintype C] (hC : 3 ≤ Fintype.card C)
    (φ : DecisionScheme I C) :
    HyllandDSIC φ ∧ HyllandPositiveUnanimity φ ↔ IsRandomDictatorship φ :=
  ⟨fun h => hylland_theorem hC h.1 h.2,
    fun h => ⟨hylland_converse_dsic h, hylland_converse_positive h⟩⟩

/-- Negative unanimity follows from incentive compatibility and positive unanimity. -/
theorem hylland_negative_of_positive [Finite I] [DecidableEq I] [Fintype C]
    (hC : 3 ≤ Fintype.card C) {φ : DecisionScheme I C} (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) : HyllandNegativeUnanimity φ := by
  have := Fintype.ofFinite I
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact hylland_converse_negative (hylland_theorem hC hφ hU)

/-- **Proposition 10.12** (Börgers, p. 196), direct form with both unanimity conditions of the
book, for any finite number of agents and any finite set of at least three candidates. -/
theorem hylland_iff_both [Fintype I] [DecidableEq I] [Fintype C] (hC : 3 ≤ Fintype.card C)
    {φ : DecisionScheme I C} (hφ : HyllandDSIC φ) :
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ↔ IsRandomDictatorship φ :=
  ⟨fun h => hylland_theorem hC hφ h.1,
    fun h => ⟨hylland_converse_positive h, hylland_negative_of_positive hC hφ
      (hylland_converse_positive h)⟩⟩

/-- A random dictatorship of two agents has the form (10.11) with one number `p`. -/
theorem randomDictatorship_two_iff [Fintype C] {φ : DecisionScheme (Fin 2) C} [DecidableEq C] :
    IsRandomDictatorship φ ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ (u : Fin 2 → StrictUtility C) (a b : C), IsBestCandidate (u 0).1 a →
        IsBestCandidate (u 1).1 b → (φ u).1 = pairLottery a b p := by
  have hform : ∀ (q : Fin 2 → ℝ) (u : Fin 2 → StrictUtility C) (a b : C),
      IsBestCandidate (u 0).1 a → IsBestCandidate (u 1).1 b → q 1 = 1 - q 0 →
      dictatorshipProb q (fun i => (u i).1) = pairLottery a b (q 0) := by
    intro q u a b ha hb hq
    funext x
    have h0 : IsBestCandidate (u 0).1 x ↔ x = a :=
      ⟨fun h => bestCandidate_unique (u 0).2 h ha, fun h => h ▸ ha⟩
    have h1 : IsBestCandidate (u 1).1 x ↔ x = b :=
      ⟨fun h => bestCandidate_unique (u 1).2 h hb, fun h => h ▸ hb⟩
    simp only [dictatorshipProb, Fin.sum_univ_two, h0, h1, pairLottery, hq, mul_ite, mul_one,
      mul_zero]
  constructor
  · rintro ⟨q, hq0, hq1, hφ⟩
    rw [Fin.sum_univ_two] at hq1
    refine ⟨q 0, hq0 0, by linarith [hq0 1], fun u a b ha hb => ?_⟩
    rw [← hform q u a b ha hb (by linarith)]
    exact funext (hφ u)
  · rintro ⟨p, hp0, hp1, hφ⟩
    refine ⟨![p, 1 - p], ?_, by simp [Fin.sum_univ_two], fun u x => ?_⟩
    · intro i
      fin_cases i
      · exact hp0
      · exact sub_nonneg.2 hp1
    · have : Nonempty C := ⟨x⟩
      obtain ⟨a, ha⟩ := exists_bestCandidate (u 0).1
      obtain ⟨b, hb⟩ := exists_bestCandidate (u 1).1
      rw [hφ u a b ha hb, hform ![p, 1 - p] u a b ha hb (by simp)]
      simp

/-- **Proposition 10.12** (Börgers, p. 196) in the setting of the book, two agents and three
candidates, direct form: an incentive-compatible rule satisfies positive and negative unanimity if
and only if there is `p ∈ [0, 1]` such that the best candidate of agent 1 is chosen with
probability `p` and that of agent 2 with probability `1 - p`. -/
theorem hylland_book_direct {φ : DecisionScheme (Fin 2) (Fin 3)} (hφ : HyllandDSIC φ) :
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ (u : Fin 2 → StrictUtility (Fin 3)) (a b : Fin 3), IsBestCandidate (u 0).1 a →
        IsBestCandidate (u 1).1 b → (φ u).1 = pairLottery a b p :=
  (hylland_iff_both (by simp) hφ).trans randomDictatorship_two_iff

/-- **Hylland's theorem for payoff types.** Agent `i` reports a payoff type in `Θ i`, and
every utility function without ties belongs to some payoff type (the assumption on p. 195). An
incentive-compatible rule with positive unanimity is a random dictatorship; in particular payoff
types with the same utility function are treated alike. -/
theorem hylland_payoff_types [Fintype I] [DecidableEq I] [Fintype C] (hC : 3 ≤ Fintype.card C)
    {Θ : I → Type*} (U : ∀ i, Θ i → StrictUtility C) (hU : ∀ i, Function.Surjective (U i))
    {G : (∀ i, Θ i) → CandidateLottery C}
    (hG : ∀ i θ (θ' : Θ i), lotteryUtility (U i (θ i)).1 (G (Function.update θ i θ')).1 ≤
      lotteryUtility (U i (θ i)).1 (G θ).1)
    (hpos : ∀ θ x, (∀ i, IsBestCandidate (U i (θ i)).1 x) → (G θ).1 x = 1) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ θ x, (G θ).1 x = dictatorshipProb p (fun i => (U i (θ i)).1) x := by
  classical
  have hsel : ∀ s : ∀ i, StrictUtility C → Θ i, (∀ i v, U i (s i v) = v) →
      IsRandomDictatorship fun u : I → StrictUtility C => G fun i => s i (u i) := by
    intro s hs
    refine hylland_theorem hC (fun i u v => ?_) fun u x hx => hpos _ x fun i => by
      rw [hs]
      exact hx i
    have h1 := hG i (fun j => s j (u j)) (s i v)
    rw [hs] at h1
    convert h1 using 4
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  choose s₀ hs₀ using hU
  obtain ⟨p, hp0, hp1, hp⟩ := hsel s₀ hs₀
  refine ⟨p, hp0, hp1, fun θ x => ?_⟩
  have hs : ∀ i v, U i (Function.update (s₀ i) (U i (θ i)) (θ i) v) = v := by
    intro i v
    rcases eq_or_ne v (U i (θ i)) with rfl | hv
    · rw [Function.update_self]
    · rw [Function.update_of_ne hv, hs₀]
  obtain ⟨q, -, -, hq⟩ := hsel (fun i => Function.update (s₀ i) (U i (θ i)) (θ i)) hs
  have hpq : p = q := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
    have hother : ∀ (c d : C), c ≠ d → ∀ i, ∃ v : StrictUtility C, IsBestCandidate v.1 c ∧
        v ≠ U i (θ i) := by
      intro c d hcd i
      by_cases h : nearPair c d 1 = U i (θ i)
      · refine ⟨nearPair c d 2, nearPair_best hcd 2, fun h' => ?_⟩
        have h1 := congrFun (congrArg Subtype.val (h.trans h'.symm)) c
        rw [nearPair_val c d one_pos, nearPair_val c d two_pos, nearPairFun_left,
          nearPairFun_left] at h1
        norm_num at h1
      · exact ⟨nearPair c d 1, nearPair_best hcd 1, h⟩
    choose f hf hf' using hother
    funext i
    have h1 : ∀ r : I → ℝ, dictatorshipProb r
        (fun j => (if j = i then f a b hab j else f b a hab.symm j).1) a = r i := by
      intro r
      unfold dictatorshipProb
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, hf]
      · intro j _ hj
        have : ¬ IsBestCandidate (f b a hab.symm j).1 a := fun h' =>
          hab (bestCandidate_unique (f b a hab.symm j).2 h' (hf b a hab.symm j))
        simp only [hj, ↓reduceIte, this]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    rw [← h1 p, ← h1 q, ← hp fun j => if j = i then f a b hab j else f b a hab.symm j,
      ← hq fun j => if j = i then f a b hab j else f b a hab.symm j]
    have he : (fun j => s₀ j (if j = i then f a b hab j else f b a hab.symm j)) =
        fun j => Function.update (s₀ j) (U j (θ j)) (θ j)
          (if j = i then f a b hab j else f b a hab.symm j) := by
      funext j
      have hne : (if j = i then f a b hab j else f b a hab.symm j) ≠ U j (θ j) := by
        split_ifs
        · exact hf' a b hab j
        · exact hf' b a hab.symm j
      rw [Function.update_of_ne hne]
    exact congrArg (fun θ' => (G θ').1 a) he
  have h2 := hq (fun i => U i (θ i)) x
  simp only [Function.update_self] at h2
  rw [h2, hpq]

/-- The lottery that chooses the candidate `c` for certain. -/
def pointLottery [Fintype C] [DecidableEq C] (c : C) : CandidateLottery C :=
  ⟨fun x => if x = c then 1 else 0, fun x => by
    dsimp only
    split_ifs <;> norm_num, by simp⟩

theorem pointLottery_utility [Fintype C] [DecidableEq C] (u : C → ℝ) (c : C) :
    lotteryUtility u (pointLottery c).1 = u c := by
  simp [lotteryUtility, pointLottery]

/-- A rule without randomisation that satisfies the hypotheses of Hylland's theorem has a dictator:
the case of Proposition 8.1 (Börgers, p. 143) with von Neumann-Morgenstern utility functions. -/
theorem hylland_deterministic [Finite I] [DecidableEq I] [Fintype C]
    (hC : 3 ≤ Fintype.card C) {φ : DecisionScheme I C} (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) (hdet : ∀ u, ∃ x, (φ u).1 x = 1) :
    ∃ i, ∀ (u : I → StrictUtility C) (x : C), IsBestCandidate (u i).1 x → (φ u).1 x = 1 := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨p, hp0, hp1, hp⟩ := hylland_theorem hC hφ hU
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < p i := by
    by_contra hcon
    push Not at hcon
    linarith [Finset.sum_nonpos hcon]
  have h1 : (φ fun j => if j = i then nearPair a b 1 else nearPair b a 1).1 a = p i := by
    rw [hp]
    unfold dictatorshipProb
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, nearPair_best hab 1]
    · intro j _ hj
      have : ¬ IsBestCandidate (nearPair b a 1).1 a := fun h' =>
        hab (bestCandidate_unique (nearPair b a 1).2 h' (nearPair_best hab.symm 1))
      simp only [hj, ↓reduceIte, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  obtain ⟨x, hx⟩ := hdet fun j => if j = i then nearPair a b 1 else nearPair b a 1
  have hpi : p i = 1 := by
    rcases eq_or_ne a x with rfl | hax
    · rw [← h1, hx]
    · rw [lottery_eq_zero_of_eq_one hx hax] at h1
      exact absurd h1 hi.ne
  refine ⟨i, fun u x hx => le_antisymm (lottery_le_one _ _) ?_⟩
  rw [hp]
  have h2 := Finset.single_le_sum (f := fun j => if IsBestCandidate (u j).1 x then p j else 0)
    (fun j _ => by split_ifs <;> [exact hp0 j; exact le_rfl]) (Finset.mem_univ i)
  simp only [hx, ↓reduceIte, hpi] at h2
  exact h2

open Classical in
/-- Two agents, two candidates: candidate 0 is chosen if both agents prefer it, and candidate 1
otherwise. -/
noncomputable def consensusScheme : DecisionScheme (Fin 2) (Fin 2) := fun u =>
  if (u 0).1 1 < (u 0).1 0 ∧ (u 1).1 1 < (u 1).1 0 then pointLottery 0 else pointLottery 1

/-- **Hylland's theorem fails with two candidates**: the rule that chooses candidate 0 only by
consensus is dominant strategy incentive-compatible, satisfies positive and negative unanimity, and
is not a random dictatorship. -/
theorem hylland_two_candidates_false : HyllandDSIC consensusScheme ∧
    HyllandPositiveUnanimity consensusScheme ∧ HyllandNegativeUnanimity consensusScheme ∧
    ¬ IsRandomDictatorship consensusScheme := by
  classical
  have h01 : ∀ v : StrictUtility (Fin 2), v.1 0 ≠ v.1 1 := fun v h => by simpa using v.2 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i u v
    fin_cases i
    · simp only [consensusScheme, Fin.zero_eta, Function.update_self, Fin.isValue]
      split_ifs with h1 h2 h2 <;> simp only [pointLottery_utility, le_refl]
      · exact not_lt.1 fun h => h2 ⟨h, h1.2⟩
      · exact h2.1.le
    · simp only [consensusScheme, Fin.mk_one, Function.update_self, Fin.isValue]
      split_ifs with h1 h2 h2 <;> simp only [pointLottery_utility, le_refl]
      · exact not_lt.1 fun h => h2 ⟨h1.1, h⟩
      · exact h2.2.le
  · intro u x hx
    unfold consensusScheme
    fin_cases x
    · have h0 := lt_of_le_of_ne (hx 0 1) (h01 (u 0)).symm
      have h1 := lt_of_le_of_ne (hx 1 1) (h01 (u 1)).symm
      dsimp only [Fin.zero_eta] at h0 h1
      simp [h0, h1, pointLottery]
    · have h0 : ¬ (u 0).1 1 < (u 0).1 0 := not_lt.2 (hx 0 0)
      simp [h0, pointLottery]
  · intro u x hx
    unfold consensusScheme
    fin_cases x
    · have h0 : ¬ (u 0).1 1 < (u 0).1 0 := not_lt.2 (hx 0 1)
      simp [h0, pointLottery]
    · have h0 := lt_of_le_of_ne (hx 0 0) (h01 (u 0)).symm
      have h1 := lt_of_le_of_ne (hx 1 0) (h01 (u 1)).symm
      dsimp only [Fin.mk_one] at h0 h1
      simp [h0, h1, pointLottery]
  · rintro ⟨p, -, hp1, hp⟩
    have hb0 : IsBestCandidate (nearPair (0 : Fin 2) 1 1).1 0 := nearPair_best (by decide) 1
    have hb1 : IsBestCandidate (nearPair (1 : Fin 2) 0 1).1 1 := nearPair_best (by decide) 1
    have hn0 : ¬ IsBestCandidate (nearPair (1 : Fin 2) 0 1).1 0 := fun h =>
      absurd (bestCandidate_unique (nearPair (1 : Fin 2) 0 1).2 h hb1) (by decide)
    have hlt : ¬ (nearPair (1 : Fin 2) 0 1).1 1 < (nearPair (1 : Fin 2) 0 1).1 0 :=
      not_lt.2 (hb1 0)
    have h1 := hp ![nearPair 0 1 1, nearPair 1 0 1] 0
    have h2 := hp ![nearPair 1 0 1, nearPair 0 1 1] 0
    simp only [consensusScheme, dictatorshipProb, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hlt, and_false, false_and, ↓reduceIte, hb0, hn0, pointLottery] at h1 h2
    rw [Fin.sum_univ_two] at hp1
    norm_num at h1 h2
    linarith

open Classical in
/-- Two agents, three candidates: a pair of candidates is drawn at random, and the member of the
pair that agent 1 prefers is chosen. -/
noncomputable def randomPairScheme : DecisionScheme (Fin 2) (Fin 3) := fun u =>
  ⟨fun x => 1 / 3 * ∑ y, if (u 0).1 y < (u 0).1 x then 1 else 0,
    fun x => mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num), by
    have h : ∀ x y : Fin 3, x ≠ y → ((if (u 0).1 y < (u 0).1 x then 1 else 0) : ℝ) +
        (if (u 0).1 x < (u 0).1 y then 1 else 0) = 1 := by
      intro x y hxy
      rcases lt_or_gt_of_ne fun e => hxy ((u 0).2 e) with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_gt]
    simp only [Fin.sum_univ_three, lt_irrefl, ↓reduceIte]
    linarith [h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)]⟩

/-- **Negative unanimity cannot replace positive unanimity**: the rule `randomPairScheme` is
dominant strategy incentive-compatible and satisfies negative unanimity, but not positive
unanimity, and it is not a random dictatorship. -/
theorem hylland_negative_not_sufficient : HyllandDSIC randomPairScheme ∧
    HyllandNegativeUnanimity randomPairScheme ∧ ¬ HyllandPositiveUnanimity randomPairScheme ∧
    ¬ IsRandomDictatorship randomPairScheme := by
  classical
  have hpos : ¬ HyllandPositiveUnanimity randomPairScheme := by
    intro h
    have h1 := h (fun _ => nearPair 0 1 1) 0 fun _ => nearPair_best (by decide) 1
    simp only [randomPairScheme, Fin.sum_univ_three, lt_irrefl, ↓reduceIte] at h1
    split_ifs at h1 <;> norm_num at h1
  refine ⟨?_, ?_, hpos, fun h => hpos (hylland_converse_positive h)⟩
  · intro i u v
    fin_cases i
    · have h : ∀ x y : Fin 3, x ≠ y →
          (u 0).1 x * (if v.1 y < v.1 x then 1 else 0) +
            (u 0).1 y * (if v.1 x < v.1 y then 1 else 0) ≤
          (u 0).1 x * (if (u 0).1 y < (u 0).1 x then 1 else 0) +
            (u 0).1 y * (if (u 0).1 x < (u 0).1 y then 1 else 0) := by
        intro x y hxy
        have h1 : (u 0).1 x ≠ (u 0).1 y := fun e => hxy ((u 0).2 e)
        have h2 : v.1 x ≠ v.1 y := fun e => hxy (v.2 e)
        rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
          simp [h1, h2, h1.not_gt, h2.not_gt, h1.le]
      simp only [lotteryUtility, randomPairScheme, Fin.sum_univ_three, Fin.zero_eta,
        Function.update_self, lt_irrefl, ↓reduceIte]
      linarith [h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)]
    · simp [randomPairScheme]
  · intro u x hx
    have h : ∀ y, ¬ (u 0).1 y < (u 0).1 x := fun y => not_lt.2 (hx 0 y)
    simp [randomPairScheme, h]

/-- A concrete instance: with two agents, three candidates and equal weights the hypotheses of
Hylland's theorem hold, and when agent 1 ranks candidate 0 and agent 2 candidate 1 first, each
of these two is chosen with probability `1 / 2`. -/
theorem hylland_instance : ∃ φ : DecisionScheme (Fin 2) (Fin 3), HyllandDSIC φ ∧
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ∧
    (φ ![nearPair 0 1 1, nearPair 1 2 1]).1 = pairLottery 0 1 (1 / 2) := by
  have hr := randomDictatorship_isRandomDictatorship (C := Fin 3) (p := fun _ : Fin 2 => 1 / 2)
    (fun _ => by norm_num) (by norm_num)
  refine ⟨_, hylland_converse_dsic hr, hylland_converse_positive hr,
    hylland_converse_negative hr, ?_⟩
  have hb0 : IsBestCandidate (nearPair (0 : Fin 3) 1 1).1 0 := nearPair_best (by decide) 1
  have hb1 : IsBestCandidate (nearPair (1 : Fin 3) 2 1).1 1 := nearPair_best (by decide) 1
  have h0 : ∀ x, IsBestCandidate (nearPair (0 : Fin 3) 1 1).1 x ↔ x = 0 := fun x =>
    ⟨fun h => bestCandidate_unique (nearPair (0 : Fin 3) 1 1).2 h hb0, fun h => h ▸ hb0⟩
  have h1 : ∀ x, IsBestCandidate (nearPair (1 : Fin 3) 2 1).1 x ↔ x = 1 := fun x =>
    ⟨fun h => bestCandidate_unique (nearPair (1 : Fin 3) 2 1).2 h hb1, fun h => h ▸ hb1⟩
  funext x
  simp only [randomDictatorship, dictatorshipProb, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, h0, h1, pairLottery, mul_ite, mul_one, mul_zero]
  norm_num

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The unanimity conditions and ex post Pareto efficiency

Börgers, p. 195: positive and negative unanimity are implied by, but weaker than, ex post Pareto
efficiency. The second part uses the random dictatorship with equal weights and a candidate that
both agents rank second, close to their best candidates.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*}

/-- No other lottery gives every agent at least the same and some agent more expected utility. -/
def IsParetoLottery [Fintype C] (u : I → StrictUtility C) (p : CandidateLottery C) : Prop :=
  ¬ ∃ q : CandidateLottery C, (∀ i, lotteryUtility (u i).1 p.1 ≤ lotteryUtility (u i).1 q.1) ∧
    ∃ i, lotteryUtility (u i).1 p.1 < lotteryUtility (u i).1 q.1

/-- Ex post Pareto efficiency implies positive and negative unanimity (Börgers, p. 195). -/
theorem claim_10_11_pareto_unanimity [Fintype C] [Nontrivial C] [Nonempty I]
    {φ : DecisionScheme I C} (h : ∀ u, IsParetoLottery u (φ u)) :
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ := by
  classical
  have i₀ : I := Classical.arbitrary I
  refine ⟨fun u x hx => ?_, fun u x hx => ?_⟩ <;> obtain ⟨y, hy⟩ := exists_ne x
  · have hle : ∀ i, lotteryUtility (u i).1 (φ u).1 ≤
        lotteryUtility (u i).1 (pointLottery x).1 := by
      intro i
      have := lotteryUtility_le (u := (u i).1) (φ u) (b := x) fun z _ => hx i z
      rw [pointLottery_utility]
      linarith
    have h1 : lotteryUtility (u i₀).1 (pointLottery x).1 ≤ lotteryUtility (u i₀).1 (φ u).1 :=
      not_lt.1 fun hlt => h u ⟨pointLottery x, hle, i₀, hlt⟩
    rw [pointLottery_utility] at h1
    rw [pairLottery_unique (u i₀).2 hy.symm (hx i₀) (α := 1)
      (by linarith [lottery_nonneg (φ u) y]) (by linarith), pairLottery_left hy.symm]
  · by_contra hne
    have hpos : 0 < (φ u).1 x := lt_of_le_of_ne (lottery_nonneg _ x) (Ne.symm hne)
    let q : CandidateLottery C := ⟨fun z => (φ u).1 z +
      ((φ u).1 x * (if z = y then 1 else 0) - (φ u).1 x * (if z = x then 1 else 0)), fun z => by
        have h1 := lottery_nonneg (φ u) z
        rcases eq_or_ne z x with rfl | hz
        · simp [hy.symm]
        · simp only [hz, ↓reduceIte, mul_zero, sub_zero]
          split_ifs <;> linarith, by
        simp [Finset.sum_add_distrib, lottery_sum]⟩
    have hq : ∀ i, lotteryUtility (u i).1 q.1 = lotteryUtility (u i).1 (φ u).1 +
        (φ u).1 x * ((u i).1 y - (u i).1 x) := by
      intro i
      simp only [q, lotteryUtility, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    have hlt : ∀ i, 0 < (φ u).1 x * ((u i).1 y - (u i).1 x) := fun i =>
      mul_pos hpos (sub_pos.2 (lt_of_le_of_ne (hx i y) fun e => hy ((u i).2 e).symm))
    exact h u ⟨q, fun i => by linarith [hq i, hlt i], i₀, by linarith [hq i₀, hlt i₀]⟩

/-- The unanimity conditions are weaker than ex post Pareto efficiency (Börgers, p. 195): the
random dictatorship with equal weights satisfies both, and is not Pareto efficient when both agents
rank candidate 2 second and nearly as high as their different best candidates. -/
theorem claim_10_11_pareto_stronger : ∃ φ : DecisionScheme (Fin 2) (Fin 3),
    HyllandDSIC φ ∧ HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ∧
      ∃ u, ¬ IsParetoLottery u (φ u) := by
  have hr := randomDictatorship_isRandomDictatorship (C := Fin 3) (p := fun _ : Fin 2 => 1 / 2)
    (fun _ => by norm_num) (by norm_num)
  obtain ⟨p, -, -, hp⟩ := randomDictatorship_two_iff.1 hr
  have h1 : Function.Injective (![10, 0, 9] : Fin 3 → ℝ) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first | rfl | norm_num at h
  have h2 : Function.Injective (![0, 10, 9] : Fin 3 → ℝ) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first | rfl | norm_num at h
  have hb1 : IsBestCandidate (![10, 0, 9] : Fin 3 → ℝ) 0 := by
    intro y
    fin_cases y <;> norm_num
  have hb2 : IsBestCandidate (![0, 10, 9] : Fin 3 → ℝ) 1 := by
    intro y
    fin_cases y <;> norm_num
  have hval : ∀ v : Fin 3 → ℝ, lotteryUtility v (randomDictatorship (C := Fin 3)
      (fun _ : Fin 2 => 1 / 2) (fun _ => by norm_num) (by norm_num)
      ![⟨_, h1⟩, ⟨_, h2⟩]).1 = 1 / 2 * v 0 + 1 / 2 * v 1 := by
    intro v
    have h3 := dictatorshipProb_utility (fun _ : Fin 2 => (1 / 2 : ℝ))
      (![⟨_, h1⟩, ⟨_, h2⟩] : Fin 2 → StrictUtility (Fin 3)) (t := ![0, 1]) (fun i => by
        fin_cases i
        · exact hb1
        · exact hb2) v
    rw [Fin.sum_univ_two] at h3
    exact h3
  refine ⟨_, hylland_converse_dsic hr, hylland_converse_positive hr,
    hylland_converse_negative hr, ![⟨_, h1⟩, ⟨_, h2⟩], fun hP => hP ⟨pointLottery 2, ?_, 0, ?_⟩⟩
  · intro i
    rw [hval, pointLottery_utility]
    fin_cases i <;> norm_num
  · rw [hval, pointLottery_utility]
    norm_num

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem for finite mechanisms

Börgers, Proposition 10.12 (p. 196), as the book states it: for a finite mechanism `(S, g)` with
private values, a type space with a large variety of certainties, and a belief-independent Bayesian
equilibrium. Definitions 10.17 and 10.18 (pp. 195-196).

The data of a type space (Definition 10.2 of the book) enter as functions: `θ i : T i → Θ i` gives
the payoff type and `β i : T i → Measure (∀ j : {j // j ≠ i}, T j)` the belief about the types of
the others. `U i : Θ i → StrictUtility C` gives the von Neumann-Morgenstern utility function of a
payoff type of agent `i`; it depends on the own payoff type only (private values).

* `mechanismOutcome g m`: the lottery over candidates when the agents use the mixed strategies `m`.
* `IsExPostMechanismEquilibrium`: every payoff type uses a best reply to the strategies of the
  others at every vector of payoff types. Every equilibrium in dominant strategies has this
  property.
* `hylland_mechanism_ex_post`: with such an equilibrium, positive unanimity, and at least three
  candidates, the outcomes are those of a random dictatorship.
* `proposition_10_12`: the book's statement, for any finite number of agents and any finite set of
  at least three candidates. `proposition_10_12_book`: two agents, three candidates, with the
  formula (10.11).
-/

namespace Borgers.RobertsHylland

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] {S : I → Type*}
  [∀ i, Fintype (S i)]

theorem sum_prod_mixed (m : ∀ i, CandidateLottery (S i)) :
    ∑ s : ∀ i, S i, ∏ i, (m i).1 (s i) = 1 := by
  have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (S i))) fun i s => (m i).1 s
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun i _ => lottery_sum (m i)

/-- The lottery over candidates in a finite mechanism with strategy sets `S i` and outcome function
`g`, when agent `i` uses the mixed strategy `m i`: the left side of (10.9)-(10.11). -/
noncomputable def mechanismOutcome (g : (∀ i, S i) → CandidateLottery C)
    (m : ∀ i, CandidateLottery (S i)) : CandidateLottery C :=
  ⟨fun x => ∑ s : ∀ i, S i, (∏ i, (m i).1 (s i)) * (g s).1 x,
    fun x => Finset.sum_nonneg fun s _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => lottery_nonneg (m i) _) (lottery_nonneg (g s) x), by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, lottery_sum, mul_one]
    exact sum_prod_mixed m⟩

variable {Θ T : I → Type*}

/-- The strategies `σ`, as functions of the payoff types, form an ex post equilibrium: at every
vector of payoff types the strategy of agent `i` is a best reply to those of the others. An
equilibrium in dominant strategies has this property, `isExPost_of_dominant`. -/
def IsExPostMechanismEquilibrium (U : ∀ i, Θ i → StrictUtility C)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, Θ i → CandidateLottery (S i)) : Prop :=
  ∀ i (t : ∀ j, Θ j) (m : CandidateLottery (S i)),
    lotteryUtility (U i (t i)).1
        (mechanismOutcome g (Function.update (fun j => σ j (t j)) i m)).1 ≤
      lotteryUtility (U i (t i)).1 (mechanismOutcome g fun j => σ j (t j)).1

/-- Equilibria in dominant strategies are ex post equilibria. -/
theorem isExPost_of_dominant {U : ∀ i, Θ i → StrictUtility C}
    {g : (∀ i, S i) → CandidateLottery C} {σ : ∀ i, Θ i → CandidateLottery (S i)}
    (h : ∀ i (t : Θ i) (n : ∀ j, CandidateLottery (S j)) (m : CandidateLottery (S i)),
      lotteryUtility (U i t).1 (mechanismOutcome g (Function.update n i m)).1 ≤
        lotteryUtility (U i t).1 (mechanismOutcome g (Function.update n i (σ i t))).1) :
    IsExPostMechanismEquilibrium U g σ := by
  intro i t m
  have h1 := h i (t i) (fun j => σ j (t j)) m
  rwa [Function.update_eq_self i fun j => σ j (t j)] at h1

/-- **Hylland's theorem for ex post equilibria of finite mechanisms**, in particular for equilibria
in dominant strategies. Every utility function without ties belongs to a payoff type, and there are
at least three candidates. If the equilibrium outcomes satisfy positive unanimity, they are those
of a random dictatorship. -/
theorem hylland_mechanism_ex_post (hC : 3 ≤ Fintype.card C) {U : ∀ i, Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) {g : (∀ i, S i) → CandidateLottery C}
    {σ : ∀ i, Θ i → CandidateLottery (S i)} (hσ : IsExPostMechanismEquilibrium U g σ)
    (hpos : ∀ (t : ∀ j, Θ j) x, (∀ i, IsBestCandidate (U i (t i)).1 x) →
      (mechanismOutcome g fun j => σ j (t j)).1 x = 1) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ (t : ∀ j, Θ j) x,
      (mechanismOutcome g fun j => σ j (t j)).1 x =
        dictatorshipProb p (fun i => (U i (t i)).1) x := by
  refine hylland_payoff_types hC U hU (G := fun t => mechanismOutcome g fun j => σ j (t j))
    (fun i t t' => ?_) hpos
  have h1 := hσ i t (σ i t')
  convert h1 using 4
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- The vector of mixed strategies in which agent `i` uses `m` and the others use `n`. -/
def joinStrategies (i : I) (m : CandidateLottery (S i))
    (n : ∀ j : {j // j ≠ i}, CandidateLottery (S j)) : ∀ j, CandidateLottery (S j) :=
  (Equiv.piSplitAt i fun j => CandidateLottery (S j)).symm (m, n)

omit [Fintype I] in
theorem joinStrategies_eq_update (i : I) (m : CandidateLottery (S i))
    (n : ∀ j, CandidateLottery (S j)) :
    joinStrategies i m (fun j => n j) = Function.update n i m := by
  unfold joinStrategies
  rw [Equiv.symm_apply_eq]
  ext j
  · simp
  · simp [j.2]

variable [∀ i, MeasurableSpace (T i)]

/-- **Definition 10.11** (Börgers, p. 178) for a finite mechanism with private values: for every
type of every agent the mixed strategy `σ i τ` maximises expected utility under the type's belief
`β i τ` about the types of the others. Measurability is not part of the definition; where an
integrand is not integrable, the integral has the value zero. For the beliefs that the proof of
Proposition 10.12 uses this does not happen: they make the integrands constant almost surely. -/
def IsBayesianMechanismEquilibrium (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j))
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ i (τ : T i) (m : CandidateLottery (S i)),
    ∫ t, lotteryUtility (U i (θ i τ)).1
        (mechanismOutcome g (joinStrategies i m fun j => σ j (t j))).1 ∂β i τ ≤
      ∫ t, lotteryUtility (U i (θ i τ)).1
        (mechanismOutcome g (joinStrategies i (σ i τ) fun j => σ j (t j))).1 ∂β i τ

omit [Fintype I] [DecidableEq I] [∀ i, MeasurableSpace (T i)] in
/-- **Definition 10.12** (Börgers, p. 179): the strategies depend only on the payoff types. -/
def IsBeliefIndependent (θ : ∀ i, T i → Θ i) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ i (τ τ' : T i), θ i τ = θ i τ' → σ i τ = σ i τ'

omit [Fintype I] [DecidableEq I] in
/-- **Definition 10.7** (Börgers, p. 177): for every agent and every vector of payoff types some
type of this agent has the own payoff type of the vector and is certain that the others have
theirs. -/
def HasLargeVarietyOfCertainties (θ : ∀ i, T i → Θ i)
    (β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)) : Prop :=
  ∀ i (v : ∀ j, Θ j), ∃ τ : T i, θ i τ = v i ∧
    ∀ᵐ t ∂β i τ, ∀ j : {j // j ≠ i}, θ j (t j) = v j

/-- **Definition 10.17 (i)** (Börgers, p. 196), positive unanimity of a finite mechanism and
strategies on a type space. -/
def MechanismPositiveUnanimity (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ (τ : ∀ i, T i) (x : C), (∀ i, IsBestCandidate (U i (θ i (τ i))).1 x) →
    (mechanismOutcome g fun i => σ i (τ i)).1 x = 1

/-- **Definition 10.17 (ii)** (Börgers, p. 196), negative unanimity of a finite mechanism and
strategies on a type space. -/
def MechanismNegativeUnanimity (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ (τ : ∀ i, T i) (x : C), (∀ i, IsWorstCandidate (U i (θ i (τ i))).1 x) →
    (mechanismOutcome g fun i => σ i (τ i)).1 x = 0

/-- **Definition 10.18** (Börgers, p. 196), for any number of agents: a mechanism and strategies on
a type space are a random dictatorship. -/
def IsMechanismRandomDictatorship (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ (τ : ∀ i, T i) (x : C),
    (mechanismOutcome g fun i => σ i (τ i)).1 x =
      dictatorshipProb p (fun i => (U i (θ i (τ i))).1) x

/-- On a type space with a large variety of certainties a belief-independent Bayesian equilibrium
is an ex post equilibrium in the payoff types (compare Proposition 10.4 of the book, p. 181). -/
theorem exists_exPost_of_beliefIndependent {U : ∀ i, Θ i → StrictUtility C}
    {θ : ∀ i, T i → Θ i} {β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)}
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] (hθ : HasLargeVarietyOfCertainties θ β)
    [∀ i, Nonempty (Θ i)] {g : (∀ i, S i) → CandidateLottery C}
    {σ : ∀ i, T i → CandidateLottery (S i)} (hσ : IsBayesianMechanismEquilibrium U θ β g σ)
    (hb : IsBeliefIndependent θ σ) :
    ∃ σ' : ∀ i, Θ i → CandidateLottery (S i), (∀ i τ, σ i τ = σ' i (θ i τ)) ∧
      IsExPostMechanismEquilibrium U g σ' := by
  have hsurj : ∀ i (v : Θ i), ∃ τ, θ i τ = v := by
    intro i v
    obtain ⟨τ, h, -⟩ := hθ i (Function.update (fun j => Classical.arbitrary (Θ j)) i v)
    exact ⟨τ, by rw [h, Function.update_self]⟩
  choose r hr using hsurj
  have h1 : ∀ i τ, σ i τ = σ i (r i (θ i τ)) := fun i τ => hb i _ _ (hr i _).symm
  refine ⟨fun i v => σ i (r i v), h1, fun i v m => ?_⟩
  obtain ⟨τ, hτ, hae⟩ := hθ i v
  have key : ∀ m' : CandidateLottery (S i), ∫ t, lotteryUtility (U i (θ i τ)).1
      (mechanismOutcome g (joinStrategies i m' fun j => σ j (t j))).1 ∂β i τ =
        lotteryUtility (U i (v i)).1
          (mechanismOutcome g (Function.update (fun j => σ j (r j (v j))) i m')).1 := by
    intro m'
    have h2 : (fun t : ∀ j : {j // j ≠ i}, T j => lotteryUtility (U i (θ i τ)).1
        (mechanismOutcome g (joinStrategies i m' fun j => σ j (t j))).1) =ᵐ[β i τ]
        fun _ => lotteryUtility (U i (v i)).1
          (mechanismOutcome g (Function.update (fun j => σ j (r j (v j))) i m')).1 := by
      filter_upwards [hae] with t ht
      have h3 : (fun j : {j // j ≠ i} => σ j (t j)) = fun j : {j // j ≠ i} =>
          σ j (r j (v j)) := by
        funext j
        rw [h1 j (t j), ht j]
      rw [h3, joinStrategies_eq_update i m' fun j => σ j (r j (v j)), hτ]
    rw [MeasureTheory.integral_congr_ae h2, MeasureTheory.integral_const]
    simp
  have h4 := hσ i τ m
  rw [key, key, h1 i τ, hτ, Function.update_eq_self i fun j => σ j (r j (v j))] at h4
  exact h4

/-- **Proposition 10.12** (Börgers, p. 196; Hylland 1980). A finite mechanism, a type space
with a large variety of certainties on which every utility function without ties belongs to a payoff
type, and a belief-independent Bayesian equilibrium. They satisfy positive and negative unanimity if
and only if they are a random dictatorship. Any finite number of agents, any finite set of at
least three candidates. -/
theorem proposition_10_12 (hC : 3 ≤ Fintype.card C) {U : ∀ i, Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) {θ : ∀ i, T i → Θ i}
    {β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)}
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] (hθ : HasLargeVarietyOfCertainties θ β)
    {g : (∀ i, S i) → CandidateLottery C} {σ : ∀ i, T i → CandidateLottery (S i)}
    (hσ : IsBayesianMechanismEquilibrium U θ β g σ) (hb : IsBeliefIndependent θ σ) :
    MechanismPositiveUnanimity U θ g σ ∧ MechanismNegativeUnanimity U θ g σ ↔
      IsMechanismRandomDictatorship U θ g σ := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
  have : ∀ i, Nonempty (Θ i) := fun i => ⟨(hU i (nearPair a b 1)).choose⟩
  constructor
  · rintro ⟨hpos, -⟩
    obtain ⟨σ', h1, h2⟩ := exists_exPost_of_beliefIndependent hθ hσ hb
    have hsurj : ∀ v : ∀ i, Θ i, ∃ τ : ∀ i, T i, ∀ i, θ i (τ i) = v i := fun v =>
      ⟨fun i => (hθ i v).choose, fun i => (hθ i v).choose_spec.1⟩
    obtain ⟨p, hp0, hp1, hp⟩ := hylland_mechanism_ex_post hC hU h2 (fun v x hx => by
      obtain ⟨τ, hτ⟩ := hsurj v
      have h3 := hpos τ x fun i => by
        rw [hτ]
        exact hx i
      simpa only [h1, hτ] using h3)
    refine ⟨p, hp0, hp1, fun τ x => ?_⟩
    simp only [h1]
    exact hp (fun i => θ i (τ i)) x
  · rintro ⟨p, hp0, hp1, hp⟩
    refine ⟨fun τ x hx => ?_, fun τ x hx => ?_⟩
    · simp only [hp, dictatorshipProb, hx, ↓reduceIte, hp1]
    · have h1 : ∀ i, ¬ IsBestCandidate (U i (θ i (τ i))).1 x := fun i hbest => by
        have h2 : ∀ y, y = x := fun y =>
          (U i (θ i (τ i))).2 (le_antisymm (hbest y) (hx i y))
        exact hab ((h2 a).trans (h2 b).symm)
      simp only [hp, dictatorshipProb, h1, ↓reduceIte, Finset.sum_const_zero]

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- **Proposition 10.12** (Börgers, p. 196) in the setting of the book, two agents and three
candidates, with the formula (10.11): there is `p ∈ [0, 1]` such that at every type vector the best
candidate of agent 1 has the weight `p` and that of agent 2 the weight `1 - p`. -/
theorem proposition_10_12_book {S Θ T : Fin 2 → Type*} [∀ i, Fintype (S i)]
    [∀ i, MeasurableSpace (T i)] {U : ∀ i, Θ i → StrictUtility (Fin 3)}
    (hU : ∀ i, Function.Surjective (U i)) {θ : ∀ i, T i → Θ i}
    {β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)}
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] (hθ : HasLargeVarietyOfCertainties θ β)
    {g : (∀ i, S i) → CandidateLottery (Fin 3)} {σ : ∀ i, T i → CandidateLottery (S i)}
    (hσ : IsBayesianMechanismEquilibrium U θ β g σ) (hb : IsBeliefIndependent θ σ) :
    MechanismPositiveUnanimity U θ g σ ∧ MechanismNegativeUnanimity U θ g σ ↔
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ (τ : ∀ i, T i) (x : Fin 3),
        (mechanismOutcome g fun i => σ i (τ i)).1 x =
          dictatorshipProb ![p, 1 - p] (fun i => (U i (θ i (τ i))).1) x := by
  rw [proposition_10_12 (by simp) hU hθ hσ hb]
  constructor
  · rintro ⟨q, hq0, hq1, hq⟩
    rw [Fin.sum_univ_two] at hq1
    have h1 : q = ![q 0, 1 - q 0] := by
      funext i
      fin_cases i
      · rfl
      · exact eq_sub_of_add_eq' hq1
    exact ⟨q 0, hq0 0, by linarith [hq0 1], fun τ x => by rw [hq τ x, ← h1]⟩
  · rintro ⟨p, hp0, hp1, hp⟩
    refine ⟨![p, 1 - p], fun i => ?_, by simp [Fin.sum_univ_two], hp⟩
    fin_cases i
    · exact hp0
    · exact sub_nonneg.2 hp1

end Borgers.RobertsHylland

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The random dictatorship mechanism

Börgers, Definition 10.19 (p. 197), for any number of agents: every agent names a candidate, and
the candidate named by agent `i` is chosen with probability `p i` (`dictatorshipMechanism`). Naming
the best candidate (`dictatorshipStrategy`) is a belief-independent Bayesian equilibrium on every
type space, and mechanism and equilibrium are a random dictatorship in the sense of
Definition 10.18.

`proposition_10_12_instance` shows that the hypotheses of Proposition 10.12 can be satisfied: two
agents, three candidates, equal weights, and the type space in which the payoff types are common
knowledge.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*} [Fintype I] [Fintype C]

/-- **Definition 10.19 (i), (ii)** (Börgers, p. 197), any number of agents: strategies are
candidates, and the candidate named by agent `i` has the weight `p i`. -/
def dictatorshipMechanism [DecidableEq C] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (s : I → C) : CandidateLottery C :=
  ⟨fun x => ∑ i, p i * (pointLottery (s i)).1 x,
    fun x => Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (lottery_nonneg _ x), by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, lottery_sum, mul_one, hs]⟩

/-- Independent mixed strategies: the expected value of a function of the strategy of agent `i`
alone. -/
theorem sum_prod_marginal [DecidableEq I] (m : I → CandidateLottery C) (i : I) (f : C → ℝ) :
    ∑ s : I → C, (∏ j, (m j).1 (s j)) * f (s i) = ∑ c, (m i).1 c * f c := by
  have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset C))
    fun j c => (m j).1 c * if j = i then f c else 1
  rw [Fintype.piFinset_univ] at h
  have h1 : ∏ j, ∑ c, ((m j).1 c * if j = i then f c else 1) = ∑ c, (m i).1 c * f c := by
    rw [Finset.prod_eq_single i]
    · simp only [↓reduceIte]
    · intro j _ hj
      simp only [hj, ↓reduceIte, mul_one, lottery_sum]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  rw [← h1, h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun j => f (s j)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The outcome under mixed strategies: candidate `x` has the probability `∑ i, p i * m i x`. -/
theorem dictatorshipMechanism_outcome [DecidableEq I] [DecidableEq C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (m : I → CandidateLottery C) (x : C) :
    (mechanismOutcome (S := fun _ => C) (dictatorshipMechanism p hp hs) m).1 x =
      ∑ i, p i * (m i).1 x := by
  simp only [mechanismOutcome, dictatorshipMechanism, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sum_prod_marginal m i fun c => p i * (pointLottery c).1 x
  rw [h]
  simp [pointLottery, mul_comm]

theorem dictatorshipMechanism_utility [DecidableEq I] [DecidableEq C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (m : I → CandidateLottery C) (u : C → ℝ) :
    lotteryUtility u
        (mechanismOutcome (S := fun _ => C) (dictatorshipMechanism p hp hs) m).1 =
      ∑ i, p i * lotteryUtility u (m i).1 := by
  simp only [lotteryUtility, dictatorshipMechanism_outcome, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Definition 10.19 (iii)** (Börgers, p. 197): every type names the best candidate for
certain. -/
noncomputable def dictatorshipStrategy [DecidableEq C] [Nonempty C] {Θ T : I → Type*}
    (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i) (i : I) (τ : T i) :
    CandidateLottery C :=
  pointLottery (exists_bestCandidate (U i (θ i τ)).1).choose

/-- Integrals of two functions that differ by a nonnegative constant are ordered, also if the
functions are not integrable. -/
theorem integral_le_of_sub_const {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] {F G : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, F x = G x - c) : ∫ x, F x ∂μ ≤ ∫ x, G x ∂μ := by
  have hF : F = fun x => G x - c := funext h
  by_cases hG : MeasureTheory.Integrable G μ
  · refine MeasureTheory.integral_mono ?_ hG fun x => ?_
    · rw [hF]
      exact hG.sub (MeasureTheory.integrable_const c)
    · dsimp only
      rw [h x]
      linarith
  · have hF' : ¬ MeasureTheory.Integrable F μ := by
      intro hi
      refine hG ((hi.add (MeasureTheory.integrable_const c)).congr
        (Filter.Eventually.of_forall fun x => ?_))
      simp [h x]
    rw [MeasureTheory.integral_undef hG, MeasureTheory.integral_undef hF']

/-- **Definition 10.19** (Börgers, p. 197): on every type space, naming the best candidate is a
belief-independent Bayesian equilibrium of the random dictatorship mechanism. -/
theorem definition_10_19_equilibrium [DecidableEq I] [DecidableEq C] [Nonempty C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {Θ T : I → Type*} [∀ i, MeasurableSpace (T i)]
    (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j))
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] :
    IsBayesianMechanismEquilibrium (S := fun _ => C) U θ β (dictatorshipMechanism p hp hs)
        (dictatorshipStrategy U θ) ∧
      IsBeliefIndependent (S := fun _ => C) θ (dictatorshipStrategy U θ) := by
  refine ⟨fun i τ m => ?_, fun i τ τ' h => by simp only [dictatorshipStrategy, h]⟩
  have hb := (exists_bestCandidate (U i (θ i τ)).1).choose_spec
  have hsplit : ∀ (n : CandidateLottery C) (r : {j // j ≠ i} → CandidateLottery C),
      lotteryUtility (U i (θ i τ)).1 (mechanismOutcome (S := fun _ => C)
        (dictatorshipMechanism p hp hs) (joinStrategies (S := fun _ => C) i n r)).1 =
      p i * lotteryUtility (U i (θ i τ)).1 n.1 +
        ∑ j : {j // j ≠ i}, p j * lotteryUtility (U i (θ i τ)).1 (r j).1 := by
    intro n r
    rw [dictatorshipMechanism_utility, Fintype.sum_eq_add_sum_subtype_ne _ i]
    congr 1
    · simp [joinStrategies]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [joinStrategies, j.2]
  refine integral_le_of_sub_const _ (c := p i * ((U i (θ i τ)).1
    (exists_bestCandidate (U i (θ i τ)).1).choose - lotteryUtility (U i (θ i τ)).1 m.1)) ?_
    fun t => ?_
  · refine mul_nonneg (hp i) (sub_nonneg.2 ?_)
    have h1 := lotteryUtility_le (u := (U i (θ i τ)).1) m
      (b := (exists_bestCandidate (U i (θ i τ)).1).choose) fun x _ => hb x
    linarith
  · rw [hsplit, hsplit, dictatorshipStrategy, pointLottery_utility]
    ring

/-- **Definition 10.19** (Börgers, p. 197): mechanism and equilibrium are a random dictatorship in
the sense of Definition 10.18, with the weights `p`. -/
theorem definition_10_19_random_dictatorship [DecidableEq I] [DecidableEq C] [Nonempty C]
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {Θ T : I → Type*}
    (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i) (τ : ∀ i, T i) (x : C) :
    (mechanismOutcome (S := fun _ => C) (dictatorshipMechanism p hp hs)
        fun i => dictatorshipStrategy U θ i (τ i)).1 x =
      dictatorshipProb p (fun i => (U i (θ i (τ i))).1) x := by
  classical
  rw [dictatorshipMechanism_outcome]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := (exists_bestCandidate (U i (θ i (τ i))).1).choose_spec
  have h1 : IsBestCandidate (U i (θ i (τ i))).1 x ↔
      x = (exists_bestCandidate (U i (θ i (τ i))).1).choose :=
    ⟨fun h => bestCandidate_unique (U i (θ i (τ i))).2 h hb, fun h => h ▸ hb⟩
  simp only [dictatorshipStrategy, pointLottery, h1, mul_ite, mul_one, mul_zero]

/-- The hypotheses of Proposition 10.12 can be satisfied. Two agents, three candidates; a type is
the vector of the utility functions of both agents, and it is certain that the other agent has the
same type, so utility functions are common knowledge. This type space has a large variety of
certainties, and the random dictatorship with equal weights has a belief-independent Bayesian
equilibrium with positive and negative unanimity. -/
theorem proposition_10_12_instance :
    ∃ (_ : MeasurableSpace (Fin 2 → StrictUtility (Fin 3)))
      (β : ∀ i : Fin 2, (Fin 2 → StrictUtility (Fin 3)) →
        MeasureTheory.Measure ({j // j ≠ i} → Fin 2 → StrictUtility (Fin 3)))
      (g : (Fin 2 → Fin 3) → CandidateLottery (Fin 3))
      (σ : Fin 2 → (Fin 2 → StrictUtility (Fin 3)) → CandidateLottery (Fin 3)),
      (∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)) ∧
      HasLargeVarietyOfCertainties (Θ := fun _ => StrictUtility (Fin 3))
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun i τ => τ i) β ∧
      IsBayesianMechanismEquilibrium (S := fun _ => Fin 3)
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i) β g σ ∧
      IsBeliefIndependent (S := fun _ => Fin 3) (Θ := fun _ => StrictUtility (Fin 3))
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun i τ => τ i) σ ∧
      MechanismPositiveUnanimity (S := fun _ => Fin 3)
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i) g σ ∧
      MechanismNegativeUnanimity (S := fun _ => Fin 3)
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i) g σ := by
  let _ : MeasurableSpace (Fin 2 → StrictUtility (Fin 3)) := ⊤
  have hp : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hs : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num
  have hprob : ∀ (i : Fin 2) (τ : Fin 2 → StrictUtility (Fin 3)),
      MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.dirac fun _ : {j // j ≠ i} => τ) := fun i τ => inferInstance
  have hcert : HasLargeVarietyOfCertainties (Θ := fun _ => StrictUtility (Fin 3))
      (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun i τ => τ i)
      fun i τ => MeasureTheory.Measure.dirac fun _ : {j // j ≠ i} => τ := by
    intro i v
    refine ⟨v, rfl, ?_⟩
    have hm : MeasurableSet {t : {j // j ≠ i} → Fin 2 → StrictUtility (Fin 3) |
        ∀ j : {j // j ≠ i}, t j j = v j} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j => ?_
      have hset : MeasurableSet {τ : Fin 2 → StrictUtility (Fin 3) | τ j = v j} :=
        MeasurableSpace.measurableSet_top
      exact measurable_pi_apply (X := fun _ : {j // j ≠ i} => Fin 2 → StrictUtility (Fin 3)) j hset
    exact (MeasureTheory.ae_dirac_iff hm).2 fun _ => rfl
  have heq := definition_10_19_equilibrium (C := Fin 3) hp hs
    (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i)
    fun i τ => MeasureTheory.Measure.dirac fun _ : {j // j ≠ i} => τ
  have h := (proposition_10_12 (by simp) (fun _ => Function.surjective_id) hcert heq.1 heq.2).2
    ⟨_, hp, hs, definition_10_19_random_dictatorship hp hs _ _⟩
  exact ⟨_, _, _, _, hprob, hcert, heq.1, heq.2, h.1, h.2⟩

end Borgers.RobertsHylland

set_option linter.style.longLine false
#print axioms Borgers.RobertsHylland.robertsCone_nat_mul_mem
#print axioms Borgers.RobertsHylland.robertsCone_smul_mem
#print axioms Borgers.RobertsHylland.robertsCone_exists_weights
#print axioms Borgers.RobertsHylland.chosenDiff
#print axioms Borgers.RobertsHylland.forcingDiff
#print axioms Borgers.RobertsHylland.loopDiff
#print axioms Borgers.RobertsHylland.forcingDiff_mono
#print axioms Borgers.RobertsHylland.forcingDiff_exists_lt
#print axioms Borgers.RobertsHylland.forcingDiff_nonempty
#print axioms Borgers.RobertsHylland.mem_range_of_forcingDiff
#print axioms Borgers.RobertsHylland.forcingDiff_ne
#print axioms Borgers.RobertsHylland.exists_types_choice_mem
#print axioms Borgers.RobertsHylland.forcingDiff_add
#print axioms Borgers.RobertsHylland.forcingDiff_add_ne_zero
#print axioms Borgers.RobertsHylland.forcingDiff_compl
#print axioms Borgers.RobertsHylland.exists_threshold
#print axioms Borgers.RobertsHylland.loopDiff_zero_notMem
#print axioms Borgers.RobertsHylland.loopDiff_mono
#print axioms Borgers.RobertsHylland.loopDiff_exists_sub
#print axioms Borgers.RobertsHylland.loopDiff_compl
#print axioms Borgers.RobertsHylland.loopDiff_add_of_ne
#print axioms Borgers.RobertsHylland.loopDiff_subset
#print axioms Borgers.RobertsHylland.loopDiff_add
#print axioms Borgers.RobertsHylland.roberts_exists_bias
#print axioms Borgers.RobertsHylland.roberts_exists_weights
#print axioms Borgers.RobertsHylland.robertsStatement
#print axioms Borgers.RobertsHylland.isFlexible_of_surjective
#print axioms Borgers.RobertsHylland.roberts_of_surjective
#print axioms Borgers.RobertsHylland.robertsSurjectiveStatement
#print axioms Borgers.RobertsHylland.roberts_range_finite
#print axioms Borgers.RobertsHylland.roberts_infinite_not_surjective
#print axioms Borgers.RobertsHylland.proposition_7_7
#print axioms Borgers.RobertsHylland.proposition_7_6
#print axioms Borgers.RobertsHylland.proposition_7_6_influential
#print axioms Borgers.RobertsHylland.roberts_of_weaklyMonotone
#print axioms Borgers.RobertsHylland.roberts_of_implementable
#print axioms Borgers.RobertsHylland.unanimityRule
#print axioms Borgers.RobertsHylland.unanimityRule_surjective
#print axioms Borgers.RobertsHylland.unanimityRule_weaklyMonotone
#print axioms Borgers.RobertsHylland.proposition_7_7_two_alternatives_false
#print axioms Borgers.RobertsHylland.proposition_7_7_instance
#print axioms Borgers.RobertsHylland.StrictUtility
#print axioms Borgers.RobertsHylland.CandidateLottery
#print axioms Borgers.RobertsHylland.DecisionScheme
#print axioms Borgers.RobertsHylland.lotteryUtility
#print axioms Borgers.RobertsHylland.IsBestCandidate
#print axioms Borgers.RobertsHylland.IsWorstCandidate
#print axioms Borgers.RobertsHylland.HyllandDSIC
#print axioms Borgers.RobertsHylland.HyllandPositiveUnanimity
#print axioms Borgers.RobertsHylland.HyllandNegativeUnanimity
#print axioms Borgers.RobertsHylland.dictatorshipProb
#print axioms Borgers.RobertsHylland.IsRandomDictatorship
#print axioms Borgers.RobertsHylland.lottery_nonneg
#print axioms Borgers.RobertsHylland.lottery_sum
#print axioms Borgers.RobertsHylland.lottery_le_one
#print axioms Borgers.RobertsHylland.lottery_eq_zero_of_eq_one
#print axioms Borgers.RobertsHylland.bestCandidate_unique
#print axioms Borgers.RobertsHylland.exists_bestCandidate
#print axioms Borgers.RobertsHylland.dictatorshipProb_nonneg
#print axioms Borgers.RobertsHylland.dictatorshipProb_utility
#print axioms Borgers.RobertsHylland.dictatorshipProb_sum
#print axioms Borgers.RobertsHylland.randomDictatorship
#print axioms Borgers.RobertsHylland.randomDictatorship_isRandomDictatorship
#print axioms Borgers.RobertsHylland.hylland_converse_dsic
#print axioms Borgers.RobertsHylland.hylland_converse_positive
#print axioms Borgers.RobertsHylland.hylland_converse_negative
#print axioms Borgers.RobertsHylland.randomDictatorship_weights_unique
#print axioms Borgers.RobertsHylland.pairLottery
#print axioms Borgers.RobertsHylland.pairLottery_left
#print axioms Borgers.RobertsHylland.pairLottery_right
#print axioms Borgers.RobertsHylland.pairLottery_other
#print axioms Borgers.RobertsHylland.pairLottery_utility
#print axioms Borgers.RobertsHylland.lotteryUtility_sub
#print axioms Borgers.RobertsHylland.lotteryUtility_le
#print axioms Borgers.RobertsHylland.lotteryUtility_ge
#print axioms Borgers.RobertsHylland.lotteryUtility_mono
#print axioms Borgers.RobertsHylland.lotteryUtility_of_eq_one
#print axioms Borgers.RobertsHylland.pairLottery_unique
#print axioms Borgers.RobertsHylland.update_injective_of_ne
#print axioms Borgers.RobertsHylland.baseUtility
#print axioms Borgers.RobertsHylland.baseUtility_neg
#print axioms Borgers.RobertsHylland.neg_one_le_baseUtility
#print axioms Borgers.RobertsHylland.baseUtility_injective
#print axioms Borgers.RobertsHylland.nearPairFun
#print axioms Borgers.RobertsHylland.nearPairFun_injective
#print axioms Borgers.RobertsHylland.nearPair
#print axioms Borgers.RobertsHylland.nearPair_val
#print axioms Borgers.RobertsHylland.nearPairFun_left
#print axioms Borgers.RobertsHylland.nearPairFun_right
#print axioms Borgers.RobertsHylland.nearPairFun_other
#print axioms Borgers.RobertsHylland.nearPairFun_le
#print axioms Borgers.RobertsHylland.nearPair_best
#print axioms Borgers.RobertsHylland.pairLoss
#print axioms Borgers.RobertsHylland.pairLoss_comm
#print axioms Borgers.RobertsHylland.nearPair_utility
#print axioms Borgers.RobertsHylland.pairLoss_ge
#print axioms Borgers.RobertsHylland.le_pairLoss
#print axioms Borgers.RobertsHylland.tendsto_pairLottery
#print axioms Borgers.RobertsHylland.tendsto_lotteryUtility
#print axioms Borgers.RobertsHylland.exists_nearWorst
#print axioms Borgers.RobertsHylland.IsHyllandPair
#print axioms Borgers.RobertsHylland.IsHyllandPair.swap
#print axioms Borgers.RobertsHylland.near_limit_aux
#print axioms Borgers.RobertsHylland.pairLoss_nonneg
#print axioms Borgers.RobertsHylland.exists_near_limit
#print axioms Borgers.RobertsHylland.near_limit_le
#print axioms Borgers.RobertsHylland.near_limit_add
#print axioms Borgers.RobertsHylland.IsPairCorner
#print axioms Borgers.RobertsHylland.IsPairCorner.swap
#print axioms Borgers.RobertsHylland.exists_pairCorner
#print axioms Borgers.RobertsHylland.pairCorner_le
#print axioms Borgers.RobertsHylland.exists_common_corner
#print axioms Borgers.RobertsHylland.pair_upper_bound
#print axioms Borgers.RobertsHylland.hylland_two_agents
#print axioms Borgers.RobertsHylland.group_dsic
#print axioms Borgers.RobertsHylland.group_drop
#print axioms Borgers.RobertsHylland.IsGroupWeight
#print axioms Borgers.RobertsHylland.exists_groupWeight
#print axioms Borgers.RobertsHylland.group_tops
#print axioms Borgers.RobertsHylland.groupWeight_le
#print axioms Borgers.RobertsHylland.imitation_bound
#print axioms Borgers.RobertsHylland.groupWeight_add
#print axioms Borgers.RobertsHylland.hylland_theorem
#print axioms Borgers.RobertsHylland.hylland_iff
#print axioms Borgers.RobertsHylland.hylland_negative_of_positive
#print axioms Borgers.RobertsHylland.hylland_iff_both
#print axioms Borgers.RobertsHylland.randomDictatorship_two_iff
#print axioms Borgers.RobertsHylland.hylland_book_direct
#print axioms Borgers.RobertsHylland.hylland_payoff_types
#print axioms Borgers.RobertsHylland.pointLottery
#print axioms Borgers.RobertsHylland.pointLottery_utility
#print axioms Borgers.RobertsHylland.hylland_deterministic
#print axioms Borgers.RobertsHylland.consensusScheme
#print axioms Borgers.RobertsHylland.hylland_two_candidates_false
#print axioms Borgers.RobertsHylland.randomPairScheme
#print axioms Borgers.RobertsHylland.hylland_negative_not_sufficient
#print axioms Borgers.RobertsHylland.hylland_instance
#print axioms Borgers.RobertsHylland.IsParetoLottery
#print axioms Borgers.RobertsHylland.claim_10_11_pareto_unanimity
#print axioms Borgers.RobertsHylland.claim_10_11_pareto_stronger
#print axioms Borgers.RobertsHylland.sum_prod_mixed
#print axioms Borgers.RobertsHylland.mechanismOutcome
#print axioms Borgers.RobertsHylland.IsExPostMechanismEquilibrium
#print axioms Borgers.RobertsHylland.isExPost_of_dominant
#print axioms Borgers.RobertsHylland.hylland_mechanism_ex_post
#print axioms Borgers.RobertsHylland.joinStrategies
#print axioms Borgers.RobertsHylland.joinStrategies_eq_update
#print axioms Borgers.RobertsHylland.IsBayesianMechanismEquilibrium
#print axioms Borgers.RobertsHylland.IsBeliefIndependent
#print axioms Borgers.RobertsHylland.HasLargeVarietyOfCertainties
#print axioms Borgers.RobertsHylland.MechanismPositiveUnanimity
#print axioms Borgers.RobertsHylland.MechanismNegativeUnanimity
#print axioms Borgers.RobertsHylland.IsMechanismRandomDictatorship
#print axioms Borgers.RobertsHylland.exists_exPost_of_beliefIndependent
#print axioms Borgers.RobertsHylland.proposition_10_12
#print axioms Borgers.RobertsHylland.proposition_10_12_book
#print axioms Borgers.RobertsHylland.dictatorshipMechanism
#print axioms Borgers.RobertsHylland.sum_prod_marginal
#print axioms Borgers.RobertsHylland.dictatorshipMechanism_outcome
#print axioms Borgers.RobertsHylland.dictatorshipMechanism_utility
#print axioms Borgers.RobertsHylland.dictatorshipStrategy
#print axioms Borgers.RobertsHylland.integral_le_of_sub_const
#print axioms Borgers.RobertsHylland.definition_10_19_equilibrium
#print axioms Borgers.RobertsHylland.definition_10_19_random_dictatorship
#print axioms Borgers.RobertsHylland.proposition_10_12_instance
