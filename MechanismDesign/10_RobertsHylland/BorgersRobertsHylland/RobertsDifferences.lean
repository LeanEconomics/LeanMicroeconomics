/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.PositiveAssociation
import Mathlib.Data.Fintype.Lattice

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
