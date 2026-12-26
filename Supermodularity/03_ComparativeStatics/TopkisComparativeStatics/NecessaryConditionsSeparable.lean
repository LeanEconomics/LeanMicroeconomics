/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.NecessaryConditions

/-!
# Necessary conditions by separable perturbations

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 87-89: Theorem 2.8.12. The
feasible sets are the sections of one sublattice `S` of `X × T`, and the objective function is
perturbed by all separable functions of the decision variable instead of being maximized on subsets.

* `separable_two_points`: the perturbation in the book's proof.
* `theorem_2_8_12`: the theorem, with monotonicity on the parameters at which the *perturbed*
  problem has a solution. The book prints the parameters at which the problem *without* the
  perturbation has a solution, and with this set the statement is false:
  `theorem_2_8_12_printed_false`.
* `claim_2_8_12_selections`: the version with increasing selections (p. 88).
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- **The perturbation in the proof of Theorem 2.8.12** (Topkis, pp. 88-89). Two problems have
feasible sets `A` and `B` and objective functions `F` and `G` with bounded differences. The points
of `A` whose components are all taken from `x` or `y` are `x` and `x ⊓ y`, and those of `B` are `y`
and `x ⊔ y`. If the supermodular inequality fails for these four points and `y i < x i` for some
`i`, then for some separable `w` the only maximizer of `F + w` on `A` is `x`, and the only
maximizer of `G + w` on `B` is `y`. -/
theorem separable_two_points {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {F G : (∀ i, X i) → ℝ} {A B : Set (∀ i, X i)} {x y : ∀ i, X i} (hx : x ∈ A) (hy : y ∈ B)
    (hinf : x ⊓ y ∈ A) (hsup : x ⊔ y ∈ B)
    (hA : ∀ z ∈ A, (∀ k, z k = x k ∨ z k = y k) → z = x ∨ z = x ⊓ y)
    (hB : ∀ z ∈ B, (∀ k, z k = x k ∨ z k = y k) → z = y ∨ z = x ⊔ y) {i : ι} (hi : y i < x i)
    {γ : ℝ} (hF : ∀ u ∈ A, ∀ v ∈ A, F v - F u < γ / 2) (hG : ∀ u ∈ B, ∀ v ∈ B, G v - G u < γ / 2)
    (hlt : G (x ⊔ y) + F (x ⊓ y) < F x + G y) :
    ∃ w : (∀ i, X i) → ℝ, IsSeparable w ∧ argmaxOn (fun z => F z + w z) A = {x} ∧
      argmaxOn (fun z => G z + w z) B = {y} := by
  classical
  set c := (F x - G y + G (x ⊔ y) - F (x ⊓ y)) / 2 with hc
  let g : ∀ k, X k → ℝ := fun k v =>
    if v = x k then 0 else if v = y k then (if k = i then c else 0) else -γ
  let w : (∀ i, X i) → ℝ := fun z => ∑ k, g k (z k)
  have hwbox : ∀ z : ∀ i, X i, (∀ k, z k = x k ∨ z k = y k) → w z = g i (z i) := by
    intro z hz
    refine Fintype.sum_eq_single i fun k hk => ?_
    rcases hz k with h1 | h1
    · simp [g, h1]
    · simp [g, h1, hk]
  have hgx : g i (x i) = 0 := by simp [g]
  have hgy : g i (y i) = c := by simp [g, hi.ne]
  have wx : w x = 0 := by rw [hwbox x fun _ => Or.inl rfl, hgx]
  have wy : w y = c := by rw [hwbox y fun _ => Or.inr rfl, hgy]
  have wm : w (x ⊓ y) = c := by
    rw [hwbox (x ⊓ y) fun k => min_choice (x k) (y k), Pi.inf_apply, inf_eq_right.2 hi.le, hgy]
  have wj : w (x ⊔ y) = 0 := by
    rw [hwbox (x ⊔ y) fun k => max_choice (x k) (y k), Pi.sup_apply, sup_eq_left.2 hi.le, hgx]
  have hγ : 0 < γ := by linarith [hF x hx x hx]
  have hout : ∀ z : ∀ i, X i, ¬(∀ k, z k = x k ∨ z k = y k) → w z ≤ max c 0 - γ := by
    intro z hz
    obtain ⟨k, hk⟩ := not_forall.1 hz
    rw [not_or] at hk
    have h1 : ∀ l, g l (z l) ≤ (if l = i then max c 0 else 0) + if l = k then -γ else 0 := by
      intro l
      by_cases hl : l = k
      · subst hl
        simp only [g, hk.1, hk.2, ↓reduceIte]
        split_ifs <;> linarith [le_max_right c 0]
      · simp only [g, hl, ↓reduceIte, add_zero]
        split_ifs <;> first | exact le_max_right _ _ | exact le_max_left _ _ | exact le_rfl |
          exact (neg_nonpos.2 hγ.le).trans (le_max_right _ _) | exact neg_nonpos.2 hγ.le
    refine (Finset.sum_le_sum fun l _ => h1 l).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ k]
    simp [sub_eq_add_neg]
  have f1 := hF _ hinf x hx
  have f2 := hF x hx _ hinf
  have g1 := hG _ hsup y hy
  have g2 := hG y hy _ hsup
  refine ⟨w, ⟨g, fun _ => rfl⟩, ?_, ?_⟩
  · have key : ∀ z ∈ A, z ≠ x → F z + w z < F x + w x := by
      intro z hz hzx
      by_cases hb : ∀ k, z k = x k ∨ z k = y k
      · rw [(hA z hz hb).resolve_left hzx, wm, wx]
        linarith
      · have h1 := hout z hb
        have h2 := hF x hx z hz
        rw [wx]
        rcases max_cases c 0 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 <;> linarith
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · by_contra hne
      exact (hz.2 x hx).not_gt (key z hz.1 hne)
    · rintro rfl
      refine ⟨hx, fun v hv => ?_⟩
      by_cases hvx : v = z
      · rw [hvx]
      · exact (key v hv hvx).le
  · have key : ∀ z ∈ B, z ≠ y → G z + w z < G y + w y := by
      intro z hz hzy
      by_cases hb : ∀ k, z k = x k ∨ z k = y k
      · rw [(hB z hz hb).resolve_left hzy, wj, wy]
        linarith
      · have h1 := hout z hb
        have h2 := hG y hy z hz
        rw [wy]
        rcases max_cases c 0 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 <;> linarith
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · by_contra hne
      exact (hz.2 y hy).not_gt (key z hz.1 hne)
    · rintro rfl
      refine ⟨hy, fun v hv => ?_⟩
      by_cases hvy : v = z
      · rw [hvy]
      · exact (key v hv hvy).le

universe u v w

/-- **Theorem 2.6.3 on a product `X × T`** as it is used in the proof of Theorem 2.8.12 (Topkis,
p. 88): if `F` is not supermodular on a sublattice `S` of `X × T`, with `X` a finite product of
chains and `T` a chain, then the inequality fails for some `x` and `y` in `S` such that the points
of `S` with all components taken from `x` or `y` are `x`, `y`, `x ⊔ y` and `x ⊓ y`. -/
theorem separable_exists_pair_prod {ι : Type w} [Finite ι] {X : ι → Type u}
    [∀ i, LinearOrder (X i)] {T : Type v} [LinearOrder T] {F : (∀ i, X i) × T → ℝ}
    {S : Set ((∀ i, X i) × T)} (hS : IsSublattice S) (hf : ¬SupermodularOn F S) :
    ∃ x ∈ S, ∃ y ∈ S, F (x ⊔ y) + F (x ⊓ y) < F x + F y ∧
      ∀ z ∈ S, (∀ i, z.1 i = x.1 i ∨ z.1 i = y.1 i) → (z.2 = x.2 ∨ z.2 = y.2) →
        z = x ∨ z = y ∨ z = x ⊔ y ∨ z = x ⊓ y := by
  let Y : Option ι → Type (max u v) := fun o =>
    match o with
    | none => ULift.{u} T
    | some i => ULift.{v} (X i)
  let _ : ∀ o, LinearOrder (Y o) := fun o =>
    match o with
    | none => inferInstanceAs (LinearOrder (ULift.{u} T))
    | some i => inferInstanceAs (LinearOrder (ULift.{v} (X i)))
  let φ : (∀ i, X i) × T → ∀ o, Y o := fun p o =>
    match o with
    | none => ULift.up p.2
    | some i => ULift.up (p.1 i)
  let ψ : (∀ o, Y o) → (∀ i, X i) × T := fun q =>
    (fun i => ULift.down (q (some i)), ULift.down (q none))
  have hφ : ∀ q, φ (ψ q) = q := fun q => funext fun o => by cases o <;> rfl
  have hS' : IsSublattice (ψ ⁻¹' S) :=
    ⟨fun _ ha _ hb => hS.supClosed ha hb, fun _ ha _ hb => hS.infClosed ha hb⟩
  have hf' : ¬SupermodularOn (fun q => F (ψ q)) (ψ ⁻¹' S) := fun h =>
    hf fun x hx y hy => h (x := φ x) hx (y := φ y) hy
  obtain ⟨x, hx, y, hy, hlt, hbox⟩ := converses_exists_pair hS' hf'
  refine ⟨ψ x, hx, ψ y, hy, hlt, fun z hz h1 h2 => ?_⟩
  have h3 : φ z ∈ ψ ⁻¹' S ∩ Set.univ.pi fun o => {x o, y o} := by
    refine ⟨hz, fun o _ => ?_⟩
    cases o with
    | none => exact h2.imp (congrArg ULift.up) (congrArg ULift.up)
    | some i => exact (h1 i).imp (congrArg ULift.up) (congrArg ULift.up)
  rw [hbox] at h3
  rcases h3 with h3 | h3 | h3 | h3
  · exact Or.inl (congrArg ψ h3)
  · exact Or.inr (Or.inl (congrArg ψ h3))
  · exact Or.inr (Or.inr (Or.inl (congrArg ψ h3)))
  · exact Or.inr (Or.inr (Or.inr (congrArg ψ h3)))

/-- The common part of `theorem_2_8_12` and `claim_2_8_12_selections`: the sets of maximizers of the
perturbed functions are sublattices, and for any two parameters `s < t` at which there are
maximizers, some maximizer at `s` lies below some maximizer at `t`. -/
theorem separable_necessity {ι τ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)}
    (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2)
    (hsub : ∀ w : (∀ i, X i) → ℝ, IsSeparable w → ∀ t,
      IsSublattice (argmaxOn (fun x => f x t + w x) (sectionAt S t)))
    (hsel : ∀ w : (∀ i, X i) → ℝ, IsSeparable w → ∀ s t, s < t →
      (argmaxOn (fun x => f x s + w x) (sectionAt S s)).Nonempty →
      (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty →
      ∃ a ∈ argmaxOn (fun x => f x s + w x) (sectionAt S s),
        ∃ b ∈ argmaxOn (fun x => f x t + w x) (sectionAt S t), a ≤ b) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S := by
  obtain ⟨γ, hγ⟩ := hγ
  have hsec : ∀ t, SupermodularOn (fun x => f x t) (sectionAt S t) := fun t =>
    theorem_2_7_4 ⟨fun a ha b hb => by simpa [mem_sectionAt] using hS.supClosed ha hb,
      fun a ha b hb => by simpa [mem_sectionAt] using hS.infClosed ha hb⟩ ⟨γ, hγ t⟩
      fun w hw => hsub w hw t
  by_contra hf
  obtain ⟨⟨a, s⟩, hx, ⟨b, t⟩, hy, hlt, hbox⟩ := separable_exists_pair_prod hS hf
  have key : ∀ (a b : ∀ i, X i) (s t : τ), (a, s) ∈ S → (b, t) ∈ S → s < t →
      f (a ⊔ b) t + f (a ⊓ b) s < f a s + f b t →
      (∀ z ∈ S, (∀ i, z.1 i = a i ∨ z.1 i = b i) → (z.2 = s ∨ z.2 = t) →
        z = (a, s) ∨ z = (b, t) ∨ z = (a ⊔ b, t) ∨ z = (a ⊓ b, s)) → False := by
    intro a b s t ha hb hst hlt hbox
    have hinf := hS.infClosed ha hb
    have hsup := hS.supClosed ha hb
    rw [Prod.mk_inf_mk, inf_eq_left.2 hst.le] at hinf
    rw [Prod.mk_sup_mk, sup_eq_right.2 hst.le] at hsup
    have hab : ¬a ≤ b := fun h => by
      rw [sup_eq_right.2 h, inf_eq_left.2 h] at hlt
      linarith
    obtain ⟨i, hi⟩ := not_forall.1 hab
    obtain ⟨w, hw, h1, h2⟩ := separable_two_points (F := fun x => f x s) (G := fun x => f x t)
      (A := sectionAt S s) (B := sectionAt S t) ha hb hinf hsup
      (fun z hz hz' => by
        rcases hbox (z, s) hz hz' (Or.inl rfl) with h | h | h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact absurd (congrArg Prod.snd h) hst.ne
        · exact absurd (congrArg Prod.snd h) hst.ne
        · exact Or.inr (congrArg Prod.fst h))
      (fun z hz hz' => by
        rcases hbox (z, t) hz hz' (Or.inr rfl) with h | h | h | h
        · exact absurd (congrArg Prod.snd h) hst.ne'
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h)
        · exact absurd (congrArg Prod.snd h) hst.ne')
      (not_le.1 hi) (hγ s) (hγ t) hlt
    obtain ⟨u, hu, v, hv, huv⟩ := hsel w hw s t hst ⟨a, by rw [h1]; rfl⟩ ⟨b, by rw [h2]; rfl⟩
    rw [h1] at hu
    rw [h2] at hv
    exact hab (hu ▸ hv ▸ huv)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at hlt hbox
  rcases lt_trichotomy s t with hst | rfl | hst
  · rw [sup_eq_right.2 hst.le, inf_eq_left.2 hst.le] at hlt hbox
    exact key a b s t hx hy hst hlt hbox
  · rw [sup_idem, inf_idem] at hlt
    exact hlt.not_ge (hsec s hx hy)
  · rw [sup_eq_left.2 hst.le, inf_eq_right.2 hst.le] at hlt hbox
    refine key b a t s hy hx hst (by rw [sup_comm, inf_comm]; linarith) fun z hz h1 h2 => ?_
    rw [sup_comm b a, inf_comm b a]
    rcases hbox z hz (fun i => (h1 i).symm) h2.symm with h | h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

/-- **Theorem 2.8.12 with increasing optimal selections** (Topkis, pp. 87-88). Let `X` be a product
of finitely many chains, `T` a chain, `S` a sublattice of `X × T`, and let `f x t` have bounded
differences in `x` on the sections of `S`. Suppose that for each separable function `w` on `X` the
maximizers of `f x t + w x` on the section at `t` form a sublattice for each `t`, and that there is
an increasing selection from them on the parameters at which they exist. Then `f` is supermodular in
`(x, t)` on `S`. -/
theorem claim_2_8_12_selections {ι τ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)}
    (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2)
    (hsub : ∀ w : (∀ i, X i) → ℝ, IsSeparable w → ∀ t,
      IsSublattice (argmaxOn (fun x => f x t + w x) (sectionAt S t)))
    (hsel : ∀ w : (∀ i, X i) → ℝ, IsSeparable w →
      HasIncreasingSelectionOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
        {t | (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty}) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S :=
  separable_necessity hS hγ hsub fun w hw s t hst hs ht => by
    obtain ⟨x, hx, hm⟩ := hsel w hw
    exact ⟨x s, hx s hs, x t, hx t ht, hm hs ht hst.le⟩

/-- **Theorem 2.8.12** (Topkis, p. 88). Let `X` be a product of finitely many chains, `T` a chain,
`S` a sublattice of `X × T` with sections `S_t`, and `f x t` a real function on `S` with
`f x'' t - f x' t < γ / 2` for some `γ` and all `x'`, `x''` in `S_t`. If for each separable function
`w` on `X` the sets of maximizers of `f x t + w x` on `S_t` are increasing in `t` on the set of
parameters at which they are nonempty, then `f` is supermodular in `(x, t)` on `S`.

The book has the set of parameters at which `f x t`, without `w x`, has a maximizer; see
`theorem_2_8_12_printed_false`. -/
theorem theorem_2_8_12 {ι τ : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)} (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2)
    (h : ∀ w : (∀ i, X i) → ℝ, IsSeparable w →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
        {t | (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty}) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S := by
  refine separable_necessity hS hγ (fun w hw t => ?_) fun w hw s t hst hs ht => ?_
  · by_cases hne : (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty
    · exact (h w hw).isSublattice hne
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact isSublattice_empty
  · obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨a ⊓ b, (h w hw ⟨a, ha⟩ ⟨b, hb⟩ hst.le ha hb).1, b, hb, inf_le_right⟩

/-- **Theorems 2.8.2 and 2.8.12**: under the conditions of Theorem 2.8.12 a function is supermodular
in `(x, t)` if and only if each separable perturbation of it has increasing sets of maximizers. -/
theorem theorem_2_8_12_iff {ι τ : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)} (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S ↔
      ∀ w : (∀ i, X i) → ℝ, IsSeparable w →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
          {t | (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty} := by
  refine ⟨fun hf w hw => ?_, theorem_2_8_12 hS hγ⟩
  refine theorem_2_8_2 (f := fun x t => f x t + w x) hS fun p hp q hq => ?_
  have h1 := hf hp hq
  have h2 := converses_separable_eq hw p.1 q.1
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf] at h1 ⊢
  linarith

/-- The function `x / (x + 1)` on the natural numbers takes values in `[0, 1)` and is strictly
increasing, so it has no maximizer. -/
theorem separable_ratio (n : ℕ) : 0 ≤ (n : ℝ) / (n + 1) ∧ (n : ℝ) / (n + 1) < 1 ∧
    (n : ℝ) / (n + 1) < ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) := by
  have h : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by positivity, (div_lt_one h).2 (lt_add_one _), ?_⟩
  push_cast
  rw [div_lt_div_iff₀ h (by positivity)]
  nlinarith

/-- **Theorem 2.8.12 is false as printed** (Topkis, p. 88). The book requires monotonicity in `t`
only on the set of parameters at which `f x t` itself has a maximizer. For one chain `X = ℕ`, with
`T = {0, 1}`, `S = X × T`, `f x 0 = x / (x + 1)` and `f x 1 = f x 0 / 2`, that set is empty, so the
hypothesis holds vacuously. The function is bounded and not supermodular in `(x, t)`. -/
theorem theorem_2_8_12_printed_false :
    ¬∀ (X : Fin 1 → Type) [∀ i, LinearOrder (X i)] (T : Type) [LinearOrder T]
      (f : (∀ i, X i) → T → ℝ) (S : Set ((∀ i, X i) × T)), IsSublattice S →
      (∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2) →
      (∀ w : (∀ i, X i) → ℝ, IsSeparable w →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
          {t | (argmaxOn (fun x => f x t) (sectionAt S t)).Nonempty}) →
      SupermodularOn (fun p : (∀ i, X i) × T => f p.1 p.2) S := by
  intro h
  let g : ℕ → ℝ := fun n => (n : ℝ) / (n + 1)
  let f : (Fin 1 → ℕ) → Fin 2 → ℝ := fun x t => if t = 0 then g (x 0) else g (x 0) / 2
  have hg : ∀ n, 0 ≤ g n ∧ g n < 1 ∧ g n < g (n + 1) := separable_ratio
  have h1 := h (fun _ => ℕ) (Fin 2) f Set.univ isSublattice_univ
    ⟨4, fun t x _ y _ => by
      have h2 := hg (x 0)
      have h3 := hg (y 0)
      dsimp only [f]
      split_ifs <;> linarith⟩
    (fun w _ s hs => by
      exfalso
      obtain ⟨x, -, hx⟩ := hs
      have h2 := hx (fun _ => x 0 + 1) (Set.mem_univ _)
      have h3 := hg (x 0)
      dsimp only [f] at h2
      split_ifs at h2 <;> linarith)
    (x := (fun _ => 1, 0)) (Set.mem_univ _) (y := (fun _ => 0, 1)) (Set.mem_univ _)
  have e1 : ((fun _ => 1, 0) : (Fin 1 → ℕ) × Fin 2) ⊔ (fun _ => 0, 1) = (fun _ => 1, 1) := by
    decide
  have e2 : ((fun _ => 1, 0) : (Fin 1 → ℕ) × Fin 2) ⊓ (fun _ => 0, 1) = (fun _ => 0, 0) := by
    decide
  rw [e1, e2] at h1
  norm_num [f, g] at h1

end Topkis.ComparativeStatics
