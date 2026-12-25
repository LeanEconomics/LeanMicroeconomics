/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.Comonotonicity

/-!
# Comonotonically affine functionals are Choquet integrals

The analytical core of Schmeidler's theorem (Gilboa, *Theory of Decision under Uncertainty*,
pp. 215-216; the book refers to Schmeidler, 1986). A functional on the functions `S → [0, 1]` that
vanishes at zero and is affine on mixtures of comonotonic functions is the Choquet integral for
the set function given by its values at indicator functions.

The proof replaces the pasting of the representations on the cones: a function `f` is the mixture,
with weight `m = min {f s | f s > 0}`, of the indicator function of `{f > 0}` and of a function
with a smaller support. The two are comonotonic, so induction on the support applies to every
function at once.
-/

namespace Gilboa.ChoquetUtility

variable {S : Type*} [Fintype S]

/-- **Schmeidler's representation of functionals** on `[0, 1]`-valued functions. -/
theorem choquet_of_comonotonic_affine [DecidableEq S] {J : (S → ℝ) → ℝ}
    (h0 : J (fun _ => 0) = 0)
    (hJ : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) → (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) →
      Comonotonic f g → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        J (fun s => a * f s + (1 - a) * g s) = a * J f + (1 - a) * J g)
    (f : S → ℝ) (hf : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1) :
    J f = choquet (fun A => J fun s => if s ∈ A then 1 else 0) f := by
  have hv : (fun A : Finset S => J fun s => if s ∈ A then 1 else 0) ∅ = 0 := by
    simpa using h0
  set v : Finset S → ℝ := fun A => J fun s => if s ∈ A then 1 else 0 with hvdef
  obtain ⟨n, hn⟩ : ∃ n, (Finset.univ.filter fun s => 0 < f s).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    let A : Finset S := Finset.univ.filter fun s => 0 < f s
    have hA : ∀ s, s ∈ A ↔ 0 < f s := fun s => by simp [A]
    have hz : ∀ s, s ∉ A → f s = 0 := fun s hs =>
      le_antisymm (not_lt.1 fun h => hs ((hA s).2 h)) (hf s).1
    by_cases hne : A.Nonempty
    · obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image A f hne
      have hm0 : 0 < f s0 := (hA s0).1 hs0
      by_cases hm1 : f s0 = 1
      · -- `f` is an indicator function
        have e : f = fun s => if s ∈ A then 1 else 0 := by
          funext s
          by_cases hs : s ∈ A
          · simp only [hs, ↓reduceIte]
            exact le_antisymm (hf s).2 (hm1 ▸ hmin s hs)
          · simp only [hs, ↓reduceIte]
            exact hz s hs
        rw [e, choquet_indicator hv]
      · have hm1' : f s0 < 1 := lt_of_le_of_ne (hf s0).2 hm1
        have hd : 0 < 1 - f s0 := sub_pos.2 hm1'
        let ind : S → ℝ := fun s => if s ∈ A then 1 else 0
        let g : S → ℝ := fun s => if s ∈ A then (f s - f s0) / (1 - f s0) else 0
        have hind : ∀ s, ind s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
          simp only [ind]
          split_ifs <;> simp
        have hg : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
          simp only [g]
          split_ifs with hs
          · exact ⟨div_nonneg (sub_nonneg.2 (hmin s hs)) hd.le,
              (div_le_one hd).2 (sub_le_sub_right (hf s).2 _)⟩
          · simp
        have hc : Comonotonic ind g := by
          rintro ⟨s, t, h1, h2⟩
          by_cases ht : t ∈ A
          · simp only [ind, ht, ↓reduceIte] at h1
            exact absurd h1 (not_lt.2 (hind s).2)
          · simp only [g, ht, ↓reduceIte] at h2
            exact absurd h2 (not_lt.2 (hg s).1)
        have e : f = fun s => f s0 * ind s + (1 - f s0) * g s := by
          funext s
          by_cases hs : s ∈ A
          · simp only [ind, g, hs, ↓reduceIte]
            field_simp
            ring
          · simp only [ind, g, hs, ↓reduceIte, mul_zero, add_zero]
            exact hz s hs
        have hcard : (Finset.univ.filter fun s => 0 < g s).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun s hs => ?_).2
            ⟨s0, hs0, ?_⟩)
          · by_contra hsA
            have h1 := (Finset.mem_filter.1 hs).2
            have h2 : s ∉ A := hsA
            simp [g, h2] at h1
          · simp [g]
        have h1 := ih _ hcard g hg rfl
        have h2 := choquet_mix (v := v) hv hc hm0.le hd.le
        rw [e, hJ ind g hind hg hc _ ⟨hm0, hm1'⟩, h2, h1, choquet_indicator hv]
    · have e : f = fun _ => 0 := funext fun s => hz s fun hs => hne ⟨s, hs⟩
      have h1 := claim_16_3_homogeneous (v := v) hv (fun _ => 0) (le_refl 0)
      simp only [zero_mul] at h1
      rw [e, h0, h1]

end Gilboa.ChoquetUtility
