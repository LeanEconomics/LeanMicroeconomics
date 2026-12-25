/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiPerturbedUtility.AdditiveTheorem
import StrzaleckiRandomUtility.SmallSets

/-!
# Perturbed utility, binary menus and additive random utility

Strzalecki, *Stochastic Choice Theory*, pp. 42-43.

* On binary menus an additive perturbed utility model with positive probabilities is Fechnerian
  (`claim_3_8_apu_fechnerian`); and for a finite set `X` Acyclicity for the binary menus is
  equivalent to a Fechnerian representation (`claim_3_8_binary_acyclicity`). The book mentions
  Positivity and technical conditions here; for finite `X` none are needed.
* APU and ARU are different classes: `claim_3_8_aru_not_apu` and `claim_3_8_apu_not_aru`.
-/

namespace Strzalecki.PerturbedUtility

open Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u}

/-! ### Fechnerian representations -/

/-- **Definition 3.16, a Fechnerian representation** (Strzalecki, p. 37), used on p. 43:
`ρ(x, y) = F(v(x) - v(y))` where `F` is strictly increasing on `D = {v(x) - v(y)}` and
`F(-k) = 1 - F(k)` for `k ∈ D`. -/
structure IsFechnerian (v : X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, ρ.binary x y = F (v x - v y)
  strictMono : StrictMonoOn F {k | ∃ x y, k = v x - v y}
  symmetric : ∀ k ∈ {k | ∃ x y, k = v x - v y}, F (-k) = 1 - F k

/-- A Fechnerian representation with utility `v` exists iff the binary choice probabilities are
ordered as the utility differences. -/
theorem isFechnerian_iff_order (v : X → ℝ) (ρ : SCF X) : (∃ F, IsFechnerian v F ρ) ↔
    ∀ x y z w, ρ.binary x y ≤ ρ.binary z w ↔ v x - v y ≤ v z - v w := by
  classical
  constructor
  · rintro ⟨F, h⟩ x y z w
    rw [h.binary_eq, h.binary_eq, h.strictMono.le_iff_le ⟨x, y, rfl⟩ ⟨z, w, rfl⟩]
  · intro h
    have hex : ∀ k : ℝ, ∃ t : ℝ, ∀ x y, k = v x - v y → ρ.binary x y = t := by
      intro k
      by_cases hk : ∃ x y, k = v x - v y
      · obtain ⟨x, y, hxy⟩ := hk
        refine ⟨ρ.binary x y, fun z w hzw => ?_⟩
        exact le_antisymm ((h _ _ _ _).2 (by linarith)) ((h _ _ _ _).2 (by linarith))
      · exact ⟨0, fun x y hxy => absurd ⟨x, y, hxy⟩ hk⟩
    choose F hF using hex
    refine ⟨F, fun x y => hF _ x y rfl, ?_, ?_⟩
    · rintro k ⟨x, y, hk⟩ m ⟨z, w, hm⟩ hkm
      rw [← hF k x y hk, ← hF m z w hm, ← not_le, h]
      linarith
    · rintro k ⟨x, y, hk⟩
      rw [← hF k x y hk, ← hF (-k) y x (by linarith)]
      have := ρ.binary_add x y
      linarith

/-- **The Fechnerian property of APU** (Strzalecki, p. 43): on binary menus an additive perturbed
utility model with positive probabilities has a Fechnerian representation with the same utility. The
set `X` is arbitrary. -/
theorem claim_3_8_apu_fechnerian {v : X → ℝ} {φ : ℝ → EReal} {ρ : SCF X} (h : APURep v φ ρ)
    (hpos : Positivity ρ) : ∃ F, IsFechnerian v F ρ := by
  classical
  have hφ := h.cost
  let d : ℝ → ℝ := fun p => marginal φ p - marginal φ (1 - p)
  have hd : StrictMonoOn d (Set.Ioo 0 1) := by
    intro p hp q hq hpq
    have h1 := hφ.strictMonoOn_marginal hp hq hpq
    have h2 := hφ.strictMonoOn_marginal (a := 1 - q) (b := 1 - p)
      ⟨by linarith [hq.2], by linarith [hq.1]⟩ ⟨by linarith [hp.2], by linarith [hp.1]⟩
      (by linarith)
    simp only [d]
    linarith
  have key : ∀ x y, ρ.binary x y ∈ Set.Ioo (0 : ℝ) 1 ∧ v x - v y = d (ρ.binary x y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [ρ.binary_self]
      refine ⟨by norm_num, ?_⟩
      simp only [d]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, sub_self]
    · have mx : x ∈ ({x, y} : Finset X) := Finset.mem_insert_self _ _
      have my : y ∈ ({x, y} : Finset X) := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have h1 := ρ.pair_add hxy
      have h2 := hpos _ x mx
      have h3 := hpos _ y my
      rw [ρ.binary_of_ne hxy]
      refine ⟨⟨h2, by linarith⟩, ?_⟩
      rw [(h.isBest mx).foc hφ mx my hxy h2 h3]
      simp only [d]
      rw [show 1 - ρ.P {x, y} x = ρ.P {x, y} y by linarith]
  refine (isFechnerian_iff_order v ρ).2 fun x y z w => ?_
  rw [(key x y).2, (key z w).2, hd.le_iff_le (key x y).1 (key z w).1]

/-- Fechnerian representations exist for every utility `v`. -/
theorem claim_3_8_fechnerian_instance (v : X → ℝ) : ∃ (ρ : SCF X) (F : ℝ → ℝ),
    IsFechnerian v F ρ := by
  obtain ⟨ρ, h1, h2⟩ := claim_3_8_log_instance v
  exact ⟨ρ, claim_3_8_apu_fechnerian h1 h2⟩

/-- **Acyclicity on binary menus** (Strzalecki, p. 43): for a finite set `X` the axiom restricted to
the menus with two alternatives holds iff there is a Fechnerian representation. -/
theorem claim_3_8_binary_acyclicity [Finite X] (ρ : SCF X) :
    AcyclicOn {A | A.card = 2} ρ ↔ ∃ v F, IsFechnerian v F ρ := by
  classical
  have hmem : ∀ {x y : X}, x ≠ y → ({x, y} : Finset X) ∈ {A : Finset X | A.card = 2} :=
    fun h => Finset.card_pair h
  constructor
  · intro h
    obtain ⟨v, l, h1⟩ := exists_additive_of_noCycle (fun _ _ h => le_of_lt h) h.noCycle
    refine ⟨v, (isFechnerian_iff_order v ρ).2 ?_⟩
    have key : ∀ {x y z w : X}, x ≠ y → z ≠ w →
        (ρ.P {x, y} x ≤ ρ.P {z, w} z → v x - v y ≤ v z - v w) ∧
          (ρ.P {x, y} x < ρ.P {z, w} z → v x - v y < v z - v w) := by
      intro x y z w hxy hzw
      have e1 := ρ.pair_add hxy
      have e2 := ρ.pair_add hzw
      have a1 := h1 _ (hmem hzw) _ (hmem hxy) z (by simp) x (by simp)
      have a2 := h1 _ (hmem hxy) _ (hmem hzw) y (by simp) w (by simp)
      refine ⟨fun hle => ?_, fun hlt => ?_⟩
      · have b1 := a1.1 hle
        have b2 := a2.1 (show ρ.P {z, w} w ≤ ρ.P {x, y} y by linarith)
        linarith
      · have b1 := a1.2 hlt
        have b2 := a2.2 (show ρ.P {z, w} w < ρ.P {x, y} y by linarith)
        linarith
    have half : ∀ {x y : X}, x ≠ y → (ρ.P {x, y} x ≤ 1 / 2 → v x - v y ≤ 0) ∧
        (ρ.P {x, y} x < 1 / 2 → v x - v y < 0) ∧ (1 / 2 ≤ ρ.P {x, y} x → 0 ≤ v x - v y) ∧
          (1 / 2 < ρ.P {x, y} x → 0 < v x - v y) := by
      intro x y hxy
      have e1 := ρ.pair_add hxy
      have e2 : ρ.P {y, x} y = ρ.P {x, y} y := by rw [Finset.pair_comm]
      have a1 := key hxy hxy.symm
      have a2 := key hxy.symm hxy
      rw [e2] at a1 a2
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := a1.1 (by linarith); linarith
      · have := a1.2 (by linarith); linarith
      · have := a2.1 (by linarith); linarith
      · have := a2.2 (by linarith); linarith
    intro x y z w
    by_cases hxy : x = y
    · subst hxy
      rw [ρ.binary_self, sub_self]
      by_cases hzw : z = w
      · subst hzw
        rw [ρ.binary_self, sub_self]
        simp
      · rw [ρ.binary_of_ne hzw]
        refine ⟨(half hzw).2.2.1, fun h => ?_⟩
        by_contra hn
        have := (half hzw).2.1 (not_le.1 hn)
        linarith
    · rw [ρ.binary_of_ne hxy]
      by_cases hzw : z = w
      · subst hzw
        rw [ρ.binary_self, sub_self]
        refine ⟨(half hxy).1, fun h => ?_⟩
        by_contra hn
        have := (half hxy).2.2.2 (not_le.1 hn)
        linarith
      · rw [ρ.binary_of_ne hzw]
        refine ⟨(key hxy hzw).1, fun h => ?_⟩
        by_contra hn
        have := (key hzw hxy).2 (not_le.1 hn)
        linarith
  · rintro ⟨v, F, hF⟩
    have ho := (isFechnerian_iff_order v ρ).1 ⟨F, hF⟩
    let l : Finset X → ℝ := fun A => -(∑ z ∈ A, v z) / 2
    have key : ∀ (A B : Finset X) (x y : X), A.card = 2 → B.card = 2 → x ∈ A → y ∈ B →
        (ρ.P B y ≤ ρ.P A x ↔ v y + l B ≤ v x + l A) := by
      have hpair : ∀ (A : Finset X) (x : X), A.card = 2 → x ∈ A → ∃ y, x ≠ y ∧ A = {x, y} := by
        intro A x hA hx
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨b, hab, rfl⟩
        · rw [Finset.mem_singleton.1 hx]
          exact ⟨a, hab.symm, Finset.pair_comm _ _⟩
      intro A B x y hA hB hx hy
      obtain ⟨x', hx', rfl⟩ := hpair A x hA hx
      obtain ⟨y', hy', rfl⟩ := hpair B y hB hy
      rw [← ρ.binary_of_ne hx', ← ρ.binary_of_ne hy', ho]
      simp only [l]
      rw [Finset.sum_pair hx', Finset.sum_pair hy']
      constructor <;> intro h <;> linarith
    intro n x A f g hA hm h0 hk
    by_contra hn
    have h1 : ∀ k, v (x (f k)) + l (A (g k)) ≤ v (x k) + l (A k) := fun k => by
      refine (key _ _ _ _ (hA k) (hA (g k)) (hm k).1 (hm k).2).1 ?_
      by_cases hk0 : k = 0
      · rw [hk0]; exact h0.le
      by_cases hkn : k = Fin.last n
      · rw [hkn]; exact not_lt.1 hn
      exact hk k hk0 hkn
    refine no_cycle_of_weights h1 0 (not_le.1 fun hle => ?_)
    exact absurd ((key _ _ _ _ (hA (g 0)) (hA 0) (hm 0).2 (hm 0).1).2 hle) (not_le.2 h0)

/-! ### APU and ARU are different classes -/

/-- **An additive random utility that is not APU** (Strzalecki, p. 42): the distribution of
Example 3.13 with a train and two buses. -/
theorem claim_3_8_aru_not_apu : ∃ ρ : SCF (Fin 3), HasARU ρ ∧ ¬ HasAPU ρ := by
  obtain ⟨ρ, -, h1, -, h2⟩ := example_3_13
  exact ⟨ρ, h2, claim_3_8_bus_shares h1⟩

/-- Choice probabilities on four alternatives, multiplied by `600`; alternatives `1`, `2`, `3` are
treated symmetrically. -/
def fourWeight (A : Finset (Fin 4)) (x : Fin 4) : ℕ :=
  if x ∈ A then
    if x = 0 then [0, 600, 360, 300, 204].getD A.card 0
    else if 0 ∈ A then [0, 0, 240, 150, 132].getD A.card 0
    else [0, 600, 300, 200].getD A.card 0
  else 0

/-- The multipliers of `fourWeight` for the utility `(10, 0, 0, 0)`. -/
def fourMultiplier (A : Finset (Fin 4)) : ℕ :=
  if 0 ∈ A then [0, 90, 12, 5, 0].getD A.card 0 else [0, 100, 15, 7].getD A.card 0

/-- The stochastic choice function on four alternatives with probabilities `fourWeight / 600`. -/
noncomputable def fourExample : SCF (Fin 4) where
  P A x := (fourWeight A x : ℝ) / 600
  nonneg _ _ := by positivity
  eq_zero A x hx := by simp [fourWeight, hx]
  sum_eq_one A hA := by
    have h : ∀ A : Finset (Fin 4), A.Nonempty → ∑ x ∈ A, fourWeight A x = 600 := by decide +kernel
    rw [← Finset.sum_div, ← Nat.cast_sum, h A hA]
    norm_num

/-- **An additive perturbed utility model that is not ARU** (Strzalecki, p. 42). Its cost is steep.
With `ρ(0, {0, 1}) = 0.6`, `ρ(0, {0, 1, 2}) = ρ(0, {0, 1, 3}) = 0.5` and `ρ(0, X) = 0.34` it
violates Supermodularity. -/
theorem claim_3_8_apu_not_aru : HasSteepAPU fourExample ∧ ¬ HasARU fourExample := by
  have hpos : Positivity fourExample := by
    have h : ∀ A : Finset (Fin 4), ∀ x ∈ A, 0 < fourWeight A x := by decide +kernel
    exact fun A x hx => div_pos (Nat.cast_pos.2 (h A x hx)) (by norm_num)
  constructor
  · refine (claim_3_8_additive _).2 ⟨hpos, fun x => ((if x = 0 then 10 else 0 : ℕ) : ℝ),
      fun A => (fourMultiplier A : ℝ), fun A B x y hx hy => ?_⟩
    have h : ∀ A B : Finset (Fin 4), ∀ x ∈ A, ∀ y ∈ B, (fourWeight B y ≤ fourWeight A x ↔
        (if y = 0 then 10 else 0) + fourMultiplier B ≤
          (if x = 0 then 10 else 0) + fourMultiplier A) := by decide +kernel
    change (fourWeight B y : ℝ) / 600 ≤ (fourWeight A x : ℝ) / 600 ↔ _
    rw [div_le_div_iff_of_pos_right (by norm_num), Nat.cast_le, h A B x hx y hy, ← Nat.cast_add,
      ← Nat.cast_add, Nat.cast_le]
  · intro h
    have h1 := claim_2_3_supermodularity h.hasRU {0, 1, 2} {0, 1, 3} 0 (by decide)
    have h2 : ∀ A : Finset (Fin 4), fourExample.P A 0 = (fourWeight A 0 : ℝ) / 600 := fun _ => rfl
    rw [h2, h2, h2, h2, show fourWeight {0, 1, 2} 0 = 300 by decide,
      show fourWeight {0, 1, 3} 0 = 300 by decide,
      show fourWeight ({0, 1, 2} ∪ {0, 1, 3}) 0 = 204 by decide,
      show fourWeight ({0, 1, 2} ∩ {0, 1, 3}) 0 = 360 by decide] at h1
    norm_num at h1

end Strzalecki.PerturbedUtility
