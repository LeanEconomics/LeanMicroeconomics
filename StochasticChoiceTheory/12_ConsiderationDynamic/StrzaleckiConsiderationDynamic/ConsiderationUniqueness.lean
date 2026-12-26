/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiConsiderationDynamic.ConsiderationRelations

/-!
# Independent, constant and Luce consideration: characterisation and uniqueness

Strzalecki, *Stochastic Choice Theory*, Section 11.2 (p. 153): Proposition 11.8 (independent
consideration is the same as constant and Luce consideration), the version of Kovach and Suleymanov
for a given random consideration set, Proposition 11.9 (uniqueness) and the remark on smaller
domains.

* The utility is deterministic and ranks the status quo last, `v o < v x` for `x ≠ o`. The book says
  so in Proposition 11.9 but not in Proposition 11.8.
* Uniqueness results are stated for two stochastic choice functions `ρ` and `ρ'` that agree on some
  menus; this contains the uniqueness for one `ρ` and shows which menus are needed.
* Proposition 11.8 needs `0 < γ x < 1` for `x ≠ o`: with `γ x = 1` there is no Luce representation
  (`proposition_11_8_one_false`). Proposition 11.9 (i) needs `0 < γ x` for the utility
  (`proposition_11_9_i_zero_false`); the probabilities `γ` are always unique.
* Proposition 11.9 (ii) is false as printed: the ranking of `x` and `y` is not determined if they
  are never considered together (`proposition_11_9_ii_printed_false`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory Strzalecki.RandomUtility

universe u

variable {X : Type u} [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω] {Ψ : Type*}
  [MeasurableSpace Ψ]

/-! ### Tools -/

/-- A deterministic utility ranks the status quo last. -/
def RanksLast (o : X) (v : X → ℝ) : Prop := ∀ x, x ≠ o → v o < v x

/-- **Inversion of sums over subsets**: two set functions are equal on the sets that contain `o`
if their sums over subsets are equal. -/
theorem eq_of_luceTotal_eq {o : X} {f g : Finset X → ℝ} {A : Finset X}
    (h : ∀ D, o ∈ D → D ⊆ A → luceTotal o f D = luceTotal o g D) :
    ∀ C, o ∈ C → C ⊆ A → f C = g C := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hC hCA
    have h1 := h C hC hCA
    have hmem : C ∈ C.powerset.filter (o ∈ ·) :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset_self C, hC⟩
    rw [luceTotal, luceTotal, ← Finset.add_sum_erase _ _ hmem,
      ← Finset.add_sum_erase _ _ hmem] at h1
    have h2 : ∑ D ∈ (C.powerset.filter (o ∈ ·)).erase C, f D =
        ∑ D ∈ (C.powerset.filter (o ∈ ·)).erase C, g D := by
      refine Finset.sum_congr rfl fun D hD => ?_
      obtain ⟨hne, hD⟩ := Finset.mem_erase.1 hD
      obtain ⟨hDC, hoD⟩ := Finset.mem_filter.1 hD
      have hDC' := Finset.mem_powerset.1 hDC
      exact ih D (Finset.ssubset_iff_subset_ne.2 ⟨hDC', hne⟩) hoD (hDC'.trans hCA)
    linarith

/-- The probability of being chosen, for an alternative that is ranked above the status quo, on the
menu `{o, x}`: it is the probability of being considered. -/
theorem RCRep.pair {o x : X} (hx : x ≠ o) {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v) :
    ρ.P {o, x} x = 1 - considerationLaw P Γ {o, x} {o} := by
  have h1 := ρ.pair_add hx.symm
  rw [h.default hv (Finset.mem_insert_self o _)] at h1
  linarith

/-- `{o, x} \ {o} = {x}`. -/
theorem pair_sdiff_default {o x : X} (hx : x ≠ o) : ({o, x} : Finset X) \ {o} = {x} := by
  rw [Finset.insert_sdiff_of_mem _ (Finset.mem_singleton_self o)]
  exact Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_singleton.2 hx)

omit [DecidableEq X] in
/-- The probability of an event about the consideration set, split according to a second one. -/
theorem IsRandomConsideration.real_split
    {𝒜 : Set (Finset X)} {P : Measure Ω} {Γ : Ω → Finset X → Finset X}
    (h : IsRandomConsideration 𝒜 P Γ) {A : Finset X} (hA : A ∈ 𝒜) (q r : Finset X → Prop) :
    P.real {ω | q (Γ ω A) ∧ r (Γ ω A)} + P.real {ω | q (Γ ω A) ∧ ¬ r (Γ ω A)} =
      P.real {ω | q (Γ ω A)} := by
  classical
  rw [h.real_setOf hA q, h.real_setOf hA fun C => q C ∧ r C,
    h.real_setOf hA fun C => q C ∧ ¬ r C]
  have h1 := Finset.sum_filter_add_sum_filter_not (A.powerset.filter q) r (considerationLaw P Γ A)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  convert h1

/-- Choice from a menu `{o, x, y}`: `x` is chosen if it is considered and `y` is not considered or
not better. -/
theorem RCRep.triple {o x y : X} (hx : x ≠ o) {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} {v : X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v) :
    (v y ≤ v x → ρ.P {o, x, y} x = P.real {ω | x ∈ Γ ω {o, x, y}}) ∧
      (v x < v y → ρ.P {o, x, y} x = P.real {ω | x ∈ Γ ω {o, x, y} ∧ y ∉ Γ ω {o, x, y}}) := by
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have hae := h.consideration.subset _ (mem_defaultMenus.2 hA)
  have hxA : x ∈ ({o, x, y} : Finset X) := by simp
  constructor
  · intro hyx
    rw [h.prob_eq _ hA x hxA]
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    refine propext ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun z hz => ?_⟩⟩
    have h2 := hω hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    · exact (hv x hx).le
    · exact le_rfl
    · exact hyx
  · intro hxy
    rw [h.prob_eq _ hA x hxA]
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    refine propext ⟨fun h1 => ⟨h1.1, fun h2 => absurd hxy (not_lt.2 (h1.2 y h2))⟩, fun h1 =>
      ⟨h1.1, fun z hz => ?_⟩⟩
    have h2 := hω hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    · exact (hv x hx).le
    · exact le_rfl
    · exact absurd hz h1.2

/-- **Comparing two representations on a menu `{o, x, y}`.** If in both representations `x` is
considered with probabilities `p` and `p'`, and the choice probabilities of `x` are the same, then
`v x < v y` and `v' y ≤ v' x` are only possible if the probability that both are considered in the
first representation is `p - p'`. -/
theorem RCRep.compare {o x y : X} (hx : x ≠ o) {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {ρ ρ' : SCF X}
    (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ') (hv' : RanksLast o v')
    (heq : ρ.P {o, x, y} x = ρ'.P {o, x, y} x) (h1 : v x < v y) (h2 : v' y ≤ v' x) :
    P.real {ω | {x, y} ⊆ Γ ω {o, x, y}} =
      P.real {ω | x ∈ Γ ω {o, x, y}} - Q.real {ω | x ∈ Δ ω {o, x, y}} := by
  have := h.consideration.isProb
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  rw [(h.triple hx hv).2 h1, (h'.triple hx hv').1 h2] at heq
  have h3 := h.consideration.real_split (mem_defaultMenus.2 hA) (fun C => x ∈ C) fun C => y ∈ C
  have h4 : {ω | {x, y} ⊆ Γ ω {o, x, y}} =
      {ω | x ∈ Γ ω {o, x, y} ∧ y ∈ Γ ω {o, x, y}} := by
    ext ω
    simp [Finset.insert_subset_iff]
  rw [heq] at h3
  rw [h4]
  linarith

omit [DecidableEq X] in
/-- If the ranking of `x` and `y` cannot be reversed in either direction, two utilities agree on
it. -/
theorem lt_iff_of_no_reversal {v v' : X → ℝ} {x y : X}
    (h1 : ¬ (v x < v y ∧ v' y ≤ v' x)) (h2 : ¬ (v' x < v' y ∧ v y ≤ v x)) :
    v x < v y ↔ v' x < v' y :=
  ⟨fun h => not_le.1 fun h3 => h1 ⟨h, h3⟩, fun h => not_le.1 fun h3 => h2 ⟨h, h3⟩⟩

omit [DecidableEq X] in
/-- Two utilities that rank the status quo last agree on all comparisons if they agree on the
comparisons between different alternatives other than `o`. -/
theorem ordinal_of_pairs {o : X} {v v' : X → ℝ} (hv : RanksLast o v) (hv' : RanksLast o v')
    (h : ∀ x y, x ≠ o → y ≠ o → x ≠ y → (v x < v y ↔ v' x < v' y)) (x y : X) :
    v x < v y ↔ v' x < v' y := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
    simp
  by_cases hx : x = o
  · rw [hx]
    have hy : y ≠ o := fun hy => hxy (hx.trans hy.symm)
    exact ⟨fun _ => hv' y hy, fun _ => hv y hy⟩
  by_cases hy : y = o
  · rw [hy]
    exact ⟨fun h1 => absurd h1 (hv x hx).asymm, fun h1 => absurd h1 (hv' x hx).asymm⟩
  exact h x y hx hy hxy

/-! ### Proposition 11.9 (i): independent consideration -/

/-- **Proposition 11.9 (i)** (Strzalecki, p. 153), with the menus that are needed. Let `ρ` and `ρ'`
have independent random consideration representations with deterministic utilities that rank `o`
last. If they agree on the menus `{o, x}`, then `γ = γ'`. If they also agree on the menus
`{o, x, y}` and all `γ x` are positive, then the utilities are ordinally the same. -/
theorem proposition_11_9_i_domain {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {γ γ' : X → ℝ}
    {ρ ρ' : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (hγ : IsAttention o γ) (hm : IndependentLaw o γ (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ') (hv' : RanksLast o v')
    (hγ' : IsAttention o γ') (hm' : IndependentLaw o γ' (considerationLaw Q Δ))
    (h2 : ∀ x, x ≠ o → ρ.P {o, x} x = ρ'.P {o, x} x) :
    γ = γ' ∧ ((∀ x, 0 < γ x) → (∀ x y, x ≠ o → y ≠ o → x ≠ y →
      ρ.P {o, x, y} x = ρ'.P {o, x, y} x) → ∀ x y, v x < v y ↔ v' x < v' y) := by
  have hγγ : γ = γ' := by
    funext x
    by_cases hx : x = o
    · rw [hx, hγ.default, hγ'.default]
    · have h3 := h2 x hx
      have ho : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
      rw [h.pair hx hv, h'.pair hx hv', claim_11_2_only_default hγ hm ho,
        claim_11_2_only_default hγ' hm' ho, pair_sdiff_default hx, Finset.prod_singleton,
        Finset.prod_singleton] at h3
      linarith
  refine ⟨hγγ, fun hpos h3 => ordinal_of_pairs hv hv' fun x y hx hy hxy => ?_⟩
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have hxA : ({x} : Finset X) ⊆ {o, x, y} := by simp
  have hxyA : ({x, y} : Finset X) ⊆ {o, x, y} := Finset.subset_insert o _
  have e1 : P.real {ω | x ∈ Γ ω {o, x, y}} = γ x := by
    have h4 := claim_11_2_independent h.consideration hγ hm hA hxA
    rw [Finset.prod_singleton] at h4
    rw [← h4]
    congr 1
    ext ω
    simp
  have e2 : Q.real {ω | x ∈ Δ ω {o, x, y}} = γ x := by
    have h4 := claim_11_2_independent h'.consideration hγ' hm' hA hxA
    rw [Finset.prod_singleton] at h4
    rw [hγγ, ← h4]
    congr 1
    ext ω
    simp
  have e3 : P.real {ω | {x, y} ⊆ Γ ω {o, x, y}} = γ x * γ y := by
    rw [claim_11_2_independent h.consideration hγ hm hA hxyA, Finset.prod_pair hxy]
  have e4 : Q.real {ω | {x, y} ⊆ Δ ω {o, x, y}} = γ x * γ y := by
    rw [claim_11_2_independent h'.consideration hγ' hm' hA hxyA, Finset.prod_pair hxy, hγγ]
  have hp : 0 < γ x * γ y := mul_pos (hpos x) (hpos y)
  refine lt_iff_of_no_reversal ?_ ?_
  · rintro ⟨h4, h5⟩
    have h6 := h.compare hx hv h' hv' (h3 x y hx hy hxy) h4 h5
    rw [e1, e2, e3, sub_self] at h6
    exact hp.ne' h6
  · rintro ⟨h4, h5⟩
    have h6 := h'.compare hx hv' h hv (h3 x y hx hy hxy).symm h4 h5
    rw [e1, e2, e4, sub_self] at h6
    exact hp.ne' h6

/-- **Proposition 11.9 (i)** (Strzalecki, p. 153): if `ρ` has an independent random consideration
representation with a deterministic utility that ranks `o` last, then the probabilities `γ` are
unique; if they are all positive, the utility is ordinally unique. The value `γ x = 1` is
allowed. -/
theorem proposition_11_9_i {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {γ γ' : X → ℝ}
    {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (hγ : IsAttention o γ) (hm : IndependentLaw o γ (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ) (hv' : RanksLast o v')
    (hγ' : IsAttention o γ') (hm' : IndependentLaw o γ' (considerationLaw Q Δ)) :
    γ = γ' ∧ ((∀ x, 0 < γ x) → ∀ x y, v x < v y ↔ v' x < v' y) := by
  obtain ⟨h1, h2⟩ := proposition_11_9_i_domain h hv hγ hm h' hv' hγ' hm' fun _ _ => rfl
  exact ⟨h1, fun h3 => h2 h3 fun _ _ _ _ _ => rfl⟩

/-- **Proposition 11.9 (i) needs `γ x > 0`**: if nothing but the status quo is ever considered, then
every utility that ranks the status quo last represents `ρ`. -/
theorem proposition_11_9_i_zero_false : ∃ (ρ : SCF (Fin 3)) (v v' : Fin 3 → ℝ) (γ : Fin 3 → ℝ),
    RanksLast 0 v ∧ RanksLast 0 v' ∧ IsAttention 0 γ ∧ (v 1 < v 2 ∧ v' 2 < v' 1) ∧
      ∀ w ∈ ({v, v'} : Set (Fin 3 → ℝ)), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Γ : Ω → Finset (Fin 3) → Finset (Fin 3)), RCRep (defaultMenus 0) P Γ (fun _ => w) ρ ∧
          IndependentLaw 0 γ (considerationLaw P Γ) := by
  let γ : Fin 3 → ℝ := ![1, 0, 0]
  have hγ : IsAttention 0 γ := by
    refine ⟨fun x => ?_, fun x => ?_, rfl⟩ <;> fin_cases x <;> simp [γ]
  obtain ⟨Ω, m, P, B, h1, h2⟩ := exists_independent_set hγ
  have hinj : Function.Injective (![0, 1, 2] : Fin 3 → ℝ) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ => ![0, 1, 2]) measurable_const fun _ => hinj
  have hlast : RanksLast 0 (![0, 1, 2] : Fin 3 → ℝ) := by
    intro x hx
    fin_cases x <;> simp at hx ⊢
  have hlast' : RanksLast 0 (![0, 2, 1] : Fin 3 → ℝ) := by
    intro x hx
    fin_cases x <;> simp at hx ⊢
  have hinj' : Function.Injective (![0, 2, 1] : Fin 3 → ℝ) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  obtain ⟨ρ', hρ'⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ => ![0, 2, 1]) measurable_const fun _ => hinj'
  refine ⟨ρ, ![0, 1, 2], ![0, 2, 1], γ, hlast, hlast', hγ, by simp, ?_⟩
  have hone : ∀ A : Finset (Fin 3), 0 ∈ A → ρ.P A 0 = 1 ∧ ρ'.P A 0 = 1 := by
    intro A hA
    rw [hρ.default hlast hA, hρ'.default hlast' hA, claim_11_2_only_default hγ h2 hA, and_self]
    refine Finset.prod_eq_one fun x hx => ?_
    have hx0 : x ≠ 0 := fun h => (Finset.mem_sdiff.1 hx).2 (Finset.mem_singleton.2 h)
    fin_cases x <;> simp [γ] at hx0 ⊢
  have hzero : ∀ (τ : SCF (Fin 3)) (A : Finset (Fin 3)), 0 ∈ A → τ.P A 0 = 1 → ∀ x ∈ A, x ≠ 0 →
      τ.P A x = 0 := by
    intro τ A hA h3 x hx hne
    have h4 := τ.sum_eq_one A ⟨0, hA⟩
    rw [← Finset.add_sum_erase A _ hA, h3] at h4
    have h5 : ∑ x ∈ A.erase 0, τ.P A x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => τ.nonneg A y).1 h5 x
      (Finset.mem_erase.2 ⟨hne, hx⟩)
  have heq : ∀ A : Finset (Fin 3), 0 ∈ A → ∀ x ∈ A, ρ.P A x = ρ'.P A x := by
    intro A hA x hx
    by_cases hx0 : x = 0
    · rw [hx0, (hone A hA).1, (hone A hA).2]
    · rw [hzero ρ A hA (hone A hA).1 x hx hx0, hzero ρ' A hA (hone A hA).2 x hx hx0]
  intro w hw
  rcases hw with rfl | rfl
  · exact ⟨Ω, m, P, _, hρ, h2⟩
  · exact ⟨Ω, m, P, _, ⟨hρ'.consideration, hρ'.measurable, fun A hA x hx =>
      (heq A hA x hx).trans (hρ'.prob_eq A hA x hx)⟩, h2⟩

/-! ### Proposition 11.9 (ii): constant consideration -/

/-- For a constant random consideration set, the probability that everything considered in `A`
belongs to `D` is the probability that only `o` is considered in `{o} ∪ (A \ D)`. -/
theorem luceTotal_trace {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) {A D : Finset X}
    (hA : o ∈ A) (hD : o ∈ D) (hDA : D ⊆ A) :
    luceTotal o (considerationLaw P (fun ω => traceMenu (B ω)) A) D =
      considerationLaw P (fun ω => traceMenu (B ω)) (insert o (A \ D)) {o} := by
  have h1 := h.real_setOf hA fun C => C ⊆ D
  have h2 : luceTotal o (considerationLaw P (fun ω => traceMenu (B ω)) A) D =
      P.real {ω | traceMenu (B ω) A ⊆ D} := by
    rw [h1, luceTotal]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
      exact ⟨hC.1.trans hDA, hC.1⟩
    · intro C hC
      refine h.law_eq_zero hA fun hoC => ?_
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hC
      exact hC.2 ⟨hC.1.2, hoC⟩
  rw [h2, considerationLaw]
  congr 1
  ext ω
  have hoE := default_mem_of_trace h ω
  simp only [Set.mem_ofPred_eq, Finset.subset_iff, Finset.ext_iff, mem_traceMenu,
    Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro h3 x
    refine ⟨fun h4 => ?_, fun h4 => ⟨Or.inl h4, h4 ▸ hoE⟩⟩
    rcases h4 with ⟨h4 | h4, h5⟩
    · exact h4
    · exact absurd (h3 ⟨h4.1, h5⟩) h4.2
  · intro h3 x hx
    by_contra hxD
    have h4 := (h3 x).1 ⟨Or.inr ⟨hx.1, hxD⟩, hx.2⟩
    exact hxD (h4 ▸ hD)

omit [DecidableEq X] in
/-- **Proposition 11.9 (ii), the distribution of the random set** (Strzalecki, p. 153; the book
writes `C` for `B`). If two stochastic choice functions with constant random consideration
representations, with deterministic utilities that rank `o` last, agree on the menus `D ⊆ A` that
contain `o` (it is enough that they agree on the probability of `o`), then the sets `B ∩ A` have the
same distribution. The set `X` is arbitrary and `B` may be infinite. -/
theorem proposition_11_9_ii_domain {o : X} {P : Measure Ω} {Q : Measure Ψ} {B : Ω → Set X}
    {B' : Ψ → Set X} {v v' : X → ℝ} {ρ ρ' : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q (fun ω => traceMenu (B' ω)) (fun _ => v') ρ')
    (hv' : RanksLast o v') {A : Finset X} (hA : o ∈ A)
    (heq : ∀ D ⊆ A, o ∈ D → ρ.P D o = ρ'.P D o) (C : Finset X) :
    P.real {ω | traceMenu (B ω) A = C} = Q.real {ω | traceMenu (B' ω) A = C} := by
  classical
  have h1 : ∀ D, o ∈ D → D ⊆ A →
      luceTotal o (considerationLaw P (fun ω => traceMenu (B ω)) A) D =
        luceTotal o (considerationLaw Q (fun ω => traceMenu (B' ω)) A) D := by
    intro D hD hDA
    have hoE : o ∈ insert o (A \ D) := Finset.mem_insert_self o _
    rw [luceTotal_trace h.consideration hA hD hDA, luceTotal_trace h'.consideration hA hD hDA,
      ← h.default hv hoE, ← h'.default hv' hoE]
    exact heq _ (Finset.insert_subset hA Finset.sdiff_subset) hoE
  by_cases hC : o ∈ C
  · by_cases hCA : C ⊆ A
    · exact eq_of_luceTotal_eq h1 C hC hCA
    · exact (h.consideration.law_eq_zero_of_not_subset hA hCA).trans
        (h'.consideration.law_eq_zero_of_not_subset hA hCA).symm
  · exact (h.consideration.law_eq_zero hA hC).trans (h'.consideration.law_eq_zero hA hC).symm

omit [DecidableEq X] in
/-- **Proposition 11.9 (ii), corrected** (Strzalecki, p. 153). If `ρ` has two constant random
consideration representations with deterministic utilities that rank `o` last, then the random sets
have the same distribution on every menu. The two utilities agree on every pair `x, y` that is
considered together with positive probability; if this is true for all pairs, then the utility is
ordinally unique. -/
theorem proposition_11_9_ii {o : X} {P : Measure Ω} {Q : Measure Ψ} {B : Ω → Set X}
    {B' : Ψ → Set X} {v v' : X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q (fun ω => traceMenu (B' ω)) (fun _ => v') ρ)
    (hv' : RanksLast o v') :
    (∀ A : Finset X, o ∈ A → ∀ C : Finset X,
      P.real {ω | traceMenu (B ω) A = C} = Q.real {ω | traceMenu (B' ω) A = C}) ∧
    (∀ x y, x ≠ o → y ≠ o → x ≠ y → 0 < P.real {ω | x ∈ B ω ∧ y ∈ B ω} →
      (v x < v y ↔ v' x < v' y)) ∧
    ((∀ x y, x ≠ o → y ≠ o → x ≠ y → 0 < P.real {ω | x ∈ B ω ∧ y ∈ B ω}) →
      ∀ x y, v x < v y ↔ v' x < v' y) := by
  classical
  have hlaw : ∀ A : Finset X, o ∈ A → ∀ C : Finset X,
      P.real {ω | traceMenu (B ω) A = C} = Q.real {ω | traceMenu (B' ω) A = C} := fun A hA C =>
    proposition_11_9_ii_domain h hv h' hv' hA (fun _ _ _ => rfl) C
  have hpair : ∀ x y, x ≠ o → y ≠ o → x ≠ y → 0 < P.real {ω | x ∈ B ω ∧ y ∈ B ω} →
      (v x < v y ↔ v' x < v' y) := by
    intro x y hx hy hxy hpos
    have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
    have heq : ∀ q : Finset X → Prop, P.real {ω | q (traceMenu (B ω) {o, x, y})} =
        Q.real {ω | q (traceMenu (B' ω) {o, x, y})} := by
      intro q
      rw [h.consideration.real_setOf hA q, h'.consideration.real_setOf hA q]
      exact Finset.sum_congr rfl fun C _ => hlaw _ hA C
    have e1 := heq fun C => x ∈ C
    have e2 := heq fun C => {x, y} ⊆ C
    have e3 : 0 < P.real {ω | {x, y} ⊆ traceMenu (B ω) {o, x, y}} := by
      refine hpos.trans_eq (congrArg _ ?_)
      ext ω
      simp [Finset.insert_subset_iff, mem_traceMenu]
    refine lt_iff_of_no_reversal ?_ ?_
    · rintro ⟨h4, h5⟩
      have h6 := h.compare hx hv h' hv' rfl h4 h5
      rw [e1, sub_self] at h6
      exact e3.ne' h6
    · rintro ⟨h4, h5⟩
      have h6 := h'.compare hx hv' h hv rfl h4 h5
      rw [e1, sub_self, ← e2] at h6
      exact e3.ne' h6
  exact ⟨hlaw, hpair, fun hall => ordinal_of_pairs hv hv' fun x y hx hy hxy =>
    hpair x y hx hy hxy (hall x y hx hy hxy)⟩

omit [DecidableEq X] in
/-- **Proposition 11.9 (ii) for a finite set `X`**: the distribution of the random set itself is
unique. -/
theorem proposition_11_9_ii_finite [Finite X] {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {B : Ω → Set X} {B' : Ψ → Set X} {v v' : X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q (fun ω => traceMenu (B' ω)) (fun _ => v') ρ)
    (hv' : RanksLast o v') (C : Set X) : P.real {ω | B ω = C} = Q.real {ω | B' ω = C} := by
  classical
  have := Fintype.ofFinite X
  have h1 := (proposition_11_9_ii h hv h' hv').1 Finset.univ (Finset.mem_univ o)
    C.toFinite.toFinset
  have h2 : ∀ E : Set X, traceMenu E Finset.univ = C.toFinite.toFinset ↔ E = C := by
    intro E
    simp [Finset.ext_iff, Set.ext_iff, mem_traceMenu]
  simpa only [h2] using h1

/-- The random set in the counterexample to Proposition 11.9 (ii): `{o, x}` or `{o, y}`. -/
def exclusiveSet (b : Bool) : Set (Fin 3) := if b then {0, 1} else {0, 2}

/-- **Proposition 11.9 (ii) is false as printed**: let the random set be `{o, x}` or `{o, y}`, each
with probability `1/2`. Then `x` and `y` are never considered together, and the utilities with
`x ≻ y ≻ o` and `y ≻ x ≻ o` represent the same `ρ`. -/
theorem proposition_11_9_ii_printed_false : ∃ (ρ : SCF (Fin 3)) (v v' : Fin 3 → ℝ)
    (P : Measure Bool), RanksLast 0 v ∧ RanksLast 0 v' ∧
      RCRep (defaultMenus 0) P (fun ω => traceMenu (exclusiveSet ω)) (fun _ => v) ρ ∧
      RCRep (defaultMenus 0) P (fun ω => traceMenu (exclusiveSet ω)) (fun _ => v') ρ ∧
      v 1 < v 2 ∧ v' 2 < v' 1 ∧ P.real {true} = 1 / 2 ∧ P.real {false} = 1 / 2 := by
  have h0 : ∀ _ : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hP := isProbabilityMeasure_finiteLaw h0 (by norm_num)
  have h1 : IsRandomConsideration (defaultMenus (0 : Fin 3)) (finiteLaw fun _ : Bool => 1 / 2)
      fun ω => traceMenu (exclusiveSet ω) := by
    refine isRandomConsideration_trace (fun _ => MeasurableSet.of_discrete) fun ω => ?_
    cases ω <;> simp [exclusiveSet]
  have hinj : Function.Injective (![0, 1, 2] : Fin 3 → ℝ) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ => ![0, 1, 2]) measurable_const fun _ => hinj
  refine ⟨ρ, ![0, 1, 2], ![0, 2, 1], _, ?_, ?_, hρ, ⟨h1, measurable_const, fun A hA x hx => ?_⟩,
    by simp, by simp, ?_, ?_⟩
  · intro x hx
    fin_cases x <;> simp at hx ⊢
  · intro x hx
    fin_cases x <;> simp at hx ⊢
  · rw [hρ.prob_eq A hA x hx]
    congr 1
    ext ω
    refine and_congr_right fun hxB => ?_
    have h2 := (mem_traceMenu.1 hxB).2
    refine forall_congr' fun y => imp_congr_right fun hy => ?_
    have h3 := (mem_traceMenu.1 hy).2
    cases ω <;> fin_cases x <;> fin_cases y <;> simp [exclusiveSet] at h2 h3 ⊢ <;> norm_num
  · have h2 := finiteLaw_real_setOf h0 (· = true)
    rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at h2
    exact h2
  · have h2 := finiteLaw_real_setOf h0 (· = false)
    rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at h2
    exact h2

/-! ### Proposition 11.9 (iii): Luce consideration -/

/-- Under the Luce formula an event has probability `∑ α_C / ∑ α_C`, the sum in the numerator over
the sets `C ∋ o` in the event. -/
theorem LuceLaw.real_setOf {o : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X}
    {α : Finset X → ℝ} (h : IsRandomConsideration (defaultMenus o) P Γ)
    (hα : LuceLaw o α (considerationLaw P Γ)) {A : Finset X} (hA : o ∈ A) (q : Finset X → Prop)
    [DecidablePred q] : P.real {ω | q (Γ ω A)} =
      (∑ C ∈ A.powerset with o ∈ C ∧ q C, α C) / luceTotal o α A := by
  classical
  rw [h.real_setOf hA q, Finset.sum_div]
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter] at hC ⊢
    exact ⟨hC.1, hC.2.2⟩
  · intro C hC
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hC
    exact h.law_eq_zero hA fun hoC => hC.2 ⟨hC.1.1, hoC, hC.1.2⟩
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    exact (hα.2 A hA C hC.2.1 hC.1).symm

/-- With a Luce random consideration set and a utility that ranks `o` last, the probability of `o`
is `α_{o} / ∑_{C ⊆ A} α_C`. -/
theorem LuceLaw.default {o : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} {α : Finset X → ℝ} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hv : RanksLast o v) (hα : LuceLaw o α (considerationLaw P Γ)) {A : Finset X} (hA : o ∈ A) :
    ρ.P A o = α {o} / luceTotal o α A := by
  rw [h.default hv hA, hα.2 A hA {o} (Finset.mem_singleton_self o)
    (Finset.singleton_subset_iff.2 hA)]

/-- **Proposition 11.9 (iii)** (Strzalecki, p. 153), with the menus that are needed. Let `𝒟` be a
collection of menus that contain `o`, closed under inclusion among such menus. If `ρ` and `ρ'` have
Luce random consideration representations with deterministic utilities that rank `o` last and agree
on `𝒟`, then `α` and `α'` are proportional on `𝒟`. If `𝒟` contains all menus `{o, x, y}`, then the
utilities are ordinally the same. -/
theorem proposition_11_9_iii_domain {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ}
    {α α' : Finset X → ℝ} {ρ ρ' : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hv : RanksLast o v) (hα : LuceLaw o α (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ') (hv' : RanksLast o v')
    (hα' : LuceLaw o α' (considerationLaw Q Δ)) {𝒟 : Set (Finset X)}
    (hclosed : ∀ A ∈ 𝒟, ∀ C ⊆ A, o ∈ C → C ∈ 𝒟)
    (heq : ∀ A ∈ 𝒟, o ∈ A → ∀ x ∈ A, ρ.P A x = ρ'.P A x) :
    (∀ C ∈ 𝒟, o ∈ C → α' C = α' {o} / α {o} * α C) ∧
      ((∀ x y, {o, x, y} ∈ 𝒟) → ∀ x y, v x < v y ↔ v' x < v' y) := by
  have ho : o ∈ ({o} : Finset X) := Finset.mem_singleton_self o
  have a0 := hα.1 {o} ho
  have a0' := hα'.1 {o} ho
  have hT : ∀ A ∈ 𝒟, o ∈ A → luceTotal o α' A = α' {o} / α {o} * luceTotal o α A := by
    intro A hA hoA
    have h1 := heq A hA hoA o hoA
    rw [LuceLaw.default h hv hα hoA, LuceLaw.default h' hv' hα' hoA] at h1
    have h2 := luceTotal_pos hα.1 hoA
    have h3 := luceTotal_pos hα'.1 hoA
    field_simp at h1 ⊢
    linarith
  have hprop : ∀ C ∈ 𝒟, o ∈ C → α' C = α' {o} / α {o} * α C := by
    intro C hC hoC
    refine eq_of_luceTotal_eq (o := o) (f := α') (g := fun D => α' {o} / α {o} * α D)
      (A := C) (fun D hoD hDC => ?_) C hoC subset_rfl
    rw [hT D (hclosed C hC D hDC hoD) hoD]
    simp only [luceTotal, Finset.mul_sum]
  refine ⟨hprop, fun htriple => ordinal_of_pairs hv hv' fun x y hx hy hxy => ?_⟩
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have hAD := htriple x y
  have hc : 0 < α' {o} / α {o} := div_pos a0' a0
  have hreal : ∀ q : Finset X → Prop, P.real {ω | q (Γ ω {o, x, y})} =
      Q.real {ω | q (Δ ω {o, x, y})} := by
    classical
    intro q
    rw [LuceLaw.real_setOf h.consideration hα hA q, LuceLaw.real_setOf h'.consideration hα' hA q,
      hT _ hAD hA]
    have h1 : ∑ C ∈ ({o, x, y} : Finset X).powerset with o ∈ C ∧ q C, α' C =
        α' {o} / α {o} * ∑ C ∈ ({o, x, y} : Finset X).powerset with o ∈ C ∧ q C, α C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hC
      exact hprop C (hclosed _ hAD C hC.1 hC.2.1) hC.2.1
    rw [h1, mul_div_mul_left _ _ hc.ne']
  have hpos : 0 < P.real {ω | {x, y} ⊆ Γ ω {o, x, y}} := by
    classical
    rw [LuceLaw.real_setOf h.consideration hα hA fun C => {x, y} ⊆ C]
    refine div_pos (Finset.sum_pos (fun C hC => ?_) ⟨{o, x, y}, ?_⟩) (luceTotal_pos hα.1 hA)
    · simp only [Finset.mem_filter] at hC
      exact hα.1 C hC.2.1
    · simp only [Finset.mem_filter]
      exact ⟨Finset.mem_powerset_self _, hA, Finset.subset_insert o _⟩
  have hxA : x ∈ ({o, x, y} : Finset X) := by simp
  refine lt_iff_of_no_reversal ?_ ?_
  · rintro ⟨h4, h5⟩
    have h6 := h.compare hx hv h' hv' (heq _ hAD hA x hxA) h4 h5
    rw [hreal fun C => x ∈ C, sub_self] at h6
    exact hpos.ne' h6
  · rintro ⟨h4, h5⟩
    have h6 := h'.compare hx hv' h hv (heq _ hAD hA x hxA).symm h4 h5
    rw [hreal fun C => x ∈ C, sub_self, ← hreal fun C => {x, y} ⊆ C] at h6
    exact hpos.ne' h6

/-- **Proposition 11.9 (iii)** (Strzalecki, p. 153): if `ρ` has a Luce random consideration
representation with a deterministic utility that ranks `o` last, then the utility is ordinally
unique, and the weights `α` are unique up to a common factor. -/
theorem proposition_11_9_iii {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ}
    {α α' : Finset X → ℝ} {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hv : RanksLast o v) (hα : LuceLaw o α (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ) (hv' : RanksLast o v')
    (hα' : LuceLaw o α' (considerationLaw Q Δ)) :
    (∀ x y, v x < v y ↔ v' x < v' y) ∧ ∃ c > 0, ∀ C, o ∈ C → α' C = c * α C := by
  have h1 := proposition_11_9_iii_domain h hv hα h' hv' hα' (𝒟 := Set.univ)
    (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ => rfl
  exact ⟨h1.2 fun _ _ => trivial, _, div_pos (hα'.1 _ (Finset.mem_singleton_self o))
    (hα.1 _ (Finset.mem_singleton_self o)), fun C hC => h1.1 C trivial hC⟩

/-- Luce random consideration representations exist for all positive weights and all one-to-one
utilities. -/
theorem exists_lrc {o : X} {α : Finset X → ℝ} (hα : ∀ C, o ∈ C → 0 < α C) {v : X → ℝ}
    (hv : Function.Injective v) : ∃ (ρ : SCF X) (Ω : Type u) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (Γ : Ω → Finset X → Finset X), RCRep (defaultMenus o) P Γ (fun _ => v) ρ ∧
        LuceLaw o α (considerationLaw P Γ) := by
  obtain ⟨Ω, m, P, Γ, h1, h2⟩ := exists_consideration (𝒜 := defaultMenus o)
    (fun A C => if o ∈ C then α C / luceTotal o α A else 0) (fun A hA C => by
      split_ifs with hC
      · exact (div_pos (hα C hC) (luceTotal_pos hα hA)).le
      · exact le_rfl) (fun A hA => claim_11_2_lrc_distribution hα hA)
    fun A _ C hC => ite_eq_right hC
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨o, hA⟩) h1 (U := fun _ => v)
    measurable_const fun _ => hv
  refine ⟨ρ, Ω, m, P, Γ, hρ, hα, fun A hA C hC hCA => ?_⟩
  rw [h2 A hA C (Finset.mem_powerset.2 hCA), ite_eq_left hC]

/-- **On a smaller domain only the weights of the menus in the domain are unique** (Strzalecki,
p. 153, on part (iii)): the weights of other sets do not influence the choices on a domain that is
closed under inclusion. For `𝒟` the menus with at most three elements, and four alternatives, the
weight of the whole set is not determined. -/
theorem claim_11_2_domain_weights {o : X} {P : Measure Ω} {Q : Measure Ψ}
    {Γ : Ω → Finset X → Finset X} {Δ : Ψ → Finset X → Finset X} {v : X → ℝ}
    {α α' : Finset X → ℝ} {ρ ρ' : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ)
    (hα : LuceLaw o α (considerationLaw P Γ))
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v) ρ')
    (hα' : LuceLaw o α' (considerationLaw Q Δ)) {A : Finset X} (hA : o ∈ A)
    (heq : ∀ C ⊆ A, o ∈ C → α C = α' C) : ∀ x ∈ A, ρ.P A x = ρ'.P A x := by
  classical
  intro x hx
  have hT : luceTotal o α A = luceTotal o α' A := by
    refine Finset.sum_congr rfl fun C hC => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    exact heq C hC.1 hC.2
  rw [h.det hA hx, h'.det hA hx]
  refine Finset.sum_congr rfl fun C hC => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hC
  by_cases hoC : o ∈ C
  · rw [hα.2 A hA C hoC hC.1, hα'.2 A hA C hoC hC.1, heq C hC.1 hoC, hT]
  · rw [h.consideration.law_eq_zero hA hoC, h'.consideration.law_eq_zero hA hoC]

/-! ### Proposition 11.8 -/

/-- The weights of a Luce form for independent consideration: `∏_{x ∈ C \ {o}} γ x / (1 - γ x)`. -/
noncomputable def oddsWeights (o : X) (γ : X → ℝ) (C : Finset X) : ℝ :=
  ∏ x ∈ C.erase o, γ x / (1 - γ x)

/-- **Independent consideration with `0 < γ x < 1` has the Luce form** with the weights
`∏_{x ∈ C \ {o}} γ x / (1 - γ x)`. -/
theorem independentLaw_luceLaw {o : X} {γ : X → ℝ} (hγ : IsAttention o γ)
    (hpos : ∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) {m : Finset X → Finset X → ℝ}
    (hm : IndependentLaw o γ m) : LuceLaw o (oddsWeights o γ) m := by
  have h1 : ∀ C, 0 < oddsWeights o γ C := fun C => Finset.prod_pos fun x hx => by
    obtain ⟨h2, h3⟩ := hpos x (Finset.mem_erase.1 hx).1
    exact div_pos h2 (sub_pos.2 h3)
  have h2 : ∀ A, o ∈ A → ∀ C, o ∈ C → C ⊆ A →
      m A C = oddsWeights o γ C * ∏ x ∈ A.erase o, (1 - γ x) := by
    intro A hA C hC hCA
    have h3 : A.erase o \ C.erase o = A \ C := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, not_and]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        exact ⟨h5, h6 h4⟩
      · rintro ⟨h4, h5⟩
        exact ⟨⟨fun he => h5 (he ▸ hC), h4⟩, fun _ => h5⟩
    rw [hm A hA C hC hCA, ← Finset.mul_prod_erase C γ hC, hγ.default, one_mul, oddsWeights,
      ← Finset.prod_sdiff (Finset.erase_subset_erase o hCA), h3, Finset.prod_div_distrib]
    have h4 : ∏ x ∈ C.erase o, (1 - γ x) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      (sub_pos.2 (hpos x (Finset.mem_erase.1 hx).1).2).ne'
    field_simp
  refine ⟨fun C _ => h1 C, fun A hA C hC hCA => ?_⟩
  have h3 : luceTotal o (oddsWeights o γ) A * ∏ x ∈ A.erase o, (1 - γ x) = 1 := by
    have h4 := sum_independent hγ.default hA (subset_refl A)
    rw [Finset.sdiff_self, Finset.prod_empty] at h4
    rw [luceTotal, Finset.sum_mul]
    refine Eq.trans ?_ h4
    refine Finset.sum_congr rfl fun D hD => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD
    rw [← h2 A hA D hD.2 hD.1, hm A hA D hD.2 hD.1]
  rw [h2 A hA C hC hCA, eq_div_iff (luceTotal_pos (fun C _ => h1 C) hA).ne', mul_assoc,
    mul_comm (∏ x ∈ A.erase o, (1 - γ x)), h3, mul_one]

/-- The key step: if dropping `x` from the menu changes the total weight by a factor `p x` that does
not depend on the menu, then the total weight is a product. The hypothesis is only used for one
alternative of each menu. -/
theorem luceTotal_eq_prod {o : X} {α : Finset X → ℝ} {p : X → ℝ}
    (h : ∀ A : Finset X, o ∈ A → A ≠ {o} → ∃ x ∈ A, x ≠ o ∧
      luceTotal o α (A.erase x) = p x * luceTotal o α A) :
    ∀ A : Finset X, o ∈ A → (∏ x ∈ A.erase o, p x) * luceTotal o α A = α {o} := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA
    by_cases hne : A = {o}
    · rw [hne]
      have h1 : ({o} : Finset X).powerset.filter (o ∈ ·) = {{o}} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
          Finset.subset_singleton_iff]
        constructor
        · rintro ⟨rfl | h2, h3⟩
          · exact absurd h3 (Finset.notMem_empty o)
          · exact h2
        · rintro rfl
          exact ⟨Or.inr rfl, Finset.mem_singleton_self o⟩
      rw [luceTotal, h1, Finset.sum_singleton]
      simp
    · obtain ⟨x, hx, hxo, h1⟩ := h A hA hne
      have h2 := ih (A.erase x) (Finset.erase_ssubset hx) (Finset.mem_erase.2 ⟨hxo.symm, hA⟩)
      rw [h1, Finset.erase_right_comm] at h2
      rw [← Finset.mul_prod_erase (A.erase o) p (Finset.mem_erase.2 ⟨hxo, hx⟩), ← h2]
      ring

omit [DecidableEq X] in
/-- The best alternative of a menu is chosen iff it is considered. -/
theorem RCRep.best {o x : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {v : X → ℝ}
    {ρ : SCF X} (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) {A : Finset X} (hA : o ∈ A)
    (hx : x ∈ A) (hmax : ∀ y ∈ A, v y ≤ v x) : ρ.P A x = P.real {ω | x ∈ Γ ω A} := by
  rw [h.prob_eq A hA x hx]
  refine measureReal_congr ?_
  filter_upwards [h.consideration.subset A hA] with ω hω
  exact propext ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun y hy => hmax y (hω hy)⟩⟩

/-- Under the Luce formula `x` is not considered with probability `∑_{C ⊆ A \ {x}} α_C / ∑_{C ⊆ A}
α_C`. -/
theorem LuceLaw.real_mem {o x : X} {P : Measure Ω} {Γ : Ω → Finset X → Finset X}
    {α : Finset X → ℝ} (h : IsRandomConsideration (defaultMenus o) P Γ)
    (hα : LuceLaw o α (considerationLaw P Γ)) {A : Finset X} (hA : o ∈ A) :
    P.real {ω | x ∈ Γ ω A} = 1 - luceTotal o α (A.erase x) / luceTotal o α A := by
  have := h.isProb
  have h1 := h.real_split (mem_defaultMenus.2 hA) (fun _ => True) fun C => x ∈ C
  have h2 := LuceLaw.real_setOf h hα hA fun C => x ∉ C
  have h3 : A.powerset.filter (fun C => o ∈ C ∧ x ∉ C) = (A.erase x).powerset.filter (o ∈ ·) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h4, h5, h6⟩
      exact ⟨fun y hy => Finset.mem_erase.2 ⟨fun he => h6 (he ▸ hy), h4 hy⟩, h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨h4.trans (Finset.erase_subset x A), h5, fun h6 => Finset.notMem_erase x A (h4 h6)⟩
  rw [h3] at h2
  simp only [true_and] at h1
  rw [h2] at h1
  have h4 : P.real {_ω : Ω | True} = 1 := by
    rw [Set.ofPred_true, probReal_univ]
  rw [h4] at h1
  rw [luceTotal, ← h1]
  ring

/-- The total weight of the menu `{o}`. -/
theorem luceTotal_singleton (o : X) (α : Finset X → ℝ) : luceTotal o α {o} = α {o} := by
  rw [luceTotal, sum_default_subsets (Finset.mem_singleton_self o), Finset.erase_singleton,
    Finset.powerset_empty, Finset.sum_singleton]
  rfl

/-- The total weight of a menu `{o, x}`. -/
theorem luceTotal_pair {o x : X} (hx : x ≠ o) (α : Finset X → ℝ) :
    luceTotal o α {o, x} = α {o} + α {o, x} := by
  have h1 : ({o, x} : Finset X).erase o = {x} := by
    rw [← Finset.sdiff_singleton_eq_erase, pair_sdiff_default hx]
  rw [luceTotal, sum_default_subsets (Finset.mem_insert_self o _), h1, ← insert_empty_eq x,
    Finset.sum_powerset_insert (Finset.notMem_empty x), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-- If the probability that only `o` is considered is a product, then a constant random
consideration set is independent. -/
theorem independentLaw_of_default {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) {γ : X → ℝ}
    (hγ : IsAttention o γ) (hdef : ∀ A : Finset X, o ∈ A →
      considerationLaw P (fun ω => traceMenu (B ω)) A {o} = ∏ x ∈ A \ {o}, (1 - γ x)) :
    IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  obtain ⟨Ψ, m, Q, B', h1, h2⟩ := exists_independent_set hγ
  intro A hA C hC hCA
  rw [← h2 A hA C hC hCA]
  refine eq_of_luceTotal_eq (A := A) (fun D hD hDA => ?_) C hC hCA
  have hoE : o ∈ insert o (A \ D) := Finset.mem_insert_self o _
  rw [luceTotal_trace h hA hD hDA, luceTotal_trace h1 hA hD hDA, hdef _ hoE,
    claim_11_2_only_default hγ h2 hoE]

/-- The common last step of Proposition 11.8 and of its version for a given random consideration
set. -/
theorem independentLaw_of_factor {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) {α : Finset X → ℝ}
    (hα : ∀ C, o ∈ C → 0 < α C) (hdef : ∀ A : Finset X, o ∈ A →
      considerationLaw P (fun ω => traceMenu (B ω)) A {o} = α {o} / luceTotal o α A)
    (hfac : ∀ A : Finset X, o ∈ A → A ≠ {o} → ∃ x ∈ A, x ≠ o ∧
      luceTotal o α (A.erase x) = α {o} / luceTotal o α {o, x} * luceTotal o α A) :
    ∃ γ : X → ℝ, IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
      IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  let p : X → ℝ := fun x => α {o} / luceTotal o α {o, x}
  have h0 := hα {o} (Finset.mem_singleton_self o)
  have hp : ∀ x, x ≠ o → 0 < p x ∧ p x < 1 := by
    intro x hx
    have h1 := hα {o, x} (Finset.mem_insert_self o _)
    simp only [p, luceTotal_pair hx]
    exact ⟨div_pos h0 (add_pos h0 h1), (div_lt_one (add_pos h0 h1)).2 (by linarith)⟩
  have hγ : IsAttention o fun x => if x = o then 1 else 1 - p x := by
    refine ⟨fun x => ?_, fun x => ?_, by simp⟩
    · split_ifs with hx
      · exact zero_le_one
      · linarith [(hp x hx).2]
    · split_ifs with hx
      · exact le_rfl
      · linarith [(hp x hx).1]
  refine ⟨_, hγ, fun x hx => ?_, independentLaw_of_default h hγ fun A hA => ?_⟩
  · simp only [hx, ↓reduceIte]
    constructor <;> linarith [(hp x hx).1, (hp x hx).2]
  · rw [hdef A hA, div_eq_iff (luceTotal_pos hα hA).ne', ← luceTotal_eq_prod (p := p) hfac A hA,
      Finset.sdiff_singleton_eq_erase]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [(Finset.mem_erase.1 hx).1, ↓reduceIte]
    ring

/-- **The characterisation for a given random consideration set** (Strzalecki, p. 153; Kovach and
Suleymanov, 2021): a constant random consideration set `B ∩ A` has the Luce form iff it is
independent with `0 < γ x < 1` for all `x ≠ o`. The set `X` is arbitrary. -/
theorem claim_11_2_given_representation {o : X} {P : Measure Ω} {B : Ω → Set X}
    (h : IsRandomConsideration (defaultMenus o) P fun ω => traceMenu (B ω)) :
    (∃ α, LuceLaw o α (considerationLaw P fun ω => traceMenu (B ω))) ↔
      ∃ γ : X → ℝ, IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
        IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  constructor
  · rintro ⟨α, hα⟩
    refine independentLaw_of_factor h hα.1 (fun A hA => hα.2 A hA {o}
      (Finset.mem_singleton_self o) (Finset.singleton_subset_iff.2 hA)) fun A hA hne => ?_
    have h1 : ∃ x ∈ A, x ≠ o := by
      by_contra h2
      push Not at h2
      exact hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hA, h2⟩)
    obtain ⟨x, hx, hxo⟩ := h1
    refine ⟨x, hx, hxo, ?_⟩
    have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
    have h2 := LuceLaw.real_mem (x := x) h hα hA
    have h3 := LuceLaw.real_mem (x := x) h hα hop
    have h4 : {ω | x ∈ traceMenu (B ω) A} = {ω | x ∈ traceMenu (B ω) {o, x}} := by
      ext ω
      simp [mem_traceMenu, hx]
    have h5 : ({o, x} : Finset X).erase x = {o} := by
      rw [Finset.pair_comm, Finset.erase_insert]
      simpa using hxo
    rw [h4, h3, h5, luceTotal_singleton] at h2
    have h7 := luceTotal_pos hα.1 hA
    have h8 : luceTotal o α (A.erase x) / luceTotal o α A = α {o} / luceTotal o α {o, x} := by
      linarith
    exact (div_eq_iff h7.ne').1 h8
  · rintro ⟨γ, hγ, hpos, hm⟩
    exact ⟨_, independentLaw_luceLaw hγ hpos hm⟩

/-- In a Luce random consideration representation with a utility that ranks `o` last there are no
ties. -/
theorem LuceLaw.no_tie {o x y : X} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y) {P : Measure Ω}
    {Γ : Ω → Finset X → Finset X} {v : X → ℝ} {ρ : SCF X} {α : Finset X → ℝ}
    (h : RCRep (defaultMenus o) P Γ (fun _ => v) ρ) (hv : RanksLast o v)
    (hα : LuceLaw o α (considerationLaw P Γ)) : v x ≠ v y := by
  intro he
  have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
  have h1 := ρ.sum_eq_one {o, x, y} ⟨o, hA⟩
  rw [Finset.sum_insert (by simp [hx.symm, hy.symm]), Finset.sum_pair hxy,
    LuceLaw.default h hv hα hA] at h1
  have hmax : ∀ z ∈ ({o, x, y} : Finset X), v z ≤ v x ∧ v z ≤ v y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨(hv x hx).le, (hv y hy).le⟩
    · exact ⟨le_rfl, he.le⟩
    · exact ⟨he.ge, le_rfl⟩
  rw [h.best hA (by simp) fun z hz => (hmax z hz).1, h.best hA (by simp) fun z hz => (hmax z hz).2]
    at h1
  have hc := h.consideration
  have := hc.isProb
  -- the three events cover the space, and `{x, y} ⊆ Γ` is counted twice
  have h2 := hc.real_split (mem_defaultMenus.2 hA) (fun _ => True) fun C => x ∈ C ∨ y ∈ C
  have h3 := hc.real_split (mem_defaultMenus.2 hA) (fun C => x ∈ C ∨ y ∈ C) fun C => x ∈ C
  have h4 := hc.real_split (mem_defaultMenus.2 hA) (fun C => y ∈ C) fun C => x ∈ C
  have h5 : {ω | (x ∈ Γ ω {o, x, y} ∨ y ∈ Γ ω {o, x, y}) ∧ x ∈ Γ ω {o, x, y}} =
      {ω | x ∈ Γ ω {o, x, y}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    tauto
  have h6 : {ω | (x ∈ Γ ω {o, x, y} ∨ y ∈ Γ ω {o, x, y}) ∧ ¬ x ∈ Γ ω {o, x, y}} =
      {ω | y ∈ Γ ω {o, x, y} ∧ ¬ x ∈ Γ ω {o, x, y}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    tauto
  have h7 : P.real {ω | True ∧ ¬ (x ∈ Γ ω {o, x, y} ∨ y ∈ Γ ω {o, x, y})} =
      α {o} / luceTotal o α {o, x, y} := by
    rw [← hα.2 _ hA {o} (Finset.mem_singleton_self o) (Finset.singleton_subset_iff.2 hA)]
    refine measureReal_congr ?_
    filter_upwards [hc.subset _ (mem_defaultMenus.2 hA)] with ω hω
    have ho : o ∈ Γ ω {o, x, y} := hc.mem _ hA ω
    refine propext ⟨fun h8 => ?_, fun h8 => ?_⟩
    · refine Finset.eq_singleton_iff_unique_mem.2 ⟨ho, fun z hz => ?_⟩
      have h9 := hω hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h9
      rcases h9 with h9 | rfl | rfl
      · exact h9
      · exact absurd (Or.inl hz) h8.2
      · exact absurd (Or.inr hz) h8.2
    · have h8' : Γ ω {o, x, y} = {o} := h8
      refine ⟨trivial, ?_⟩
      rw [h8']
      simp [hx, hy]
  have h8 : 0 < P.real {ω | y ∈ Γ ω {o, x, y} ∧ x ∈ Γ ω {o, x, y}} := by
    rw [LuceLaw.real_setOf hc hα hA fun C => y ∈ C ∧ x ∈ C]
    refine div_pos (Finset.sum_pos (fun C hC => ?_) ⟨{o, x, y}, ?_⟩) (luceTotal_pos hα.1 hA)
    · simp only [Finset.mem_filter] at hC
      exact hα.1 C hC.2.1
    · simp
  have h9 : P.real {_ω : Ω | True} = 1 := by
    rw [Set.ofPred_true, probReal_univ]
  simp only [true_and] at h2 h7
  rw [h5, h6] at h3
  rw [h9, h7] at h2
  linarith

/-- **Proposition 11.8, "if"** (Strzalecki, p. 153; Suleymanov, 2023). Let `ρ` have a constant
random consideration representation and a Luce random consideration representation, both with
deterministic utilities that rank `o` last; the two representations may be different. Then the
utilities are ordinally the same, and the constant representation is an independent one, with
`0 < γ x < 1` for `x ≠ o`. The set `X` is arbitrary and the random set may be infinite. -/
theorem proposition_11_8_if {o : X} {P : Measure Ω} {Q : Measure Ψ} {B : Ω → Set X}
    {Δ : Ψ → Finset X → Finset X} {v v' : X → ℝ} {α : Finset X → ℝ} {ρ : SCF X}
    (h : RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ) (hv : RanksLast o v)
    (h' : RCRep (defaultMenus o) Q Δ (fun _ => v') ρ) (hv' : RanksLast o v')
    (hα : LuceLaw o α (considerationLaw Q Δ)) :
    (∀ x y, v x < v y ↔ v' x < v' y) ∧
      ∃ γ : X → ℝ, IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
        IndependentLaw o γ (considerationLaw P fun ω => traceMenu (B ω)) := by
  have hc := h.consideration
  have hc' := h'.consideration
  have := hc.isProb
  -- the best alternative of a menu is chosen with the same probability as from `{o, x}`
  have hbest : ∀ (A : Finset X) (x : X), o ∈ A → x ∈ A → x ≠ o → (∀ y ∈ A, v y ≤ v x) →
      ρ.P A x = 1 - α {o} / luceTotal o α {o, x} := by
    intro A x hA hx hxo hmax
    have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
    have hxp : x ∈ ({o, x} : Finset X) := by simp
    have h1 : ρ.P {o, x} x = P.real {ω | x ∈ traceMenu (B ω) {o, x}} :=
      h.best hop hxp fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (hv x hxo).le
        · exact le_rfl
    have h2 : {ω | x ∈ traceMenu (B ω) A} = {ω | x ∈ traceMenu (B ω) {o, x}} := by
      ext ω
      simp [mem_traceMenu, hx]
    rw [h.best hA hx hmax, h2, ← h1, h'.pair hxo hv', hα.2 _ hop {o} (Finset.mem_singleton_self o)
      (Finset.singleton_subset_iff.2 hop)]
  have hlt : ∀ x y, x ≠ o → y ≠ o → x ≠ y → v y ≤ v x → v' y < v' x := by
    intro x y hx hy hxy hyx
    have hA : o ∈ ({o, x, y} : Finset X) := Finset.mem_insert_self o _
    refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (LuceLaw.no_tie hx hy hxy h' hv' hα).symm
    have h2 := hbest {o, x, y} x hA (by simp) hx fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (hv x hx).le
      · exact le_rfl
      · exact hyx
    rw [(h'.triple hx hv').2 h1] at h2
    -- under the Luce form the set is `{o, x}` in this event
    have h3 : Q.real {ω | x ∈ Δ ω {o, x, y} ∧ y ∉ Δ ω {o, x, y}} =
        α {o, x} / luceTotal o α {o, x, y} := by
      have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
      rw [← hα.2 _ hA {o, x} hop (Finset.insert_subset_insert o (by simp))]
      refine measureReal_congr ?_
      filter_upwards [hc'.subset _ (mem_defaultMenus.2 hA)] with ω hω
      have ho : o ∈ Δ ω {o, x, y} := hc'.mem _ hA ω
      refine propext ⟨fun h8 => ?_, fun h8 => ?_⟩
      · ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          have h9 := hω hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at h9
          rcases h9 with h9 | h9 | rfl
          · exact Or.inl h9
          · exact Or.inr h9
          · exact absurd hz h8.2
        · rintro (rfl | rfl)
          · exact ho
          · exact h8.1
      · have h8' : Δ ω {o, x, y} = {o, x} := h8
        change x ∈ Δ ω {o, x, y} ∧ y ∉ Δ ω {o, x, y}
        rw [h8']
        simp [hy, hxy.symm]
    have hop : o ∈ ({o, x} : Finset X) := Finset.mem_insert_self o _
    have a0 := hα.1 {o} (Finset.mem_singleton_self o)
    have a1 := hα.1 {o, x} hop
    have a2 := hα.1 {o, x, y} hA
    have h4 : luceTotal o α {o, x} < luceTotal o α {o, x, y} := by
      refine Finset.sum_lt_sum_of_subset (i := {o, x, y}) ?_ ?_ ?_ a2 ?_
      · exact Finset.filter_subset_filter _
          (Finset.powerset_mono.2 (Finset.insert_subset_insert o (by simp)))
      · simp
      · simp only [Finset.mem_filter, Finset.mem_powerset, not_and]
        intro h5
        have h6 : y ∈ ({o, x} : Finset X) := h5 (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h6
        exact absurd h6 (not_or.2 ⟨hy, hxy.symm⟩)
      · intro C hC _
        exact (hα.1 C (Finset.mem_filter.1 hC).2).le
    rw [h3, luceTotal_pair hx] at h2
    rw [luceTotal_pair hx] at h4
    have h5 : 1 - α {o} / (α {o} + α {o, x}) = α {o, x} / (α {o} + α {o, x}) := by
      field_simp
      ring
    rw [h5] at h2
    exact absurd h2 (div_lt_div_of_pos_left a1 (add_pos a0 a1) h4).ne
  have hord : ∀ x y, v x < v y ↔ v' x < v' y := ordinal_of_pairs hv hv' fun x y hx hy hxy =>
    ⟨fun h1 => hlt y x hy hx hxy.symm h1.le, fun h1 => not_le.1 fun h2 =>
      (hlt x y hx hy hxy h2).asymm h1⟩
  refine ⟨hord, independentLaw_of_factor hc hα.1 (fun A hA => ?_) fun A hA hne => ?_⟩
  · rw [← h.default hv hA, LuceLaw.default h' hv' hα hA]
  · obtain ⟨x, hx, hmax⟩ := A.exists_max_image v ⟨o, hA⟩
    have hxo : x ≠ o := by
      rintro rfl
      refine hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hA, fun y hy => ?_⟩)
      by_contra hy'
      exact absurd (hv y hy') (not_lt.2 (hmax y hy))
    refine ⟨x, hx, hxo, ?_⟩
    have hmax' : ∀ y ∈ A, v' y ≤ v' x := fun y hy => not_lt.1 fun h1 =>
      absurd ((hord x y).2 h1) (not_lt.2 (hmax y hy))
    have h1 := hbest A x hA hx hxo hmax
    rw [h'.best hA hx hmax', LuceLaw.real_mem hc' hα hA] at h1
    have h2 : luceTotal o α (A.erase x) / luceTotal o α A = α {o} / luceTotal o α {o, x} := by
      linarith
    exact (div_eq_iff (luceTotal_pos hα.1 hA).ne').1 h2

/-- **Proposition 11.8, "only if"** (Strzalecki, p. 153), for a finite set `X`: an independent
random consideration representation with `0 < γ x < 1` for `x ≠ o`, in which utility is independent
of consideration, also has the Luce form, and `ρ` has a constant random consideration
representation. -/
theorem proposition_11_8_only_if [Finite X] {Ω : Type u} [MeasurableSpace Ω] {o : X}
    {P : Measure Ω} {Γ : Ω → Finset X → Finset X} {U : Ω → X → ℝ} {ρ : SCF X} {γ : X → ℝ}
    (h : RCRep (defaultMenus o) P Γ U ρ) (hi : IndependentTastes (defaultMenus o) P Γ U)
    (hγ : IsAttention o γ) (hpos : ∀ x, x ≠ o → 0 < γ x ∧ γ x < 1)
    (hm : IndependentLaw o γ (considerationLaw P Γ)) : HasCRC o ρ ∧ HasLRC o ρ :=
  ⟨proposition_11_6_irc_crc h hi hγ hm,
    Ω, inferInstance, P, Γ, U, _, h, independentLaw_luceLaw hγ hpos hm⟩

/-- `ρ` has an independent random consideration representation with a deterministic utility that
ranks the status quo last and with probabilities `0 < γ x < 1` for `x ≠ o`. -/
def HasDetIRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (v : X → ℝ) (γ : X → ℝ), RCRep (defaultMenus o) P Γ (fun _ => v) ρ ∧ RanksLast o v ∧
      IsAttention o γ ∧ (∀ x, x ≠ o → 0 < γ x ∧ γ x < 1) ∧
        IndependentLaw o γ (considerationLaw P Γ)

omit [DecidableEq X] in
/-- `ρ` has a constant random consideration representation with a random menu and a deterministic
utility that ranks the status quo last. -/
def HasDetCRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Ω → Finset X) (v : X → ℝ),
    RCRep (defaultMenus o) P (fun ω => traceMenu (B ω)) (fun _ => v) ρ ∧ RanksLast o v

/-- `ρ` has a Luce random consideration representation with a deterministic utility that ranks the
status quo last. -/
def HasDetLRC (o : X) (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Γ : Ω → Finset X → Finset X)
    (v : X → ℝ) (α : Finset X → ℝ), RCRep (defaultMenus o) P Γ (fun _ => v) ρ ∧ RanksLast o v ∧
      LuceLaw o α (considerationLaw P Γ)

/-- **Proposition 11.8** (Strzalecki, p. 153), for a finite set `X`, deterministic utilities that
rank the status quo last, and probabilities `γ x` strictly between zero and one: `ρ` has an
independent random consideration representation iff it has a constant one and a Luce one. -/
theorem proposition_11_8 [Finite X] (o : X) (ρ : SCF X) :
    HasDetIRC o ρ ↔ HasDetCRC o ρ ∧ HasDetLRC o ρ := by
  classical
  constructor
  · rintro ⟨Ω, m, P, Γ, v, γ, h, hv, hγ, hpos, hm⟩
    refine ⟨?_, Ω, m, P, Γ, v, _, h, hv, independentLaw_luceLaw hγ hpos hm⟩
    have := h.consideration.isProb
    obtain ⟨Ψ, m', Q, B, h1, h2⟩ := exists_independent_set hγ
    have h3 := h.transfer (independentTastes_const _ P Γ v) h1 fun A hA C hC hCA => by
      rw [h2 A hA C hC hCA, hm A hA C hC hCA]
    refine ⟨Ψ × Ω, inferInstance, Q.prod P, fun s => (B s.1).toFinite.toFinset, v, ?_, hv⟩
    simpa using h3
  · rintro ⟨⟨Ω, m, P, B, v, h, hv⟩, Ψ, m', Q, Δ, v', α, h', hv', hα⟩
    obtain ⟨-, γ, hγ, hpos, hm⟩ := proposition_11_8_if h hv h' hv' hα
    exact ⟨Ω, m, P, _, v, γ, h, hv, hγ, hpos, hm⟩

/-- In a Luce random consideration representation the status quo is always chosen with positive
probability, also if the utility is random. -/
theorem HasLRC.default_pos {o : X} {ρ : SCF X} (h : HasLRC o ρ) {A : Finset X} (hA : o ∈ A) :
    0 < ρ.P A o := by
  obtain ⟨Ω, m, P, Γ, U, α, h, hα⟩ := h
  have := h.consideration.isProb
  have h1 := hα.2 A hA {o} (Finset.mem_singleton_self o) (Finset.singleton_subset_iff.2 hA)
  have h2 : 0 < considerationLaw P Γ A {o} := by
    rw [h1]
    exact div_pos (hα.1 _ (Finset.mem_singleton_self o)) (luceTotal_pos hα.1 hA)
  rw [h.prob_eq A hA o hA]
  refine h2.trans_le (measureReal_mono fun ω hω => ?_)
  have hω' : Γ ω A = {o} := hω
  change o ∈ Γ ω A ∧ ∀ y ∈ Γ ω A, U ω y ≤ U ω o
  rw [hω']
  simp

/-- **Proposition 11.8 fails if `γ x = 1` is allowed** for an alternative `x ≠ o` ("between zero and
one" on p. 152 can be read in this way): if everything is always considered, then `ρ` has an
independent and a constant representation, but no Luce representation, because in the latter the
status quo is chosen with positive probability. -/
theorem proposition_11_8_one_false : ∃ ρ : SCF (Fin 2),
    HasIRC 0 ρ ∧ HasDetCRC 0 ρ ∧ ¬ HasLRC 0 ρ := by
  have hγ : IsAttention (0 : Fin 2) fun _ => 1 :=
    ⟨fun _ => zero_le_one, fun _ => le_rfl, rfl⟩
  obtain ⟨Ω, m, P, B, h1, h2⟩ := exists_independent_set hγ
  have hinj : Function.Injective fun x : Fin 2 => ((x : ℕ) : ℝ) := fun x y hxy =>
    Fin.ext (Nat.cast_injective hxy)
  have hlast : RanksLast (0 : Fin 2) fun x => ((x : ℕ) : ℝ) := by
    intro x hx
    have : 0 < (x : ℕ) := Nat.pos_of_ne_zero fun h => hx (Fin.ext h)
    simpa using this
  obtain ⟨ρ, hρ⟩ := exists_scf_of_injective (fun A hA => ⟨0, hA⟩) h1
    (U := fun _ x => ((x : ℕ) : ℝ)) measurable_const fun _ => hinj
  refine ⟨ρ, ⟨Ω, m, P, _, _, _, hρ, hγ, h2⟩, ?_, fun h => ?_⟩
  · classical
    refine ⟨Ω, m, P, fun ω => (B ω).toFinite.toFinset, _, ?_, hlast⟩
    have h4 : (fun ω => traceMenu ((B ω).toFinite.toFinset : Set (Fin 2))) =
        fun ω => traceMenu (B ω) := by
      funext ω
      rw [Set.Finite.coe_toFinset]
    rw [h4]
    exact hρ
  · have h3 := h.default_pos (A := {0, 1}) (by simp)
    rw [hρ.default hlast (mem_defaultMenus.2 (by simp)),
      claim_11_2_only_default hγ h2 (by simp), pair_sdiff_default (by simp)] at h3
    simp at h3

end Strzalecki.ConsiderationDynamic
