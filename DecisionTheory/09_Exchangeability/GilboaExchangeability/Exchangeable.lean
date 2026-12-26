/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi

/-!
# Exchangeable sequences

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (p. 64): the definition of an
exchangeable sequence of random variables, and its first consequences. The variables take values
in an arbitrary measurable space.

* `ExchangeableFin`, `Exchangeable`: for every `n` the joint distribution of the first `n`
  variables is symmetric;
* exchangeable variables are identically distributed;
* independent and identically distributed variables are exchangeable;
* the joint law of any finite family of distinct variables depends only on their number, and the
  law of the whole sequence is invariant under permutations (indeed injections) of the indices;
* exchangeability is a property of the law of the sequence.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- A finite family `X_0, ..., X_{n-1}` is exchangeable when its joint distribution is symmetric,
that is, unchanged by every permutation of the indices (Gilboa, p. 64). -/
def ExchangeableFin {n : ℕ} (X : Fin n → Ω → E) (P : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), P.map (fun ω i => X (σ i) ω) = P.map (fun ω i => X i ω)

/-- **Exchangeable sequence** (Gilboa, p. 64): for every `n` the joint distribution of the first
`n` variables is symmetric. -/
def Exchangeable (X : ℕ → Ω → E) (P : Measure Ω) : Prop :=
  ∀ n : ℕ, ExchangeableFin (fun (i : Fin n) => X i) P

/-- Any `k` distinct variables of an exchangeable sequence have the joint law of the first `k`. -/
theorem exchangeable_map_fin {X : ℕ → Ω → E} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) {k : ℕ} {f : Fin k → ℕ} (hf : Function.Injective f) :
    P.map (fun ω i => X (f i) ω) = P.map (fun ω (i : Fin k) => X i ω) := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ i, f i < n :=
    ⟨Finset.univ.sup f + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  have hkn : k ≤ n := by
    have h1 : Function.Injective (fun i : Fin k => (⟨f i, hn i⟩ : Fin n)) :=
      fun a b hab => hf (by simpa using hab)
    simpa using Fintype.card_le_of_injective _ h1
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hkn)
    (fun i : Fin k => (⟨f i, hn i⟩ : Fin n)) (Fin.castLE_injective hkn)
    (fun a b hab => hf (by simpa using hab))
  have h2 := congrArg
    (Measure.map (fun (x : Fin n → E) (i : Fin k) => x (Fin.castLE hkn i))) (h n σ)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  simpa [Function.comp_def, hσ] using h2

/-- Two finite families of distinct variables of an exchangeable sequence, indexed by the same set,
have the same joint law. -/
theorem exchangeable_map_injective {X : ℕ → Ω → E} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (h : Exchangeable X P) {ι : Type*} [Finite ι] {f g : ι → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    P.map (fun ω i => X (f i) ω) = P.map (fun ω i => X (g i) ω) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h1 := (exchangeable_map_fin hX h (hf.comp e.symm.injective)).trans
    (exchangeable_map_fin hX h (hg.comp e.symm.injective)).symm
  have h2 := congrArg (Measure.map (fun (x : Fin k → E) (i : ι) => x (e i))) h1
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  simpa [Function.comp_def] using h2

/-- The variables of an exchangeable sequence are **identically distributed**
(Gilboa, p. 64: the marginal of the first variable equals that of the `n`-th). -/
theorem claim_6_3_3_identically_distributed {X : ℕ → Ω → E} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) (i j : ℕ) :
    IdentDistrib (X i) (X j) P P := by
  refine ⟨(hX i).aemeasurable, (hX j).aemeasurable, ?_⟩
  have h1 := exchangeable_map_injective hX h (ι := Unit) (f := fun _ => i) (g := fun _ => j)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have h2 := congrArg (Measure.map (fun x : Unit → E => x ())) h1
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  exact h2

/-- Independent and identically distributed variables are **exchangeable** (Gilboa, p. 64). -/
theorem claim_6_3_3_iid_exchangeable {X : ℕ → Ω → E} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) : Exchangeable X P := by
  intro n σ
  have hP := hind.isProbabilityMeasure
  have h1 : iIndepFun (fun i : Fin n => X i) P := hind.precomp Fin.val_injective
  have h2 : iIndepFun (fun i : Fin n => X (σ i)) P := h1.precomp σ.injective
  have h3 := iIndepFun.map_fun_eq_infinitePi_map (X := fun i : Fin n => X i) (fun i => hX i) h1
  have h4 := iIndepFun.map_fun_eq_infinitePi_map (X := fun i : Fin n => X (σ i))
    (fun i => hX (σ i)) h2
  refine h4.trans (Eq.trans ?_ h3.symm)
  congr 1
  funext i
  rw [(hid (σ i)).map_eq, (hid i).map_eq]

/-- The law of an exchangeable sequence is unchanged when the variables are re-indexed by any
injective map of the indices; in particular by any permutation, and by dropping variables. -/
theorem exchangeable_law_reindex {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) {τ : ℕ → ℕ}
    (hτ : Function.Injective τ) :
    P.map (fun ω i => X (τ i) ω) = P.map (fun ω i => X i ω) := by
  have hlim : ∀ ρ : ℕ → ℕ, Function.Injective ρ → IsProjectiveLimit
      (P.map (fun ω i => X (ρ i) ω)) (fun s : Finset ℕ => P.map (fun ω (i : s) => X i ω)) := by
    intro ρ hρ s
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact exchangeable_map_injective hX h (f := fun i : s => ρ i) (g := fun i : s => i)
      (hρ.comp Subtype.val_injective) Subtype.val_injective
  exact (hlim τ hτ).unique (hlim id Function.injective_id)

/-- A sequence is exchangeable exactly when the law of the whole infinite sequence is invariant
under every permutation of the indices. -/
theorem exchangeable_iff_law_perm {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) :
    Exchangeable X P ↔
      ∀ τ : Equiv.Perm ℕ, P.map (fun ω i => X (τ i) ω) = P.map (fun ω i => X i ω) := by
  refine ⟨fun h τ => exchangeable_law_reindex hX h τ.injective, fun h n σ => ?_⟩
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin n => (i : ℕ))
    (fun i : Fin n => (σ i : ℕ)) Fin.val_injective (Fin.val_injective.comp σ.injective)
  have h2 := congrArg (Measure.map (fun (x : ℕ → E) (i : Fin n) => x i)) (h τ)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  simpa [Function.comp_def, hτ] using h2

/-- Exchangeability is a property of the law of the sequence: `X` is exchangeable exactly when the
coordinate variables are exchangeable under the law of `X`. -/
theorem exchangeable_iff_law {X : ℕ → Ω → E} {P : Measure Ω} (hX : ∀ i, Measurable (X i)) :
    Exchangeable X P ↔
      Exchangeable (fun (i : ℕ) (x : ℕ → E) => x i) (P.map (fun ω i => X i ω)) := by
  refine forall_congr' fun n => forall_congr' fun σ => ?_
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Two sequences with the same law are exchangeable together. -/
theorem exchangeable_congr_law {Ω' : Type*} [MeasurableSpace Ω'] {X : ℕ → Ω → E} {P : Measure Ω}
    {Y : ℕ → Ω' → E} {P' : Measure Ω'} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (h : P.map (fun ω i => X i ω) = P'.map (fun ω i => Y i ω)) :
    Exchangeable X P ↔ Exchangeable Y P' := by
  rw [exchangeable_iff_law hX, exchangeable_iff_law hY, h]

end Gilboa.Exchangeability
