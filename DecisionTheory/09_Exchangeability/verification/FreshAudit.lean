import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Moments.Covariance
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixtures of i.i.d. sequences

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 64-65): a parameter is drawn
from a distribution `μ`, and given the parameter the variables are independent and identically
distributed. The parameter here is an arbitrary index (footnote 33 on p. 65): a point of a
measurable space `Θ`, with a Markov kernel `κ` giving the common law of the variables.

* `iidKernel κ`: the law of the i.i.d. sequence, as a kernel;
* `mixture μ κ`: the law of the sequence when the parameter is not observed;
* the finite-dimensional distributions of a mixture;
* every mixture of i.i.d. sequences is exchangeable;
* a mixture with a known parameter (a point mass) is an i.i.d. sequence.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory

variable {Ω Θ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace E]

/-- The law of an i.i.d. sequence depends measurably on the law of one variable. -/
theorem measurable_iid (κ : Kernel Θ E) [IsMarkovKernel κ] :
    Measurable (fun θ => Measure.infinitePi (fun _ : ℕ => κ θ)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have h1 : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  simp_rw [Measure.infinitePi_pi _ (fun i _ => h1 i)]
  exact Finset.measurable_prod _ (fun i _ => κ.measurable_coe (h1 i))

/-- The kernel that sends a parameter `θ` to the law of an i.i.d. sequence with marginal `κ θ`. -/
noncomputable def iidKernel (κ : Kernel Θ E) [IsMarkovKernel κ] : Kernel Θ (ℕ → E) :=
  ⟨fun θ => Measure.infinitePi (fun _ : ℕ => κ θ), measurable_iid κ⟩

/-- The value of `iidKernel` is the infinite product measure. -/
theorem iidKernel_apply (κ : Kernel Θ E) [IsMarkovKernel κ] (θ : Θ) :
    iidKernel κ θ = Measure.infinitePi (fun _ : ℕ => κ θ) := rfl

/-- The i.i.d. laws are probability measures. -/
theorem isMarkovKernel_iidKernel (κ : Kernel Θ E) [IsMarkovKernel κ] :
    IsMarkovKernel (iidKernel κ) :=
  ⟨fun θ => by rw [iidKernel_apply]; infer_instance⟩

attribute [instance] isMarkovKernel_iidKernel

/-- The **mixture of i.i.d. sequences** (Gilboa, p. 65): the parameter is drawn from `μ`, and
given `θ` the variables are i.i.d. with law `κ θ`. This is the law of the sequence alone. -/
noncomputable def mixture (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] :
    Measure (ℕ → E) := μ.bind (iidKernel κ)

/-- A mixture over a probability measure is a probability measure. -/
theorem isProbabilityMeasure_mixture (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ E)
    [IsMarkovKernel κ] : IsProbabilityMeasure (mixture μ κ) := by
  unfold mixture
  infer_instance

attribute [instance] isProbabilityMeasure_mixture

/-- The mixture is the second marginal of the joint law of the parameter and the sequence. -/
theorem mixture_eq_snd (μ : Measure Θ) [SFinite μ] (κ : Kernel Θ E) [IsMarkovKernel κ] :
    mixture μ κ = (μ ⊗ₘ iidKernel κ).map Prod.snd := by
  exact (Measure.snd_compProd μ (iidKernel κ)).symm

/-- Finite-dimensional distributions of a mixture, in extended nonnegative reals. -/
theorem mixture_pi (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] (s : Finset ℕ)
    {t : ℕ → Set E} (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    mixture μ κ (Set.pi s t) = ∫⁻ θ, ∏ i ∈ s, κ θ (t i) ∂μ := by
  rw [mixture, Measure.bind_apply (.pi s.countable_toSet (fun i hi => ht i hi))
    (iidKernel κ).measurable.aemeasurable]
  simp_rw [iidKernel_apply, Measure.infinitePi_pi _ ht]

/-- Finite-dimensional distributions of a mixture: the probability that the variables `i ∈ s` fall
in the sets `t i` is the average over the parameter of the product of the probabilities. -/
theorem mixture_real_pi (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] (s : Finset ℕ)
    {t : ℕ → Set E} (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    (mixture μ κ).real (Set.pi s t) = ∫ θ, ∏ i ∈ s, (κ θ).real (t i) ∂μ := by
  rw [measureReal_def, mixture_pi μ κ s ht, ← integral_toReal]
  · simp [measureReal_def, ENNReal.toReal_prod]
  · exact (Finset.measurable_prod _ (fun i hi => κ.measurable_coe (ht i hi))).aemeasurable
  · exact Filter.Eventually.of_forall fun θ =>
      ENNReal.prod_lt_top (fun i _ => measure_lt_top _ _)

/-- **Mixtures of i.i.d. sequences are exchangeable** (Gilboa, pp. 64-65), for an arbitrary
parameter space and an arbitrary mixing measure. The whole infinite sequence is covered: this is
the completion of the joint distributions for all `n` that the book leaves to the reader. -/
theorem claim_6_3_3_mixture_exchangeable (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ] :
    Exchangeable (fun (i : ℕ) (x : ℕ → E) => x i) (mixture μ κ) := by
  intro n σ
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA, mixture,
    Measure.bind_apply ((by fun_prop : Measurable _) hA) (iidKernel κ).measurable.aemeasurable,
    Measure.bind_apply ((by fun_prop : Measurable _) hA) (iidKernel κ).measurable.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => κ θ)
    (f := fun i : Fin n => (σ i : ℕ)) (Fin.val_injective.comp σ.injective)
  have h2 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => κ θ)
    (f := fun i : Fin n => (i : ℕ)) Fin.val_injective
  have h3 := congrArg (fun m => m A) (h1.trans h2.symm)
  simp only at h3
  rwa [Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA] at h3

/-- Random variables whose law is a mixture of i.i.d. sequences are exchangeable. -/
theorem claim_6_3_3_mixture_exchangeable_variables {X : ℕ → Ω → E} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i)) (μ : Measure Θ) (κ : Kernel Θ E) [IsMarkovKernel κ]
    (h : P.map (fun ω i => X i ω) = mixture μ κ) : Exchangeable X P := by
  rw [exchangeable_iff_law hX, h]
  exact claim_6_3_3_mixture_exchangeable μ κ

/-- When the parameter is known, the mixture is the i.i.d. law of that parameter. -/
theorem mixture_dirac (κ : Kernel Θ E) [IsMarkovKernel κ] (θ : Θ) :
    mixture (Measure.dirac θ) κ = Measure.infinitePi (fun _ : ℕ => κ θ) := by
  rw [mixture, Measure.dirac_bind (iidKernel κ).measurable, iidKernel_apply]

/-- When the parameter is known, the variables are independent, with law `κ θ`. -/
theorem iid_of_law_mixture_dirac {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (κ : Kernel Θ E) [IsMarkovKernel κ] (θ : Θ)
    (h : P.map (fun ω i => X i ω) = mixture (Measure.dirac θ) κ) :
    iIndepFun X P ∧ ∀ i, P.map (X i) = κ θ := by
  rw [mixture_dirac] at h
  have h1 : ∀ i, P.map (X i) = κ θ := by
    intro i
    have h2 := congrArg (Measure.map (fun x : ℕ → E => x i)) h
    rwa [Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval] at h2
  refine ⟨?_, h1⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX, h]
  simp_rw [h1]

end Gilboa.Exchangeability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixtures of Bernoulli sequences

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 64-65): 0-1 variables that are
i.i.d. `B(p)` given a parameter `p ∈ [0, 1]`, where `p` is drawn from a distribution `μ`.

* `ZeroOneValued`: the variables take the values 0 and 1 with probability one;
* `bernoulliKernel`, `coinMixture μ`: the law of the mixture;
* the probability of every finite pattern of zeros and ones under the mixture;
* a law on 0-1 sequences is determined by the probabilities that all variables in a finite set of
  indices are equal to one.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The variables take only the values 0 and 1, with probability one. -/
def ZeroOneValued (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1

/-- The Bernoulli law `B(p)` depends measurably on `p`. -/
theorem measurable_bernoulliMeasure :
    Measurable (fun p : unitInterval => bernoulliMeasure (1 : ℝ) 0 p) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  classical
  simp_rw [bernoulliMeasure_apply _ hs]
  have h1 : Measurable (fun p : unitInterval => (toNNReal p : ℝ≥0∞)) :=
    toNNReal_continuous.measurable.coe_nnreal_ennreal
  have h2 : Measurable (fun p : unitInterval => (toNNReal (σ p) : ℝ≥0∞)) :=
    (toNNReal_continuous.comp continuous_symm).measurable.coe_nnreal_ennreal
  split_ifs
  exacts [measurable_const, h1, h2, measurable_const]

/-- The Bernoulli laws on `{0, 1}` as a kernel: `p` is the probability of the value 1. -/
noncomputable def bernoulliKernel : Kernel unitInterval ℝ :=
  ⟨fun p => bernoulliMeasure 1 0 p, measurable_bernoulliMeasure⟩

/-- The value of the Bernoulli kernel. -/
theorem bernoulliKernel_apply (p : unitInterval) :
    bernoulliKernel p = bernoulliMeasure 1 0 p := rfl

/-- The Bernoulli laws are probability measures. -/
theorem isMarkovKernel_bernoulliKernel : IsMarkovKernel bernoulliKernel :=
  ⟨fun p => by rw [bernoulliKernel_apply]; infer_instance⟩

attribute [instance] isMarkovKernel_bernoulliKernel

/-- Under `B(p)` the value 1 has probability `p`. -/
theorem bernoulliKernel_real_one (p : unitInterval) : (bernoulliKernel p).real {1} = p := by
  rw [bernoulliKernel_apply]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by simp)

/-- Under `B(p)` the value 0 has probability `1 - p`. -/
theorem bernoulliKernel_real_zero (p : unitInterval) :
    (bernoulliKernel p).real {0} = 1 - p := by
  rw [bernoulliKernel_apply]
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) rfl

/-- The mean of `B(p)` is `p`. -/
theorem bernoulliKernel_mean (p : unitInterval) : ∫ y, y ∂(bernoulliKernel p) = p := by
  rw [bernoulliKernel_apply, integral_bernoulliMeasure]
  simp

/-- The law of a sequence of 0-1 variables that are i.i.d. `B(p)` given `p`, with `p` drawn from
`μ` (Gilboa, p. 65). -/
noncomputable abbrev coinMixture (μ : Measure unitInterval) : Measure (ℕ → ℝ) :=
  mixture μ bernoulliKernel

/-- Under a mixture of Bernoulli sequences the variables take only the values 0 and 1. -/
theorem coinMixture_zeroOneValued (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    ZeroOneValued (fun i (x : ℕ → ℝ) => x i) (coinMixture μ) := by
  intro i
  have h1 := mixture_pi μ bernoulliKernel {i} (t := fun _ => {0, 1})
    (fun _ _ => (Set.toFinite _).measurableSet)
  have h2 : ∀ p : unitInterval, bernoulliKernel p {0, 1} = 1 := fun p => by
    rw [bernoulliKernel_apply]
    exact bernoulliMeasure_apply_of_mem_of_mem p (Set.toFinite _).measurableSet
      (by simp) (by simp)
  simp only [Finset.prod_singleton, h2, lintegral_const, measure_univ, mul_one] at h1
  have h3 := (mem_ae_iff_prob_eq_one
    (.pi (Finset.countable_toSet {i}) (fun _ _ => (Set.toFinite _).measurableSet))).2 h1
  filter_upwards [h3] with x hx
  simpa using hx

/-- **Probability of a finite pattern** under a mixture of Bernoulli sequences: ones at the indices
in `A` and zeros at those in `B` have probability `∫ p ^ |A| (1 - p) ^ |B| dμ`. This completes the
joint distribution of the first `n` variables for every `n` (Gilboa, p. 65). -/
theorem claim_6_3_3_pattern_probability (μ : Measure unitInterval) {A B : Finset ℕ}
    (hAB : Disjoint A B) :
    (coinMixture μ).real {x | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
      ∫ p, (p : ℝ) ^ A.card * (1 - p) ^ B.card ∂μ := by
  classical
  have h1 := mixture_real_pi μ bernoulliKernel (A ∪ B)
    (t := fun i => if i ∈ A then {1} else {0})
    (fun i _ => by split_ifs <;> exact measurableSet_singleton _)
  have h2 : {x : ℕ → ℝ | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
      Set.pi (↑(A ∪ B)) (fun i => if i ∈ A then {1} else {0}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨ha, hb⟩ i hi
      by_cases hiA : i ∈ A
      · simpa [hiA] using ha i hiA
      · simpa [hiA] using hb i (hi.resolve_left hiA)
    · intro h
      refine ⟨fun i hi => by simpa [hi] using h i (Or.inl hi), fun i hi => ?_⟩
      simpa [Finset.disjoint_right.1 hAB hi] using h i (Or.inr hi)
  rw [h2, h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  have h3 : ∏ i ∈ A, (bernoulliKernel p).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ A, (p : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [hi, bernoulliKernel_real_one])
  have h4 : ∏ i ∈ B, (bernoulliKernel p).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ B, (1 - p : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [Finset.disjoint_right.1 hAB hi, bernoulliKernel_real_zero])
  rw [Finset.prod_union hAB, h3, h4, Finset.prod_const, Finset.prod_const]

/-- Under a mixture, the variables in a finite set `S` of indices are all equal to one with
probability `∫ p ^ |S| dμ`: the moments of the mixing measure. -/
theorem coinMixture_real_ones (μ : Measure unitInterval) (S : Finset ℕ) :
    (coinMixture μ).real {x | ∀ i ∈ S, x i = 1} = ∫ p, (p : ℝ) ^ S.card ∂μ := by
  have h := claim_6_3_3_pattern_probability μ (Finset.disjoint_empty_right S)
  simpa using h

/-- The events "all variables with index in `S` are equal to one" determine a law on 0-1
sequences. -/
theorem zeroOne_law_ext {Q₁ Q₂ : Measure (ℕ → ℝ)} [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] (h₁ : ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q₁)
    (h₂ : ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q₂)
    (h : ∀ S : Finset ℕ, Q₁ {x | ∀ i ∈ S, x i = 1} = Q₂ {x | ∀ i ∈ S, x i = 1}) : Q₁ = Q₂ := by
  classical
  let enc : (ℕ → ℝ) → (ℕ → Bool) := fun x i => decide (x i = 1)
  let dec : (ℕ → Bool) → (ℕ → ℝ) := fun y i => if y i then 1 else 0
  have henc : Measurable enc := by
    refine Measurable.of_eval fun i => measurable_to_bool ?_
    have : (fun x : ℕ → ℝ => decide (x i = 1)) ⁻¹' {true} = {x | x i = 1} := by
      ext x; simp
    rw [this]
    exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hdec : Measurable dec := by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply i)
  have hround : ∀ Q : Measure (ℕ → ℝ), ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q →
      (Q.map enc).map dec = Q := by
    intro Q hQ
    rw [Measure.map_map hdec henc]
    conv_rhs => rw [← Measure.map_id (μ := Q)]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.2 hQ] with x hx
    funext i
    rcases hx i with h0 | h0 <;> simp [enc, dec, h0]
  have hS : ∀ S : Finset ℕ, MeasurableSet {y : ℕ → Bool | ∀ i ∈ S, y i = true} := by
    intro S
    have : {y : ℕ → Bool | ∀ i ∈ S, y i = true} = Set.pi (↑S) (fun _ => {true}) := by
      ext y
      simp
    rw [this]
    exact .pi S.countable_toSet (fun _ _ => measurableSet_singleton _)
  have hkey : Q₁.map enc = Q₂.map enc := by
    refine ext_of_generate_finite
      (Set.range fun S : Finset ℕ => {y : ℕ → Bool | ∀ i ∈ S, y i = true}) ?_ ?_ ?_ ?_
    · refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
      · refine Measurable.comap_le (@measurable_to_bool _ (_) _ ?_)
        refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, ?_⟩
        ext y
        simp
      · rintro _ ⟨S, rfl⟩
        exact hS S
    · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _
      refine ⟨S ∪ T, ?_⟩
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
        fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
    · rintro _ ⟨S, rfl⟩
      have hp : enc ⁻¹' {y : ℕ → Bool | ∀ i ∈ S, y i = true} = {x | ∀ i ∈ S, x i = 1} := by
        ext x
        simp [enc]
      rw [Measure.map_apply henc (hS S), Measure.map_apply henc (hS S), hp, h S]
    · rw [Measure.map_apply henc .univ, Measure.map_apply henc .univ]
      simp
  rw [← hround Q₁ h₁, ← hround Q₂ h₂, hkey]

end Gilboa.Exchangeability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The law of large numbers for mixtures of i.i.d. sequences

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (p. 66): the sample average of a
mixture of i.i.d. sequences converges with probability one to the conditional expectation given the
parameter, not to a constant.

* `sampleMean x n`: the average of the first `n` terms of the sequence `x`;
* the law of large numbers for a mixture with an arbitrary parameter space, for real variables with
  a finite conditional mean;
* `limitFrequency x`: the limit of the sample averages of a 0-1 sequence, as a point of `[0, 1]`;
* under a mixture of Bernoulli sequences the limit frequency is the parameter, so the parameter is
  a function of the sequence, and the mixing measure is the law of the limit frequency.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- The average of the first `n` terms of a sequence (Gilboa, p. 66). -/
noncomputable def sampleMean (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, x i) / n

/-- The sample average is a measurable function of the sequence. -/
theorem measurable_sampleMean (n : ℕ) : Measurable (fun x : ℕ → ℝ => sampleMean x n) := by
  unfold sampleMean
  fun_prop

/-- For a known parameter the strong law of large numbers holds: the sample average converges to
the mean with probability one. -/
theorem iid_sampleMean_tendsto (κ : Kernel Θ ℝ) [IsMarkovKernel κ] {θ : Θ}
    (hint : Integrable (fun y => y) (κ θ)) :
    ∀ᵐ x ∂(iidKernel κ θ), Tendsto (sampleMean x) atTop (𝓝 (∫ y, y ∂(κ θ))) := by
  rw [iidKernel_apply]
  have hmap : ∀ i : ℕ, (Measure.infinitePi (fun _ : ℕ => κ θ)).map (fun x => x i) = κ θ :=
    fun i => Measure.infinitePi_map_eval _ i
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i)
      (Measure.infinitePi (fun _ : ℕ => κ θ)) :=
    iIndepFun_infinitePi (X := fun _ y => y) (fun _ => measurable_id)
  have h0 : Integrable (fun x : ℕ → ℝ => x 0) (Measure.infinitePi (fun _ : ℕ => κ θ)) := by
    have h1 : Integrable (fun y : ℝ => y)
        ((Measure.infinitePi (fun _ : ℕ => κ θ)).map (fun x => x 0)) := by rwa [hmap 0]
    exact h1.comp_measurable (by fun_prop)
  have h2 := strong_law_ae_real (fun (i : ℕ) (x : ℕ → ℝ) => x i) h0
    (fun i j hij => hind.indepFun hij)
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap i, hmap 0]⟩)
  have h3 : ∫ x : ℕ → ℝ, x 0 ∂(Measure.infinitePi (fun _ : ℕ => κ θ)) = ∫ y, y ∂(κ θ) := by
    have h4 : IdentDistrib (fun x : ℕ → ℝ => x 0) (fun y : ℝ => y)
        (Measure.infinitePi (fun _ : ℕ => κ θ)) (κ θ) :=
      ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable,
        (hmap 0).trans Measure.map_id.symm⟩
    exact h4.integral_eq
  rw [h3] at h2
  exact h2

/-- **Law of large numbers for mixtures** (Gilboa, p. 66): when the variables are i.i.d. given a
parameter `θ` in an arbitrary space, with a finite mean for almost every `θ`, the sample average
converges with probability one to the conditional mean `∫ y ∂(κ θ)` given the parameter. The
statement is about the joint law of the parameter and the sequence. -/
theorem claim_6_3_3_lln_mixture (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ ℝ)
    [IsMarkovKernel κ] (hint : ∀ᵐ θ ∂μ, Integrable (fun y => y) (κ θ)) :
    ∀ᵐ q ∂(μ ⊗ₘ iidKernel κ), Tendsto (sampleMean q.2) atTop (𝓝 (∫ y, y ∂(κ q.1))) := by
  have hg : Measurable (fun θ => ∫ y, y ∂(κ θ)) :=
    (StronglyMeasurable.integral_kernel (κ := κ) stronglyMeasurable_id).measurable
  have hm : MeasurableSet {q : Θ × (ℕ → ℝ) |
      Tendsto (sampleMean q.2) atTop (𝓝 (∫ y, y ∂(κ q.1)))} :=
    measurableSet_tendsto_fun (fun n => (measurable_sampleMean n).comp measurable_snd)
      (hg.comp measurable_fst)
  rw [Measure.ae_compProd_iff hm]
  filter_upwards [hint] with θ hθ using iid_sampleMean_tendsto κ hθ

/-- The limit of the sample averages of a sequence, as a point of `[0, 1]`. The upper limit is used
so that it is defined for every sequence. -/
noncomputable def limitFrequency (x : ℕ → ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (limsup (sampleMean x) atTop)

/-- The limit frequency is a measurable function of the sequence. -/
theorem measurable_limitFrequency : Measurable limitFrequency :=
  continuous_projIcc.measurable.comp (Measurable.limsup measurable_sampleMean)

/-- When the sample averages converge to a point of `[0, 1]`, this point is the limit frequency. -/
theorem limitFrequency_eq {x : ℕ → ℝ} {p : unitInterval}
    (h : Tendsto (sampleMean x) atTop (𝓝 (p : ℝ))) : limitFrequency x = p := by
  rw [limitFrequency, h.limsup_eq, Set.projIcc_val]

/-- Given the parameter `p`, the sample average of the 0-1 variables converges to `p` with
probability one. -/
theorem coin_sampleMean_tendsto (p : unitInterval) :
    ∀ᵐ x ∂(iidKernel bernoulliKernel p), Tendsto (sampleMean x) atTop (𝓝 (p : ℝ)) := by
  have h := iid_sampleMean_tendsto bernoulliKernel (θ := p)
    (by rw [bernoulliKernel_apply]; exact integrable_bernoulliMeasure 1 0 p _)
  rwa [bernoulliKernel_mean] at h

/-- In the joint law of the parameter and the 0-1 variables, the sample average converges to the
parameter with probability one. -/
theorem claim_6_3_3_lln_coin_mixture (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    ∀ᵐ q ∂(μ ⊗ₘ iidKernel bernoulliKernel), Tendsto (sampleMean q.2) atTop (𝓝 (q.1 : ℝ)) := by
  have h := claim_6_3_3_lln_mixture μ bernoulliKernel (Eventually.of_forall fun p => by
    rw [bernoulliKernel_apply]; exact integrable_bernoulliMeasure 1 0 p _)
  simpa only [bernoulliKernel_mean] using h

/-- The joint law of the limit frequency and the sequence, under a mixture of Bernoulli sequences,
is the joint law of the parameter and the sequence. -/
theorem coinMixture_map_limitFrequency (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    (coinMixture μ).map (fun x => (limitFrequency x, x)) = μ ⊗ₘ iidKernel bernoulliKernel := by
  have hL := measurable_limitFrequency
  rw [coinMixture, mixture_eq_snd, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← Measure.map_id (μ := μ ⊗ₘ iidKernel bernoulliKernel)]
  refine Measure.map_congr ?_
  filter_upwards [claim_6_3_3_lln_coin_mixture μ] with q hq
  simp [limitFrequency_eq hq]

/-- The mixing measure is the law of the limit frequency. -/
theorem coinMixture_limitFrequency_law (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    (coinMixture μ).map limitFrequency = μ := by
  have hL := measurable_limitFrequency
  have h := congrArg (Measure.map Prod.fst) (coinMixture_map_limitFrequency μ)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h.trans (Measure.fst_compProd μ _)

/-- **The mixing measure is unique**: different measures on `[0, 1]` give different laws of the
sequence of 0-1 variables. -/
theorem coinMixture_injective {μ ν : Measure unitInterval} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : coinMixture μ = coinMixture ν) : μ = ν := by
  rw [← coinMixture_limitFrequency_law μ, h, coinMixture_limitFrequency_law ν]

end Gilboa.Exchangeability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# de Finetti's theorem for 0-1 variables

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (p. 65): mixing i.i.d. sequences is
the only way to generate exchangeable sequences. The theorem is proved for variables with the
values 0 and 1.

* the `k`-th moment of the average of the first `n` variables tends to the probability that `k`
  distinct variables are all equal to one;
* the laws of the averages on `[0, 1]` have a limit point (compactness of the probability measures
  on a compact space), and its moments are these probabilities;
* `claim_6_3_3_de_finetti`: the sequence is exchangeable exactly when there is a probability `μ`
  on `[0, 1]` such that the law of the sequence is the `μ`-mixture of Bernoulli i.i.d. laws, and
  this `μ` is unique;
* the same theorem for laws on the space of sequences, and in the form of the probabilities of
  finite patterns.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of the product of the first `k` variables; for 0-1 variables it is the probability
that they are all equal to one. -/
noncomputable def jointOnes (X : ℕ → Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, ∏ i : Fin k, X i ω ∂P

/-- With probability one all the variables are 0 or 1 at the same time. -/
theorem zeroOneValued_ae {X : ℕ → Ω → ℝ} {P : Measure Ω} (h01 : ZeroOneValued X P) :
    ∀ᵐ ω ∂P, ∀ i, X i ω = 0 ∨ X i ω = 1 := ae_all_iff.2 h01

/-- A product of numbers equal to 0 or 1 lies in `[0, 1]`. -/
theorem zeroOne_prod_mem {ι : Type*} (s : Finset ι) {x : ι → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) :
    ∏ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => by rcases h i with h | h <;> simp [h]
  exact ⟨Finset.prod_nonneg fun i _ => (h0 i).1,
    Finset.prod_le_one₀ (fun i _ => (h0 i).1) (fun i _ => (h0 i).2)⟩

/-- Products of 0-1 variables are integrable. -/
theorem zeroOne_prod_integrable {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : Integrable (fun ω => ∏ i ∈ s, X (f i) ω) P := by
  refine Integrable.of_bound (C := 1)
    (Finset.measurable_prod s fun i _ => hX (f i)).aestronglyMeasurable ?_
  filter_upwards [zeroOneValued_ae h01] with ω hω
  have h := zeroOne_prod_mem s (x := fun i => X (f i) ω) (fun i => hω (f i))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h.1], h.2⟩

/-- For an exchangeable sequence the mean of a product of distinct variables depends only on their
number. -/
theorem exchangeable_integral_prod {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hf : Function.Injective f) :
    ∫ ω, ∏ i, X (f i) ω ∂P = jointOnes X P (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  have h1 := exchangeable_map_injective hX h hf (g := fun i => (e i : ℕ))
    (Fin.val_injective.comp e.injective)
  have h2 := congrArg (fun m => ∫ x : ι → ℝ, ∏ i, x i ∂m) h1
  have hm : Measurable (fun x : ι → ℝ => ∏ i, x i) := by fun_prop
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable,
    integral_map (by fun_prop) hm.aestronglyMeasurable] at h2
  rw [h2, jointOnes]
  congr 1
  funext ω
  exact Equiv.prod_comp e (fun i => X i ω)

/-- The average of 0-1 variables lies in `[0, 1]`. -/
theorem sampleMean_mem {x : ℕ → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) (n : ℕ) :
    sampleMean x n ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => by rcases h i with h | h <;> simp [h]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h0 i).1) (Nat.cast_nonneg n), ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  calc ∑ i ∈ Finset.range n, x i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (h0 i).2
    _ = n := by simp

/-- The number of maps from `k` points to `n` points that are not injective. -/
theorem card_not_injective (k n : ℕ) :
    ((Finset.univ.filter fun p : Fin k → Fin n => ¬ Function.Injective p).card : ℝ) =
      (n : ℝ) ^ k - n.descFactorial k := by
  classical
  have h1 : (Finset.univ.filter fun p : Fin k → Fin n => Function.Injective p).card =
      n.descFactorial k := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq]
    simp
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun p : Fin k → Fin n => Function.Injective p)
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  have h3 : (n.descFactorial k : ℝ) + ((Finset.univ.filter
      fun p : Fin k → Fin n => ¬ Function.Injective p).card : ℝ) = (n : ℝ) ^ k := by
    exact_mod_cast h2
  linarith

/-- The `k`-th moment of the average of the first `n` variables differs from the probability of
`k` ones by at most the share of the `k`-tuples of indices that have a repetition. -/
theorem sampleMean_moment_bound {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) (k : ℕ) {n : ℕ}
    (hn : 0 < n) :
    |∫ ω, (sampleMean (fun i => X i ω) n) ^ k ∂P - jointOnes X P k| ≤
      1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k := by
  classical
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have h1 : ∀ ω, (sampleMean (fun i => X i ω) n) ^ k =
      (∑ p : Fin k → Fin n, ∏ i, X (p i) ω) / (n : ℝ) ^ k := by
    intro ω
    rw [sampleMean, div_pow, Finset.sum_range (fun i => X i ω), Finset.sum_pow',
      Fintype.piFinset_univ]
  have hint : ∀ p : Fin k → Fin n, Integrable (fun ω => ∏ i, X (p i) ω) P :=
    fun p => zeroOne_prod_integrable hX h01 Finset.univ (fun i => (p i : ℕ))
  have hbd : ∀ p : Fin k → Fin n, ∫ ω, ∏ i, X (p i) ω ∂P ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hae : ∀ᵐ ω ∂P, ∏ i, X (p i) ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [zeroOneValued_ae h01] with ω hω
      exact zeroOne_prod_mem Finset.univ (x := fun i => X (p i) ω) (fun i => hω (p i))
    refine ⟨integral_nonneg_of_ae (hae.mono fun ω hω => hω.1), ?_⟩
    calc ∫ ω, ∏ i, X (p i) ω ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono_ae (hint p) (integrable_const _) (hae.mono fun ω hω => hω.2)
      _ = 1 := by simp
  have hinj : ∀ p : Fin k → Fin n, Function.Injective p →
      ∫ ω, ∏ i, X (p i) ω ∂P = jointOnes X P k := by
    intro p hp
    have := exchangeable_integral_prod hX h (f := fun i => (p i : ℕ)) (Fin.val_injective.comp hp)
    simpa using this
  have hJ : jointOnes X P k ∈ Set.Icc (0 : ℝ) 1 := by
    have hae : ∀ᵐ ω ∂P, ∏ i : Fin k, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [zeroOneValued_ae h01] with ω hω
      exact zeroOne_prod_mem Finset.univ (x := fun i : Fin k => X i ω) (fun i => hω i)
    refine ⟨integral_nonneg_of_ae (hae.mono fun ω hω => hω.1), ?_⟩
    calc ∫ ω, ∏ i : Fin k, X i ω ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono_ae (zeroOne_prod_integrable hX h01 Finset.univ (fun i : Fin k => (i : ℕ)))
            (integrable_const _) (hae.mono fun ω hω => hω.2)
      _ = 1 := by simp
  simp_rw [h1]
  rw [integral_div, integral_finsetSum _ (fun p _ => hint p)]
  have h2 : (∑ p : Fin k → Fin n, ∫ ω, ∏ i, X (p i) ω ∂P) / (n : ℝ) ^ k - jointOnes X P k =
      (∑ p : Fin k → Fin n, (∫ ω, ∏ i, X (p i) ω ∂P - jointOnes X P k)) / (n : ℝ) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp
  have h3 : |∑ p : Fin k → Fin n, (∫ ω, ∏ i, X (p i) ω ∂P - jointOnes X P k)| ≤
      (n : ℝ) ^ k - n.descFactorial k := by
    rw [← card_not_injective k n, Finset.card_filter, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    by_cases hp : Function.Injective p
    · simp [hinj p hp, hp]
    · have h4 := hbd p
      simp only [hp, not_false_eq_true, ite_true, Nat.cast_one]
      rw [abs_le]
      exact ⟨by linarith [h4.1, hJ.2], by linarith [h4.2, hJ.1]⟩
  rw [h2, abs_div, abs_of_pos hnk, div_le_iff₀ hnk, sub_mul, div_mul_cancel₀ _ hnk.ne', one_mul]
  exact h3

/-- The moments of the averages converge to the probabilities of ones. -/
theorem sampleMean_moment_tendsto {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) (k : ℕ) :
    Tendsto (fun n => ∫ ω, (sampleMean (fun i => X i ω) n) ^ k ∂P) atTop
      (𝓝 (jointOnes X P k)) := by
  have h1 : Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
    have h2 := isEquivalent_descFactorial k
    rwa [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop 0).mono fun n hn => by positivity)] at h2
  have h2 : Tendsto (fun n : ℕ => 1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using h1.const_sub 1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq]
  exact sampleMean_moment_bound hX h01 h k hn

/-- There is a probability measure on `[0, 1]` whose moments are the probabilities that `k`
distinct variables of the exchangeable sequence are all equal to one. -/
theorem exists_measure_moments {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      ∀ k : ℕ, ∫ p, (p : ℝ) ^ k ∂μ = jointOnes X P k := by
  let A : ℕ → Ω → unitInterval :=
    fun n ω => Set.projIcc 0 1 zero_le_one (sampleMean (fun i => X i ω) n)
  have hA : ∀ n, Measurable (A n) := fun n =>
    continuous_projIcc.measurable.comp ((measurable_sampleMean n).comp (by fun_prop))
  let ν : ℕ → ProbabilityMeasure unitInterval := fun n => ⟨P.map (A n), inferInstance⟩
  let U := (hyperfilter ℕ).map ν
  have hU : Tendsto ν (hyperfilter ℕ : Filter ℕ) (𝓝 U.lim) := U.le_nhds_lim
  refine ⟨U.lim, inferInstance, fun k => ?_⟩
  let f : BoundedContinuousFunction unitInterval ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p => (p : ℝ) ^ k, by fun_prop⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hU) f
  have h2 : ∀ n, ∫ p, f p ∂(ν n : Measure unitInterval) =
      ∫ ω, (sampleMean (fun i => X i ω) n) ^ k ∂P := by
    intro n
    have h3 : ∫ p, f p ∂(P.map (A n)) = ∫ ω, f (A n ω) ∂P :=
      integral_map (hA n).aemeasurable f.continuous.aestronglyMeasurable
    refine h3.trans (integral_congr_ae ?_)
    filter_upwards [zeroOneValued_ae h01] with ω hω
    have h4 := Set.projIcc_of_mem (zero_le_one (α := ℝ)) (sampleMean_mem hω n)
    simp [f, A, h4]
  simp_rw [h2] at h1
  exact tendsto_nhds_unique h1
    ((sampleMean_moment_tendsto hX h01 h k).mono_left Nat.hyperfilter_le_atTop)

/-- For 0-1 variables the probability that all variables with index in `S` are equal to one is the
mean of their product. -/
theorem zeroOne_real_ones {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (h01 : ZeroOneValued X P) (S : Finset ℕ) :
    P.real {ω | ∀ i ∈ S, X i ω = 1} = ∫ ω, ∏ i ∈ S, X i ω ∂P := by
  have hm : MeasurableSet {ω | ∀ i ∈ S, X i ω = 1} := by
    have h1 : {ω | ∀ i ∈ S, X i ω = 1} = ⋂ i ∈ S, X i ⁻¹' {1} := by
      ext ω
      simp
    rw [h1]
    exact S.measurableSet_biInter fun i _ => hX i (measurableSet_singleton _)
  rw [← integral_indicator_one hm]
  refine integral_congr_ae ?_
  filter_upwards [zeroOneValued_ae h01] with ω hω
  by_cases hS : ∀ i ∈ S, X i ω = 1
  · rw [Set.indicator_of_mem (by exact hS), Finset.prod_congr rfl hS]
    simp
  · rw [Set.indicator_of_notMem (by exact hS)]
    push Not at hS
    obtain ⟨i, hi, hne⟩ := hS
    exact (Finset.prod_eq_zero hi ((hω i).resolve_right hne)).symm

/-- The law of a sequence of 0-1 variables is concentrated on 0-1 sequences. -/
theorem zeroOneValued_map {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i)) :
    ZeroOneValued X P ↔
      ZeroOneValued (fun i (x : ℕ → ℝ) => x i) (P.map (fun ω i => X i ω)) := by
  refine forall_congr' fun i => ?_
  have hm : MeasurableSet {x : ℕ → ℝ | x i = 0 ∨ x i = 1} :=
    ((Set.toFinite {(0 : ℝ), 1}).measurableSet).preimage (measurable_pi_apply i)
  rw [ae_map_iff (by fun_prop) hm]

/-- **de Finetti's theorem, existence** (Gilboa, p. 65): the law of an exchangeable sequence of
0-1 variables is a mixture of the laws of Bernoulli i.i.d. sequences. -/
theorem claim_6_3_3_de_finetti_exists {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      P.map (fun ω i => X i ω) = coinMixture μ := by
  obtain ⟨μ, hμ, hmom⟩ := exists_measure_moments hX h01 h
  refine ⟨μ, hμ, ?_⟩
  refine zeroOne_law_ext ((zeroOneValued_map hX).1 h01) (coinMixture_zeroOneValued μ) fun S => ?_
  rw [← measureReal_eq_measureReal_iff, coinMixture_real_ones, hmom]
  have hm : MeasurableSet {x : ℕ → ℝ | ∀ i ∈ S, x i = 1} := by
    have h1 : {x : ℕ → ℝ | ∀ i ∈ S, x i = 1} = Set.pi (↑S) (fun _ => {1}) := by
      ext x
      simp
    rw [h1]
    exact .pi S.countable_toSet (fun _ _ => measurableSet_singleton _)
  rw [map_measureReal_apply (by fun_prop) hm]
  have h2 := exchangeable_integral_prod hX h (f := fun i : S => (i : ℕ)) Subtype.val_injective
  rw [Fintype.card_coe] at h2
  rw [← h2]
  refine (zeroOne_real_ones hX h01 S).trans ?_
  congr 1
  funext ω
  exact (Finset.prod_coe_sort S (fun i => X i ω)).symm

/-- **de Finetti's theorem** for 0-1 variables (Gilboa, p. 65): a sequence of 0-1 random variables
on any probability space is exchangeable if and only if there is one and only one probability
measure `μ` on `[0, 1]` such that the sequence has the law of variables that are i.i.d. `B(p)`
given a parameter `p` drawn from `μ`. -/
theorem claim_6_3_3_de_finetti {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) :
    Exchangeable X P ↔ ∃! μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      P.map (fun ω i => X i ω) = coinMixture μ := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
    refine ⟨μ, ⟨hμ, hlaw⟩, ?_⟩
    rintro ν ⟨hν, hlaw'⟩
    exact coinMixture_injective (hlaw'.symm.trans hlaw)
  · rintro ⟨μ, ⟨_, hlaw⟩, -⟩
    exact claim_6_3_3_mixture_exchangeable_variables hX μ bernoulliKernel hlaw

/-- **de Finetti's theorem for laws on sequences**: a probability on the space of sequences that is
concentrated on 0-1 sequences is exchangeable if and only if it is the mixture of Bernoulli i.i.d.
laws for one and only one mixing probability on `[0, 1]`. -/
theorem claim_6_3_3_de_finetti_law {Q : Measure (ℕ → ℝ)} [IsProbabilityMeasure Q]
    (h01 : ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q) :
    Exchangeable (fun (i : ℕ) (x : ℕ → ℝ) => x i) Q ↔
      ∃! μ : Measure unitInterval, IsProbabilityMeasure μ ∧ Q = coinMixture μ := by
  have h := claim_6_3_3_de_finetti (P := Q) (fun i => measurable_pi_apply i) h01
  have h1 : Q.map (fun (x : ℕ → ℝ) i => x i) = Q := Measure.map_id
  rwa [h1] at h

/-- **de Finetti's theorem, probabilities of finite patterns**: for an exchangeable sequence of 0-1
variables there is a probability `μ` on `[0, 1]` such that every pattern with ones at the indices
in `A` and zeros at those in `B` has probability `∫ p ^ |A| (1 - p) ^ |B| dμ`. -/
theorem claim_6_3_3_de_finetti_patterns {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ ∀ A B : Finset ℕ, Disjoint A B →
      P.real {ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} =
        ∫ p, (p : ℝ) ^ A.card * (1 - p) ^ B.card ∂μ := by
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  refine ⟨μ, hμ, fun A B hAB => ?_⟩
  rw [← claim_6_3_3_pattern_probability μ hAB, ← hlaw, map_measureReal_apply (by fun_prop)]
  · rfl
  · have h1 : {x : ℕ → ℝ | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
        Set.pi (↑A) (fun _ => {1}) ∩ Set.pi (↑B) (fun _ => {0}) := by
      ext x
      simp
    rw [h1]
    exact (MeasurableSet.pi A.countable_toSet (fun _ _ => measurableSet_singleton _)).inter
      (.pi B.countable_toSet (fun _ _ => measurableSet_singleton _))

end Gilboa.Exchangeability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The parameter: independence given `p` and the law of large numbers

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 65-66). An exchangeable sequence
can be thought of as i.i.d. *given* a parameter `p`, and the sample average converges with
probability one to the conditional expectation of any one of the variables given `p`.

* `IIDGiven T X κ P`: given the random parameter `T` (in any measurable space), the variables are
  i.i.d. with law `κ T`;
* its consequences: the conditional probabilities of finite-dimensional events are products,
  conditional independence in the sense of Mathlib, the conditional expectation of each variable,
  and the law of large numbers with the conditional expectation as the limit;
* `parameter X`: the limit of the sample averages; for an exchangeable sequence of 0-1 variables
  the sequence is i.i.d. `B(p)` given `p = parameter X`, the law of `p` is the mixing measure, and
  `p` is the only such parameter with values in `[0, 1]`, up to events of probability zero.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω Θ E : Type*} [mΩ : MeasurableSpace Ω] [mΘ : MeasurableSpace Θ]
  [mE : MeasurableSpace E]

/-- **Independent and identically distributed given a parameter** (Gilboa, p. 65 and footnote 33):
the joint law of the parameter `T` and the sequence `X` is obtained by drawing `T` from its law and
then drawing the variables independently from `κ T`. -/
def IIDGiven (T : Ω → Θ) (X : ℕ → Ω → E) (κ : Kernel Θ E) [IsMarkovKernel κ]
    (P : Measure Ω) : Prop :=
  P.map (fun ω => (T ω, fun i => X i ω)) = P.map T ⊗ₘ iidKernel κ

/-- A sequence that is i.i.d. given a parameter has the law of the mixture, the mixing measure
being the law of the parameter. -/
theorem IIDGiven.law {T : Ω → Θ} {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) : P.map (fun ω i => X i ω) = mixture (P.map T) κ := by
  have h1 := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h1
  rw [mixture_eq_snd]
  exact h1

/-- A sequence that is i.i.d. given a parameter is exchangeable. -/
theorem IIDGiven.exchangeable {T : Ω → Θ} {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) : Exchangeable X P :=
  claim_6_3_3_mixture_exchangeable_variables hX _ κ (h.law hT hX)

/-- For every prior on the parameter and every family of laws there is a model: the parameter and
the sequence are the coordinates of the product space. -/
theorem iidGiven_model (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ E)
    [IsMarkovKernel κ] :
    IIDGiven (fun q : Θ × (ℕ → E) => q.1) (fun i q => q.2 i) κ (μ ⊗ₘ iidKernel κ) ∧
      (μ ⊗ₘ iidKernel κ).map (fun q => q.1) = μ := by
  have h1 : (μ ⊗ₘ iidKernel κ).map (fun q => q.1) = μ := Measure.fst_compProd μ _
  refine ⟨?_, h1⟩
  rw [IIDGiven, h1]
  exact Measure.map_id

/-- The conditional law of the sequence given the parameter is the i.i.d. law. -/
theorem IIDGiven.condDistrib_eq [StandardBorelSpace E] [Nonempty E] {T : Ω → Θ} {X : ℕ → Ω → E}
    {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Measurable T) (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) :
    ∀ᵐ ω ∂P, condDistrib (fun ω i => X i ω) T P (T ω) = iidKernel κ (T ω) :=
  ae_of_ae_map hT.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd hT.aemeasurable (by fun_prop) h)

/-- **Conditional independence given the parameter** (Gilboa, p. 65): given the parameter, the
probability that the variables with index in `S` fall in the sets `t i` is the product of the
probabilities `κ T (t i)`. -/
theorem claim_6_3_3_conditional_product [StandardBorelSpace E] [Nonempty E] {T : Ω → Θ}
    {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Measurable T) (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (S : Finset ℕ)
    {t : ℕ → Set E} (ht : ∀ i ∈ S, MeasurableSet (t i)) :
    P⟦⋂ i ∈ S, X i ⁻¹' t i | mΘ.comap T⟧ =ᵐ[P] fun ω => ∏ i ∈ S, (κ (T ω)).real (t i) := by
  have hm : MeasurableSet (Set.pi (↑S) t) := .pi S.countable_toSet (fun i hi => ht i hi)
  have h1 : (fun ω i => X i ω) ⁻¹' (Set.pi (↑S) t) = ⋂ i ∈ S, X i ⁻¹' t i := by
    ext ω
    simp
  have h2 := condDistrib_ae_eq_condExp (μ := P) hT (measurable_pi_iff.2 hX) hm
  rw [h1] at h2
  refine h2.symm.trans ?_
  filter_upwards [h.condDistrib_eq hT hX] with ω hω
  rw [hω, iidKernel_apply, measureReal_def, Measure.infinitePi_pi _ ht, ENNReal.toReal_prod]
  rfl

/-- **Identical distribution given the parameter**: the conditional law of every variable is
`κ T`, the same for all of them. -/
theorem claim_6_3_3_conditional_marginal [StandardBorelSpace E] [Nonempty E] {T : Ω → Θ}
    {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Measurable T) (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (i : ℕ)
    {t : Set E} (ht : MeasurableSet t) :
    P⟦X i ⁻¹' t | mΘ.comap T⟧ =ᵐ[P] fun ω => (κ (T ω)).real t := by
  have h1 := claim_6_3_3_conditional_product hT hX h {i} (t := fun _ => t) (fun _ _ => ht)
  simpa using h1

/-- The variables are conditionally independent given the parameter, in the sense of Mathlib's
`iCondIndepFun` (which needs a standard Borel probability space). -/
theorem claim_6_3_3_iCondIndepFun [StandardBorelSpace Ω] [StandardBorelSpace E] [Nonempty E]
    {T : Ω → Θ} {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) : iCondIndepFun (mΘ.comap T) hT.comap_le X P := by
  rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ => mE) X hX]
  intro S t ht
  refine (claim_6_3_3_conditional_product hT hX h S ht).trans ?_
  have h1 : ∀ᵐ ω ∂P, ∀ i ∈ S, (P⟦X i ⁻¹' t i | mΘ.comap T⟧) ω = (κ (T ω)).real (t i) := by
    exact (S.eventually_all).2 fun i hi => claim_6_3_3_conditional_marginal hT hX h i (ht i hi)
  filter_upwards [h1] with ω hω
  rw [Finset.prod_apply]
  exact (Finset.prod_congr rfl hω).symm

/-- When the variables are integrable, almost every conditional law has a finite mean. -/
theorem IIDGiven.integrable_ae {T : Ω → Θ} {X : ℕ → Ω → ℝ} {κ : Kernel Θ ℝ} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) (hint : Integrable (X 0) P) :
    ∀ᵐ θ ∂(P.map T), Integrable (fun y => y) (κ θ) := by
  have hmeas : Measurable (fun ω => (T ω, fun i => X i ω)) := by fun_prop
  have h1 : Integrable (fun q : Θ × (ℕ → ℝ) => q.2 0) (P.map T ⊗ₘ iidKernel κ) := by
    rw [← h, integrable_map_measure (by fun_prop) hmeas.aemeasurable]
    exact hint
  have h2 := ((Measure.integrable_compProd_iff h1.aestronglyMeasurable).1 h1).1
  filter_upwards [h2] with θ hθ
  have h3 : (iidKernel κ θ).map (fun x => x 0) = κ θ := by
    rw [iidKernel_apply]
    exact Measure.infinitePi_map_eval _ 0
  have h4 : IdentDistrib (fun x : ℕ → ℝ => x 0) (fun y : ℝ => y) (iidKernel κ θ) (κ θ) :=
    ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable,
      h3.trans Measure.map_id.symm⟩
  exact h4.integrable_snd hθ

/-- **The conditional expectation of every variable given the parameter** is the mean of `κ T`; it
does not depend on the index `i` (Gilboa, p. 66). -/
theorem claim_6_3_3_conditional_expectation {T : Ω → Θ} {X : ℕ → Ω → ℝ} {κ : Kernel Θ ℝ}
    [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T)
    (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (hint : Integrable (X 0) P) (i : ℕ) :
    P[X i | mΘ.comap T] =ᵐ[P] fun ω => ∫ y, y ∂(κ (T ω)) := by
  have hi : Integrable (X i) P :=
    (claim_6_3_3_identically_distributed hX (h.exchangeable hT hX) 0 i).integrable_snd hint
  have h1 := condExp_ae_eq_integral_condDistrib (μ := P) hT
    (Y := fun ω i => X i ω) (by fun_prop) (f := fun x : ℕ → ℝ => x i)
    (measurable_pi_apply i).stronglyMeasurable hi
  refine h1.trans ?_
  filter_upwards [h.condDistrib_eq hT hX] with ω hω
  rw [hω]
  have h3 : (iidKernel κ (T ω)).map (fun x => x i) = κ (T ω) := by
    rw [iidKernel_apply]
    exact Measure.infinitePi_map_eval _ i
  have h4 : IdentDistrib (fun x : ℕ → ℝ => x i) (fun y : ℝ => y) (iidKernel κ (T ω)) (κ (T ω)) :=
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable,
      h3.trans Measure.map_id.symm⟩
  exact h4.integral_eq

/-- **Law of large numbers for sequences that are i.i.d. given a parameter** (Gilboa, p. 66): for
integrable real variables and a parameter in any measurable space, the sample average converges
with probability one to the conditional expectation, given the parameter, of any one of the
variables. -/
theorem claim_6_3_3_lln_given_parameter {T : Ω → Θ} {X : ℕ → Ω → ℝ} {κ : Kernel Θ ℝ}
    [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T)
    (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (hint : Integrable (X 0) P) (i : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (sampleMean (fun j => X j ω)) atTop (𝓝 ((P[X i | mΘ.comap T]) ω)) := by
  have hTP : IsProbabilityMeasure (P.map T) := inferInstance
  have h1 := claim_6_3_3_lln_mixture (P.map T) κ (h.integrable_ae hT hX hint)
  rw [← h] at h1
  have h2 := ae_of_ae_map (by fun_prop) h1
  filter_upwards [h2, claim_6_3_3_conditional_expectation hT hX h hint i] with ω hω hω'
  rw [hω']
  exact hω

/-- The parameter of a sequence of variables: the limit of its sample averages, in `[0, 1]`. -/
noncomputable def parameter (X : ℕ → Ω → ℝ) (ω : Ω) : unitInterval :=
  limitFrequency (fun i => X i ω)

/-- The parameter is a random variable. -/
theorem measurable_parameter {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (parameter X) :=
  measurable_limitFrequency.comp (measurable_pi_iff.2 hX)

/-- When the law of the sequence is a mixture of Bernoulli sequences, the mixing measure is the law
of the parameter. -/
theorem parameter_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) : P.map (parameter X) = μ := by
  rw [← coinMixture_limitFrequency_law μ, ← hlaw,
    Measure.map_map measurable_limitFrequency (by fun_prop)]
  rfl

/-- **An exchangeable sequence of 0-1 variables is i.i.d. `B(p)` given a parameter `p`**
(Gilboa, p. 65). The parameter is a random variable on the given probability space, the limit of
the sample averages. -/
theorem claim_6_3_3_iid_given_parameter {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    IIDGiven (parameter X) X bernoulliKernel P := by
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  have hL := measurable_limitFrequency
  rw [IIDGiven, parameter_law hX hlaw, ← coinMixture_map_limitFrequency μ, ← hlaw,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Law of large numbers for exchangeable 0-1 variables** (Gilboa, p. 66): the sample average
converges with probability one, and the limit is the parameter `p`. -/
theorem claim_6_3_3_lln_exchangeable {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∀ᵐ ω ∂P, Tendsto (sampleMean (fun i => X i ω)) atTop (𝓝 (parameter X ω : ℝ)) := by
  have hP := measurable_parameter hX
  have hTP : IsProbabilityMeasure (P.map (parameter X)) := inferInstance
  have h1 := claim_6_3_3_lln_coin_mixture (P.map (parameter X))
  rw [← claim_6_3_3_iid_given_parameter hX h01 h] at h1
  exact ae_of_ae_map (by fun_prop) h1

/-- For an exchangeable sequence of 0-1 variables the conditional expectation of every variable
given the parameter is the parameter (Gilboa, p. 66: it does not depend on `i`). -/
theorem claim_6_3_3_condExp_eq_parameter {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P)
    (h : Exchangeable X P) (i : ℕ) :
    P[X i | MeasurableSpace.comap (parameter X) inferInstance] =ᵐ[P]
      fun ω => (parameter X ω : ℝ) := by
  have h0 : Integrable (X 0) P := by
    simpa using zeroOne_prod_integrable hX h01 {0} (fun i => i)
  have h1 := claim_6_3_3_conditional_expectation (measurable_parameter hX) hX
    (claim_6_3_3_iid_given_parameter hX h01 h) h0 i
  simpa only [bernoulliKernel_mean] using h1

/-- **de Finetti's law of large numbers** as the book states it (Gilboa, p. 66), for exchangeable
0-1 variables: the sample average converges with probability one to the conditional expectation of
`X i` given the parameter, for every `i`. Independence is not assumed. -/
theorem claim_6_3_3_lln_condExp {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) (i : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (sampleMean (fun j => X j ω)) atTop
      (𝓝 ((P[X i | MeasurableSpace.comap (parameter X) inferInstance]) ω)) := by
  filter_upwards [claim_6_3_3_lln_exchangeable hX h01 h,
    claim_6_3_3_condExp_eq_parameter hX h01 h i] with ω hω hω'
  rwa [hω']

/-- Given the parameter, ones at the indices in `A` and zeros at those in `B` have conditional
probability `p ^ |A| (1 - p) ^ |B|`. -/
theorem claim_6_3_3_conditional_pattern {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P)
    {A B : Finset ℕ} (hAB : Disjoint A B) :
    P⟦{ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} |
      MeasurableSpace.comap (parameter X) inferInstance⟧ =ᵐ[P]
      fun ω => (parameter X ω : ℝ) ^ A.card * (1 - parameter X ω) ^ B.card := by
  classical
  have h1 := claim_6_3_3_conditional_product (measurable_parameter hX) hX
    (claim_6_3_3_iid_given_parameter hX h01 h) (A ∪ B)
    (t := fun i => if i ∈ A then {1} else {0})
    (fun i _ => by split_ifs <;> exact measurableSet_singleton _)
  have h2 : (⋂ i ∈ A ∪ B, X i ⁻¹' (if i ∈ A then {1} else {0})) =
      {ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_union, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [hi] using h i (Or.inl hi), fun i hi => ?_⟩
      simpa [Finset.disjoint_right.1 hAB hi] using h i (Or.inr hi)
    · rintro ⟨ha, hb⟩ i hi
      by_cases hiA : i ∈ A
      · simpa [hiA] using ha i hiA
      · simpa [hiA] using hb i (hi.resolve_left hiA)
  rw [h2] at h1
  refine h1.trans (Eventually.of_forall fun ω => ?_)
  have h3 : ∏ i ∈ A, (bernoulliKernel (parameter X ω)).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ A, (parameter X ω : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [hi, bernoulliKernel_real_one])
  have h4 : ∏ i ∈ B, (bernoulliKernel (parameter X ω)).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ B, (1 - parameter X ω : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [Finset.disjoint_right.1 hAB hi, bernoulliKernel_real_zero])
  simp only
  rw [Finset.prod_union hAB, h3, h4, Finset.prod_const, Finset.prod_const]

/-- **The parameter is unique**: any random variable `T` in `[0, 1]` given which the variables are
i.i.d. `B(T)` is equal, with probability one, to the limit of the sample averages. -/
theorem claim_6_3_3_parameter_unique {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {T : Ω → unitInterval} (hT : Measurable T)
    (h : IIDGiven T X bernoulliKernel P) : T =ᵐ[P] parameter X := by
  have hTP : IsProbabilityMeasure (P.map T) := inferInstance
  have h1 := claim_6_3_3_lln_coin_mixture (P.map T)
  rw [← h] at h1
  filter_upwards [ae_of_ae_map (by fun_prop) h1] with ω hω
  exact (limitFrequency_eq hω).symm

end Gilboa.Exchangeability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Correlations are due to the unknown parameter

Gilboa, *Theory of Decision under Uncertainty*, Sections 6.3.2-6.3.3 (pp. 62-63 and 65). When 0-1
variables are i.i.d. given `p` and `p` is drawn from `μ`:

* the mean of each variable is the mean of `p`, and the covariance of two variables is the variance
  of `p`, so it is never negative;
* the variables are independent if and only if `p` is known, that is, `μ` is a point mass; it is
  the same to ask that two of the variables are independent, or uncorrelated;
* the sample average converges to a constant with probability one only in that case.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variables whose law is a mixture of Bernoulli sequences are 0-1 variables. -/
theorem zeroOneValued_of_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) : ZeroOneValued X P := by
  rw [zeroOneValued_map hX, hlaw]
  exact coinMixture_zeroOneValued μ

/-- The probability of a finite pattern of ones and zeros, for variables whose law is the mixture
with mixing measure `μ`. -/
theorem pattern_probability_of_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} (hlaw : P.map (fun ω i => X i ω) = coinMixture μ)
    {A B : Finset ℕ} (hAB : Disjoint A B) :
    P.real {ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} =
      ∫ p, (p : ℝ) ^ A.card * (1 - p) ^ B.card ∂μ := by
  rw [← claim_6_3_3_pattern_probability μ hAB, ← hlaw, map_measureReal_apply (by fun_prop)]
  · rfl
  · have h1 : {x : ℕ → ℝ | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
        Set.pi (↑A) (fun _ => {1}) ∩ Set.pi (↑B) (fun _ => {0}) := by
      ext x
      simp
    rw [h1]
    exact (MeasurableSet.pi A.countable_toSet (fun _ _ => measurableSet_singleton _)).inter
      (.pi B.countable_toSet (fun _ _ => measurableSet_singleton _))

/-- The mean of a product of distinct variables is a moment of the mixing measure. -/
theorem integral_prod_of_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) (S : Finset ℕ) :
    ∫ ω, ∏ i ∈ S, X i ω ∂P = ∫ p, (p : ℝ) ^ S.card ∂μ := by
  rw [← zeroOne_real_ones hX (zeroOneValued_of_law hX hlaw)]
  simpa using pattern_probability_of_law hX hlaw (Finset.disjoint_empty_right S)

/-- The mean of each variable is the mean of the parameter. -/
theorem claim_6_3_3_mean {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) (i : ℕ) :
    ∫ ω, X i ω ∂P = ∫ p, (p : ℝ) ∂μ := by
  simpa using integral_prod_of_law hX hlaw {i}

/-- A 0-1 variable is square integrable. -/
theorem zeroOne_memLp {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (i : ℕ) : MemLp (X i) 2 P := by
  refine MemLp.of_bound (hX i).aestronglyMeasurable 1 ?_
  filter_upwards [h01 i] with ω hω
  rcases hω with h | h <;> simp [h]

/-- The parameter is square integrable. -/
theorem unitInterval_memLp (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    MemLp (fun p : unitInterval => (p : ℝ)) 2 μ := by
  refine MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg p.2.1]
  exact p.2.2

/-- **All correlation is due to the unknown parameter** (Gilboa, p. 65): the covariance of two
different variables is the variance of the parameter. -/
theorem claim_6_3_3_covariance {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) {i j : ℕ} (hij : i ≠ j) :
    cov[X i, X j; P] = Var[fun p : unitInterval => (p : ℝ); μ] := by
  have h01 := zeroOneValued_of_law hX hlaw
  have h1 := integral_prod_of_law hX hlaw {i, j}
  simp only [Finset.prod_pair hij, Finset.card_pair hij] at h1
  rw [covariance_eq_sub (zeroOne_memLp hX h01 i) (zeroOne_memLp hX h01 j),
    variance_eq_sub (unitInterval_memLp μ), claim_6_3_3_mean hX hlaw i,
    claim_6_3_3_mean hX hlaw j, sq (∫ p, (p : ℝ) ∂μ)]
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [h1]

/-- Two variables of an infinite exchangeable sequence of 0-1 variables are never negatively
correlated. -/
theorem claim_6_3_3_covariance_nonneg {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) {i j : ℕ}
    (hij : i ≠ j) : 0 ≤ cov[X i, X j; P] := by
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  rw [claim_6_3_3_covariance hX hlaw hij]
  exact variance_nonneg _ _

/-- A parameter with variance zero is known: its law is a point mass. -/
theorem eq_dirac_of_variance_eq_zero {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (h : Var[fun p : unitInterval => (p : ℝ); μ] = 0) : ∃ p, μ = Measure.dirac p := by
  have h1 := ae_eq_integral_of_variance_eq_zero (unitInterval_memLp μ) h
  obtain ⟨q, hq⟩ := h1.exists
  refine ⟨q, ?_⟩
  have h2 : (fun p : unitInterval => p) =ᵐ[μ] fun _ => q := by
    filter_upwards [h1] with p hp
    exact Subtype.ext (hp.trans hq.symm)
  have h3 : μ.map (fun p : unitInterval => p) = μ.map (fun _ => q) := Measure.map_congr h2
  rw [Measure.map_const, measure_univ, one_smul] at h3
  exact Measure.map_id.symm.trans h3

/-- **Independence only when the parameter is known** (Gilboa, pp. 62-63): for 0-1 variables that
are i.i.d. given a parameter drawn from `μ`, the following are equivalent: the variables are
independent; two given variables are independent; they are uncorrelated; `μ` is a point mass. -/
theorem claim_6_3_2_independent_iff_known {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) {μ : Measure unitInterval}
    [IsProbabilityMeasure μ] (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) {i j : ℕ}
    (hij : i ≠ j) :
    [iIndepFun X P, IndepFun (X i) (X j) P, cov[X i, X j; P] = 0,
      ∃ p, μ = Measure.dirac p].TFAE := by
  have h01 := zeroOneValued_of_law hX hlaw
  tfae_have 1 → 2 := fun h => h.indepFun hij
  tfae_have 2 → 3 := fun h =>
    h.covariance_eq_zero (zeroOne_memLp hX h01 i) (zeroOne_memLp hX h01 j)
  tfae_have 3 → 4 := by
    intro h
    rw [claim_6_3_3_covariance hX hlaw hij] at h
    exact eq_dirac_of_variance_eq_zero h
  tfae_have 4 → 1 := by
    rintro ⟨p, rfl⟩
    exact (iid_of_law_mixture_dirac hX bernoulliKernel p hlaw).1
  tfae_finish

/-- **The classical law of large numbers does not apply** when `p` is not known (Gilboa, p. 62): the
sample average converges with probability one to a constant if and only if `μ` is a point mass. -/
theorem claim_6_3_2_constant_limit_iff_known {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) {μ : Measure unitInterval}
    [IsProbabilityMeasure μ] (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) :
    (∃ c : ℝ, ∀ᵐ ω ∂P, Tendsto (sampleMean (fun i => X i ω)) atTop (𝓝 c)) ↔
      ∃ p, μ = Measure.dirac p := by
  have h01 := zeroOneValued_of_law hX hlaw
  have hlln := claim_6_3_3_lln_exchangeable hX h01
    (claim_6_3_3_mixture_exchangeable_variables hX μ bernoulliKernel hlaw)
  have hpar := parameter_law hX hlaw
  constructor
  · rintro ⟨c, hc⟩
    have h1 : ∀ᵐ ω ∂P, (parameter X ω : ℝ) = c := by
      filter_upwards [hc, hlln] with ω h2 h3 using tendsto_nhds_unique h3 h2
    obtain ⟨ω₀, hω₀⟩ := h1.exists
    refine ⟨parameter X ω₀, ?_⟩
    have h2 : parameter X =ᵐ[P] fun _ => parameter X ω₀ := by
      filter_upwards [h1] with ω hω using Subtype.ext (hω.trans hω₀.symm)
    rw [← hpar, Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    have h1 : ∀ᵐ q ∂(P.map (parameter X)), q = p := by
      rw [hpar, ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [hlln, ae_of_ae_map (measurable_parameter hX).aemeasurable h1] with ω h2 h3
    rwa [h3] at h2

end Gilboa.Exchangeability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two examples of exchangeable variables that are not independent

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 64-65).

* The joint distribution of two variables for a known `p`, with the tables for `p = 1/3` and
  `p = 2/3`.
* `p` is `1/3` or `2/3` with equal probability: the table with entries `5/18` and `2/9`.
* `p` is `0` or `1` with equal probability: the table with entries `1/2` and `0`; any one of the
  variables determines all the others.

In both examples the whole infinite sequence is exchangeable, the variables are identically
distributed, and they are not independent; hence the converse of "i.i.d. implies exchangeable" is
false. The tables are proved for any variables with the given mixture as their law, and such
variables exist on any space of the form `(ℕ → ℝ, coinMixture μ)`.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint and marginal probabilities of two different 0-1 variables whose law is a mixture with
mixing measure `μ`: the four cells of the table, then the two marginals of one variable. -/
theorem pair_table {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = ∫ p, (1 - p : ℝ) ^ 2 ∂μ ∧
    P.real {ω | X i ω = 0 ∧ X j ω = 1} = ∫ p, (p : ℝ) * (1 - p) ∂μ ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = ∫ p, (p : ℝ) * (1 - p) ∂μ ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 1} = ∫ p, (p : ℝ) ^ 2 ∂μ ∧
    P.real {ω | X i ω = 0} = ∫ p, (1 - p : ℝ) ∂μ ∧
    P.real {ω | X i ω = 1} = ∫ p, (p : ℝ) ∂μ := by
  have h := fun (A B : Finset ℕ) (hAB : Disjoint A B) => pattern_probability_of_law hX hlaw hAB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Finset.card_pair hij] using h ∅ {i, j} (Finset.disjoint_empty_left _)
  · simpa [and_comm] using h {j} {i} (by simpa using hij.symm)
  · simpa using h {i} {j} (by simpa using hij)
  · simpa [Finset.card_pair hij] using h {i, j} ∅ (Finset.disjoint_empty_right _)
  · simpa using h ∅ {i} (Finset.disjoint_empty_left _)
  · simpa using h {i} ∅ (Finset.disjoint_empty_right _)

/-- The point `1/3` of the unit interval. -/
noncomputable def oneThird : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The point `2/3` of the unit interval. -/
noncomputable def twoThirds : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

/-- The point `1/2` of the unit interval. -/
noncomputable def oneHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The parameter takes the values `a` and `b` with probability `1/2` each. -/
noncomputable abbrev evenPrior (a b : unitInterval) : Measure unitInterval :=
  bernoulliMeasure a b oneHalf

/-- The mean of a function under the prior that puts probability `1/2` on each of two points. -/
theorem integral_evenPrior (a b : unitInterval) (f : unitInterval → ℝ) :
    ∫ p, f p ∂(evenPrior a b) = (f a + f b) / 2 := by
  rw [evenPrior, integral_bernoulliMeasure]
  simp only [oneHalf, smul_eq_mul]
  ring

/-- The table for `p = 1/3` (Gilboa, p. 64): cells `4/9, 2/9, 2/9, 1/9`, marginals `2/3, 1/3`. -/
theorem claim_6_3_3_table_one_third {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (Measure.dirac oneThird)) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 4 / 9 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 2 / 9 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 2 / 9 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 1 / 9 ∧
    P.real {ω | X i ω = 0} = 2 / 3 ∧ P.real {ω | X i ω = 1} = 1 / 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_dirac, oneThird]
  norm_num

/-- The table for `p = 2/3` (Gilboa, p. 64): cells `1/9, 2/9, 2/9, 4/9`, marginals `1/3, 2/3`. -/
theorem claim_6_3_3_table_two_thirds {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (Measure.dirac twoThirds)) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 1 / 9 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 2 / 9 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 2 / 9 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 4 / 9 ∧
    P.real {ω | X i ω = 0} = 1 / 3 ∧ P.real {ω | X i ω = 1} = 2 / 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_dirac, twoThirds]
  norm_num

/-- **First example** (Gilboa, pp. 64-65): `p` is `1/3` or `2/3` with equal probability. The table
of two variables has cells `5/18, 2/9, 2/9, 5/18` and marginals `1/2, 1/2`. -/
theorem claim_6_3_3_table_mixed {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior oneThird twoThirds)) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 5 / 18 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 2 / 9 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 2 / 9 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 5 / 18 ∧
    P.real {ω | X i ω = 0} = 1 / 2 ∧ P.real {ω | X i ω = 1} = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_evenPrior, oneThird, twoThirds]
  norm_num

/-- **Second example** (Gilboa, p. 65): `p` is `0` or `1` with equal probability. The table of two
variables has cells `1/2, 0, 0, 1/2` and marginals `1/2, 1/2`. -/
theorem claim_6_3_3_table_extreme {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior 0 1)) {i j : ℕ} (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 1 / 2 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 0 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 0 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 1 / 2 ∧
    P.real {ω | X i ω = 0} = 1 / 2 ∧ P.real {ω | X i ω = 1} = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_evenPrior, Set.Icc.coe_zero, Set.Icc.coe_one]
  norm_num

/-- A prior that puts probability `1/2` on each of two different points is not a point mass. -/
theorem evenPrior_ne_dirac {a b : unitInterval} (hab : a ≠ b) :
    ¬ ∃ p, evenPrior a b = Measure.dirac p := by
  rintro ⟨p, hp⟩
  have h1 := congrArg (fun m : Measure unitInterval => ∫ q, (q : ℝ) ∂m) hp
  have h2 := congrArg (fun m : Measure unitInterval => ∫ q, (q : ℝ) ^ 2 ∂m) hp
  simp only [integral_evenPrior, integral_dirac] at h1 h2
  refine hab (Subtype.ext ?_)
  have h3 : ((a : ℝ) - b) ^ 2 = 0 := by
    rw [← h1] at h2
    linarith
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

/-- In both examples, and for every prior on two different values of `p`, the variables are
exchangeable and identically distributed, but no two of them are independent (Gilboa, p. 65). -/
theorem claim_6_3_3_two_point_prior {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {a b : unitInterval} (hab : a ≠ b)
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior a b)) :
    Exchangeable X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧
      ∀ i j, i ≠ j → ¬ IndepFun (X i) (X j) P := by
  have h := claim_6_3_3_mixture_exchangeable_variables hX _ bernoulliKernel hlaw
  refine ⟨h, claim_6_3_3_identically_distributed hX h, fun i j hij hind => ?_⟩
  exact evenPrior_ne_dirac hab
    (((claim_6_3_2_independent_iff_known hX hlaw hij).out 2 4).1 hind)

/-- The first example: exchangeable, identically distributed, not independent. -/
theorem claim_6_3_3_first_example {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior oneThird twoThirds)) :
    Exchangeable X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧
      ∀ i j, i ≠ j → ¬ IndepFun (X i) (X j) P :=
  claim_6_3_3_two_point_prior hX (fun h => by
    have := congrArg Subtype.val h
    norm_num [oneThird, twoThirds] at this) hlaw

/-- The second example: exchangeable, identically distributed, not independent. -/
theorem claim_6_3_3_second_example {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior 0 1)) :
    Exchangeable X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧
      ∀ i j, i ≠ j → ¬ IndepFun (X i) (X j) P :=
  claim_6_3_3_two_point_prior hX zero_ne_one hlaw

/-- In the second example one variable determines all the others: with probability one all the
variables are equal (Gilboa, p. 65). -/
theorem claim_6_3_3_extreme_determined {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior 0 1)) :
    ∀ᵐ ω ∂P, ∀ i j, X i ω = X j ω := by
  have h01 := zeroOneValued_of_law hX hlaw
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · subst hij
    exact Eventually.of_forall fun _ => rfl
  obtain ⟨-, h1, h2, -⟩ := claim_6_3_3_table_extreme hX hlaw hij
  rw [measureReal_eq_zero_iff] at h1 h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2,
    h01 i, h01 j] with ω g1 g2 g3 g4
  simp only [not_and] at g1 g2
  rcases g3 with g3 | g3 <;> rcases g4 with g4 | g4
  · rw [g3, g4]
  · exact absurd g4 (g1 g3)
  · exact absurd g4 (g2 g3)
  · rw [g3, g4]

/-- **The converse is false** (Gilboa, p. 64): there is an exchangeable sequence of identically
distributed 0-1 variables that are not independent. The law is the first example of the book. -/
theorem claim_6_3_3_converse_false :
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧
      ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q ∧
      Exchangeable (fun (i : ℕ) (x : ℕ → ℝ) => x i) Q ∧
      (∀ i j : ℕ, IdentDistrib (fun x : ℕ → ℝ => x i) (fun x => x j) Q Q) ∧
      ¬ iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) Q := by
  have h := claim_6_3_3_first_example (P := coinMixture (evenPrior oneThird twoThirds))
    (X := fun i x => x i) (fun i => measurable_pi_apply i) Measure.map_id
  exact ⟨coinMixture (evenPrior oneThird twoThirds), inferInstance,
    coinMixture_zeroOneValued _, h.1, h.2.1, fun hind => h.2.2 0 1 zero_ne_one
      (hind.indepFun zero_ne_one)⟩

end Gilboa.Exchangeability

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A finite exchangeable family need not be a mixture

A companion to Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (p. 65). The book
states de Finetti's theorem for an infinite sequence `X_1, ..., X_n, ...`, and this matters: two
draws without replacement from an urn that contains one ball marked 0 and one ball marked 1 are
exchangeable, but their joint distribution is not a mixture of i.i.d. distributions, and they are
not the first two terms of any infinite exchangeable sequence of 0-1 variables. Their covariance is
`-1/4`, while in an infinite exchangeable sequence it is never negative.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory

/-- The order in which the two balls are drawn: the state `true` means that the ball marked 1 comes
first. The two orders have the same probability. -/
noncomputable abbrev urnMeasure : Measure Bool := bernoulliMeasure true false oneHalf

/-- The marks of the two balls drawn without replacement. -/
def urnDraw (i : Fin 2) (b : Bool) : ℝ := if i = 0 then (if b then 1 else 0) else
  (if b then 0 else 1)

/-- The law of the two draws: `(1, 0)` and `(0, 1)` with probability `1/2` each. -/
theorem urnDraw_law :
    urnMeasure.map (fun b i => urnDraw i b) =
      bernoulliMeasure (fun i => urnDraw i true) (fun i => urnDraw i false) oneHalf :=
  map_bernoulliMeasure' true false (measurable_of_countable _) oneHalf

/-- Two draws without replacement are **exchangeable**. -/
theorem claim_6_3_3_urn_exchangeable : ExchangeableFin urnDraw urnMeasure := by
  intro σ
  have h1 : urnMeasure.map (fun b i => urnDraw (σ i) b) =
      bernoulliMeasure (fun i => urnDraw (σ i) true) (fun i => urnDraw (σ i) false) oneHalf :=
    map_bernoulliMeasure' true false (measurable_of_countable _) oneHalf
  rw [h1, urnDraw_law]
  have hhalf : unitInterval.symm oneHalf = oneHalf := by
    refine Subtype.ext ?_
    simp only [oneHalf, unitInterval.coe_symm_eq]
    norm_num
  have hσ : (∀ i, σ i = i) ∨ (∀ i, σ i = 1 - i) := by
    clear h1
    revert σ
    decide
  rcases hσ with h | h
  · simp_rw [h]
  · simp_rw [h, bernoulliMeasure_def, hhalf]
    rw [add_comm]
    congr 3 <;> funext i <;> fin_cases i <;> simp [urnDraw]

/-- The two draws are never equal: the pairs `(1, 1)` and `(0, 0)` have probability zero. -/
theorem urnDraw_pair_zero :
    (urnMeasure.map (fun b i => urnDraw i b)).real {x | x 0 = 1 ∧ x 1 = 1} = 0 ∧
      (urnMeasure.map (fun b i => urnDraw i b)).real {x | x 0 = 0 ∧ x 1 = 0} = 0 := by
  have hm : ∀ c : ℝ, MeasurableSet {x : Fin 2 → ℝ | x 0 = c ∧ x 1 = c} := fun c =>
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
  constructor <;> rw [urnDraw_law] <;>
    exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ (hm _) (by simp [urnDraw])
      (by simp [urnDraw])

/-- **A finite exchangeable family need not be a mixture of i.i.d. families**: no probability `μ`
on `[0, 1]` gives the two draws without replacement as the first two of a mixture of Bernoulli
sequences. -/
theorem claim_6_3_3_urn_not_mixture :
    ¬ ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      urnMeasure.map (fun b i => urnDraw i b) =
        (coinMixture μ).map (fun x (i : Fin 2) => x i) := by
  rintro ⟨μ, hμ, h⟩
  obtain ⟨h1, h0⟩ := urnDraw_pair_zero
  have hm : ∀ c : ℝ, MeasurableSet {x : Fin 2 → ℝ | x 0 = c ∧ x 1 = c} := fun c =>
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
  rw [h, map_measureReal_apply (by fun_prop) (hm _)] at h1 h0
  obtain ⟨g0, -, -, g1, -⟩ := pair_table (P := coinMixture μ) (X := fun i x => x i)
    (fun i => measurable_pi_apply i) (μ := μ) Measure.map_id (zero_ne_one (α := ℕ))
  have e1 : ∫ p : unitInterval, (p : ℝ) ^ 2 ∂μ = 0 := g1.symm.trans h1
  have e0 : ∫ p : unitInterval, (1 - p : ℝ) ^ 2 ∂μ = 0 := g0.symm.trans h0
  have i1 : Integrable (fun p : unitInterval => (p : ℝ) ^ 2) μ :=
    (by fun_prop : Continuous fun p : unitInterval => (p : ℝ) ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i0 : Integrable (fun p : unitInterval => (1 - p : ℝ) ^ 2) μ :=
    (by fun_prop : Continuous fun p : unitInterval =>
      (1 - p : ℝ) ^ 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ _p : unitInterval, (1 / 2 : ℝ) ∂μ ≤
      ∫ p : unitInterval, ((p : ℝ) ^ 2 + (1 - p) ^ 2) ∂μ :=
    integral_mono (integrable_const _) (i1.add i0) fun p => by
      simp only
      nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  rw [integral_add i1 i0, e1, e0] at h2
  norm_num at h2

/-- The two draws without replacement are not the first two terms of any infinite exchangeable
sequence of 0-1 variables. -/
theorem claim_6_3_3_urn_not_extendable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    P.map (fun ω (i : Fin 2) => X i ω) ≠ urnMeasure.map (fun b i => urnDraw i b) := by
  intro heq
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  refine claim_6_3_3_urn_not_mixture ⟨μ, hμ, ?_⟩
  rw [← heq, ← hlaw, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The covariance of the two draws without replacement is `-1/4`: it is negative, which is
impossible for two variables of an infinite exchangeable sequence. -/
theorem claim_6_3_3_urn_covariance : cov[urnDraw 0, urnDraw 1; urnMeasure] = -(1 / 4) := by
  have hL : ∀ i, MemLp (urnDraw i) 2 urnMeasure := fun i =>
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b => by
        fin_cases i <;> cases b <;> simp [urnDraw])
  rw [covariance_eq_sub (hL 0) (hL 1)]
  simp only [urnMeasure, integral_bernoulliMeasure, Pi.mul_apply, urnDraw, oneHalf]
  norm_num

end Gilboa.Exchangeability

set_option linter.style.longLine false
#print axioms Gilboa.Exchangeability.ExchangeableFin
#print axioms Gilboa.Exchangeability.Exchangeable
#print axioms Gilboa.Exchangeability.exchangeable_map_fin
#print axioms Gilboa.Exchangeability.exchangeable_map_injective
#print axioms Gilboa.Exchangeability.claim_6_3_3_identically_distributed
#print axioms Gilboa.Exchangeability.claim_6_3_3_iid_exchangeable
#print axioms Gilboa.Exchangeability.exchangeable_law_reindex
#print axioms Gilboa.Exchangeability.exchangeable_iff_law_perm
#print axioms Gilboa.Exchangeability.exchangeable_iff_law
#print axioms Gilboa.Exchangeability.exchangeable_congr_law
#print axioms Gilboa.Exchangeability.measurable_iid
#print axioms Gilboa.Exchangeability.iidKernel
#print axioms Gilboa.Exchangeability.iidKernel_apply
#print axioms Gilboa.Exchangeability.isMarkovKernel_iidKernel
#print axioms Gilboa.Exchangeability.mixture
#print axioms Gilboa.Exchangeability.isProbabilityMeasure_mixture
#print axioms Gilboa.Exchangeability.mixture_eq_snd
#print axioms Gilboa.Exchangeability.mixture_pi
#print axioms Gilboa.Exchangeability.mixture_real_pi
#print axioms Gilboa.Exchangeability.claim_6_3_3_mixture_exchangeable
#print axioms Gilboa.Exchangeability.claim_6_3_3_mixture_exchangeable_variables
#print axioms Gilboa.Exchangeability.mixture_dirac
#print axioms Gilboa.Exchangeability.iid_of_law_mixture_dirac
#print axioms Gilboa.Exchangeability.ZeroOneValued
#print axioms Gilboa.Exchangeability.measurable_bernoulliMeasure
#print axioms Gilboa.Exchangeability.bernoulliKernel
#print axioms Gilboa.Exchangeability.bernoulliKernel_apply
#print axioms Gilboa.Exchangeability.isMarkovKernel_bernoulliKernel
#print axioms Gilboa.Exchangeability.bernoulliKernel_real_one
#print axioms Gilboa.Exchangeability.bernoulliKernel_real_zero
#print axioms Gilboa.Exchangeability.bernoulliKernel_mean
#print axioms Gilboa.Exchangeability.coinMixture
#print axioms Gilboa.Exchangeability.coinMixture_zeroOneValued
#print axioms Gilboa.Exchangeability.claim_6_3_3_pattern_probability
#print axioms Gilboa.Exchangeability.coinMixture_real_ones
#print axioms Gilboa.Exchangeability.zeroOne_law_ext
#print axioms Gilboa.Exchangeability.sampleMean
#print axioms Gilboa.Exchangeability.measurable_sampleMean
#print axioms Gilboa.Exchangeability.iid_sampleMean_tendsto
#print axioms Gilboa.Exchangeability.claim_6_3_3_lln_mixture
#print axioms Gilboa.Exchangeability.limitFrequency
#print axioms Gilboa.Exchangeability.measurable_limitFrequency
#print axioms Gilboa.Exchangeability.limitFrequency_eq
#print axioms Gilboa.Exchangeability.coin_sampleMean_tendsto
#print axioms Gilboa.Exchangeability.claim_6_3_3_lln_coin_mixture
#print axioms Gilboa.Exchangeability.coinMixture_map_limitFrequency
#print axioms Gilboa.Exchangeability.coinMixture_limitFrequency_law
#print axioms Gilboa.Exchangeability.coinMixture_injective
#print axioms Gilboa.Exchangeability.jointOnes
#print axioms Gilboa.Exchangeability.zeroOneValued_ae
#print axioms Gilboa.Exchangeability.zeroOne_prod_mem
#print axioms Gilboa.Exchangeability.zeroOne_prod_integrable
#print axioms Gilboa.Exchangeability.exchangeable_integral_prod
#print axioms Gilboa.Exchangeability.sampleMean_mem
#print axioms Gilboa.Exchangeability.card_not_injective
#print axioms Gilboa.Exchangeability.sampleMean_moment_bound
#print axioms Gilboa.Exchangeability.sampleMean_moment_tendsto
#print axioms Gilboa.Exchangeability.exists_measure_moments
#print axioms Gilboa.Exchangeability.zeroOne_real_ones
#print axioms Gilboa.Exchangeability.zeroOneValued_map
#print axioms Gilboa.Exchangeability.claim_6_3_3_de_finetti_exists
#print axioms Gilboa.Exchangeability.claim_6_3_3_de_finetti
#print axioms Gilboa.Exchangeability.claim_6_3_3_de_finetti_law
#print axioms Gilboa.Exchangeability.claim_6_3_3_de_finetti_patterns
#print axioms Gilboa.Exchangeability.IIDGiven
#print axioms Gilboa.Exchangeability.IIDGiven.law
#print axioms Gilboa.Exchangeability.IIDGiven.exchangeable
#print axioms Gilboa.Exchangeability.iidGiven_model
#print axioms Gilboa.Exchangeability.IIDGiven.condDistrib_eq
#print axioms Gilboa.Exchangeability.claim_6_3_3_conditional_product
#print axioms Gilboa.Exchangeability.claim_6_3_3_conditional_marginal
#print axioms Gilboa.Exchangeability.claim_6_3_3_iCondIndepFun
#print axioms Gilboa.Exchangeability.IIDGiven.integrable_ae
#print axioms Gilboa.Exchangeability.claim_6_3_3_conditional_expectation
#print axioms Gilboa.Exchangeability.claim_6_3_3_lln_given_parameter
#print axioms Gilboa.Exchangeability.parameter
#print axioms Gilboa.Exchangeability.measurable_parameter
#print axioms Gilboa.Exchangeability.parameter_law
#print axioms Gilboa.Exchangeability.claim_6_3_3_iid_given_parameter
#print axioms Gilboa.Exchangeability.claim_6_3_3_lln_exchangeable
#print axioms Gilboa.Exchangeability.claim_6_3_3_condExp_eq_parameter
#print axioms Gilboa.Exchangeability.claim_6_3_3_lln_condExp
#print axioms Gilboa.Exchangeability.claim_6_3_3_conditional_pattern
#print axioms Gilboa.Exchangeability.claim_6_3_3_parameter_unique
#print axioms Gilboa.Exchangeability.zeroOneValued_of_law
#print axioms Gilboa.Exchangeability.pattern_probability_of_law
#print axioms Gilboa.Exchangeability.integral_prod_of_law
#print axioms Gilboa.Exchangeability.claim_6_3_3_mean
#print axioms Gilboa.Exchangeability.zeroOne_memLp
#print axioms Gilboa.Exchangeability.unitInterval_memLp
#print axioms Gilboa.Exchangeability.claim_6_3_3_covariance
#print axioms Gilboa.Exchangeability.claim_6_3_3_covariance_nonneg
#print axioms Gilboa.Exchangeability.eq_dirac_of_variance_eq_zero
#print axioms Gilboa.Exchangeability.claim_6_3_2_independent_iff_known
#print axioms Gilboa.Exchangeability.claim_6_3_2_constant_limit_iff_known
#print axioms Gilboa.Exchangeability.pair_table
#print axioms Gilboa.Exchangeability.oneThird
#print axioms Gilboa.Exchangeability.twoThirds
#print axioms Gilboa.Exchangeability.oneHalf
#print axioms Gilboa.Exchangeability.evenPrior
#print axioms Gilboa.Exchangeability.integral_evenPrior
#print axioms Gilboa.Exchangeability.claim_6_3_3_table_one_third
#print axioms Gilboa.Exchangeability.claim_6_3_3_table_two_thirds
#print axioms Gilboa.Exchangeability.claim_6_3_3_table_mixed
#print axioms Gilboa.Exchangeability.claim_6_3_3_table_extreme
#print axioms Gilboa.Exchangeability.evenPrior_ne_dirac
#print axioms Gilboa.Exchangeability.claim_6_3_3_two_point_prior
#print axioms Gilboa.Exchangeability.claim_6_3_3_first_example
#print axioms Gilboa.Exchangeability.claim_6_3_3_second_example
#print axioms Gilboa.Exchangeability.claim_6_3_3_extreme_determined
#print axioms Gilboa.Exchangeability.claim_6_3_3_converse_false
#print axioms Gilboa.Exchangeability.urnMeasure
#print axioms Gilboa.Exchangeability.urnDraw
#print axioms Gilboa.Exchangeability.urnDraw_law
#print axioms Gilboa.Exchangeability.claim_6_3_3_urn_exchangeable
#print axioms Gilboa.Exchangeability.urnDraw_pair_zero
#print axioms Gilboa.Exchangeability.claim_6_3_3_urn_not_mixture
#print axioms Gilboa.Exchangeability.claim_6_3_3_urn_not_extendable
#print axioms Gilboa.Exchangeability.claim_6_3_3_urn_covariance
