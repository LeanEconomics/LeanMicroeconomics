/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.EndowmentDemand

/-!
# Quasilinear aggregation with a finite target

Kreps I, p. 313. For arbitrary nonseparable nonmoney utility, finite attainment
of its surplus problem gives a high-income demand formula. Strict concavity
makes the surplus target and demand unique. The common affine Engel slope and
distribution independence of actual aggregate demand follow. Finite attainment
is explicit; the accompanying counterexample shows why it cannot be omitted.

Three definitions and three elementary bundle proofs are selected adapted copies
from Chapter 3 at revision `0c49aa8d029bcc844b4f59c8f0318b147742aaca`:
`NonmoneyPrices`, `NonmoneyBundle`, `expenditure_nonmoney_split`,
`NumeraireResidualBundle`, `nonmoney_residualBundle`, `residualBundle_expenditure`.
See THIRD_PARTY_NOTICES.md for the source modules. Their existing definitions and
proofs are retained in the receiving Consumer namespace. The surplus arguments,
arbitrary nonseparable utility, affine formula and aggregate theorem are new.
-/

namespace Kreps.Aggregation.Consumer
open scoped NNReal
variable {k : ℕ}

/-- The first prices, excluding the linear numeraire price. -/
def NonmoneyPrices (p : PositivePrices (k + 1)) : PositivePrices k :=
  ⟨fun j => p.val j.castSucc, fun j => p.property j.castSucc⟩

/-- Nonmoney quantities of a complete consumption bundle. -/
def NonmoneyBundle (x : NonnegativeOrthant (k + 1)) : NonnegativeOrthant k :=
  ⟨fun j => x.val j.castSucc, fun j => x.property j.castSucc⟩

/-- Expenditure separates into nonmoney expenditure and the final commodity's cost. -/
theorem expenditure_nonmoney_split (p : PositivePrices (k + 1))
    (x : NonnegativeOrthant (k + 1)) :
    Expenditure p x = Expenditure (NonmoneyPrices p) (NonmoneyBundle x) +
      p.val (Fin.last k) * x.val (Fin.last k) := by
  simp [Expenditure, NonmoneyPrices, NonmoneyBundle, Fin.sum_univ_castSucc]

/-- Buy fixed nonmoney quantities and allocate all remaining income to the last good. -/
noncomputable def NumeraireResidualBundle (p : PositivePrices (k + 1))
    (q : NonnegativeOrthant k) (y : ℝ≥0)
    (hy : Expenditure (NonmoneyPrices p) q ≤ (y : ℝ)) : NonnegativeOrthant (k + 1) :=
  ⟨Fin.lastCases (((y : ℝ) - Expenditure (NonmoneyPrices p) q) / p.val (Fin.last k)) q.val, by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last, Pi.zero_apply] using
        div_nonneg (sub_nonneg.mpr hy) (p.property (Fin.last k)).le
    · simpa only [Fin.lastCases_castSucc, Pi.zero_apply] using q.property j⟩

/-- The residual construction preserves every nonmoney quantity. -/
theorem nonmoney_residualBundle (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (y : ℝ≥0) (hy : Expenditure (NonmoneyPrices p) q ≤ (y : ℝ)) :
    NonmoneyBundle (NumeraireResidualBundle p q y hy) = q := by
  apply Subtype.ext
  ext j
  simp [NonmoneyBundle, NumeraireResidualBundle]

/-- The residual construction exhausts the stated income exactly. -/
theorem residualBundle_expenditure (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (y : ℝ≥0) (hy : Expenditure (NonmoneyPrices p) q ≤ (y : ℝ)) :
    Expenditure p (NumeraireResidualBundle p q y hy) = (y : ℝ) := by
  rw [expenditure_nonmoney_split, nonmoney_residualBundle]
  simp only [NumeraireResidualBundle, Fin.lastCases_last]
  rw [mul_div_cancel₀ _ (p.property _).ne']
  ring

end Kreps.Aggregation.Consumer

namespace Kreps.Aggregation
open Consumer
open scoped NNReal

/-- The p. 313 utility: an arbitrary nonmoney utility plus the final numeraire quantity. -/
def quasilinearUtility {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (x : NonnegativeOrthant (k + 1)) : ℝ := v (NonmoneyBundle x) + x.val (Fin.last k)

/-- The income-independent nonmoney objective after eliminating the numeraire budget constraint. -/
noncomputable def nonmoneySurplus {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k) : ℝ :=
  v q - Expenditure (NonmoneyPrices p) q / p.val (Fin.last k)

/-- Every feasible bundle has utility bounded by its nonmoney surplus plus income in numeraire
units. -/
theorem quasilinear_budget_bound {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) {Y : ℝ≥0} {z : NonnegativeOrthant (k + 1)}
    (hz : z ∈ BudgetSet p Y) :
    quasilinearUtility v z ≤
      nonmoneySurplus v p (NonmoneyBundle z) + (Y : ℝ) / p.val (Fin.last k) := by
  have h := hz
  change Expenditure p z ≤ (Y : ℝ) at h
  rw [expenditure_nonmoney_split] at h
  have hn : z.val (Fin.last k) ≤
      ((Y : ℝ) - Expenditure (NonmoneyPrices p) (NonmoneyBundle z)) / p.val (Fin.last k) := by
    apply (le_div_iff₀ (p.property _)).mpr
    nlinarith
  unfold quasilinearUtility nonmoneySurplus
  simp only [sub_div] at hn
  linarith

/-- The residual-income bundle realizes exactly the nonmoney surplus plus numeraire-valued
income. -/
theorem residual_quasilinear_value {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k) (Y : ℝ≥0)
    (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    quasilinearUtility v (NumeraireResidualBundle p q Y hY) =
      nonmoneySurplus v p q + (Y : ℝ) / p.val (Fin.last k) := by
  unfold quasilinearUtility
  rw [nonmoney_residualBundle]
  simp only [NumeraireResidualBundle, Fin.lastCases_last, nonmoneySurplus]
  ring

/-- A finite surplus maximizer gives optimal residual-numeraire demand at and above its purchase
cost. -/
theorem finite_surplus_target_optimal {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus v p z ≤ nonmoneySurplus v p q)
    (Y : ℝ≥0) (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    NumeraireResidualBundle p q Y hY ∈ MarshallianDemand (quasilinearUtility v) p Y := by
  refine ⟨?_, fun z hz => ?_⟩
  · change Expenditure p _ ≤ (Y : ℝ)
    rw [residualBundle_expenditure]
  · change quasilinearUtility v z ≤ quasilinearUtility v (NumeraireResidualBundle p q Y hY)
    rw [residual_quasilinear_value]
    have h := quasilinear_budget_bound v p hz
    linarith [hq (NonmoneyBundle z)]

/-- A unique finite surplus maximizer makes the residual formula the only demand above its cost. -/
theorem finite_unique_surplus_target_demand {k : ℕ} (v : NonnegativeOrthant k → ℝ)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus v p z ≤ nonmoneySurplus v p q)
    (hunique : ∀ z, nonmoneySurplus v p z = nonmoneySurplus v p q → z = q)
    {Y : ℝ≥0} (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ))
    {x : NonnegativeOrthant (k + 1)} (hx : x ∈ MarshallianDemand (quasilinearUtility v) p Y) :
    x = NumeraireResidualBundle p q Y hY := by
  have hopt := finite_surplus_target_optimal v p q hq Y hY
  have hval : quasilinearUtility v x = quasilinearUtility v (NumeraireResidualBundle p q Y hY) :=
    le_antisymm (hopt.2 x hx.1) (hx.2 _ hopt.1)
  have hbound := quasilinear_budget_bound v p hx.1
  rw [hval, residual_quasilinear_value] at hbound
  have he : nonmoneySurplus v p (NonmoneyBundle x) = nonmoneySurplus v p q :=
    le_antisymm (hq _) (by linarith)
  have hnon := hunique (NonmoneyBundle x) he
  have hnum : x.val (Fin.last k) =
      ((Y : ℝ) - Expenditure (NonmoneyPrices p) q) / p.val (Fin.last k) := by
    unfold quasilinearUtility at hval
    rw [hnon, nonmoney_residualBundle] at hval
    simp only [NumeraireResidualBundle, Fin.lastCases_last] at hval
    linarith
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [NumeraireResidualBundle, Fin.lastCases_last] using hnum
  · have hcoord := congrArg (fun z : NonnegativeOrthant k => z.val j) hnon
    simpa only [NonmoneyBundle, NumeraireResidualBundle, Fin.lastCases_castSucc] using hcoord

/-- Strict concavity of the nonmoney utility makes an attained surplus maximum unique. -/
theorem surplus_unique_of_strictConcave {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hs : StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) f)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus (fun x => f x.val) p z ≤
      nonmoneySurplus (fun x => f x.val) p q)
    {z : NonnegativeOrthant k}
    (he : nonmoneySurplus (fun x => f x.val) p z =
      nonmoneySurplus (fun x => f x.val) p q) : z = q := by
  by_contra hne
  let m := Mix (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) z q (1 / 2) (by norm_num)
  have hv : z.val ≠ q.val := fun h => hne (Subtype.ext h)
  have hstrict := hs.2 z.property q.property hv (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hm : (1 / 2 : ℝ) * f z.val + (1 / 2 : ℝ) * f q.val < f m.val := by
    convert hstrict using 1
    norm_num [m, Mix]
  have hc := expenditure_mix (NonmoneyPrices p) z q (1 / 2) (by norm_num)
  change Expenditure (NonmoneyPrices p) m = _ at hc
  norm_num at hc
  have hdiv : Expenditure (NonmoneyPrices p) m / p.val (Fin.last k) =
      (1 / 2 : ℝ) * (Expenditure (NonmoneyPrices p) z / p.val (Fin.last k)) +
      (1 / 2 : ℝ) * (Expenditure (NonmoneyPrices p) q / p.val (Fin.last k)) := by
    rw [hc]
    ring
  have hb := hq m
  unfold nonmoneySurplus at he hb
  linarith

/-- Corrected p. 313 statement: strict concavity and finite surplus attainment give the full
high-income demand formula. -/
theorem strictly_concave_finite_target_demand {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hs : StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) f)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus (fun x => f x.val) p z ≤
      nonmoneySurplus (fun x => f x.val) p q)
    (Y : ℝ≥0) (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    MarshallianDemand (quasilinearUtility (fun x => f x.val)) p Y =
      {NumeraireResidualBundle p q Y hY} := by
  ext x
  constructor
  · intro hx
    exact Set.mem_singleton_iff.mpr (finite_unique_surplus_target_demand
      (fun x => f x.val) p q hq (fun z hz => surplus_unique_of_strictConcave hs p q hq hz) hY hx)
  · rintro rfl
    exact finite_surplus_target_optimal (fun x => f x.val) p q hq Y hY

/-- The common Engel slope in equation (13.1): zero on nonmoney goods and reciprocal numeraire
price on the final good. -/
noncomputable def numeraireIncomeSlope {k : ℕ} (p : PositivePrices (k + 1)) :
    Fin (k + 1) → ℝ := Fin.lastCases (1 / p.val (Fin.last k)) (fun _ => 0)

/-- The nonmoney target and its negative numeraire purchase cost form the consumer-specific
affine intercept. -/
noncomputable def numeraireIntercept {k : ℕ} (p : PositivePrices (k + 1))
    (q : NonnegativeOrthant k) : Fin (k + 1) → ℝ :=
  Fin.lastCases (-Expenditure (NonmoneyPrices p) q / p.val (Fin.last k)) q.val

/-- The residual construction has exactly the affine Engel form printed on p. 313. -/
theorem residualBundle_affine {k : ℕ} (p : PositivePrices (k + 1))
    (q : NonnegativeOrthant k) (Y : ℝ≥0) (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ)) :
    (NumeraireResidualBundle p q Y hY).val =
      numeraireIntercept p q + (Y : ℝ) • numeraireIncomeSlope p := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [NumeraireResidualBundle, numeraireIntercept, numeraireIncomeSlope,
      Fin.lastCases_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [NumeraireResidualBundle, numeraireIntercept, numeraireIncomeSlope]

/-- The common numeraire income slope has price-weighted value one. -/
theorem numeraireIncomeSlope_walras {k : ℕ} (p : PositivePrices (k + 1)) :
    p.val ⬝ᵥ numeraireIncomeSlope p = 1 := by
  simp [dotProduct, numeraireIncomeSlope, Fin.sum_univ_castSucc, (p.property _).ne']

/-- Every actual high-income demand has the common affine slope when the strictly concave
surplus problem attains its maximum. -/
theorem quasilinear_demand_affine {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hs : StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) f)
    (p : PositivePrices (k + 1)) (q : NonnegativeOrthant k)
    (hq : ∀ z, nonmoneySurplus (fun x => f x.val) p z ≤
      nonmoneySurplus (fun x => f x.val) p q)
    {Y : ℝ≥0} (hY : Expenditure (NonmoneyPrices p) q ≤ (Y : ℝ))
    {x : NonnegativeOrthant (k + 1)}
    (hx : x ∈ MarshallianDemand (quasilinearUtility (fun x => f x.val)) p Y) :
    x.val = numeraireIntercept p q + (Y : ℝ) • numeraireIncomeSlope p := by
  rw [strictly_concave_finite_target_demand hs p q hq Y hY, Set.mem_singleton_iff] at hx
  rw [hx]
  exact residualBundle_affine p q Y hY

/-- Above the individual finite thresholds, the actual aggregate demands agree at any two income
distributions with the same total. -/
theorem quasilinear_aggregate_distribution_independent {ι : Type*} [Fintype ι] {k : ℕ}
    {f : ι → (Fin k → ℝ) → ℝ}
    (hs : ∀ i, StrictConcaveOn ℝ (Set.Ici (0 : Fin k → ℝ)) (f i))
    (p : PositivePrices (k + 1)) (q : ι → NonnegativeOrthant k)
    (hq : ∀ i z, nonmoneySurplus (fun x => f i x.val) p z ≤
      nonmoneySurplus (fun x => f i x.val) p (q i))
    {Y Z : ι → ℝ≥0} (hY : ∀ i, Expenditure (NonmoneyPrices p) (q i) ≤ (Y i : ℝ))
    (hZ : ∀ i, Expenditure (NonmoneyPrices p) (q i) ≤ (Z i : ℝ))
    (hYZ : (∑ i, (Y i : ℝ)) = ∑ i, (Z i : ℝ))
    {x z : ι → NonnegativeOrthant (k + 1)}
    (hx : ∀ i, x i ∈ MarshallianDemand (quasilinearUtility (fun a => f i a.val)) p (Y i))
    (hz : ∀ i, z i ∈ MarshallianDemand (quasilinearUtility (fun a => f i a.val)) p (Z i)) :
    (∑ i, (x i).val) = ∑ i, (z i).val := by
  have hxe := fun i => quasilinear_demand_affine (hs i) p (q i) (hq i) (hY i) (hx i)
  have hze := fun i => quasilinear_demand_affine (hs i) p (q i) (hq i) (hZ i) (hz i)
  simp only [hxe, hze, Finset.sum_add_distrib, ← Finset.sum_smul, hYZ]

end Kreps.Aggregation
