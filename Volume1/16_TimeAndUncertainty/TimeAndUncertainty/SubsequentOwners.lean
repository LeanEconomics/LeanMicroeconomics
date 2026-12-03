/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ProductionEquilibriumCorrespondence

/-!
# Subsequent owners and the technology qualification

Kreps I, pp. 425–427, Problem 16.15, p. 436, and Student’s Guide SG-16.16–18.
A precise subtree-splicing condition rules out dependence on unrealized branches.
Past production and inherited financing are held fixed. The resulting operating
and equity-value comparisons support nonnegative current stakes through budget
inclusion. The initial equity objective is also linked exactly to operating NPV.

Source: https://pup-assets.s3.amazonaws.com/public/resources/9780691155838/
microeconomic-foundations-1-chap16guide.pdf
-/

namespace Kreps.TimeAndUncertainty

variable {N K S : Type*} [Fintype N] [Fintype K] [Fintype S]

open Classical in
/-- Retain the original plan off the selected subtree and use the proposed continuation inside
it. -/
noncomputable def spliceProduction (T : EventTree N) (n : N)
    (z w : N → K → ℝ) : N → K → ℝ :=
  fun m => if n ∈ ancestry T m then w m else z m

/-- The proposed plan preserves every production action strictly before the current node on its
realized history. -/
def SameProductionPast (T : EventTree N) (n : N) (z w : N → K → ℝ) : Prop :=
  ∀ m, StrictDescendant T m n → w m = z m

/-- A precise sufficient technology condition for the caveat on SG-16.18: feasible continuations
sharing the realized past can be spliced into the original plan without changing any
unrealized branch. -/
def StateSeparableTechnology (T : EventTree N) (Z : Set (N → K → ℝ)) : Prop :=
  ∀ n, ∀ z ∈ Z, ∀ w ∈ Z, SameProductionPast T n z w → spliceProduction T n z w ∈ Z

/-- Splicing changes total operating value by exactly the difference in subtree operating
values. -/
theorem spliceProduction_value (T : EventTree N) (π : N → ℝ) (r z w : N → K → ℝ)
    (n : N) :
    contingentValue (fun m k => π m * r m k) (spliceProduction T n z w) =
      contingentValue (fun m k => π m * r m k) z +
        subtreeValue T π (firmOperatingCash r w) n -
          subtreeValue T π (firmOperatingCash r z) n := by
  classical
  simp only [← firmOperatingCash_contingentValue, dotProduct, subtreeValue,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : n ∈ ancestry T m <;> simp [spliceProduction, firmOperatingCash, hm]

/-- A globally value-maximizing plan also maximizes continuation value among feasible revisions
preserving the realized past, under the stated technology condition. -/
theorem stateSeparable_continuation_optimal (T : EventTree N)
    {Z : Set (N → K → ℝ)} (hZ : StateSeparableTechnology T Z)
    (π : N → ℝ) (r : N → K → ℝ) {z : N → K → ℝ} (hz : z ∈ Z)
    (hmax : ∀ w ∈ Z, contingentValue (fun m k => π m * r m k) w ≤
      contingentValue (fun m k => π m * r m k) z)
    (n : N) {w : N → K → ℝ} (hw : w ∈ Z) (hpast : SameProductionPast T n z w) :
    subtreeValue T π (firmOperatingCash r w) n ≤
      subtreeValue T π (firmOperatingCash r z) n := by
  have h := hmax _ (hZ n z hz w hw hpast)
  rw [spliceProduction_value] at h
  linarith

omit [Fintype N] [Fintype K] in
/-- Independent node-by-node production possibilities satisfy the technology condition. -/
theorem stateSeparable_product (T : EventTree N) (Z : N → Set (K → ℝ)) :
    StateSeparableTechnology T {z | ∀ n, z n ∈ Z n} := by
  classical
  intro n z hz w hw _ m
  dsimp [spliceProduction]
  split_ifs
  · exact hw m
  · exact hz m

/-- Dividend value in the realized subtree equals operating value plus the inherited financing
portfolio's liquidation value, using the existing subtree transfer identity. -/
theorem firmBooksClear_subtree_value (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π cash dividend : N → ℝ}
    {finance : N → S → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hf : FirmBooksClear A cash dividend finance) (n : N) :
    subtreeValue T π dividend n = subtreeValue T π cash n +
      π n * inheritedValue (tradingExtension T A π) finance n := by
  have he : dividend = cash + transfer A finance := funext (fun n => (hf.2.2 n).symm)
  rw [he, subtreeValue_add, ← tradingExtension_transfer T A ht hπ hf.1,
    subtree_value_eq_inherited T A ht hπ.1]

omit [Fintype N] in
/-- Preserving past financial positions preserves the financing portfolio entering the current
node. -/
theorem inheritedValue_samePast (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n : N) (y w : N → S → ℝ)
    (hpast : ∀ m, StrictDescendant T m n → w m = y m) :
    inheritedValue A w n = inheritedValue A y n := by
  cases hp : T.predecessor n with
  | none => simp [inheritedValue, inherited, ht, hp]
  | some p =>
    have hpn : StrictDescendant T p n :=
      (strictDescendant_step T hp p).mpr (self_mem_ancestry T p)
    simp [inheritedValue, inherited, ht, hp, hpast p hpn]

/-- A share's current dividend plus its ex-dividend present-value quote equals normalized
subtree dividend value, including at a terminal node. -/
theorem firmEquityMarket_current_value (T : EventTree N) (π : N → ℝ)
    (dividend : N → ℝ) (n : N) (hπ : 0 < π n) :
    dividend n + (firmEquityMarket T π (fun (_ : Unit) => dividend)).price n () =
      subtreeValue T π dividend n / π n := by
  classical
  have he : subtreeValue T π dividend n = π n * dividend n +
      ∑ m, if StrictDescendant T n m then π m * dividend m else 0 := by
    have hs : π n * dividend n = ∑ m, if m = n then π m * dividend m else 0 := by simp
    rw [subtreeValue, hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m = n
    · subst m
      simp [StrictDescendant, self_mem_ancestry]
    · simp [StrictDescendant, hm, Ne.symm hm]
  rw [he, add_div, mul_div_cancel_left₀ _ hπ.ne']
  rfl

/-- Under the technology condition, a feasible revision preserving past production and financing
cannot improve the current dividend-plus-equity value. -/
theorem subsequent_owner_equity_value (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    {Z : Set (N → K → ℝ)} (hZ : StateSeparableTechnology T Z)
    (r : N → K → ℝ) {z w : N → K → ℝ} (hz : z ∈ Z) (hw : w ∈ Z)
    (hmax : ∀ v ∈ Z, contingentValue (fun m k => π m * r m k) v ≤
      contingentValue (fun m k => π m * r m k) z)
    {d e : N → ℝ} {y v : N → S → ℝ}
    (hf : FirmBooksClear A (firmOperatingCash r z) d y)
    (hg : FirmBooksClear A (firmOperatingCash r w) e v) (n : N)
    (hpast : SameProductionPast T n z w)
    (hfinance : ∀ m, StrictDescendant T m n → v m = y m) :
    e n + (firmEquityMarket T π (fun (_ : Unit) => e)).price n () ≤
      d n + (firmEquityMarket T π (fun (_ : Unit) => d)).price n () := by
  rw [firmEquityMarket_current_value T π e n (hπ.1 n),
    firmEquityMarket_current_value T π d n (hπ.1 n)]
  apply (div_le_div_iff_of_pos_right (hπ.1 n)).mpr
  rw [firmBooksClear_subtree_value T A ht hπ hg,
    firmBooksClear_subtree_value T A ht hπ hf,
    inheritedValue_samePast T (tradingExtension T A π) ht n y v hfinance]
  exact add_le_add (stateSeparable_continuation_optimal T hZ π r hz hmax n hw hpast)
    (le_refl _)



/-- The initial dividend plus equity price equals root-normalized operating profit, including
when a firm pays a dividend at the root. -/
theorem firmEquityMarket_root_profit (T : EventTree N) (A : Securities N S)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (r z : N → K → ℝ) {d : N → ℝ} {y : N → S → ℝ}
    (hf : FirmBooksClear A (firmOperatingCash r z) d y) :
    d T.root + (firmEquityMarket T π (fun (_ : Unit) => d)).price T.root () =
      firmNetPresentProfit π r z T.root := by
  rw [firmEquityMarket_current_value T π d T.root (hπ.1 T.root)]
  have he : subtreeValue T π d T.root = π ⬝ᵥ d := by
    simp [subtreeValue, root_mem_ancestry, dotProduct]
  rw [he, firmBooksClear_value hπ hf]
  rfl

/-- Maximizing initial equity value over feasible nonnegative-dividend financing plans is
equivalent to maximizing operating NPV. Negative-value alternatives are dominated by any
cleared firm plan. -/
theorem financed_equity_maximization_iff (T : EventTree N) (A : Securities N S)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (Z : Set (N → K → ℝ)) {z : N → K → ℝ}
    {d : N → ℝ} {y : N → S → ℝ}
    (hf : FirmBooksClear A (firmOperatingCash r z) d y) :
    (∀ w ∈ Z, ∀ e v, FirmBooksClear A (firmOperatingCash r w) e v →
      e T.root + (firmEquityMarket T π (fun (_ : Unit) => e)).price T.root () ≤
        d T.root + (firmEquityMarket T π (fun (_ : Unit) => d)).price T.root ()) ↔
    ∀ w ∈ Z, firmNetPresentProfit π r w T.root ≤ firmNetPresentProfit π r z T.root := by
  let : Nonempty N := ⟨T.root⟩
  constructor
  · intro hm w hw
    by_cases hval : 0 ≤ π ⬝ᵥ firmOperatingCash r w
    · obtain ⟨e, v, hv⟩ := (firmBooksClear_exists_iff hπ hd _).mpr hval
      simpa only [firmEquityMarket_root_profit T A hπ r w hv,
        firmEquityMarket_root_profit T A hπ r z hf] using hm w hw e v hv
    · apply (firmNetPresentProfit_order π r w z T.root (hπ.1 T.root)).mpr
      rw [← firmOperatingCash_contingentValue, ← firmOperatingCash_contingentValue]
      exact (le_of_not_ge hval).trans (firmBooksClear_nonnegative_value hπ hf)
  · intro hm w hw e v hv
    rw [firmEquityMarket_root_profit T A hπ r w hv,
      firmEquityMarket_root_profit T A hπ r z hf]
    exact hm w hw

/-- For a nonnegative current stake and unchanged other wealth, a larger current equity value
weakly expands the consolidated continuation consumption budget. -/
theorem subsequent_owner_budget_inclusion {π : N → ℝ} (T : EventTree N)
    (r : N → K → ℝ) (n : N) (oldValue newValue θ otherWealth : ℝ)
    (hvalue : newValue ≤ oldValue) (hθ : 0 ≤ θ) (x : N → K → ℝ) :
    subtreeValue T π (firmOperatingCash r x) n / π n ≤ otherWealth + θ * newValue →
    subtreeValue T π (firmOperatingCash r x) n / π n ≤ otherWealth + θ * oldValue := by
  intro hx
  exact hx.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hvalue hθ))




/-- The subsequent-owner value comparison applies to each firm in the actual production EPPPE,
with its original technology, inherited financing and traded equity quote. -/
theorem productionEPPPE_subsequent_owner {H F : Type*} [Fintype H] [Fintype F]
    (E : GeneralEquilibrium.Economy H F (Fintype.card (N × K))) (T : EventTree N)
    (A : Securities N S) (B : Securities N F) (π : N → ℝ) (r : N → K → ℝ)
    (x : H → Fin (Fintype.card (N × K)) → ℝ) (z : F → Fin (Fintype.card (N × K)) → ℝ)
    (finance : F → N → S → ℝ) (cons : H → N → S → ℝ) (stock : H → N → F → ℝ)
    (he : ProductionEPPPE E T A B π r x z finance cons stock) (f : F)
    (hZ : StateSeparableTechnology T {v | relabelConsumption v ∈ E.production f})
    (n : N) (hn : ¬ Terminal T n) (w : N → K → ℝ)
    (hw : relabelConsumption w ∈ E.production f) (e : N → ℝ) (v : N → S → ℝ)
    (hg : FirmBooksClear A (firmOperatingCash r w) e v)
    (hpast : SameProductionPast T n (relabelConsumption.symm (z f)) w)
    (hfinance : ∀ m, StrictDescendant T m n → v m = finance f m) :
    e n + (firmEquityMarket T π (fun (_ : Unit) => e)).price n () ≤
      B.dividend n f + B.price n f := by
  have hz : relabelConsumption (relabelConsumption.symm (z f)) ∈ E.production f := by
    simpa only [Equiv.apply_symm_apply] using he.firm_feasible f
  have hm : ∀ v, relabelConsumption v ∈ E.production f →
      contingentValue (fun m k => π m * r m k) v ≤
        contingentValue (fun m k => π m * r m k) (relabelConsumption.symm (z f)) := by
    intro v hv
    have h := he.firm_optimal f (relabelConsumption v) hv
    rw [Equiv.symm_apply_apply] at h
    exact (firmNetPresentProfit_order π r _ _ T.root
      (he.financial_pricing.1 T.root)).mp h
  have h := subsequent_owner_equity_value T A he.financial_predecessor he.financial_pricing
    hZ r hz hw hm (he.firm_financed f) hg n hpast hfinance
  have hquote := productionEPPPE_equity_quotes E T A B π r x z finance cons stock he n hn f
  change B.price n f =
    (firmEquityMarket T π (fun (_ : Unit) m => B.dividend m f)).price n () at hquote
  rw [← hquote] at h
  exact h

end Kreps.TimeAndUncertainty
