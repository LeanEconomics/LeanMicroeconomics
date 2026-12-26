/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.FirmConstantPrice
import TopkisComparativeStatics.ParameterizedProblems

/-!
# The manufacturing firm with a constant price: Example 3.3.2 and Corollary 3.3.1

Topkis, *Supermodularity and Complementarity*, pp. 107-109; a version of the model of Milgrom and
Roberts (1990b).

The model has 14 variables. After the changes of sign on p. 108 they are the coordinates of a vector
`v : Fin 14 → ℝ`, in the order of the book:

`v = (η, q, α, σ, θ, γ, -r, -a, -b, -s, -w, -d, -e, τ)`.

Any subset `I` of the coordinates can be the decision variables; the others are parameters. The
vector with decision `x` and parameter `t` is `joinCoords I x t`, and `firmVectors I X T` is the set
of these vectors. The hypotheses are stated for the functions of `v`; on a sublattice of vectors
this is the same as to state them for the variables on which a function depends.

* `manufacturingProfit`: the profit (3.3.3) in the variables of the book.
* `ShrinkageConditions` and `shrinkage_supermodular`: the factor `δ(a + ω + b, τ)`, which is also
  used for Corollary 3.3.2.
* `ManufacturingConditions`, `corollary_3_3_1_a`, `_b`, `_c`, and `manufacturing_instance`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Functions of the coordinates of a vector -/

/-- A function of one coordinate is a valuation. -/
theorem firm_coord_fun {ι : Type*} (f : ℝ → ℝ) (i : ι) (v w : ι → ℝ) :
    f ((v ⊔ w) i) + f ((v ⊓ w) i) = f (v i) + f (w i) := by
  rw [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (v i) (w i) with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- The product of two coordinates is supermodular. -/
theorem firm_coord_mul {ι : Type*} (i j : ι) (v w : ι → ℝ) :
    v i * v j + w i * w j ≤ (v ⊔ w) i * (v ⊔ w) j + (v ⊓ w) i * (v ⊓ w) j := by
  simp only [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (v i) (w i) with h | h <;> rcases le_total (v j) (w j) with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-! ### Decision variables and parameters -/

/-- The vectors whose coordinates in `I`, the decision, are in `X`, and whose other coordinates, the
parameter, are in `T`. -/
def firmVectors {ι : Type*} (I : Set ι) (X : Set (I → ℝ)) (T : Set (↥Iᶜ → ℝ)) : Set (ι → ℝ) :=
  {v | coordProj I v ∈ X ∧ coordProj Iᶜ v ∈ T}

/-- A decision in `X` and a parameter in `T` form a vector in `firmVectors I X T`. -/
theorem firmVectors_join {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} {x : I → ℝ}
    {t : ↥Iᶜ → ℝ} (hx : x ∈ X) (ht : t ∈ T) : joinCoords I x t ∈ firmVectors I X T :=
  ⟨by rwa [coordProj_joinCoords], by rwa [coordProj_compl_joinCoords]⟩

/-- `firmVectors I X T` is a sublattice if `X` and `T` are. -/
theorem firmVectors_isSublattice {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)}
    (hX : IsSublattice X) (hT : IsSublattice T) : IsSublattice (firmVectors I X T) :=
  ⟨fun _ hv _ hw => ⟨hX.supClosed hv.1 hw.1, hT.supClosed hv.2 hw.2⟩,
    fun _ hv _ hw => ⟨hX.infClosed hv.1 hw.1, hT.infClosed hv.2 hw.2⟩⟩

/-- A smaller set of parameters gives a smaller set of vectors. -/
theorem firmVectors_mono {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T T' : Set (↥Iᶜ → ℝ)}
    (h : T' ⊆ T) : firmVectors I X T' ⊆ firmVectors I X T := fun _ hv => ⟨hv.1, h hv.2⟩

/-- Joining is monotone. -/
theorem firmVectors_join_mono {ι : Type*} {I : Set ι} {x y : I → ℝ} {s t : ↥Iᶜ → ℝ} (h : x ≤ y)
    (h' : s ≤ t) : joinCoords I x s ≤ joinCoords I y t := by
  rw [← sup_eq_right, ← joinCoords_sup, sup_eq_right.2 h, sup_eq_right.2 h']

/-- A function that is supermodular in the vector is supermodular in the decision and the
parameter. -/
theorem firmVectors_supermodular {ι : Type*} {I : Set ι} {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)}
    {F : (ι → ℝ) → ℝ} (h : SupermodularOn F (firmVectors I X T)) :
    SupermodularOn (fun q : (I → ℝ) × (↥Iᶜ → ℝ) => F (joinCoords I q.1 q.2)) (X ×ˢ T) := by
  intro q hq r hr
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, joinCoords_sup, joinCoords_inf]
  exact h (firmVectors_join hq.1 hq.2) (firmVectors_join hr.1 hr.2)

/-- A box of vectors is of the form `firmVectors I X T`, for each choice `I` of the decision
variables. -/
theorem firmVectors_Icc {ι : Type*} (I : Set ι) (l u : ι → ℝ) :
    firmVectors I (Set.Icc (coordProj I l) (coordProj I u))
      (Set.Icc (coordProj Iᶜ l) (coordProj Iᶜ u)) = Set.Icc l u := by
  ext v
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases h : i ∈ I
    exacts [h1 ⟨i, h⟩, h3 ⟨i, h⟩, h2 ⟨i, h⟩, h4 ⟨i, h⟩]
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i => h1 i, fun i => h2 i⟩, ⟨fun i => h1 i, fun i => h2 i⟩⟩

/-! ### The shrinkage factor and the costs that do not depend on production -/

variable (δ : ℝ → ℝ → ℝ) (Ω : (Fin 14 → ℝ) → ℝ) (D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses on the shrinkage function `δ(z, τ)` and on the time `ω` to manufacture an order,
here a function `Ω` of the vector of variables (Topkis, p. 108). The delays are in the convex set
`D`. -/
structure ShrinkageConditions : Prop where
  convex_delays : Convex ℝ D
  delay_mem : ∀ v ∈ V, -v 7 + Ω v + -v 8 ∈ D
  delta_nonneg : ∀ z ∈ D, ∀ v ∈ V, 0 ≤ δ z (v 13)
  delta_anti : ∀ v ∈ V, AntitoneOn (fun z => δ z (v 13)) D
  delta_convex : ∀ v ∈ V, ConvexOn ℝ D fun z => δ z (v 13)
  delta_mono : ∀ z ∈ D, MonotoneOn (fun v : Fin 14 → ℝ => δ z (v 13)) V
  delta_sub : SubmodularOn (fun q : ℝ × (Fin 14 → ℝ) => δ q.1 (q.2 13)) (D ×ˢ V)
  omega_anti : AntitoneOn Ω V
  omega_sub : SubmodularOn Ω V

/-- The hypotheses on the shrinkage factor pass to subsets. -/
theorem ShrinkageConditions.mono {δ : ℝ → ℝ → ℝ} {Ω : (Fin 14 → ℝ) → ℝ} {D : Set ℝ}
    {V V' : Set (Fin 14 → ℝ)} (h : ShrinkageConditions δ Ω D V) (hV : V' ⊆ V) :
    ShrinkageConditions δ Ω D V' where
  convex_delays := h.convex_delays
  delay_mem v hv := h.delay_mem v (hV hv)
  delta_nonneg z hz v hv := h.delta_nonneg z hz v (hV hv)
  delta_anti v hv := h.delta_anti v (hV hv)
  delta_convex v hv := h.delta_convex v (hV hv)
  delta_mono z hz := (h.delta_mono z hz).mono hV
  delta_sub := h.delta_sub.mono (Set.prod_mono_right hV)
  omega_anti := h.omega_anti.mono hV
  omega_sub := h.omega_sub.mono hV

/-- **The shrinkage factor `δ(a + ω + b, τ)` is nonnegative, increasing and supermodular** in the
vector of variables: the last step of the proof of Corollary 3.3.1 (Topkis, p. 109). -/
theorem shrinkage_supermodular {δ : ℝ → ℝ → ℝ} {Ω : (Fin 14 → ℝ) → ℝ} {D : Set ℝ}
    {V : Set (Fin 14 → ℝ)} (hV : IsSublattice V) (h : ShrinkageConditions δ Ω D V) :
    (∀ v ∈ V, 0 ≤ δ (-v 7 + Ω v + -v 8) (v 13)) ∧
      MonotoneOn (fun v => δ (-v 7 + Ω v + -v 8) (v 13)) V ∧
      SupermodularOn (fun v => δ (-v 7 + Ω v + -v 8) (v 13)) V := by
  refine ⟨fun v hv => h.delta_nonneg _ (h.delay_mem v hv) v hv, fun v hv w hw hvw => ?_, ?_⟩
  · have h1 := h.omega_anti hv hw hvw
    have h2 : -w 7 + Ω w + -w 8 ≤ -v 7 + Ω v + -v 8 := by linarith [hvw 7, hvw 8]
    exact (h.delta_anti v hv (h.delay_mem w hw) (h.delay_mem v hv) h2).trans
      (h.delta_mono _ (h.delay_mem w hw) hv hw hvw)
  · have key := lemma_2_6_4_one (X := V) (f := fun v => v 7 - Ω v + v 8) (Z := Neg.neg ⁻¹' D)
      (g := fun y v => δ (-y) (v 13)) hV (fun v hv w hw hvw => ?_) (fun v hv w hw => ?_) ?_
      (fun v hv => ?_) ?_ (fun v hv y hy z hz hyz => ?_) fun v hv => ?_
    · refine key.congr hV fun v _ => ?_
      congr 1
      ring
    · simp only
      linarith [hvw 7, hvw 8, h.omega_anti hv hw hvw]
    · have h1 := submodularOn_iff.1 h.omega_sub hv hw
      have h2 := firm_coord_fun id 7 v w
      have h3 := firm_coord_fun id 8 v w
      simp only [id] at h2 h3
      simp only
      linarith
    · intro y hy z hz a b ha hb hab
      have h1 := h.convex_delays hy hz ha hb hab
      simp only [smul_eq_mul, Set.mem_preimage] at h1 ⊢
      convert h1 using 1
      ring
    · have h1 := h.delay_mem v hv
      simp only [Set.mem_preimage]
      convert h1 using 1
      ring
    · rintro ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
      simp only [Set.mem_preimage] at hy hz hv hw
      have h1 := submodularOn_iff.1 h.delta_sub (x := (-y, w)) ⟨hy, hw⟩ (y := (-z, v)) ⟨hz, hv⟩
      have h2 := submodularOn_iff.1 h.delta_sub (x := (-y, v)) ⟨hy, hv⟩ (y := (-z, w)) ⟨hz, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply] at h1 h2 ⊢
      rcases le_total y z with h3 | h3 <;> rcases le_total (v 13) (w 13) with h4 | h4 <;>
        simp only [sup_eq_right.2 h3, inf_eq_left.2 h3, sup_eq_left.2 h3, inf_eq_right.2 h3,
          sup_eq_right.2 h4, inf_eq_left.2 h4, sup_eq_left.2 h4, inf_eq_right.2 h4,
          sup_eq_right.2 (neg_le_neg h3), inf_eq_left.2 (neg_le_neg h3),
          sup_eq_left.2 (neg_le_neg h3), inf_eq_right.2 (neg_le_neg h3)] at h1 h2 ⊢ <;>
        linarith
    · exact h.delta_anti v hv hz hy (neg_le_neg hyz)
    · refine ⟨?_, fun y hy z hz a b ha hb hab => ?_⟩
      · intro y hy z hz a b ha hb hab
        have h1 := h.convex_delays hy hz ha hb hab
        simp only [smul_eq_mul, Set.mem_preimage] at h1 ⊢
        convert h1 using 1
        ring
      · have h1 := (h.delta_convex v hv).2 hy hz ha hb hab
        simp only [smul_eq_mul] at h1 ⊢
        convert h1 using 2
        ring

/-- The cost that does not depend on production, `γ (s + w) + q (d + e) + κ + α + ψ`, is submodular
in the vector of variables if the capital cost `κ` and the cost `ψ` of servicing the market are,
here as functions `K` and `Ψ` of the vector. -/
theorem fixedCost_submodular {K Ψ : (Fin 14 → ℝ) → ℝ} {V : Set (Fin 14 → ℝ)}
    (hK : SubmodularOn K V) (hΨ : SubmodularOn Ψ V) :
    SubmodularOn (fun v => v 5 * (-v 9 + -v 10) + v 1 * (-v 11 + -v 12) + K v + v 2 + Ψ v) V := by
  rw [submodularOn_iff] at hK hΨ ⊢
  intro v hv w hw
  have h1 := hK hv hw
  have h2 := hΨ hv hw
  have h3 := firm_coord_fun id 2 v w
  simp only [id] at h3
  linarith [firm_coord_mul 5 9 v w, firm_coord_mul 5 10 v w, firm_coord_mul 1 11 v w,
    firm_coord_mul 1 12 v w]

/-! ### Example 3.3.2 -/

/-- The data of **Example 3.3.2** (Topkis, pp. 107-108): the base demand `ν(η, q, α, σ, τ)`, the
shrinkage function `δ(z, τ)`, the time `ω(η, θ, γ, r)` to manufacture an order, the production cost
`lam(z, θ, τ)`, the capital cost `κ(η, θ, r, a, b, s, w, d, e, τ)`, the cost `ψ(σ, τ)` of servicing
the market, the price `p`, the repair cost `ρ` and the holding cost `h`. -/
structure ManufacturingModel where
  ν : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  δ : ℝ → ℝ → ℝ
  ω : ℝ → ℝ → ℝ → ℝ → ℝ
  lam : ℝ → ℝ → ℝ → ℝ
  κ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  ψ : ℝ → ℝ → ℝ
  p : ℝ
  ρ : ℝ
  h : ℝ

/-- **The profit function (3.3.3)** (Topkis, p. 108), in the original variables. -/
noncomputable def manufacturingProfit (M : ManufacturingModel)
    (η q α σ θ γ r a b s w d e τ : ℝ) : ℝ :=
  M.p * (M.ν η q α σ τ * M.δ (a + M.ω η θ γ r + b) τ) -
    M.lam (M.ν η q α σ τ * M.δ (a + M.ω η θ γ r + b) τ) θ τ -
    (M.ρ * r + M.h / γ) * (M.ν η q α σ τ * M.δ (a + M.ω η θ γ r + b) τ) -
    γ * (s + w) - q * (d + e) - M.κ η θ r a b s w d e τ - α - M.ψ σ τ

/-- The profit (3.3.3) as a function of the vector
`v = (η, q, α, σ, θ, γ, -r, -a, -b, -s, -w, -d, -e, τ)` of p. 108. -/
noncomputable def manufacturingValue (M : ManufacturingModel) (v : Fin 14 → ℝ) : ℝ :=
  manufacturingProfit M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (-v 6) (-v 7) (-v 8) (-v 9) (-v 10)
    (-v 11) (-v 12) (v 13)

variable (M : ManufacturingModel) (Z D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses of **Corollary 3.3.1** (Topkis, p. 108) on the set `V` of vectors of variables.
The convex sets `Z` and `D` contain the levels of production and the delays. The signs of `ρ`, `h`
and `γ`, which the book does not state, are needed for the costs of repair and inventory. -/
structure ManufacturingConditions : Prop where
  shrink : ShrinkageConditions M.δ (fun v => M.ω (v 0) (v 4) (v 5) (-v 6)) D V
  nu_nonneg : ∀ v ∈ V, 0 ≤ M.ν (v 0) (v 1) (v 2) (v 3) (v 13)
  nu_mono : MonotoneOn (fun v : Fin 14 → ℝ => M.ν (v 0) (v 1) (v 2) (v 3) (v 13)) V
  nu_super : SupermodularOn (fun v : Fin 14 → ℝ => M.ν (v 0) (v 1) (v 2) (v 3) (v 13)) V
  convex_levels : Convex ℝ Z
  levels_nonneg : ∀ z ∈ Z, 0 ≤ z
  demand_mem : ∀ v ∈ V, M.ν (v 0) (v 1) (v 2) (v 3) (v 13) *
    M.δ (-v 7 + M.ω (v 0) (v 4) (v 5) (-v 6) + -v 8) (v 13) ∈ Z
  margin_mono : ∀ v ∈ V, MonotoneOn
    (fun z => M.p * z - M.lam z (v 4) (v 13) - (M.ρ * -v 6 + M.h / v 5) * z) Z
  lam_concave : ∀ v ∈ V, ConcaveOn ℝ Z fun z => M.lam z (v 4) (v 13)
  lam_sub : SubmodularOn (fun q : ℝ × (Fin 14 → ℝ) => M.lam q.1 (q.2 4) (q.2 13)) (Z ×ˢ V)
  kappa_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.κ (v 0) (v 4) (-v 6) (-v 7) (-v 8) (-v 9)
    (-v 10) (-v 11) (-v 12) (v 13)) V
  psi_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.ψ (v 3) (v 13)) V
  repair_nonneg : 0 ≤ M.ρ
  holding_nonneg : 0 ≤ M.h
  setups_pos : ∀ v ∈ V, 0 < v 5

/-- The hypotheses of Corollary 3.3.1 pass to subsets. -/
theorem ManufacturingConditions.mono {M : ManufacturingModel} {Z D : Set ℝ}
    {V V' : Set (Fin 14 → ℝ)} (h : ManufacturingConditions M Z D V) (hV : V' ⊆ V) :
    ManufacturingConditions M Z D V' where
  shrink := h.shrink.mono hV
  nu_nonneg v hv := h.nu_nonneg v (hV hv)
  nu_mono := h.nu_mono.mono hV
  nu_super := h.nu_super.mono hV
  convex_levels := h.convex_levels
  levels_nonneg := h.levels_nonneg
  demand_mem v hv := h.demand_mem v (hV hv)
  margin_mono v hv := h.margin_mono v (hV hv)
  lam_concave v hv := h.lam_concave v (hV hv)
  lam_sub := h.lam_sub.mono (Set.prod_mono_right hV)
  kappa_sub := h.kappa_sub.mono hV
  psi_sub := h.psi_sub.mono hV
  repair_nonneg := h.repair_nonneg
  holding_nonneg := h.holding_nonneg
  setups_pos v hv := h.setups_pos v (hV hv)

/-- The unit cost `ρ r + h / γ` of repair and inventory is decreasing, and it is a valuation. -/
theorem unitCost_antitone {ρ h : ℝ} {V : Set (Fin 14 → ℝ)} (hρ : 0 ≤ ρ) (hh : 0 ≤ h)
    (hγ : ∀ v ∈ V, 0 < v 5) :
    AntitoneOn (fun v : Fin 14 → ℝ => ρ * -v 6 + h / v 5) V ∧
      ∀ v w : Fin 14 → ℝ, (ρ * -(v ⊔ w) 6 + h / (v ⊔ w) 5) + (ρ * -(v ⊓ w) 6 + h / (v ⊓ w) 5) =
        (ρ * -v 6 + h / v 5) + (ρ * -w 6 + h / w 5) := by
  refine ⟨fun v hv w _ hvw => ?_, fun v w => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (neg_le_neg (hvw 6)) hρ
    have h2 := div_le_div_of_nonneg_left hh (hγ v hv) (hvw 5)
    simp only
    linarith
  · have h1 := firm_coord_fun (fun y => ρ * -y) 6 v w
    have h2 := firm_coord_fun (fun y => h / y) 5 v w
    linarith

/-- **Corollary 3.3.1(a) in all variables**: the profit (3.3.3) is supermodular in the vector
`(η, q, α, σ, θ, γ, -r, -a, -b, -s, -w, -d, -e, τ)`. -/
theorem manufacturing_supermodular {M : ManufacturingModel} {Z D : Set ℝ} {V : Set (Fin 14 → ℝ)}
    (hV : IsSublattice V) (h : ManufacturingConditions M Z D V) :
    SupermodularOn (manufacturingValue M) V := by
  obtain ⟨h1, h2, h3⟩ := shrinkage_supermodular hV h.shrink
  obtain ⟨h4, h5⟩ := unitCost_antitone h.repair_nonneg h.holding_nonneg h.setups_pos
  have h6 := profit_operating_supermodular (p := M.p)
    (μ := fun v => M.ν (v 0) (v 1) (v 2) (v 3) (v 13) *
      M.δ (-v 7 + M.ω (v 0) (v 4) (v 5) (-v 6) + -v 8) (v 13))
    (c := fun z v => M.lam z (v 4) (v 13) + (M.ρ * -v 6 + M.h / v 5) * z) hV h.convex_levels
    h.demand_mem
    (fun v hv w hw hvw => mul_le_mul (h.nu_mono hv hw hvw) (h2 hv hw hvw) (h1 v hv)
      (h.nu_nonneg w hw))
    (SupermodularOn.mul hV h.nu_nonneg h1 (.inl ⟨h.nu_mono, h2⟩) h.nu_super h3)
    (fun v hv y hy z hz hyz => by
      have := h.margin_mono v hv hy hz hyz
      simp only at this ⊢
      linarith)
    (fun v hv => (h.lam_concave v hv).add (cost_linear_concave_convex _ h.convex_levels).1)
    (lemma_2_6_1_b_submodular h.lam_sub
      (((cost_linear_submodular_iff hV (c := fun v => M.ρ * -v 6 + M.h / v 5)).2
        ⟨h4, submodularOn_iff.2 fun v _ w _ => (h5 v w).le⟩).mono
          (Set.prod_mono_left h.levels_nonneg)))
  refine (h6.sub (fixedCost_submodular h.kappa_sub h.psi_sub)).congr hV fun v _ => ?_
  simp only [manufacturingValue, manufacturingProfit]
  ring

/-- **Corollary 3.3.1(a)** (Topkis, p. 108): for each choice `I` of the decision variables, the
profit is supermodular in the decision and the parameter. -/
theorem corollary_3_3_1_a {M : ManufacturingModel} {Z D : Set ℝ} {I : Set (Fin 14)}
    {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : ManufacturingConditions M Z D (firmVectors I X T)) :
    SupermodularOn (fun q : (I → ℝ) × (↥Iᶜ → ℝ) => manufacturingValue M (joinCoords I q.1 q.2))
      (X ×ˢ T) :=
  firmVectors_supermodular (manufacturing_supermodular (firmVectors_isSublattice hX hT) h)

/-- **Corollary 3.3.1(b)** (Topkis, p. 108): the maximal profit is supermodular in the
parameter. -/
theorem corollary_3_3_1_b {M : ManufacturingModel} {Z D : Set ℝ} {I : Set (Fin 14)}
    {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : ManufacturingConditions M Z D (firmVectors I X T)) {W : (↥Iᶜ → ℝ) → ℝ}
    (hW : ∀ t ∈ T, IsGreatest ((fun x => manufacturingValue M (joinCoords I x t)) '' X) (W t)) :
    SupermodularOn W T :=
  firm_statics_max (corollary_3_3_1_a hX hT h) hX hT hW

/-- **Corollary 3.3.1(c)** (Topkis, p. 108): the set of optimal decisions is increasing in the
parameter and in the set of decisions. -/
theorem corollary_3_3_1_c {M : ManufacturingModel} {Z D : Set ℝ} {I : Set (Fin 14)}
    {X : Set (I → ℝ)} {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X)
    (h : ForChains T fun T' => ManufacturingConditions M Z D (firmVectors I X T'))
    {X₁ X₂ : Set (I → ℝ)} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : ↥Iᶜ → ℝ}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => manufacturingValue M (joinCoords I x t₁)) X₁)
      (argmaxOn (fun x => manufacturingValue M (joinCoords I x t₂)) X₂) :=
  firm_statics_argmax (F := fun x t => manufacturingValue M (joinCoords I x t))
    (corollary_3_3_1_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)) h₁ h₂ h12 (.inl rfl)
    (.inr rfl) ht

/-! ### An instance -/

/-- The least vector of the box in `manufacturing_instance`. -/
def manufacturingLower : Fin 14 → ℝ := ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1]

/-- The greatest vector of the box in `manufacturing_instance`. -/
def manufacturingUpper : Fin 14 → ℝ := ![2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The bounds on the coordinates that are used in `manufacturing_instance`. -/
theorem manufacturing_bounds {v : Fin 14 → ℝ}
    (hv : v ∈ Set.Icc manufacturingLower manufacturingUpper) :
    (1 ≤ v 0 ∧ v 0 ≤ 2) ∧ (1 ≤ v 1 ∧ v 1 ≤ 2) ∧ (1 ≤ v 2 ∧ v 2 ≤ 2) ∧ (1 ≤ v 3 ∧ v 3 ≤ 2) ∧
      (1 ≤ v 4 ∧ v 4 ≤ 2) ∧ (1 ≤ v 5 ∧ v 5 ≤ 2) ∧ (-1 ≤ v 6 ∧ v 6 ≤ 0) ∧ (-1 ≤ v 7 ∧ v 7 ≤ 0) ∧
      (-1 ≤ v 8 ∧ v 8 ≤ 0) ∧ (1 ≤ v 13 ∧ v 13 ≤ 2) :=
  ⟨⟨hv.1 0, hv.2 0⟩, ⟨hv.1 1, hv.2 1⟩, ⟨hv.1 2, hv.2 2⟩, ⟨hv.1 3, hv.2 3⟩, ⟨hv.1 4, hv.2 4⟩,
    ⟨hv.1 5, hv.2 5⟩, ⟨hv.1 6, hv.2 6⟩, ⟨hv.1 7, hv.2 7⟩, ⟨hv.1 8, hv.2 8⟩, ⟨hv.1 13, hv.2 13⟩⟩

/-- The data of `manufacturing_instance`: `ν = η q + α σ + τ`, `δ = (10 - z) τ`,
`ω = 6 + r - γ - η θ`, `lam = (6 - θ - τ) z - z² / 1000`, `κ = θ² + θ r - θ τ`, `ψ = σ² - σ τ`,
price `20`, `ρ = h = 1`. -/
noncomputable def manufacturingExample : ManufacturingModel where
  ν η q α σ τ := η * q + α * σ + τ
  δ z τ := (10 - z) * τ
  ω η θ γ r := 6 + r - γ - η * θ
  lam z θ τ := (6 - θ - τ) * z - z ^ 2 / 1000
  κ _ θ r _ _ _ _ _ _ τ := θ ^ 2 + θ * r - θ * τ
  ψ σ τ := σ ^ 2 - σ * τ
  p := 20
  ρ := 1
  h := 1

/-- **An instance of Corollary 3.3.1** in which all functions vary: the variables `η`, `q`, `α`,
`σ`, `θ`, `γ`, `τ` are in `[1, 2]` and `r`, `a`, `b`, `s`, `w`, `d`, `e` in `[0, 1]`. By
`firmVectors_Icc` it is an instance for each choice `I` of the decision variables. -/
theorem manufacturing_instance :
    ManufacturingConditions manufacturingExample (Set.Icc 0 200) (Set.Icc 0 10)
      (Set.Icc manufacturingLower manufacturingUpper) where
  shrink :=
    { convex_delays := convex_Icc 0 10
      delay_mem := fun v hv => by
        obtain ⟨h0, -, -, -, h4, h5, h6, h7, h8, -⟩ := manufacturing_bounds hv
        simp only [manufacturingExample]
        constructor <;>
          nlinarith [mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.1),
            mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.2),
            mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.2),
            mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.1)]
      delta_nonneg := fun z hz v hv => mul_nonneg (sub_nonneg.2 hz.2)
        (by linarith [(manufacturing_bounds hv).2.2.2.2.2.2.2.2.2.1])
      delta_anti := fun v hv y _ z _ hyz => mul_le_mul_of_nonneg_right (by linarith)
        (by linarith [(manufacturing_bounds hv).2.2.2.2.2.2.2.2.2.1])
      delta_convex := fun v _ => ⟨convex_Icc 0 10, fun y _ z _ a b _ _ hab => by
        obtain rfl : b = 1 - a := by linarith
        simp only [manufacturingExample, smul_eq_mul]
        linarith⟩
      delta_mono := fun z hz v _ w _ hvw => mul_le_mul_of_nonneg_left (hvw 13) (sub_nonneg.2 hz.2)
      delta_sub := by
        rw [submodularOn_iff]
        rintro ⟨y, v⟩ - ⟨z, w⟩ -
        simp only [manufacturingExample, Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply,
          Pi.inf_apply]
        rcases le_total y z with h | h <;> rcases le_total (v 13) (w 13) with h' | h' <;>
          simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
            sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
          nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
      omega_anti := fun v hv w hw hvw => by
        have h1 := manufacturing_bounds hv
        have h2 := manufacturing_bounds hw
        have h3 := mul_le_mul (hvw 0) (hvw 4) (by linarith [h1.2.2.2.2.1.1]) (by linarith [h2.1.1])
        simp only [manufacturingExample]
        linarith [hvw 5, hvw 6]
      omega_sub := submodularOn_iff.2 fun v _ w _ => by
        have h1 := firm_coord_mul 0 4 v w
        have h2 := firm_coord_fun id 5 v w
        have h3 := firm_coord_fun id 6 v w
        simp only [id] at h2 h3
        simp only [manufacturingExample]
        linarith }
  nu_nonneg v hv := by
    obtain ⟨h0, h1, h2, h3, -, -, -, -, -, h13⟩ := manufacturing_bounds hv
    have h4 := mul_nonneg (zero_le_one.trans h0.1) (zero_le_one.trans h1.1)
    have h5 := mul_nonneg (zero_le_one.trans h2.1) (zero_le_one.trans h3.1)
    simp only [manufacturingExample]
    linarith
  nu_mono v hv w hw hvw := by
    obtain ⟨h0, h1, h2, h3, -⟩ := manufacturing_bounds hv
    obtain ⟨k0, k1, k2, k3, -⟩ := manufacturing_bounds hw
    have h4 := mul_le_mul (hvw 0) (hvw 1) (by linarith) (by linarith)
    have h5 := mul_le_mul (hvw 2) (hvw 3) (by linarith) (by linarith)
    simp only [manufacturingExample]
    linarith [hvw 13]
  nu_super v _ w _ := by
    have h1 := firm_coord_fun id 13 v w
    simp only [id] at h1
    simp only [manufacturingExample]
    linarith [firm_coord_mul 0 1 v w, firm_coord_mul 2 3 v w]
  convex_levels := convex_Icc 0 200
  levels_nonneg z hz := hz.1
  demand_mem v hv := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h13⟩ := manufacturing_bounds hv
    simp only [manufacturingExample]
    have k1 := mul_le_mul h0.2 h1.2 (by linarith) (by norm_num)
    have k2 := mul_le_mul h2.2 h3.2 (by linarith) (by norm_num)
    have k3 := mul_nonneg (zero_le_one.trans h0.1) (zero_le_one.trans h1.1)
    have k4 := mul_nonneg (zero_le_one.trans h2.1) (zero_le_one.trans h3.1)
    have k5 := mul_le_mul h0.2 h4.2 (by linarith) (by norm_num)
    have k6 := mul_le_mul h0.1 h4.1 (by norm_num) (by linarith)
    have k7 : 0 ≤ 10 - (-v 7 + (6 + -v 6 - v 5 - v 0 * v 4) + -v 8) := by linarith
    have k8 : 10 - (-v 7 + (6 + -v 6 - v 5 - v 0 * v 4) + -v 8) ≤ 10 := by linarith
    have k9 := mul_nonneg k7 (zero_le_one.trans h13.1)
    have k10 := mul_le_mul k8 h13.2 (zero_le_one.trans h13.1) (by norm_num)
    have k11 : 0 ≤ v 0 * v 1 + v 2 * v 3 + v 13 := by linarith
    have k12 : v 0 * v 1 + v 2 * v 3 + v 13 ≤ 10 := by linarith
    refine ⟨mul_nonneg k11 k9, ?_⟩
    have k13 := mul_le_mul k12 k10 k9 (by norm_num)
    linarith
  margin_mono v hv y hy z hz hyz := by
    obtain ⟨-, -, -, -, h4, h5, h6, -, -, h13⟩ := manufacturing_bounds hv
    have h1 : 1 / v 5 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h5.1
    simp only [manufacturingExample]
    nlinarith [mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h4.1),
      mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h6.1),
      mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h13.1),
      mul_nonneg (sub_nonneg.2 hyz) (add_nonneg hy.1 hz.1)]
  lam_concave v _ := by
    refine ⟨convex_Icc 0 200, fun y _ z _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [manufacturingExample, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y - z))]
  lam_sub := by
    rw [submodularOn_iff]
    rintro ⟨y, v⟩ - ⟨z, w⟩ -
    simp only [manufacturingExample, Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply]
    rcases le_total y z with h | h <;> rcases le_total (v 13) (w 13) with h' | h' <;>
      rcases le_total (v 4) (w 4) with h'' | h'' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
        sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'),
        mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'')]
  kappa_sub := submodularOn_iff.2 fun v _ w _ => by
    have h1 := firm_coord_fun (fun y => y ^ 2) 4 v w
    simp only [manufacturingExample]
    linarith [firm_coord_mul 4 6 v w, firm_coord_mul 4 13 v w]
  psi_sub := submodularOn_iff.2 fun v _ w _ => by
    have h1 := firm_coord_fun (fun y => y ^ 2) 3 v w
    simp only [manufacturingExample]
    linarith [firm_coord_mul 3 13 v w]
  repair_nonneg := zero_le_one
  holding_nonneg := zero_le_one
  setups_pos v hv := by linarith [(manufacturing_bounds hv).2.2.2.2.2.1.1]

/-- The instance satisfies the hypotheses of Corollary 3.3.1 for each choice `I` of the decision
variables, for all parameters together and so also for each chain of parameters. -/
theorem manufacturing_instance_all (I : Set (Fin 14)) :
    ManufacturingConditions manufacturingExample (Set.Icc 0 200) (Set.Icc 0 10)
        (firmVectors I (Set.Icc (coordProj I manufacturingLower) (coordProj I manufacturingUpper))
          (Set.Icc (coordProj Iᶜ manufacturingLower) (coordProj Iᶜ manufacturingUpper))) ∧
      ForChains (Set.Icc (coordProj Iᶜ manufacturingLower) (coordProj Iᶜ manufacturingUpper))
        fun T' => ManufacturingConditions manufacturingExample (Set.Icc 0 200) (Set.Icc 0 10)
          (firmVectors I
            (Set.Icc (coordProj I manufacturingLower) (coordProj I manufacturingUpper)) T') := by
  have h := manufacturing_instance
  rw [← firmVectors_Icc I] at h
  exact ⟨h, fun T' hT' _ => h.mono (firmVectors_mono hT')⟩

end Topkis.MatchingFirm
