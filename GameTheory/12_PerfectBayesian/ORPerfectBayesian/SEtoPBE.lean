/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.Bridges
import Mathlib.Topology.Sequences

/-!
# Sequential equilibria of the associated game are perfect Bayesian equilibria

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 234: Proposition 234.1,
Exercise 234.2 (prove the proposition) and the claim preceding it (claim 12.3.i) that every
sequential equilibrium of the extensive game associated with a finite Bayesian extensive game
with observable actions is equivalent to a perfect Bayesian equilibrium.

## The proof

Let `(β, µ)` be a sequential equilibrium of the associated game (project 11's
`IsSeqEquilibrium`) and `βⁿ → β` completely mixed profiles whose Bayes beliefs converge to `µ`.
Every `βⁿ` is `βⁿᵢ(I(θᵢ, h)) = σⁿᵢ(θᵢ)(h)` for type-indexed strategies `σⁿ`
(`exists_assocBehav`), under which every history of `Γ` has positive likelihood for every type
(`typeLikelihood_pos`). Let `νⁿⱼ(h)(t) = pⱼ(t) Lⱼⁿ(t, h) / ∑ₜ' pⱼ(t') Lⱼⁿ(t', h)` be the Bayes
posterior of the type of `j` after `h` (`typePosterior`). Because the type draws are
independent and each player's moves depend only on his own type, the Bayes belief of `βⁿ` at
`I(θᵢ, h)` is the product `∏_{j ≠ i} νⁿⱼ(h)(θⱼ)` (`prodBelief_eq_bayes`). The posteriors lie in
the compact cube `[0, 1]^(N × H × Θ)`, so a subsequence converges to some `µ'`; then
* the SE beliefs are `µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ)` (limits of products);
* correct initial beliefs, action-determined beliefs and Bayesian updating hold for every `νⁿ`
  (`typePosterior_nil`, `typePosterior_append_of_not`, `typePosterior_append`) and pass to the
  limit (for Bayesian updating the limit denominator is positive by hypothesis);
* sequential rationality of `(σ, µ')` is that of `(β, µ)`: at `I(θᵢ, h)`, with the product
  beliefs, the conditional expected payoff of the associated game is type `θᵢ`'s payoff from
  `O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)` (`condExpPayoff_assoc`), and the SE beliefs agree with the product
  beliefs on the information set (`condExpPayoff_congr_assoc`).

## Departures

* As for the associated game itself (`ORPerfectBayesian.Associated`), the game form `Γ` has one
  mover per history (`E.toSimultaneous`), which covers every game of the chapter; the
  simultaneous-move case is OPEN with the associated game (docs/corrections.md).
* The printed product formula "for all `θ ∈ Θ` and `h ∈ H`" is read for the histories `(θ, h)`
  of the information sets `I(θᵢ, h)` (`h` nonterminal, `i = P(h)`, `θ` with `i`-th component
  `θᵢ`), the only histories at which `µ(I(θᵢ, h))` is defined; the `µ'ⱼ(h)` are probability
  measures at every `h ∈ H`, as printed.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

variable {N A : Type*} {Θ : N → Type*}

/-- If every action of player `j` has positive probability under `σⱼ(t)`, then every history of
`Γ` has positive likelihood `Lⱼ(t, h)` for type `t` of `j`. -/
theorem typeLikelihood_pos {E : ExtensiveGameForm N A} (σ : (k : N) → Θ k → List A → A → ℝ)
    (j : N) (t : Θ j)
    (hσ : ∀ h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H → 0 < σ j t h x) :
    ∀ h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous σ j t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simp [typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨x, hx⟩
    rw [typeLikelihood_append]
    refine mul_pos (ih hh) ?_
    split_ifs with hj
    · exact hσ h x hn ((mem_players_toSimultaneous E).mp hj).symm hx
    · exact zero_lt_one

variable {E : ExtensiveGameForm N A} [∀ i, Fintype (Θ i)]

variable (G : BEGOA E.toSimultaneous Θ)

/-- One more move of player `i = P(h)` multiplies the weight `pᵢ(t) Lᵢ(t, h)` by the
probability `σᵢ(t)(h)(x)`. -/
theorem typeWeight_append_of_mem (σ : (j : N) → Θ j → List A → A → ℝ) {i : N} {h : List A}
    (x : A) (hi : i ∈ E.toSimultaneous.players h) (t : Θ i) :
    typeWeight G σ i (h ++ [x]) t = typeWeight G σ i h t * σ i t h (E.toSimultaneous.comp i x) := by
  unfold typeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte]
  ring

/-- A move of another player does not change the weight `pᵢ(t) Lᵢ(t, h)`. -/
theorem typeWeight_append_of_not (σ : (j : N) → Θ j → List A → A → ℝ) {i : N} {h : List A}
    (x : A) (hi : i ∉ E.toSimultaneous.players h) (t : Θ i) :
    typeWeight G σ i (h ++ [x]) t = typeWeight G σ i h t := by
  unfold typeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte, mul_one]

open Classical in
/-- The Bayes posterior `νⱼ(h)(t) = pⱼ(t) Lⱼ(t, h) / ∑ₜ' pⱼ(t') Lⱼ(t', h)` of the type of `j`
after the history `h` of `Γ` under the type-indexed profile `σ` (zero off `H`). -/
noncomputable def typePosterior (σ : (j : N) → Θ j → List A → A → ℝ) :
    (j : N) → List A → Θ j → ℝ :=
  fun j h t => if h ∈ E.H then typeWeight G σ j h t / ∑ t', typeWeight G σ j h t' else 0

theorem typePosterior_of_mem (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hh : h ∈ E.H) (t : Θ j) :
    typePosterior G σ j h t = typeWeight G σ j h t / ∑ t', typeWeight G σ j h t' := by
  simp [typePosterior, hh]

theorem typePosterior_of_not_mem (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hh : h ∉ E.H) (t : Θ j) : typePosterior G σ j h t = 0 := by
  simp [typePosterior, hh]

/-- The posteriors sum to one where the weights are not all zero. -/
theorem sum_typePosterior (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hh : h ∈ E.H) (hpos : 0 < ∑ t, typeWeight G σ j h t) : ∑ t, typePosterior G σ j h t = 1 := by
  simp only [typePosterior_of_mem G σ hh]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- The posterior at `∅` is the prior. -/
theorem typePosterior_nil (σ : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    typePosterior G σ i [] = G.prior i := by
  funext t
  rw [typePosterior_of_mem G σ E.nil_mem]
  simp [typeWeight, typeLikelihood, likeFrom, G.prior_sum]

/-- A move of another player does not change the posterior about `i`. -/
theorem typePosterior_append_of_not (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {h : List A} {x : A} (hx : h ++ [x] ∈ E.H) (hi : i ∉ E.toSimultaneous.players h) :
    typePosterior G σ i (h ++ [x]) = typePosterior G σ i h := by
  funext t
  have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
  simp only [typePosterior_of_mem G σ hx, typePosterior_of_mem G σ hh,
    typeWeight_append_of_not G σ x hi]

/-- Bayes' rule for the posteriors: after a move `x` of `i = P(h)`,
`νᵢ(h, x)(t') = σᵢ(t')(h)(x) νᵢ(h)(t') / ∑ₜ σᵢ(t)(h)(x) νᵢ(h)(t)`. -/
theorem typePosterior_append (σ : (j : N) → Θ j → List A → A → ℝ) {i : N} {h : List A}
    {x : A} (hx : h ++ [x] ∈ E.H) (hi : i ∈ E.toSimultaneous.players h)
    (hpos : 0 < ∑ t, typeWeight G σ i h t) (t' : Θ i) :
    typePosterior G σ i (h ++ [x]) t' =
      σ i t' h (E.toSimultaneous.comp i x) * typePosterior G σ i h t' /
        ∑ t, σ i t h (E.toSimultaneous.comp i x) * typePosterior G σ i h t := by
  have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
  simp only [typePosterior_of_mem G σ hx, typePosterior_of_mem G σ hh,
    typeWeight_append_of_mem G σ x hi]
  set S := ∑ t, typeWeight G σ i h t
  have e : ∑ t, σ i t h (E.toSimultaneous.comp i x) * (typeWeight G σ i h t / S) =
      (∑ t, typeWeight G σ i h t * σ i t h (E.toSimultaneous.comp i x)) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [e, show σ i t' h (E.toSimultaneous.comp i x) * (typeWeight G σ i h t' / S) =
      typeWeight G σ i h t' * σ i t' h (E.toSimultaneous.comp i x) / S by ring,
    div_div_div_cancel_right₀ hpos.ne']

/-- The weights `pⱼ(t) Lⱼ(t, h)` have a positive sum when every likelihood is positive. -/
theorem sum_typeWeight_pos (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hL : ∀ t, 0 < typeLikelihood E.toSimultaneous σ j t h) : 0 < ∑ t, typeWeight G σ j h t := by
  obtain ⟨t0⟩ : Nonempty (Θ j) := Fintype.card_pos_iff.mp (G.card_types_pos j)
  exact Finset.sum_pos (fun t _ => mul_pos (G.prior_pos j t) (hL t)) ⟨t0, Finset.mem_univ t0⟩

/-- The posteriors lie in `[0, 1]`. -/
theorem typePosterior_mem_Icc [Fintype A] (σ : (j : N) → Θ j → List A → A → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t)) (j : N) (h : List A) (t : Θ j) :
    typePosterior G σ j h t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hh : h ∈ E.H
  · rw [typePosterior_of_mem G σ hh]
    have h0 : ∀ t, 0 ≤ typeWeight G σ j h t := typeWeight_nonneg G σ hσ j hh
    exact ⟨div_nonneg (h0 t) (Finset.sum_nonneg fun t _ => h0 t),
      div_le_one_of_le₀ (Finset.single_le_sum (f := fun t => typeWeight G σ j h t)
        (fun t _ => h0 t) (Finset.mem_univ t)) (Finset.sum_nonneg fun t _ => h0 t)⟩
  · rw [typePosterior_of_not_mem G σ hh]
    exact ⟨le_rfl, zero_le_one⟩

variable [Fintype N] [DecidableEq N]

/-- `σᵢ(θᵢ)(h)(x) = βᵢ(I(θᵢ, h))(x)` when `β` is the behavioral profile given by `σ`. -/
theorem assocBehav_apply_infoOf (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {β : (assocForm G).InfoSet i → AssocAct Θ A → ℝ} (hβ : assocBehav G σ i = β)
    {θ : (j : N) → Θ j} {h : List A} (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (x : A) : σ i (θ i) h x = β ((assocForm G).infoOf hm) (Sum.inr x) := by
  rw [← hβ]
  exact (behavAt_assocBehav G σ hm x).symm

variable [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] (hfin : E.H.Finite)

/-- Every information set `I(θᵢ, h)` is reached with positive probability when every history
of `Γ` has positive likelihood for every type. -/
theorem infoReach_pos_assoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (hL : ∀ j t h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous σ j t h)
    {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    0 < ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome (assoc_finite G hfin)
        (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l := by
  obtain ⟨θa, g, e, hn, -⟩ := (movesAt_assoc_iff G).mp hm
  have hh : h ∈ E.H := by
    rw [(assocHist_inj.mp e).2]
    exact hn.1
  rw [infoFinset_assoc G hfin hm, Finset.sum_image fun θ₁ _ θ₂ _ e => (assocHist_inj.mp e).1]
  refine Finset.sum_pos (fun θ' _ => ?_) ⟨θ, by simp⟩
  rw [behavOutcome_assoc G hfin σ θ' h hh, stepsProb_eq_prod_likelihood]
  exact mul_pos (G.jointPrior_pos θ') (Finset.prod_pos fun j _ => hL j (θ' j) h hh)

/-- Project 11's conditional expected payoff at `S` depends on the beliefs only through their
values on `S`. -/
theorem condExpPayoff_congr_assoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    {μ μ' : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ} {i : N}
    (S : (assocForm G).InfoSet i) (hμ : ∀ l ∈ S.1, μ i S l = μ' i S l) (j : N) :
    condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ S j =
      condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ' S j := by
  unfold condExpPayoff condOutcome
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hμ l ((mem_infoFinset S).mp hl)]

/-- **Proposition 234.1** (O&R, p. 234). Let `(β, µ)` be a sequential equilibrium of the
extensive game associated with the finite Bayesian extensive game with observable actions `G`
(one mover per history). Let `σᵢ(θᵢ)(h) = βᵢ(I(θᵢ, h))` (`assocBehav G σ i = β i`; pointwise
`assocBehav_apply_infoOf`). Then there are probability measures `µ'ⱼ(h)` on `Θⱼ` (`h ∈ H`) with
`µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ)` at every history `(θ, h)` of every information set
`I(θᵢ, h)`, and `((σᵢ), (µ'ᵢ))` is a perfect Bayesian equilibrium of `G`. -/
theorem proposition_234_1 {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, (∀ i, assocBehav G σ i = β i) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
          μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) ∧
        IsPBE G hfin σ μ' := by
  obtain ⟨⟨hβ, -⟩, hSR, βs, hcm, hlim, hbel⟩ := hSE
  -- the type-indexed strategies of `β` and of the trembles `βⁿ`
  have hex : ∀ j, ∃ τ : (k : N) → Θ k → List A → A → ℝ, assocBehav G τ j = β j :=
    fun j => exists_assocBehav G (β j) (hβ j)
  choose τ hτ using hex
  obtain ⟨σ, hσβ⟩ : ∃ σ : (j : N) → Θ j → List A → A → ℝ, ∀ j, assocBehav G σ j = β j :=
    ⟨fun j => τ j j, hτ⟩
  have hexs : ∀ n j, ∃ τ : (k : N) → Θ k → List A → A → ℝ, assocBehav G τ j = βs n j :=
    fun n j => exists_assocBehav G (βs n j) ((hcm n).1 j)
  choose τs hτs using hexs
  obtain ⟨σs, hσs⟩ : ∃ σs : ℕ → (j : N) → Θ j → List A → A → ℝ,
      ∀ n j, assocBehav G (σs n) j = βs n j := ⟨fun n j => τs n j j, hτs⟩
  have hprof : β = assocProfile G σ := funext fun j => (hσβ j).symm
  have hprofs : ∀ n, βs n = assocProfile G (σs n) := fun n => funext fun j => (hσs n j).symm
  have hσb : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t) := fun j =>
    (isBehavioral_assocBehav G σ j).mp (by rw [hσβ j]; exact hβ j)
  have hσsb : ∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t) := fun n j =>
    (isBehavioral_assocBehav G (σs n) j).mp (by rw [hσs n j]; exact (hcm n).1 j)
  obtain ⟨θ0⟩ := nonempty_profiles G
  have hmk : ∀ j (t : Θ j) h, E.IsNonterminal h → E.player h = j →
      MovesAt (assocForm G).base j (assocHist (update θ0 j t) h) :=
    fun j t h hn hp => (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hn, hp⟩
  have hval : ∀ (τ : (k : N) → Θ k → List A → A → ℝ) (j : N) (t : Θ j) (h : List A) (x : A)
      (hm : MovesAt (assocForm G).base j (assocHist (update θ0 j t) h)),
      assocBehav G τ j ((assocForm G).infoOf hm) (Sum.inr x) = τ j t h x := by
    intro τ j t h x hm
    have e := behavAt_assocBehav G τ hm x
    rw [update_self] at e
    exact e
  -- the trembles give every action positive probability
  have hσspos : ∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
      0 < σs n j t h x := by
    intro n j t h x hn hp hx
    have hm := hmk j t h hn hp
    have hc := (hcm n).2 j ((assocForm G).infoOf hm) (Sum.inr x)
      ((mem_actionsAt_assoc G hm).mpr ⟨x, rfl, hx⟩)
    rw [← hσs n j, hval] at hc
    exact hc
  have hL : ∀ n j t h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous (σs n) j t h :=
    fun n j t => typeLikelihood_pos (σs n) j t fun h x hn hp hx => hσspos n j t h x hn hp hx
  have hWpos : ∀ n j h, h ∈ E.H → 0 < ∑ t, typeWeight G (σs n) j h t :=
    fun n j h hh => sum_typeWeight_pos G (σs n) fun t => hL n j t h hh
  -- the trembles converge to `σ` where it matters
  have hσconv : ∀ j (t : Θ j) h x, E.IsNonterminal h → E.player h = j →
      Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x)) := by
    intro j t h x hn hp
    have hm := hmk j t h hn hp
    have hc := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j)
      ((assocForm G).infoOf hm)) (Sum.inr x)
    have e : β j ((assocForm G).infoOf hm) (Sum.inr x) = σ j t h x := by rw [← hσβ j, hval]
    rw [e] at hc
    exact hc.congr fun n => by rw [← hσs n j, hval]
  -- a convergent subsequence of the posteriors
  have hνK : ∀ n, typePosterior G (σs n) ∈ Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List A => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1 := fun n =>
    Set.mem_univ_pi.mpr fun j => Set.mem_univ_pi.mpr fun h => Set.mem_univ_pi.mpr fun t =>
      typePosterior_mem_Icc G (σs n) (hσsb n) j h t
  have hK : IsCompact (Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List A => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc
  obtain ⟨ν', hν'K, φ, hφ, hconv⟩ := hK.tendsto_subseq hνK
  have hco : ∀ j h t, Tendsto (fun n => typePosterior G (σs (φ n)) j h t) atTop
      (𝓝 (ν' j h t)) :=
    fun j h t => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv j) h) t
  have hν'01 : ∀ j h t, ν' j h t ∈ Set.Icc (0 : ℝ) 1 := fun j h t =>
    Set.mem_univ_pi.mp (Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hν'K j) h) t
  have hν'sum : ∀ j h, h ∈ E.H → ∑ t, ν' j h t = 1 := by
    intro j h hh
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun t _ => hco j h t) ?_
    exact tendsto_const_nhds.congr fun n =>
      (sum_typePosterior G (σs (φ n)) hh (hWpos _ j h hh)).symm
  -- the SE beliefs are the products of the limit posteriors
  have hprod : ∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
      μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, ν' j h (θ j) := by
    intro i S θ h hmem
    have hm : MovesAt (assocForm G).base i (assocHist θ h) := movesAt_of_mem S hmem
    have hS : (assocForm G).infoOf hm = S := infoOf_eq_of_mem S hmem
    subst hS
    have hbel' := (hbel i _ _ hmem).comp hφ.tendsto_atTop
    have hlimP : Tendsto (fun n => ∏ j ∈ Finset.univ.erase i, typePosterior G (σs (φ n)) j h (θ j))
        atTop (𝓝 (∏ j ∈ Finset.univ.erase i, ν' j h (θ j))) :=
      tendsto_finsetProd _ fun j _ => hco j h (θ j)
    refine tendsto_nhds_unique hbel' (hlimP.congr fun n => ?_)
    change _ = bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (βs (φ n)) i ((assocForm G).infoOf hm) (assocHist θ h)
    rw [hprofs (φ n), ← prodBelief_assocHist G (typePosterior G (σs (φ n)))
      ((assocForm G).infoOf hm)]
    exact prodBelief_eq_bayes G hfin (σs (φ n)) (hσsb (φ n)) (typePosterior G (σs (φ n)))
      (fun h' hh' _ j t => typePosterior_of_mem G _ hh' t) hm
      (infoReach_pos_assoc G hfin (σs (φ n)) (hL (φ n)) hm) rfl
  -- correct initial beliefs
  have hinit : ∀ i, ν' i [] = G.prior i := by
    intro i
    funext t
    refine tendsto_nhds_unique (hco i [] t) ?_
    exact tendsto_const_nhds.congr fun n => by rw [typePosterior_nil]
  refine ⟨σ, hσβ, ν', fun j h hh => ⟨fun t => (hν'01 j h t).1, hν'sum j h hh⟩, hprod, ?_⟩
  refine
    { behav := hσb
      beliefs := fun j h hn => ⟨fun t => (hν'01 j h t).1, hν'sum j h hn.1⟩
      seqRational := ?_
      correctInitial := hinit
      actionDetermined := ?_
      bayes := ?_ }
  · -- sequential rationality, from that of the sequential equilibrium
    intro h hn i hi t s hs
    have hp : E.player h = i := ((mem_players_toSimultaneous E).mp hi).symm
    have hm := hmk i t h hn hp
    have hβ' : (assocForm G).IsBehavioral i (assocBehav G (update σ i fun _ => s) i) :=
      (isBehavioral_assocBehav G _ i).mpr fun _ => by rw [update_self]; exact hs
    have hupd : update β i (assocBehav G (update σ i fun _ => s) i) =
        assocProfile G (update σ i fun _ => s) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [update_self]
      · rw [update_of_ne hj, ← hσβ j]
        change assocBehav G σ j = assocBehav G (update σ i fun _ => s) j
        unfold assocBehav
        rw [update_of_ne hj]
    have hcongr : ∀ τ : (j : N) → Θ j → List A → A → ℝ,
        condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G τ) μ ((assocForm G).infoOf hm) i =
        condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G τ) (prodBelief G ν') ((assocForm G).infoOf hm) i := by
      intro τ
      refine condExpPayoff_congr_assoc G hfin _ _ (fun l hl => ?_) i
      have hl' := hl
      change l ∈ (assocForm G).info (assocHist (update θ0 i t) h) at hl
      rw [info_assocHist] at hl
      obtain ⟨θ', -, rfl⟩ := hl
      rw [prodBelief_assocHist]
      exact hprod i _ θ' h hl'
    have key := hSR i ((assocForm G).infoOf hm) _ hβ'
    rw [hupd, hprof, hcongr, hcongr, condExpPayoff_assoc G hfin _ ν' hm,
      condExpPayoff_assoc G hfin _ ν' hm, typePayoff_update_self] at key
    simp only [update_self] at key
    exact key
  · -- action-determined beliefs
    intro h a ha
    refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
    · funext t
      refine tendsto_nhds_unique (hco i (h ++ [a]) t) ?_
      exact (hco i h t).congr fun n => by rw [typePosterior_append_of_not G _ ha hi]
    · have e' : a = a' := e
      rw [e']
  · -- Bayesian updating
    intro h a ha i hi ⟨t0, ht0μ, ht0σ⟩ t'
    have hh : h ∈ E.H := E.mem_of_append_mem h [a] ha
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨a, ha⟩
    have hp : E.player h = i := ((mem_players_toSimultaneous E).mp hi).symm
    have hconvσ : ∀ t, Tendsto (fun n => σs (φ n) i t h (E.toSimultaneous.comp i a)) atTop
        (𝓝 (σ i t h (E.toSimultaneous.comp i a))) :=
      fun t => (hσconv i t h a hn hp).comp hφ.tendsto_atTop
    have hden : 0 < ∑ t, σ i t h (E.toSimultaneous.comp i a) * ν' i h t :=
      Finset.sum_pos' (fun t _ => mul_nonneg ((hσb i t h hn hi).1 _) (hν'01 i h t).1)
        ⟨t0, Finset.mem_univ _, mul_pos ht0σ ht0μ⟩
    refine tendsto_nhds_unique (hco i (h ++ [a]) t') ?_
    refine (((hconvσ t').mul (hco i h t')).div (tendsto_finsetSum _ fun t _ =>
      (hconvσ t).mul (hco i h t)) hden.ne').congr fun n => ?_
    exact (typePosterior_append G _ ha hi (hWpos _ i h hh) t').symm

/-- **Exercise 234.2** (O&R, p. 234). "Prove the proposition": Proposition 234.1, with the main
difficulty that the beliefs of the sequential equilibrium are reproduced by common independent
beliefs `µ'ⱼ(h)` about the players' types (the factorisation `µ(I(θᵢ, h))(θ, h) =
∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`). -/
theorem exercise_234_2 {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, (∀ i, assocBehav G σ i = β i) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
          μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) ∧
        IsPBE G hfin σ μ' :=
  proposition_234_1 G hfin hSE

/-- **Claim** (O&R, §12.3, p. 234). Every sequential equilibrium `(β, µ)` of the extensive game
associated with a finite Bayesian extensive game with observable actions (one mover per
history) is equivalent to a perfect Bayesian equilibrium `((σᵢ), (µ'ᵢ))`: the same behaviour
(`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)`) and the same beliefs (`µ` agrees on every information set with
the beliefs `∏_{j ≠ i} µ'ⱼ(h)(θⱼ)` of the PBE, claim 12.3.c). -/
theorem claim_12_3_i {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ (σ : (j : N) → Θ j → List A → A → ℝ) (μ' : (j : N) → List A → Θ j → ℝ),
      IsPBE G hfin σ μ' ∧ assocProfile G σ = β ∧
        ∀ i (S : (assocForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = prodBelief G μ' i S l := by
  obtain ⟨σ, hσ, μ', -, hμ, hP⟩ := proposition_234_1 G hfin hSE
  refine ⟨σ, μ', hP, funext hσ, fun i S l hl => ?_⟩
  have hl' := hl
  obtain ⟨θ, h, hm, rfl, -, -⟩ := exists_infoSet_assoc G S
  change l ∈ (assocForm G).info (assocHist θ h) at hl
  rw [info_assocHist] at hl
  obtain ⟨θ', -, rfl⟩ := hl
  rw [prodBelief_assocHist]
  exact hμ i _ θ' h hl'

end OR.PerfectBayesian
