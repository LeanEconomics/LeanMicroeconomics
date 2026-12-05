/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.SEtoPBE

/-!
# Example 234.3: a perfect Bayesian equilibrium that is not a sequential equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, pp. 234-235 (Example
234.3, Figure 235.1), with the claims around it (claims 12.3.j and 12.3.k).

* **Tools** used by this module and by `ORPerfectBayesian.NoReversal` and
  `ORPerfectBayesian.Bargaining`: expected payoffs in two-player games
  (`typePayoff_fin_two_zero`, `typePayoff_fin_two_one`, type profiles `prof2`), pure deviations
  at one history (`isBehavStrategy_pureAt`), and three facts about the associated game:
  a consistent assessment `(β, µ')` with `β` given by `σ` comes from trembles `σⁿ → σ` whose type
  posteriors give the beliefs in the limit (`consistent_assoc_extract`); conversely such
  trembles make `(β, ∏ µⱼ)` consistent (`isConsistent_assoc_of`); and a perfect Bayesian
  equilibrium is sequentially rational in the associated game (`isSeqRational_of_isPBE`), so
  with such trembles it is a sequential equilibrium (`isSeqEquilibrium_of_isPBE`).
* **Example 234.3.** The game form of Figure 235.1 (`form234`; `Out = 0`, `C = 1`, `L = 2`,
  `M = 3`, `R = 4`, player 2's two unlabelled actions `0`, `1`), three equally likely types
  `x, y, z` of player 1 and arbitrary payoffs (`G234 u`). The profile `σ234` (the arrows of the
  figure) with the beliefs `µ234` satisfies all conditions of Definition 232.1 except possibly
  sequential rationality, whatever the payoffs (`example_234_3_a_iff`); for the payoffs `u234` it
  is a PBE (`example_234_3_a`). For every payoff function the associated assessment is not
  consistent (`example_234_3_b`: Bayes' rule at `I₂ᴸ` forces `cⁿₓ/cⁿ_y → 0`, at `I₂ᴹ`
  `cⁿ_y/cⁿₓ → 0`), so it is not a sequential equilibrium: the converse of Proposition 234.1 fails
  (`example_234_3_c`, `claim_12_3_j`, `claim_12_3_k`).
* **Claim 12.3.k, the other half.** Each of the two off-path beliefs is attainable on its own:
  with explicit trembles `tr234 q εₙ` (`εₙ = 1/(n + 3)`) the beliefs of `µ234` changed only at
  `I₂ᴹ` (to `y`) and those changed only at `I₂ᴸ` (to `x`) are both consistent with the behavior
  of `σ234`, for every payoff function (`claim_12_3_k_separate`).

## Departures

* "May (depending on the payoffs) be a perfect Bayesian equilibrium" is formalised as: whatever
  the payoffs, the pair meets every condition except sequential rationality, and for some payoffs
  it is a PBE. At `(C)` Bayesian updating forces `µ₁(C)` to put probability `1` on `z` (only `z`
  chooses `C`); the book does not state `µ₁(∅)`, `µ₁(C)`, `µ₁(Out)`.
* "Not consistent" is proved for every belief system that agrees with `µ234` at the two
  histories `(y, C, L)` and `(x, C, M)` (the only beliefs the book's argument uses).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-! ### Two-player tools -/

/-- The type profile `(a, b)` of a two-player game. -/
def prof2 {Θ : Fin 2 → Type*} (a : Θ 0) (b : Θ 1) : (j : Fin 2) → Θ j :=
  (piFinTwoEquiv Θ).symm (a, b)

theorem prof2_zero {Θ : Fin 2 → Type*} (a : Θ 0) (b : Θ 1) : prof2 a b 0 = a := by
  simp [prof2]

theorem prof2_one {Θ : Fin 2 → Type*} (a : Θ 0) (b : Θ 1) : prof2 a b 1 = b := by
  simp [prof2]

theorem sum_prof2 {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (f : ((j : Fin 2) → Θ j) → ℝ) :
    ∑ θ, f θ = ∑ a : Θ 0, ∑ b : Θ 1, f (prof2 a b) :=
  sum_types_fin_two f

variable {X : Type*} {B : Fin 2 → Type*} {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]
  {F : SimultaneousGameForm (Fin 2) X B}

/-- Player 1's (`0`) expected payoff in a two-player game. -/
theorem typePayoff_fin_two_zero (G : BEGOA F Θ) (hfin : F.form.H.Finite)
    (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (μ : (j : Fin 2) → List X → Θ j → ℝ)
    (s : List X → B 0 → ℝ) (t : Θ 0) (h : List X) :
    typePayoff G hfin σ μ 0 s t h = ∑ b : Θ 1, μ 1 h b *
      expectFrom F hfin (devProfile σ (prof2 t b) 0 s) h (G.payoff 0 (prof2 t b)) := by
  classical
  unfold typePayoff
  have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [sum_prof2, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [othersWeight, prof2_zero, prof2_one, he]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [othersWeight, prof2_zero, ha]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- Player 2's (`1`) expected payoff in a two-player game. -/
theorem typePayoff_fin_two_one (G : BEGOA F Θ) (hfin : F.form.H.Finite)
    (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (μ : (j : Fin 2) → List X → Θ j → ℝ)
    (s : List X → B 1 → ℝ) (w : Θ 1) (h : List X) :
    typePayoff G hfin σ μ 1 s w h = ∑ a : Θ 0, μ 0 h a *
      expectFrom F hfin (devProfile σ (prof2 a w) 1 s) h (G.payoff 1 (prof2 a w)) := by
  classical
  unfold typePayoff
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [sum_prof2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single w]
  · simp [othersWeight, prof2_zero, prof2_one, he]
  · intro b _ hb
    simp [othersWeight, prof2_one, hb]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

omit [∀ i, Fintype (Θ i)] in
theorem dev_zero_zero (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 0 → ℝ) : devProfile σ θ 0 s 0 = s :=
  devProfile_self σ θ 0 s

omit [∀ i, Fintype (Θ i)] in
theorem dev_zero_one (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 0 → ℝ) : devProfile σ θ 0 s 1 = σ 1 (θ 1) :=
  devProfile_of_ne σ θ s (by decide)

omit [∀ i, Fintype (Θ i)] in
theorem dev_one_one (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 1 → ℝ) : devProfile σ θ 1 s 1 = s :=
  devProfile_self σ θ 1 s

omit [∀ i, Fintype (Θ i)] in
theorem dev_one_zero (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 1 → ℝ) : devProfile σ θ 1 s 0 = σ 0 (θ 0) :=
  devProfile_of_ne σ θ s (by decide)

/-- Replacing a behavioral strategy by a pure action `a ∈ Aᵢ(h₀)` at one history `h₀` gives a
behavioral strategy. -/
theorem isBehavStrategy_pureAt {N : Type*} {B : N → Type*} [∀ j, Fintype (B j)]
    [DecidableEq X] {F : SimultaneousGameForm N X B} {i : N} [DecidableEq (B i)]
    {s : List X → B i → ℝ} (hs : IsBehavStrategy F i s) (h₀ : List X) {a : B i}
    (ha : a ∈ F.actionSetOf i h₀) :
    IsBehavStrategy F i fun h b => if h = h₀ then (if b = a then 1 else 0) else s h b := by
  intro h hn hi
  by_cases e : h = h₀
  · subst e
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · simp only [↓reduceIte]
      split_ifs <;> norm_num
    · have hba : b ≠ a := fun e => hb (e ▸ ha)
      simp [hba]
    · simp
  · simp only [e, ↓reduceIte]
    exact hs h hn hi
end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-! ### Consistency and sequential rationality in the associated game -/

variable {N A : Type*} {Θ : N → Type*} {E : ExtensiveGameForm N A} [Fintype N] [DecidableEq N]
  [∀ i, Fintype (Θ i)] [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)]
  (G : BEGOA E.toSimultaneous Θ) (hfin : E.H.Finite)

/-- **Consistency, unpacked.** If `(β, µ')`, with `β` given by the type-indexed profile `σ`, is a
consistent assessment of the associated game, then there are type-indexed trembles `σⁿ`
(behavioral, positive on every available action) converging to `σ` where the players move, such
that at every history `(θ, h)` of every information set `I(θᵢ, h)` the product of the type
posteriors `∏_{j ≠ i} νⁿⱼ(h)(θⱼ)` (the Bayes belief of `σⁿ`) tends to `µ'(I(θᵢ, h))(θ, h)`. -/
theorem consistent_assoc_extract {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ' : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hc : IsConsistentAssessment (assocForm G) (assoc_finite G hfin) (assoc_h0 G)
      (assocPayoff G) (assocProfile G σ) μ') :
    ∃ σs : ℕ → (j : N) → Θ j → List A → A → ℝ,
      (∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t)) ∧
      (∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
        0 < σs n j t h x) ∧
      (∀ j (t : Θ j) h x, E.IsNonterminal h → E.player h = j →
        Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x))) ∧
      ∀ i (θ : (j : N) → Θ j) h (hm : MovesAt (assocForm G).base i (assocHist θ h)),
        Tendsto (fun n => ∏ j ∈ Finset.univ.erase i, typePosterior G (σs n) j h (θ j)) atTop
          (𝓝 (μ' i ((assocForm G).infoOf hm) (assocHist θ h))) := by
  obtain ⟨βs, hcm, hlim, hbel⟩ := hc
  have hexs : ∀ n j, ∃ τ : (k : N) → Θ k → List A → A → ℝ, assocBehav G τ j = βs n j :=
    fun n j => exists_assocBehav G (βs n j) ((hcm n).1 j)
  choose τs hτs using hexs
  obtain ⟨σs, hσs⟩ : ∃ σs : ℕ → (j : N) → Θ j → List A → A → ℝ,
      ∀ n j, assocBehav G (σs n) j = βs n j := ⟨fun n j => τs n j j, hτs⟩
  have hprofs : ∀ n, βs n = assocProfile G (σs n) := fun n => funext fun j => (hσs n j).symm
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
  refine ⟨σs, hσsb, hσspos, fun j t h x hn hp => ?_, fun i θ h hm => ?_⟩
  · have hm := hmk j t h hn hp
    have hc := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j)
      ((assocForm G).infoOf hm)) (Sum.inr x)
    have e : assocProfile G σ j ((assocForm G).infoOf hm) (Sum.inr x) = σ j t h x :=
      hval σ j t h x hm
    rw [e] at hc
    exact hc.congr fun n => by rw [← hσs n j, hval]
  · have hmem : assocHist θ h ∈ ((assocForm G).infoOf hm).1 := (assocForm G).mem_info i _ hm
    have key : ∀ n, ∏ j ∈ Finset.univ.erase i, typePosterior G (σs n) j h (θ j) =
        bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (βs n) i ((assocForm G).infoOf hm) (assocHist θ h) := by
      intro n
      rw [hprofs n, ← prodBelief_assocHist G (typePosterior G (σs n)) ((assocForm G).infoOf hm)]
      exact prodBelief_eq_bayes G hfin (σs n) (hσsb n) (typePosterior G (σs n))
        (fun h' hh' _ j t => typePosterior_of_mem G _ hh' t) hm
        (infoReach_pos_assoc G hfin (σs n) (hL n) hm) rfl
    exact (hbel i _ _ hmem).congr fun n => (key n).symm

/-- **Consistency from trembles.** If type-indexed trembles `σⁿ` (behavioral, positive on every
available action) converge to `σ` and their type posteriors converge to the common beliefs
`µⱼ(h)` at every nonterminal history, then the assessment `(β, ∏ µⱼ)` of the associated game
(`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)`) is consistent (Definition 224.2). -/
theorem isConsistent_assoc_of {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (σs : ℕ → (j : N) → Θ j → List A → A → ℝ)
    (hb : ∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t))
    (hpos : ∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
      0 < σs n j t h x)
    (hconv : ∀ j t h x, Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x)))
    (hpost : ∀ j h t, E.IsNonterminal h →
      Tendsto (fun n => typePosterior G (σs n) j h t) atTop (𝓝 (μ j h t))) :
    IsConsistentAssessment (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (assocProfile G σ) (prodBelief G μ) := by
  have hL : ∀ n j t h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous (σs n) j t h :=
    fun n j t => typeLikelihood_pos (σs n) j t fun h x hn hp hx => hpos n j t h x hn hp hx
  refine ⟨fun n => assocProfile G (σs n), fun n => ⟨fun j =>
    (isBehavioral_assocBehav G _ j).mpr (hb n j), fun j S a ha => ?_⟩, ?_, ?_⟩
  · obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    obtain ⟨x, rfl, hx⟩ := (mem_actionsAt_assoc G hm).mp ha
    have e := behavAt_assocBehav G (σs n) hm x
    unfold ImperfectGameForm.behavAt at e
    change 0 < assocBehav G (σs n) j ((assocForm G).infoOf hm) (Sum.inr x)
    rw [e]
    exact hpos n j (θ j) h x hn hp hx
  · rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_pi_nhds]
    intro S
    rw [tendsto_pi_nhds]
    intro a
    rcases a with θ' | x
    · exact tendsto_const_nhds
    · exact hconv j _ _ x
  · intro i S l hl
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    have hl' : l ∈ (assocForm G).info (assocHist θ h) := hl
    rw [info_assocHist] at hl'
    obtain ⟨θ', hθ', rfl⟩ := hl'
    have hθ'' : θ' i = θ i := by
      have h1 : θ' (E.player h) = θ (E.player h) := hθ'
      rw [hp] at h1
      exact h1
    rw [prodBelief_assocHist]
    have key : ∀ n, ∏ j ∈ Finset.univ.erase i, typePosterior G (σs n) j h (θ' j) =
        bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G (σs n)) i ((assocForm G).infoOf hm) (assocHist θ' h) := by
      intro n
      rw [← prodBelief_assocHist G (typePosterior G (σs n)) ((assocForm G).infoOf hm)]
      exact prodBelief_eq_bayes G hfin (σs n) (hb n) (typePosterior G (σs n))
        (fun h' hh' _ j t => typePosterior_of_mem G _ hh' t) hm
        (infoReach_pos_assoc G hfin (σs n) (hL n) hm) hθ''
    exact (tendsto_finsetProd _ fun j _ => hpost j h (θ' j) hn).congr key

/-- **A perfect Bayesian equilibrium is sequentially rational in the associated game**: with the
beliefs `∏_{j ≠ i} µⱼ(h)(θⱼ)`, the profile `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` is sequentially rational
(Definition 224.1), because at `I(θᵢ, h)` every behavioral strategy of `i` of the associated
game gives type `θᵢ` the payoff of a strategy of `Γ` (`condExpPayoff_assoc`). -/
theorem isSeqRational_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    IsSeqRational (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (assocProfile G σ) (prodBelief G μ) := by
  intro i S β' hβ'
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨τ, hτ⟩ := exists_assocBehav G β' hβ'
  have hupd : update (assocProfile G σ) i β' = assocProfile G (update σ i (τ i)) := by
    funext j
    by_cases hj : j = i
    · rw [hj, update_self, ← hτ]
      change assocBehav G τ i = assocBehav G (update σ i (τ i)) i
      unfold assocBehav
      rw [update_self]
    · rw [update_of_ne hj]
      change assocBehav G σ j = assocBehav G (update σ i (τ i)) j
      unfold assocBehav
      rw [update_of_ne hj]
  rw [hupd, condExpPayoff_assoc G hfin _ μ hm, condExpPayoff_assoc G hfin σ μ hm,
    typePayoff_update_self, update_self]
  have hs : IsBehavStrategy E.toSimultaneous i (τ i (θ i)) :=
    (isBehavioral_assocBehav G τ i).mp (by rw [hτ]; exact hβ') (θ i)
  exact hP.seqRational h hn i ((mem_players_toSimultaneous E).mpr hp.symm) (θ i) _ hs

/-- **A perfect Bayesian equilibrium supported by trembles is a sequential equilibrium**: if
`(σ, µ)` is a PBE and trembles `σⁿ → σ` have type posteriors converging to `µ` at the nonterminal
histories, then `(β, ∏ µⱼ)` is a sequential equilibrium of the associated game. -/
theorem isSeqEquilibrium_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ)
    (σs : ℕ → (j : N) → Θ j → List A → A → ℝ)
    (hb : ∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t))
    (hpos : ∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
      0 < σs n j t h x)
    (hconv : ∀ j t h x, Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x)))
    (hpost : ∀ j h t, E.IsNonterminal h →
      Tendsto (fun n => typePosterior G (σs n) j h t) atTop (𝓝 (μ j h t))) :
    IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (assocProfile G σ) (prodBelief G μ) :=
  ⟨⟨fun j => (isBehavioral_assocBehav G σ j).mpr (hP.behav j),
    isBeliefs_prodBelief G hfin μ fun j h hn => hP.beliefs j h hn⟩,
    isSeqRational_of_isPBE G hfin hP, isConsistent_assoc_of G hfin σs hb hpos hconv hpost⟩

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-! ### Example 234.3 -/

/-- The histories of the game form of Figure 235.1 (O&R, p. 235), without the chance move
(the types of player 1): `Out = 0`, `C = 1`, `L = 2`, `M = 3`, `R = 4`; after `(C, K)` player 2
chooses one of two (unlabelled) actions `0`, `1`. -/
def hist234 : List (List (Fin 5)) :=
  [[], [0], [1], [1, 2], [1, 3], [1, 4], [1, 2, 0], [1, 2, 1], [1, 3, 0], [1, 3, 1], [1, 4, 0],
    [1, 4, 1]]

/-- The game form of Figure 235.1: player 1 (`0`) moves at `∅` and `(C)`, player 2 (`1`) after
`(C, K)`. -/
abbrev form234 : ExtensiveGameForm (Fin 2) (Fin 5) :=
  ExtensiveGameForm.ofList hist234 (by decide) (by decide) fun h => if h.length = 2 then 1 else 0

theorem mem234 {h : List (Fin 5)} : h ∈ form234.H ↔ h ∈ hist234 :=
  ExtensiveGameForm.mem_ofList

theorem fin234 : form234.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

theorem p234_nil : (if ([] : List (Fin 5)).length = 2 then (1 : Fin 2) else 0) = 0 := rfl

theorem p234_one : (if [(1 : Fin 5)].length = 2 then (1 : Fin 2) else 0) = 0 := rfl

theorem p234_two (k : Fin 5) : (if [1, k].length = 2 then (1 : Fin 2) else 0) = 1 := rfl

theorem nt234 {h : List (Fin 5)} (hh : h ∈ hist234) (a : Fin 5) (ha : h ++ [a] ∈ hist234) :
    form234.toSimultaneous.form.IsNonterminal h :=
  ⟨mem234.mpr hh, a, mem234.mpr ha⟩

theorem exp234_term {z : List (Fin 5)} (hz : z ∈ hist234 ∧ ∀ a : Fin 5, z ++ [a] ∉ hist234)
    (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s z g = g z :=
  expectFrom_of_terminal _ _ _ ⟨mem234.mpr hz.1, fun a ha => hz.2 a (mem234.mp ha)⟩ g

theorem exp234_out {z : List (Fin 5)} (hz : z ∉ hist234)
    (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s z g = 0 :=
  expectFrom_of_not_mem _ _ _ (fun h => hz (mem234.mp h)) g

/-- Expected values after `(C, K)`. -/
theorem exp234_k (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ)
    (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    expectFrom form234.toSimultaneous fin234 s [1, k] g =
      s 1 [1, k] 0 * g [1, k, 0] + s 1 [1, k] 1 * g [1, k, 1] := by
  rcases hk with rfl | rfl | rfl <;>
  · rw [expectFrom_of_nonterminal _ _ _ (nt234 (by decide) 0 (by decide)), Fin.sum_univ_five]
    simp (disch := decide) only [moveProb_toSimultaneous, p234_two, List.cons_append,
      List.nil_append, exp234_term, exp234_out, mul_zero, add_zero]

/-- Expected values after `(C)`. -/
theorem exp234_1 (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s [1] g =
      s 0 [1] 2 * (s 1 [1, 2] 0 * g [1, 2, 0] + s 1 [1, 2] 1 * g [1, 2, 1]) +
      s 0 [1] 3 * (s 1 [1, 3] 0 * g [1, 3, 0] + s 1 [1, 3] 1 * g [1, 3, 1]) +
      s 0 [1] 4 * (s 1 [1, 4] 0 * g [1, 4, 0] + s 1 [1, 4] 1 * g [1, 4, 1]) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt234 (by decide) 2 (by decide)), Fin.sum_univ_five]
  simp (disch := decide) only [moveProb_toSimultaneous, p234_one, List.cons_append,
    List.nil_append, exp234_out, mul_zero, zero_add]
  rw [exp234_k s g 2 (by decide), exp234_k s g 3 (by decide), exp234_k s g 4 (by decide)]

/-- Expected values at the start. -/
theorem exp234_0 (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s [] g =
      s 0 [] 0 * g [0] + s 0 [] 1 * (
      s 0 [1] 2 * (s 1 [1, 2] 0 * g [1, 2, 0] + s 1 [1, 2] 1 * g [1, 2, 1]) +
      s 0 [1] 3 * (s 1 [1, 3] 0 * g [1, 3, 0] + s 1 [1, 3] 1 * g [1, 3, 1]) +
      s 0 [1] 4 * (s 1 [1, 4] 0 * g [1, 4, 0] + s 1 [1, 4] 1 * g [1, 4, 1])) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt234 (by decide) 0 (by decide)), Fin.sum_univ_five]
  simp (disch := decide) only [moveProb_toSimultaneous, p234_nil, List.nil_append,
    exp234_term, exp234_out, mul_zero, add_zero]
  rw [exp234_1]

/-- One more move in Figure 235.1. -/
theorem append234 {h : List (Fin 5)} {a : Fin 5} (ha : h ++ [a] ∈ form234.H) :
    (h = [] ∧ (a = 0 ∨ a = 1)) ∨ (h = [1] ∧ (a = 2 ∨ a = 3 ∨ a = 4)) ∨
      ((h = [1, 2] ∨ h = [1, 3] ∨ h = [1, 4]) ∧ (a = 0 ∨ a = 1)) := by
  rw [mem234] at ha
  rcases h with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  all_goals simp [hist234] at ha ⊢
  all_goals tauto

theorem nonterminal234 {h : List (Fin 5)} :
    form234.toSimultaneous.form.IsNonterminal h ↔
      h = [] ∨ h = [1] ∨ h = [1, 2] ∨ h = [1, 3] ∨ h = [1, 4] := by
  constructor
  · rintro ⟨-, a, ha⟩
    rcases append234 ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h3 | h3 | h3, -⟩ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact nt234 (by decide) 0 (by decide)
    · exact nt234 (by decide) 2 (by decide)
    all_goals exact nt234 (by decide) 0 (by decide)

/-- The types of Example 234.3: player 1 has three types `x = 0`, `y = 1`, `z = 2`, player 2
one. -/
abbrev T234 : Fin 2 → Type := fun i => Fin (if i = 0 then 3 else 1)

/-- Type `x`. -/
def tx : T234 0 := ⟨0, by decide⟩
/-- Type `y`. -/
def ty : T234 0 := ⟨1, by decide⟩
/-- Type `z`. -/
def tz : T234 0 := ⟨2, by decide⟩
/-- Player 2's type. -/
def w0 : T234 1 := ⟨0, by decide⟩

theorem T234_0_cases (t : T234 0) : t = tx ∨ t = ty ∨ t = tz := by
  obtain ⟨tv, htv⟩ := t
  have : tv < 3 := by simpa using htv
  interval_cases tv
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem T234_1_eq (t : T234 1) : t = w0 := by
  obtain ⟨tv, htv⟩ := t
  have : tv < 1 := by simpa using htv
  interval_cases tv
  rfl

theorem sum_T234_0 (f : T234 0 → ℝ) : ∑ a, f a = f tx + f ty + f tz :=
  Fin.sum_univ_three f

theorem sum_T234_1 (f : T234 1 → ℝ) : ∑ a, f a = f w0 :=
  Fin.sum_univ_one f

/-- The priors of Example 234.3: player 1's types are equally likely. -/
noncomputable def prior234 : (i : Fin 2) → T234 i → ℝ := fun i _ => if i = 0 then 1 / 3 else 1

theorem prior234_pos : ∀ i t, 0 < prior234 i t := by
  intro i t
  unfold prior234
  split_ifs <;> norm_num

theorem prior234_sum : ∀ i, ∑ t, prior234 i t = 1 := by
  intro i
  unfold prior234
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> norm_num

/-- **Example 234.3** (O&R, pp. 234-235). The Bayesian extensive games with observable actions
with the structure of Figure 235.1: game form `form234`, three equally likely types of
player 1, one type of player 2, and arbitrary payoffs `u`. -/
noncomputable def G234 (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    BEGOA form234.toSimultaneous T234 where
  prior := prior234
  prior_pos := prior234_pos
  prior_sum := prior234_sum
  payoff := u

/-- Player 1's strategy: type `x` chooses `(Out, L)`, type `y` chooses `(Out, M)`, type `z`
chooses `(C, R)` (the arrows of Figure 235.1). -/
def s234 (t : ℕ) : List (Fin 5) → Fin 5 → ℝ
  | [], a => if (a : ℕ) = (if t = 2 then 1 else 0) then 1 else 0
  | [1], a => if (a : ℕ) = t + 2 then 1 else 0
  | _, _ => 0

/-- Player 2's strategy: action `0` after every `(C, K)`. -/
def r234 : List (Fin 5) → Fin 5 → ℝ
  | [1, _], a => if a = 0 then 1 else 0
  | _, _ => 0

/-- The strategy profile of Example 234.3. -/
def σ234 : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ :=
  fun j t h => if j = 0 then s234 t h else r234 h

/-- Player 2's belief that player 1 is of type `t`: the prior at `∅`; `x` or `y` with
probability `1/2` each after `Out`; `z` after `C`; `y` after `(C, L)`, `x` after `(C, M)`, `z`
after `(C, R)`. -/
noncomputable def bel234 : List (Fin 5) → ℕ → ℝ
  | [], _ => 1 / 3
  | [0], t => if t = 2 then 0 else 1 / 2
  | 1 :: 2 :: _, t => if t = 1 then 1 else 0
  | 1 :: 3 :: _, t => if t = 0 then 1 else 0
  | _, t => if t = 2 then 1 else 0

/-- The beliefs of Example 234.3. -/
noncomputable def μ234 : (j : Fin 2) → List (Fin 5) → T234 j → ℝ :=
  fun j h t => if j = 0 then bel234 h t else 1

/-- Payoffs for which the profile is a PBE: player 1 gets `1` from `Out`, type `z` gets `2`
from `(C, R)`, everything else gives `0`. -/
def pay234 (t : ℕ) : List (Fin 5) → ℝ
  | [0] => 1
  | [1, 4, _] => if t = 2 then 2 else 0
  | _ => 0

/-- The payoff functions `u` with `pay234` for player 1 and `0` for player 2. -/
def u234 : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ :=
  fun i θ z => if i = 0 then pay234 (θ 0) z else 0

theorem behav234 : ∀ i t, IsBehavStrategy form234.toSimultaneous i (σ234 i t) := by
  intro i t h hn hi
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp [σ234, s234, tx, ty, tz]
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp_all [σ234, s234, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases T234_0_cases t with rfl | rfl | rfl <;> simp [σ234, s234, tx, ty, tz]
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp [σ234, s234, tx, ty, tz]
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp_all [σ234, s234, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases T234_0_cases t with rfl | rfl | rfl <;> simp [σ234, s234, tx, ty, tz]
  all_goals
    have hi1 : i = 1 := hi
    subst hi1
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · fin_cases b <;> simp [σ234, r234]
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      fin_cases b <;> simp_all [σ234, r234, hist234]
    · rw [Fin.sum_univ_five]
      simp [σ234, r234]

/-- Player 1's expected payoffs in Example 234.3 with the payoffs `u234`, at `∅`. -/
theorem tp234_nil (s : List (Fin 5) → Fin 5 → ℝ) (t : T234 0) :
    typePayoff (G234 u234) fin234 σ234 μ234 0 s t [] =
      s [] 0 + s [] 1 * (s [1] 4 * (if (t : ℕ) = 2 then 2 else 0)) := by
  rw [typePayoff_fin_two_zero, sum_T234_1, exp234_0]
  simp [μ234, dev_zero_zero, dev_zero_one, σ234, r234, G234, u234, pay234, prof2_zero]

/-- Player 1's expected payoffs in Example 234.3 with the payoffs `u234`, after `(C)`. -/
theorem tp234_one (s : List (Fin 5) → Fin 5 → ℝ) (t : T234 0) :
    typePayoff (G234 u234) fin234 σ234 μ234 0 s t [1] =
      s [1] 4 * (if (t : ℕ) = 2 then 2 else 0) := by
  rw [typePayoff_fin_two_zero, sum_T234_1, exp234_1]
  simp [μ234, dev_zero_zero, dev_zero_one, σ234, r234, G234, u234, pay234, prof2_zero]

/-- Player 2's payoffs are zero. -/
theorem tp234_two (s : List (Fin 5) → Fin 5 → ℝ) (w : T234 1) (h : List (Fin 5)) :
    typePayoff (G234 u234) fin234 σ234 μ234 1 s w h = 0 := by
  rw [typePayoff_fin_two_one]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : (G234 u234).payoff 1 (prof2 a w) = fun _ => 0 := by
    funext z
    simp [G234, u234]
  rw [this]
  simp [expectFrom]

/-- Player 2's beliefs about player 2's own (single) type are `1`. -/
theorem μ234_one (h : List (Fin 5)) (t : T234 1) : μ234 1 h t = 1 := by
  simp [μ234]

/-- The beliefs of Example 234.3 are probability measures. -/
theorem beliefs234 : ∀ i h, form234.toSimultaneous.form.IsNonterminal h →
    (∀ t, 0 ≤ μ234 i h t) ∧ ∑ t, μ234 i h t = 1 := by
  intro i h hh
  rcases fin_two_cases i with rfl | rfl
  · refine ⟨fun t => ?_, ?_⟩
    · rcases nonterminal234.mp hh with rfl | rfl | rfl | rfl | rfl <;>
        rcases T234_0_cases t with rfl | rfl | rfl <;> norm_num [μ234, bel234, tx, ty, tz]
    · rw [sum_T234_0]
      rcases nonterminal234.mp hh with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [μ234, bel234, tx, ty, tz]
  · exact ⟨fun t => by rw [μ234_one]; norm_num, by rw [sum_T234_1, μ234_one]⟩

/-- Correct initial beliefs (for every payoff function). -/
theorem init234 (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ∀ i, μ234 i [] = (G234 u).prior i := by
  intro i
  funext t
  rcases fin_two_cases i with rfl | rfl <;> simp [μ234, bel234, G234, prior234]

/-- **Example 234.3** (O&R, pp. 234-235): the beliefs satisfy the condition of action-determined
beliefs. -/
theorem adb234 : ∀ (h : List (Fin 5)) (a : Fin 5), h ++ [a] ∈ form234.toSimultaneous.form.H →
    (∀ i, i ∉ form234.toSimultaneous.players h → μ234 i (h ++ [a]) = μ234 i h) ∧
    ∀ i ∈ form234.toSimultaneous.players h, ∀ a', h ++ [a'] ∈ form234.toSimultaneous.form.H →
      form234.toSimultaneous.comp i a = form234.toSimultaneous.comp i a' →
        μ234 i (h ++ [a]) = μ234 i (h ++ [a']) := by
  intro h a ha
  refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
  · rw [mem_players_toSimultaneous] at hi
    rcases append234 ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hk, ha0⟩
    · rcases fin_two_cases i with rfl | rfl
      · exact absurd rfl hi
      · funext t
        simp [μ234]
    · rcases fin_two_cases i with rfl | rfl
      · exact absurd rfl hi
      · funext t
        simp [μ234]
    · rcases hk with rfl | rfl | rfl <;> rcases fin_two_cases i with rfl | rfl
      all_goals first
        | exact absurd rfl hi
        | (funext t; rcases ha0 with rfl | rfl <;> simp [μ234, bel234])
  · have e' : a = a' := e
    rw [e']

/-- **Example 234.3** (O&R, pp. 234-235): the beliefs satisfy Bayesian updating (the beliefs
after `(C, L)` and `(C, M)` are unconstrained: no type with positive probability chooses `L`
or `M` after `(C)`). -/
theorem bu234 : ∀ (h : List (Fin 5)) (a : Fin 5), h ++ [a] ∈ form234.toSimultaneous.form.H →
    ∀ i ∈ form234.toSimultaneous.players h,
      (∃ t, 0 < μ234 i h t ∧ 0 < σ234 i t h (form234.toSimultaneous.comp i a)) → ∀ t',
        μ234 i (h ++ [a]) t' = σ234 i t' h (form234.toSimultaneous.comp i a) * μ234 i h t' /
          ∑ t, σ234 i t h (form234.toSimultaneous.comp i a) * μ234 i h t := by
  intro h a ha i hi hex t'
  rw [mem_players_toSimultaneous] at hi
  rcases append234 ha with ⟨rfl, ha0⟩ | ⟨rfl, ha0⟩ | ⟨hk, -⟩
  · have hi0 : i = 0 := hi
    subst hi0
    rw [sum_T234_0]
    rcases ha0 with rfl | rfl <;> rcases T234_0_cases t' with rfl | rfl | rfl <;>
      norm_num [μ234, bel234, σ234, s234, tx, ty, tz]
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨t0, ht0μ, ht0σ⟩ := hex
    rw [sum_T234_0]
    rcases ha0 with rfl | rfl | rfl <;> rcases T234_0_cases t0 with rfl | rfl | rfl <;>
      rcases T234_0_cases t' with rfl | rfl | rfl <;> revert ht0μ ht0σ <;>
      norm_num [μ234, bel234, σ234, s234, tx, ty, tz]
  · have hi1 : i = 1 := by rcases hk with rfl | rfl | rfl <;> exact hi
    subst hi1
    obtain ⟨t0, -, ht0σ⟩ := hex
    rw [sum_T234_1, T234_1_eq t', μ234_one, μ234_one, mul_one]
    rw [T234_1_eq t0] at ht0σ
    exact (div_self ht0σ.ne').symm

/-- **Example 234.3** (O&R, pp. 234-235). Whatever the payoffs `u`, the profile `σ234` with the
beliefs `µ234` satisfies all conditions of Definition 232.1 except possibly sequential
rationality (in particular action-determined beliefs and Bayesian updating): it is a perfect
Bayesian equilibrium iff it is sequentially rational, i.e. "depending on the payoffs". -/
theorem example_234_3_a_iff (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    IsPBE (G234 u) fin234 σ234 μ234 ↔
      ∀ h, form234.toSimultaneous.form.IsNonterminal h →
        ∀ i ∈ form234.toSimultaneous.players h, ∀ (t : T234 i) (s : List (Fin 5) → Fin 5 → ℝ),
          IsBehavStrategy form234.toSimultaneous i s →
            typePayoff (G234 u) fin234 σ234 μ234 i s t h ≤
              typePayoff (G234 u) fin234 σ234 μ234 i (σ234 i t) t h :=
  ⟨fun hP => hP.seqRational, fun hSR => ⟨behav234, beliefs234, hSR, init234 u, adb234, bu234⟩⟩

/-- **Example 234.3** (O&R, pp. 234-235), part (a). With the payoffs `u234` (player 1 gets `1`
from `Out` and type `z` gets `2` from `(C, R)`; all other payoffs `0`), `σ234` with the beliefs
`µ234` (player 2 is sure of `y` after `(C, L)`, of `x` after `(C, M)`, of `z` after `(C, R)`) is
a perfect Bayesian equilibrium. -/
theorem example_234_3_a : IsPBE (G234 u234) fin234 σ234 μ234 := by
  refine (example_234_3_a_iff u234).mpr fun h hh i hi t s hs => ?_
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal234.mp hh with rfl | rfl | rfl | rfl | rfl
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨hs0, -, hs1⟩ := hs [] hh rfl
    rw [Fin.sum_univ_five] at hs1
    have hn1 : form234.toSimultaneous.form.IsNonterminal [1] := nt234 (by decide) 2 (by decide)
    obtain ⟨hs0', -, hs1'⟩ := hs [1] hn1 rfl
    rw [Fin.sum_univ_five] at hs1'
    have h4 : s [1] 4 ≤ 1 := by linarith [hs0' 0, hs0' 1, hs0' 2, hs0' 3]
    have hm : s [] 1 * s [1] 4 ≤ s [] 1 := mul_le_of_le_one_right (hs0 1) h4
    rw [tp234_nil, tp234_nil]
    rcases T234_0_cases t with rfl | rfl | rfl <;> norm_num [σ234, s234, tx, ty, tz] <;>
      nlinarith [hs0 0, hs0 1, hs0 2, hs0 3, hs0 4, hs0' 4]
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨hs0, -, hs1⟩ := hs [1] hh rfl
    rw [Fin.sum_univ_five] at hs1
    rw [tp234_one, tp234_one]
    rcases T234_0_cases t with rfl | rfl | rfl <;> norm_num [σ234, s234, tx, ty, tz]
    nlinarith [hs0 0, hs0 1, hs0 2, hs0 3, hs0 4]
  all_goals
    have hi1 : i = 1 := hi
    subst hi1
    rw [tp234_two, tp234_two]

/-- **Example 234.3** (O&R, pp. 234-235): the profile and beliefs as printed. Type `x` chooses
`(Out, L)`, `y` chooses `(Out, M)`, `z` chooses `(C, R)`; player 2 assigns probability `1` to
`y` after `(C, L)`, to `x` after `(C, M)` and to `z` after `(C, R)`; and the histories `(C, L)`,
`(C, M)` have probability zero under `σ₁` (every type's likelihood is `0`). -/
theorem example_234_3_profile :
    (σ234 0 tx [] 0 = 1 ∧ σ234 0 tx [1] 2 = 1) ∧ (σ234 0 ty [] 0 = 1 ∧ σ234 0 ty [1] 3 = 1) ∧
    (σ234 0 tz [] 1 = 1 ∧ σ234 0 tz [1] 4 = 1) ∧
    μ234 0 [1, 2] ty = 1 ∧ μ234 0 [1, 3] tx = 1 ∧ μ234 0 [1, 4] tz = 1 ∧
    ∀ t, typeLikelihood form234.toSimultaneous σ234 0 t [1, 2] = 0 ∧
      typeLikelihood form234.toSimultaneous σ234 0 t [1, 3] = 0 := by
  refine ⟨by norm_num [σ234, s234, tx], by norm_num [σ234, s234, ty],
    by norm_num [σ234, s234, tz], by norm_num [μ234, bel234, ty], by norm_num [μ234, bel234, tx],
    by norm_num [μ234, bel234, tz], fun t => ?_⟩
  rcases T234_0_cases t with rfl | rfl | rfl <;>
    simp [typeLikelihood, likeFrom, σ234, s234, tx, ty, tz]


/-! ### Example 234.3 (b), (c): the associated assessment is not consistent -/

/-- `(θ, h)` lies in its own information set. -/
theorem mem234_info {u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ}
    {θ : (j : Fin 2) → T234 j} {h : List (Fin 5)}
    (hm : MovesAt (assocForm (G234 u)).base 1 (assocHist θ h)) :
    assocHist θ h ∈ ((assocForm (G234 u)).infoOf hm).1 :=
  (assocForm (G234 u)).mem_info 1 _ hm

/-- The likelihood of `(C, K)` for type `t` of player 1. -/
theorem like234 (σ' : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ) (t : T234 0)
    (k : Fin 5) :
    typeLikelihood form234.toSimultaneous σ' 0 t [1, k] = σ' 0 t [] 1 * σ' 0 t [1] k := by
  simp [typeLikelihood, likeFrom]

/-- The posterior of type `t` after `(C, K)`, `K = L, M, R`. -/
theorem post234 (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
    (σ' : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ) (k : Fin 5)
    (hk : k = 2 ∨ k = 3 ∨ k = 4) (t : T234 0) :
    typePosterior (G234 u) σ' 0 [1, k] t = σ' 0 t [] 1 * σ' 0 t [1] k /
      (σ' 0 tx [] 1 * σ' 0 tx [1] k + σ' 0 ty [] 1 * σ' 0 ty [1] k +
        σ' 0 tz [] 1 * σ' 0 tz [1] k) := by
  have hmem : [1, k] ∈ form234.H := mem234.mpr (by rcases hk with rfl | rfl | rfl <;> decide)
  rw [typePosterior_of_mem _ _ hmem, sum_T234_0]
  simp only [typeWeight, like234]
  have hp : ∀ t, (G234 u).prior 0 t = 1 / 3 := fun t => by simp [G234, prior234]
  rw [hp, hp, hp, hp, ← mul_add, ← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0)]

/-- **Example 234.3** (O&R, p. 235), part (b). Whatever the payoffs `u`, no assessment of the
associated game with the behavioral profile of `σ234` and beliefs that put probability `1` on
`(y, C, L)` at `I₂ᴸ` and on `(x, C, M)` at `I₂ᴹ` is consistent: along trembles `βⁿ → β`, Bayes'
rule at `I₂ᴸ` gives `cⁿₓℓⁿₓ < cⁿ_yℓⁿ_y` eventually (so `cⁿₓ/cⁿ_y → 0` as `ℓⁿₓ → 1`) and at `I₂ᴹ`
`cⁿ_ymⁿ_y < cⁿₓmⁿₓ` (so `cⁿ_y/cⁿₓ → 0`), a contradiction. -/
theorem example_234_3_b (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
    (μ' : (j : Fin 2) → (assocForm (G234 u)).InfoSet j → List (AssocAct T234 (Fin 5)) → ℝ)
    (hL : ∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 ty w0) [1, 2] ∈ S.1 →
      μ' 1 S (assocHist (prof2 ty w0) [1, 2]) = 1)
    (hM : ∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 tx w0) [1, 3] ∈ S.1 →
      μ' 1 S (assocHist (prof2 tx w0) [1, 3]) = 1) :
    ¬ IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
      (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234) μ' := by
  intro hc
  obtain ⟨σs, hb, hpos, hconv, hpost⟩ := consistent_assoc_extract (G234 u) fin234 hc
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hn2 : form234.IsNonterminal [1, 2] := nt234 (by decide) 0 (by decide)
  have hn3 : form234.IsNonterminal [1, 3] := nt234 (by decide) 0 (by decide)
  have hn1 : form234.IsNonterminal [1] := nt234 (by decide) 2 (by decide)
  have hn0 : form234.IsNonterminal [] := nt234 (by decide) 1 (by decide)
  have hmL : MovesAt (assocForm (G234 u)).base 1 (assocHist (prof2 ty w0) [1, 2]) :=
    (movesAt_assoc_iff _).mpr ⟨_, _, rfl, hn2, rfl⟩
  have hmM : MovesAt (assocForm (G234 u)).base 1 (assocHist (prof2 tx w0) [1, 3]) :=
    (movesAt_assoc_iff _).mpr ⟨_, _, rfl, hn3, rfl⟩
  have tL := hpost 1 _ _ hmL
  have tM := hpost 1 _ _ hmM
  rw [hL _ (mem234_info hmL)] at tL
  rw [hM _ (mem234_info hmM)] at tM
  simp only [he, Finset.prod_singleton, prof2_zero, post234 u _ 2 (by decide),
    post234 u _ 3 (by decide)] at tL tM
  have tlx := hconv 0 tx [1] 2 hn1 rfl
  have tmy := hconv 0 ty [1] 3 hn1 rfl
  have tmx := hconv 0 tx [1] 3 hn1 rfl
  have e1 : σ234 0 tx [1] 2 = 1 := by norm_num [σ234, s234, tx]
  have e2 : σ234 0 ty [1] 3 = 1 := by norm_num [σ234, s234, ty]
  have e3 : σ234 0 tx [1] 3 = 0 := by norm_num [σ234, s234, tx]
  rw [e1] at tlx
  rw [e2] at tmy
  rw [e3] at tmx
  obtain ⟨n, h1, h2, h3, h4, h5⟩ :=
    ((tL.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    ((tM.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    ((tlx.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    ((tmy.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (tmx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))))).exists
  have hc : ∀ t, 0 < σs n 0 t [] 1 := fun t => hpos n 0 t [] 1 hn0 rfl (mem234.mpr (by decide))
  have hl : ∀ t (k : Fin 5), k = 2 ∨ k = 3 ∨ k = 4 → 0 < σs n 0 t [1] k := by
    intro t k hk
    exact hpos n 0 t [1] k hn1 rfl (mem234.mpr (by rcases hk with rfl | rfl | rfl <;> decide))
  have hly : σs n 0 ty [1] 2 ≤ 1 := by
    obtain ⟨h0, -, h1⟩ := hb n 0 ty [1] hn1 rfl
    rw [← h1]
    exact Finset.single_le_sum (f := fun a => σs n 0 ty [1] a) (fun a _ => h0 a)
      (Finset.mem_univ _)
  have hcx := hc tx
  have hcy := hc ty
  have hcz := hc tz
  have hlx := hl tx 2 (by decide)
  have hlz := hl tz 2 (by decide)
  have hmz := hl tz 3 (by decide)
  have hmy' := hl ty 3 (by decide)
  have hmx' := hl tx 3 (by decide)
  have hly' := hl ty 2 (by decide)
  have hDL : 0 < σs n 0 tx [] 1 * σs n 0 tx [1] 2 + σs n 0 ty [] 1 * σs n 0 ty [1] 2 +
      σs n 0 tz [] 1 * σs n 0 tz [1] 2 := by positivity
  have hDM : 0 < σs n 0 tx [] 1 * σs n 0 tx [1] 3 + σs n 0 ty [] 1 * σs n 0 ty [1] 3 +
      σs n 0 tz [] 1 * σs n 0 tz [1] 3 := by positivity
  rw [lt_div_iff₀ hDL] at h1
  rw [lt_div_iff₀ hDM] at h2
  have A : σs n 0 tx [] 1 * σs n 0 tx [1] 2 < σs n 0 ty [] 1 * σs n 0 ty [1] 2 := by
    nlinarith [mul_pos hcz hlz]
  have B : σs n 0 ty [] 1 * σs n 0 ty [1] 3 < σs n 0 tx [] 1 * σs n 0 tx [1] 3 := by
    nlinarith [mul_pos hcz hmz]
  have C1 : σs n 0 tx [] 1 / 2 < σs n 0 tx [] 1 * σs n 0 tx [1] 2 := by nlinarith
  have C2 : σs n 0 ty [] 1 * σs n 0 ty [1] 2 ≤ σs n 0 ty [] 1 :=
    mul_le_of_le_one_right hcy.le hly
  have C3 : σs n 0 ty [] 1 / 2 < σs n 0 ty [] 1 * σs n 0 ty [1] 3 := by nlinarith
  have C4 : σs n 0 tx [] 1 * σs n 0 tx [1] 3 < σs n 0 tx [] 1 / 4 := by nlinarith
  linarith

/-- **Example 234.3** (O&R, pp. 234-235), part (c): the converse of Proposition 234.1 fails. The
pair `(σ234, µ234)` is a perfect Bayesian equilibrium of `G234 u234`, but no assessment of the
associated game with the behavior of `σ234` and the beliefs `∏ µ234` (on every information
set) is a sequential equilibrium. -/
theorem example_234_3_c :
    IsPBE (G234 u234) fin234 σ234 μ234 ∧
      ∀ μ' : (j : Fin 2) → (assocForm (G234 u234)).InfoSet j →
          List (AssocAct T234 (Fin 5)) → ℝ,
        (∀ i (S : (assocForm (G234 u234)).InfoSet i), ∀ l ∈ S.1,
          μ' i S l = prodBelief (G234 u234) μ234 i S l) →
        ¬ IsSeqEquilibrium (assocForm (G234 u234)) (assoc_finite (G234 u234) fin234)
          (assoc_h0 (G234 u234)) (assocPayoff (G234 u234)) (assocProfile (G234 u234) σ234) μ' := by
  refine ⟨example_234_3_a, fun μ' hμ' hSE => example_234_3_b u234 μ' (fun S hS => ?_)
    (fun S hS => ?_) hSE.2.2⟩
  all_goals
    rw [hμ' 1 S _ hS, prodBelief_assocHist]
    have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp only [he, Finset.prod_singleton, prof2_zero]
    norm_num [μ234, bel234, tx, ty]

/-- **Claim** (O&R, §12.3, p. 234), formal part: even for Bayesian extensive games with
observable actions, perfect Bayesian equilibrium and sequential equilibrium are not equivalent:
the game `G234 u234` has a PBE whose associated assessment is not a sequential equilibrium. -/
theorem claim_12_3_j :
    ∃ (σ : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ)
      (μ : (j : Fin 2) → List (Fin 5) → T234 j → ℝ),
      IsPBE (G234 u234) fin234 σ μ ∧
        ¬ IsSeqEquilibrium (assocForm (G234 u234)) (assoc_finite (G234 u234) fin234)
          (assoc_h0 (G234 u234)) (assocPayoff (G234 u234)) (assocProfile (G234 u234) σ)
          (prodBelief (G234 u234) μ) :=
  ⟨σ234, μ234, example_234_3_c.1, example_234_3_c.2 _ fun _ _ _ _ => rfl⟩

/-- **Claim** (O&R, §12.3, p. 235). Sequential equilibrium requires the beliefs of player 2 at
the two unreached information sets `I₂ᴸ`, `I₂ᴹ` to come from the same sequence of perturbed
strategies of player 1; perfect Bayesian equilibrium does not. Formally: in Example 234.3 the
histories `(C, L)`, `(C, M)` have probability zero, the PBE `(σ234, µ234)` puts probability `1`
on `y` after `(C, L)` and on `x` after `(C, M)`, and for every payoff function no sequence of
trembles produces both beliefs. -/
theorem claim_12_3_k :
    (IsPBE (G234 u234) fin234 σ234 μ234 ∧ μ234 0 [1, 2] ty = 1 ∧ μ234 0 [1, 3] tx = 1 ∧
      ∀ t, typeLikelihood form234.toSimultaneous σ234 0 t [1, 2] = 0 ∧
        typeLikelihood form234.toSimultaneous σ234 0 t [1, 3] = 0) ∧
    ∀ (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
      (μ' : (j : Fin 2) → (assocForm (G234 u)).InfoSet j → List (AssocAct T234 (Fin 5)) → ℝ),
      (∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 ty w0) [1, 2] ∈ S.1 →
        μ' 1 S (assocHist (prof2 ty w0) [1, 2]) = 1) →
      (∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 tx w0) [1, 3] ∈ S.1 →
        μ' 1 S (assocHist (prof2 tx w0) [1, 3]) = 1) →
      ¬ IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
        (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234) μ' :=
  ⟨⟨example_234_3_a, example_234_3_profile.2.2.2.1, example_234_3_profile.2.2.2.2.1,
    example_234_3_profile.2.2.2.2.2.2⟩, example_234_3_b⟩

/-! ### Claim 12.3.k: each off-path belief separately comes from trembles -/

/-- The tremble size `εₙ = 1 / (n + 3)` used for claim 12.3.k. -/
noncomputable def eps234 (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)

theorem eps234_pos (n : ℕ) : 0 < eps234 n := by
  unfold eps234
  positivity

theorem eps234_le (n : ℕ) : eps234 n ≤ 1 / 3 := by
  unfold eps234
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem eps234_tendsto : Tendsto eps234 atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr
    fun n => ?_
  simp only [Function.comp_apply, eps234]
  push_cast
  ring_nf

/-- Coefficient of `ε` in player 1's trembles. Type `q` (`x = 0` or `y = 1`) chooses `C` with
probability `ε³`, the other of `x`, `y` with probability `ε`, and `z` chooses `Out` with
probability `ε`; after `(C)` types `x` and `y` take each of their two unchosen actions with
probability `ε`. -/
def k234d1 (q t : ℕ) : List (Fin 5) → Fin 5 → ℝ
  | [], a => if t = 2 then (if a = 0 then 1 else if a = 1 then -1 else 0)
      else if t = q then 0 else (if a = 0 then -1 else if a = 1 then 1 else 0)
  | [1], a => if t = 2 then 0 else if (a : ℕ) = t + 2 then -2 else if 2 ≤ (a : ℕ) then 1 else 0
  | _, _ => 0

/-- Coefficient of `ε³` in player 1's trembles: type `q` chooses `C` with probability `ε³`, and
type `z` takes `L` and `M` with probability `ε³` each. -/
def k234d3 (q t : ℕ) : List (Fin 5) → Fin 5 → ℝ
  | [], a => if t = q then (if a = 0 then -1 else if a = 1 then 1 else 0) else 0
  | [1], a => if t = 2 then (if a = 4 then -2 else if 2 ≤ (a : ℕ) then 1 else 0) else 0
  | _, _ => 0

/-- Coefficient of `ε` in player 2's trembles: action `1` with probability `ε`. -/
def k234d2 : List (Fin 5) → Fin 5 → ℝ
  | [1, _], a => if a = 0 then -1 else if a = 1 then 1 else 0
  | _, _ => 0

/-- The trembles of claim 12.3.k: `σ234 + ε d₁ + ε³ d₃`. With `q = 0` (type `x` trembles to `C`
with probability `ε³`, type `y` with probability `ε`) the posterior after `(C, L)` and after
`(C, M)` tends to `y`; with `q = 1` (roles of `x` and `y` exchanged) both tend to `x`. -/
noncomputable def tr234 (q : ℕ) (e : ℝ) : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ :=
  fun j t h a => σ234 j t h a + e * (if j = 0 then k234d1 q t h a else k234d2 h a) +
    e ^ 3 * (if j = 0 then k234d3 q t h a else 0)

theorem tr234_xL (q : ℕ) (e : ℝ) : tr234 q e 0 tx [1] 2 = 1 - 2 * e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
  ring
theorem tr234_xM (q : ℕ) (e : ℝ) : tr234 q e 0 tx [1] 3 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_xR (q : ℕ) (e : ℝ) : tr234 q e 0 tx [1] 4 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_yL (q : ℕ) (e : ℝ) : tr234 q e 0 ty [1] 2 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_yM (q : ℕ) (e : ℝ) : tr234 q e 0 ty [1] 3 = 1 - 2 * e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
  ring
theorem tr234_yR (q : ℕ) (e : ℝ) : tr234 q e 0 ty [1] 4 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_zL (q : ℕ) (e : ℝ) : tr234 q e 0 tz [1] 2 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tz]
theorem tr234_zM (q : ℕ) (e : ℝ) : tr234 q e 0 tz [1] 3 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tz]
theorem tr234_zR (q : ℕ) (e : ℝ) : tr234 q e 0 tz [1] 4 = 1 - 2 * e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tz]
  ring
theorem tr234_xC0 (e : ℝ) : tr234 0 e 0 tx [] 1 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_yC0 (e : ℝ) : tr234 0 e 0 ty [] 1 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_xC1 (e : ℝ) : tr234 1 e 0 tx [] 1 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_yC1 (e : ℝ) : tr234 1 e 0 ty [] 1 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_zC (q : ℕ) (hq : q = 0 ∨ q = 1) (e : ℝ) : tr234 q e 0 tz [] 1 = 1 - e := by
  rcases hq with rfl | rfl <;> norm_num [tr234, σ234, s234, k234d1, k234d3, tz] <;> ring

/-- The trembles are behavioral strategies for `0 < ε ≤ 1/3`. -/
theorem tr234_behav (q : ℕ) (hq : q = 0 ∨ q = 1) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 3) :
    ∀ i t, IsBehavStrategy form234.toSimultaneous i (tr234 q e i t) := by
  have e3 : e ^ 3 ≤ e := by nlinarith [mul_pos he0 he0]
  have e3p : 0 < e ^ 3 := by positivity
  intro i t h hn hi
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;>
        nlinarith
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> simp_all [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz]
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;>
        nlinarith
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> simp_all [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;> ring
  all_goals
    have hi1 : i = 1 := hi
    subst hi1
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · fin_cases b <;> norm_num [tr234, σ234, r234, k234d2] <;> linarith
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      fin_cases b <;> simp_all [tr234, σ234, r234, k234d2, hist234]
    · rw [Fin.sum_univ_five]
      norm_num [tr234, σ234, r234, k234d2]

/-- The trembles put positive probability on every available action for `0 < ε ≤ 1/3`. -/
theorem tr234_pos (q : ℕ) (hq : q = 0 ∨ q = 1) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 3) :
    ∀ j (t : T234 j) h x, form234.IsNonterminal h → form234.player h = j →
      h ++ [x] ∈ form234.H → 0 < tr234 q e j t h x := by
  have e3 : e ^ 3 ≤ e := by nlinarith [mul_pos he0 he0]
  have e3p : 0 < e ^ 3 := by positivity
  intro j t h x _ hp hx
  rcases append234 hx with ⟨rfl, hx0⟩ | ⟨rfl, hx0⟩ | ⟨hk, hx0⟩
  · have hj : j = 0 := by rw [← hp]; rfl
    subst hj
    rcases hx0 with rfl | rfl <;> rcases hq with rfl | rfl <;>
      rcases T234_0_cases t with rfl | rfl | rfl <;>
      norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;> nlinarith
  · have hj : j = 0 := by rw [← hp]; rfl
    subst hj
    rcases T234_0_cases t with rfl | rfl | rfl <;> rcases hx0 with rfl | rfl | rfl <;>
      simp only [tr234_xL, tr234_xM, tr234_xR, tr234_yL, tr234_yM, tr234_yR, tr234_zL,
        tr234_zM, tr234_zR] <;> nlinarith
  · have hj : j = 1 := by rcases hk with rfl | rfl | rfl <;> (rw [← hp]; rfl)
    subst hj
    rcases hk with rfl | rfl | rfl <;> rcases hx0 with rfl | rfl <;>
      norm_num [tr234, σ234, r234, k234d2] <;> linarith

/-- The trembles converge to `σ234`. -/
theorem tr234_conv (q : ℕ) : ∀ j t h x,
    Tendsto (fun n => tr234 q (eps234 n) j t h x) atTop (𝓝 (σ234 j t h x)) := by
  intro j t h x
  have := ((tendsto_const_nhds (x := σ234 j t h x)).add
    (eps234_tendsto.mul_const (if j = 0 then k234d1 q t h x else k234d2 h x))).add
    ((eps234_tendsto.pow 3).mul_const (if j = 0 then k234d3 q t h x else 0))
  rw [zero_mul, add_zero, zero_pow (by norm_num), zero_mul, add_zero] at this
  exact this

/-- The posterior of type `t` after `(C)`. -/
theorem post234_one (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
    (σ' : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ) (t : T234 0) :
    typePosterior (G234 u) σ' 0 [1] t =
      σ' 0 t [] 1 / (σ' 0 tx [] 1 + σ' 0 ty [] 1 + σ' 0 tz [] 1) := by
  have hmem : [1] ∈ form234.H := mem234.mpr (by decide)
  rw [typePosterior_of_mem _ _ hmem, sum_T234_0]
  have hl : ∀ t, typeLikelihood form234.toSimultaneous σ' 0 t [1] = σ' 0 t [] 1 := by
    intro t
    simp [typeLikelihood, likeFrom]
  simp only [typeWeight, hl]
  have hp : ∀ t, (G234 u).prior 0 t = 1 / 3 := fun t => by simp [G234, prior234]
  rw [hp, hp, hp, hp, ← mul_add, ← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0)]

/-- Limits of three posteriors `wₓ / (wₓ + w_y + w_z)` when every weight has the common factor
`εₙᵏ > 0` and the cofactors converge to limits with a nonzero sum. -/
theorem tendsto_post3 {e : ℕ → ℝ} {X0 Y0 Z0 : ℝ} (k : ℕ) (he : ∀ n, 0 < e n)
    (wx wy wz X Y Z : ℕ → ℝ)
    (hx : ∀ n, wx n = e n ^ k * X n) (hy : ∀ n, wy n = e n ^ k * Y n)
    (hz : ∀ n, wz n = e n ^ k * Z n) (hX : Tendsto X atTop (𝓝 X0))
    (hY : Tendsto Y atTop (𝓝 Y0)) (hZ : Tendsto Z atTop (𝓝 Z0)) (h0 : X0 + Y0 + Z0 ≠ 0) :
    Tendsto (fun n => wx n / (wx n + wy n + wz n)) atTop (𝓝 (X0 / (X0 + Y0 + Z0))) ∧
    Tendsto (fun n => wy n / (wx n + wy n + wz n)) atTop (𝓝 (Y0 / (X0 + Y0 + Z0))) ∧
    Tendsto (fun n => wz n / (wx n + wy n + wz n)) atTop (𝓝 (Z0 / (X0 + Y0 + Z0))) := by
  have hS := (hX.add hY).add hZ
  have key : ∀ n, wx n + wy n + wz n = e n ^ k * (X n + Y n + Z n) := by
    intro n
    rw [hx, hy, hz]
    ring
  have hne : ∀ n, e n ^ k ≠ 0 := fun n => (pow_pos (he n) k).ne'
  refine ⟨(hX.div hS h0).congr fun n => ?_, (hY.div hS h0).congr fun n => ?_,
    (hZ.div hS h0).congr fun n => ?_⟩
  · rw [key n, hx n, mul_div_mul_left _ _ (hne n)]
    rfl
  · rw [key n, hy n, mul_div_mul_left _ _ (hne n)]
    rfl
  · rw [key n, hz n, mul_div_mul_left _ _ (hne n)]
    rfl

/-- Player 1's beliefs of Example 234.3 changed at the single history `(C, K)` to certainty of
type `s`: `µ234' 3 1` (certainty of `y` at `I₂ᴹ`) and `µ234' 2 0` (certainty of `x` at
`I₂ᴸ`). -/
noncomputable def μ234' (k : Fin 5) (s : ℕ) : (j : Fin 2) → List (Fin 5) → T234 j → ℝ :=
  fun j h t => if j = 0 ∧ h = [1, k] then (if (t : ℕ) = s then 1 else 0) else μ234 j h t

/-- Player 2's posterior about player 2's single type is `1`. -/
theorem tr234_post_two (q : ℕ) (hq : q = 0 ∨ q = 1)
    (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) (h : List (Fin 5))
    (hh : h ∈ form234.H) (t : T234 1) (n : ℕ) :
    typePosterior (G234 u) (tr234 q (eps234 n)) 1 h t = 1 := by
  have hL : ∀ t', 0 < typeLikelihood form234.toSimultaneous (tr234 q (eps234 n)) 1 t' h :=
    fun t' => typeLikelihood_pos _ 1 t'
      (fun h' x hn' hp hx => tr234_pos q hq (eps234_pos n) (eps234_le n) 1 t' h' x hn' hp hx)
      h hh
  have hs := sum_typePosterior (G234 u) _ hh (sum_typeWeight_pos (G234 u) _ hL)
  rw [sum_T234_1, ← T234_1_eq t] at hs
  exact hs

/-- The posteriors along the trembles `tr234 0` converge to `µ234' 3 1`. -/
theorem tr234_post_L (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ∀ j h t, form234.IsNonterminal h →
      Tendsto (fun n => typePosterior (G234 u) (tr234 0 (eps234 n)) j h t) atTop
        (𝓝 (μ234' 3 1 j h t)) := by
  intro j h t hn
  have hC := tr234_zC 0 (Or.inl rfl)
  have he := eps234_tendsto
  rcases fin_two_cases j with rfl | rfl
  · rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
    · have e : (G234 u).prior 0 t = μ234' 3 1 0 [] t := by
        simp [G234, prior234, μ234', μ234, bel234]
      simp only [typePosterior_nil, e]
      exact tendsto_const_nhds
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1) (fun n => tr234 0 (eps234 n) 0 ty [] 1)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1) (fun n => eps234 n ^ 3) eps234
        (fun n => 1 - eps234 n) (fun n => by simp [tr234_xC0]) (fun n => by simp [tr234_yC0])
        (fun n => by simp [hC]) (he.pow 3) he (tendsto_const_nhds.sub he) (by norm_num)
      simp only [post234_one]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 2 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1 * tr234 0 (eps234 n) 0 tx [1] 2)
        (fun n => tr234 0 (eps234 n) 0 ty [] 1 * tr234 0 (eps234 n) 0 ty [1] 2)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1 * tr234 0 (eps234 n) 0 tz [1] 2)
        (fun n => eps234 n * (1 - 2 * eps234 n)) (fun _ => 1)
        (fun n => (1 - eps234 n) * eps234 n)
        (fun n => by simp only [tr234_xC0, tr234_xL]; ring)
        (fun n => by simp only [tr234_yC0, tr234_yL]; ring)
        (fun n => by simp only [hC, tr234_zL]; ring)
        (he.mul (tendsto_const_nhds.sub (he.const_mul 2))) tendsto_const_nhds
        ((tendsto_const_nhds.sub he).mul he) (by norm_num)
      simp only [post234 u _ 2 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 1 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1 * tr234 0 (eps234 n) 0 tx [1] 3)
        (fun n => tr234 0 (eps234 n) 0 ty [] 1 * tr234 0 (eps234 n) 0 ty [1] 3)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1 * tr234 0 (eps234 n) 0 tz [1] 3)
        (fun n => eps234 n ^ 3) (fun n => 1 - 2 * eps234 n)
        (fun n => (1 - eps234 n) * eps234 n ^ 2)
        (fun n => by simp only [tr234_xC0, tr234_xM]; ring)
        (fun n => by simp only [tr234_yC0, tr234_yM]; ring)
        (fun n => by simp only [hC, tr234_zM]; ring)
        (he.pow 3) (tendsto_const_nhds.sub (he.const_mul 2))
        ((tendsto_const_nhds.sub he).mul (he.pow 2)) (by norm_num)
      simp only [post234 u _ 3 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1 * tr234 0 (eps234 n) 0 tx [1] 4)
        (fun n => tr234 0 (eps234 n) 0 ty [] 1 * tr234 0 (eps234 n) 0 ty [1] 4)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1 * tr234 0 (eps234 n) 0 tz [1] 4)
        (fun n => eps234 n ^ 4) (fun n => eps234 n ^ 2)
        (fun n => (1 - eps234 n) * (1 - 2 * eps234 n ^ 3))
        (fun n => by simp only [tr234_xC0, tr234_xR]; ring)
        (fun n => by simp only [tr234_yC0, tr234_yR]; ring)
        (fun n => by simp only [hC, tr234_zR]; ring)
        (he.pow 4) (he.pow 2)
        ((tendsto_const_nhds.sub he).mul (tendsto_const_nhds.sub ((he.pow 3).const_mul 2)))
        (by norm_num)
      simp only [post234 u _ 4 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
  · simp only [tr234_post_two 0 (Or.inl rfl) u h hn.1 t]
    rw [show μ234' 3 1 1 h t = 1 by simp [μ234', μ234]]
    exact tendsto_const_nhds

/-- The posteriors along the trembles `tr234 1` converge to `µ234' 2 0`. -/
theorem tr234_post_M (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ∀ j h t, form234.IsNonterminal h →
      Tendsto (fun n => typePosterior (G234 u) (tr234 1 (eps234 n)) j h t) atTop
        (𝓝 (μ234' 2 0 j h t)) := by
  intro j h t hn
  have hC := tr234_zC 1 (Or.inr rfl)
  have he := eps234_tendsto
  rcases fin_two_cases j with rfl | rfl
  · rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
    · have e : (G234 u).prior 0 t = μ234' 2 0 0 [] t := by
        simp [G234, prior234, μ234', μ234, bel234]
      simp only [typePosterior_nil, e]
      exact tendsto_const_nhds
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1) (fun n => tr234 1 (eps234 n) 0 ty [] 1)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1) eps234 (fun n => eps234 n ^ 3)
        (fun n => 1 - eps234 n) (fun n => by simp [tr234_xC1]) (fun n => by simp [tr234_yC1])
        (fun n => by simp [hC]) he (he.pow 3) (tendsto_const_nhds.sub he) (by norm_num)
      simp only [post234_one]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 1 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1 * tr234 1 (eps234 n) 0 tx [1] 2)
        (fun n => tr234 1 (eps234 n) 0 ty [] 1 * tr234 1 (eps234 n) 0 ty [1] 2)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1 * tr234 1 (eps234 n) 0 tz [1] 2)
        (fun n => 1 - 2 * eps234 n) (fun n => eps234 n ^ 3)
        (fun n => (1 - eps234 n) * eps234 n ^ 2)
        (fun n => by simp only [tr234_xC1, tr234_xL]; ring)
        (fun n => by simp only [tr234_yC1, tr234_yL]; ring)
        (fun n => by simp only [hC, tr234_zL]; ring)
        (tendsto_const_nhds.sub (he.const_mul 2)) (he.pow 3)
        ((tendsto_const_nhds.sub he).mul (he.pow 2)) (by norm_num)
      simp only [post234 u _ 2 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 2 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1 * tr234 1 (eps234 n) 0 tx [1] 3)
        (fun n => tr234 1 (eps234 n) 0 ty [] 1 * tr234 1 (eps234 n) 0 ty [1] 3)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1 * tr234 1 (eps234 n) 0 tz [1] 3)
        (fun _ => 1) (fun n => eps234 n * (1 - 2 * eps234 n))
        (fun n => (1 - eps234 n) * eps234 n)
        (fun n => by simp only [tr234_xC1, tr234_xM]; ring)
        (fun n => by simp only [tr234_yC1, tr234_yM]; ring)
        (fun n => by simp only [hC, tr234_zM]; ring)
        tendsto_const_nhds (he.mul (tendsto_const_nhds.sub (he.const_mul 2)))
        ((tendsto_const_nhds.sub he).mul he) (by norm_num)
      simp only [post234 u _ 3 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1 * tr234 1 (eps234 n) 0 tx [1] 4)
        (fun n => tr234 1 (eps234 n) 0 ty [] 1 * tr234 1 (eps234 n) 0 ty [1] 4)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1 * tr234 1 (eps234 n) 0 tz [1] 4)
        (fun n => eps234 n ^ 2) (fun n => eps234 n ^ 4)
        (fun n => (1 - eps234 n) * (1 - 2 * eps234 n ^ 3))
        (fun n => by simp only [tr234_xC1, tr234_xR]; ring)
        (fun n => by simp only [tr234_yC1, tr234_yR]; ring)
        (fun n => by simp only [hC, tr234_zR]; ring)
        (he.pow 2) (he.pow 4)
        ((tendsto_const_nhds.sub he).mul (tendsto_const_nhds.sub ((he.pow 3).const_mul 2)))
        (by norm_num)
      simp only [post234 u _ 4 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
  · simp only [tr234_post_two 1 (Or.inr rfl) u h hn.1 t]
    rw [show μ234' 2 0 1 h t = 1 by simp [μ234', μ234]]
    exact tendsto_const_nhds

/-- **Claim** (O&R, §12.3, p. 235), the other half: PBE "imposes no such restriction", because
each of the two off-path beliefs of Example 234.3 separately comes from perturbed strategies.
Whatever the payoffs `u`: with the trembles `tr234 0 εₙ` (`x` trembles to `C` with probability
`εₙ³`, `y` with `εₙ`) the assessment with the behavior of `σ234` and the beliefs `µ234' 3 1`
(those of `µ234`, so certainty of `y` at `I₂ᴸ`, except certainty of `y` at `I₂ᴹ`) is consistent;
with `tr234 1 εₙ` (roles of `x`, `y` exchanged) the beliefs `µ234' 2 0` (those of `µ234`, so
certainty of `x` at `I₂ᴹ`, except certainty of `x` at `I₂ᴸ`) are consistent. -/
theorem claim_12_3_k_separate (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ((∀ j h, h ≠ [1, 3] → μ234' 3 1 j h = μ234 j h) ∧ μ234' 3 1 0 [1, 3] ty = 1 ∧
      IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
        (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234)
        (prodBelief (G234 u) (μ234' 3 1))) ∧
    ((∀ j h, h ≠ [1, 2] → μ234' 2 0 j h = μ234 j h) ∧ μ234' 2 0 0 [1, 2] tx = 1 ∧
      IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
        (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234)
        (prodBelief (G234 u) (μ234' 2 0))) := by
  refine ⟨⟨fun j h hh => ?_, by norm_num [μ234', ty], ?_⟩,
    ⟨fun j h hh => ?_, by norm_num [μ234', tx], ?_⟩⟩
  · funext t
    simp [μ234', hh]
  · exact isConsistent_assoc_of (G234 u) fin234 (fun n => tr234 0 (eps234 n))
      (fun n => tr234_behav 0 (Or.inl rfl) (eps234_pos n) (eps234_le n))
      (fun n => tr234_pos 0 (Or.inl rfl) (eps234_pos n) (eps234_le n)) (tr234_conv 0)
      (tr234_post_L u)
  · funext t
    simp [μ234', hh]
  · exact isConsistent_assoc_of (G234 u) fin234 (fun n => tr234 1 (eps234 n))
      (fun n => tr234_behav 1 (Or.inr rfl) (eps234_pos n) (eps234_le n))
      (fun n => tr234_pos 1 (Or.inr rfl) (eps234_pos n) (eps234_le n)) (tr234_conv 1)
      (tr234_post_M u)

end OR.PerfectBayesian
