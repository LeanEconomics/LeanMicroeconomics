/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.Associated

/-!
# The associated extensive game with simultaneous moves

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 232: the extensive
game "with imperfect information and simultaneous moves" associated with a Bayesian extensive
game with observable actions `⟨Γ, (Θᵢ), (pᵢ), (uᵢ)⟩` (claim 12.3.b), for a general game form
`Γ = F : SimultaneousGameForm N X B` in which several players may move after a history.
`ORPerfectBayesian.Associated` treats the games with one mover per history.

## API notes

* **Sequentialisation.** Definition 200.1 (one mover per history) cannot express simultaneous
  moves, so the movers `P(h)` move one after the other, in the fixed order
  `sqMovers F h = (movers F h).toList`, each without seeing the choices of the earlier movers
  at `h`; then a chance move (the *assembly* step) records the action vector. The actions are
  `SqAct Θ X B = Θ ⊕ (((i : N) × B i) ⊕ X)`: `inl θ` is chance's draw of the type profile,
  `inr (inl ⟨k, b⟩)` is mover `k` choosing the component `b`, `inr (inr x)` is the assembly
  step recording `x` (a Dirac chance move).
* **Encoding.** `sqBlock F g x` (the components of `x` after `g`, in mover order), `sqSteps`,
  `sqHist F θ h` (the play of `h` after the draw `θ`; `sqHist_append`) and
  `sqPos F θ h x r = sqHist F θ h ++ take r (sqBlock F h x)` (the first `r` movers at `h` have
  chosen their components of `x`). Decoding: `sqX` (the `Γ`-history), `sqTrail` (the components
  chosen at the current history), `sqHead` (the type profile); `sqPos_inj`, `sqHist_inj`.
* **The game.** `sqExt Θ F` (histories `mem_sqExt`, `sq_append_mem`; player function
  `sqExt_player_sqPos`), `sqBase G` (chance: the prior at `∅`, `sqBase_chance_nil`; the Dirac
  assembly step, `sqBase_chance_assembly`), `sqForm G` (information sets `info_sqPos`:
  `I(θₖ, h, r) = {sqPos θ' h x' r : θ'ₖ = θₖ, x' ∈ A(h)}` for the `r`-th mover `k` at `h`;
  `mem_info_sqPos_iff`: exactly the histories whose first `r` components lie in the `Aⱼ(h)`).
  `movesAt_sq_iff`, `isChanceHistory_sq_iff`, `sqPos_append_mem_iff` (the actions of the
  `r`-th mover `k` are the components `b ∈ Aₖ(h)`) describe it; `claim_12_3_b_general` collects
  the claim. `sq_finite`, `sq_chanceFullSupport`, `sq_hasPerfectRecall` give the hypotheses of
  project 11's results.
* **Claim 12.3.c.** `sqProfile G σ j` (at `I(θⱼ, h, r)`, `j` chooses the component `b` with
  probability `σⱼ(θⱼ)(h)(b)`; `behavAt_sqProfile`), `isBehavioral_sqProfile`,
  `exists_sqProfile`; `sqBelief G σ µ` (the types' product `∏_{j ≠ i} µⱼ(h)(θⱼ)` times the
  probabilities of the components already chosen at `h`; `sqBelief_sqPos`),
  `isBeliefs_sqBelief` (via the layers `sqLayer`, `sum_sqLayer`), `sum_sqBelief_type` (the
  weight of the type profile `θ'` in `I(θᵢ, h, r)` is `∏_{j ≠ i} µⱼ(h)(θ'ⱼ)`);
  `claim_12_3_c_general` collects them.

## Departures

* O&R do not define extensive games with imperfect information and simultaneous moves; the
  sequentialisation of the movers inside information sets and the assembly chance step are
  ours (as project 11's `fig248sForm` does for one game). Every mover at `h` is ignorant of the
  components already chosen at `h`, so the information of a player is that of O&R's
  simultaneous move. The assembly step makes the `Γ`-history readable from the history of the
  associated game.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-- The actions of the sequentialised associated game: chance's draw of a type profile (`inl`),
a mover's choice of a component (`inr (inl ⟨k, b⟩)`), or chance's record of the action vector
(`inr (inr x)`, the assembly step). -/
abbrev SqAct (Θ : N → Type*) (X : Type*) (B : N → Type*) : Type _ :=
  ((i : N) → Θ i) ⊕ (((i : N) × B i) ⊕ X)

/-! ### Decoding -/

/-- The action vector recorded by an assembly step. -/
def sqXOf : SqAct Θ X B → Option X
  | Sum.inr (Sum.inr x) => some x
  | _ => none

/-- The history of `Γ` recorded along a history of the associated game. -/
def sqX (l : List (SqAct Θ X B)) : List X := l.filterMap sqXOf

/-- One step of `sqTrail`: a component is appended, any other action resets the trail. -/
def sqTrailStep (acc : List ((i : N) × B i)) : SqAct Θ X B → List ((i : N) × B i)
  | Sum.inr (Sum.inl e) => acc ++ [e]
  | _ => []

/-- The components chosen since the last assembly step (or the draw of types). -/
def sqTrail (l : List (SqAct Θ X B)) : List ((i : N) × B i) := l.foldl sqTrailStep []

/-- The type profile drawn at the start of a history. -/
def sqHead : List (SqAct Θ X B) → Option ((i : N) → Θ i)
  | Sum.inl θ :: _ => some θ
  | _ => none

theorem sqX_append (l l' : List (SqAct Θ X B)) : sqX (l ++ l') = sqX l ++ sqX l' :=
  List.filterMap_append

theorem sqX_map_comp (cs : List ((i : N) × B i)) :
    sqX (cs.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)) = [] := by
  simp [sqX, sqXOf]

theorem sqTrail_map_comp (acc cs : List ((i : N) × B i)) :
    (cs.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)).foldl sqTrailStep acc = acc ++ cs := by
  induction cs generalizing acc with
  | nil => simp
  | cons e t ih => simp [sqTrailStep, ih]

theorem sqTrail_append_map_comp (l : List (SqAct Θ X B)) (cs : List ((i : N) × B i)) :
    sqTrail (l ++ cs.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)) = sqTrail l ++ cs := by
  rw [sqTrail, List.foldl_append, sqTrail_map_comp]
  rfl

theorem sqTrail_append_asm (l : List (SqAct Θ X B)) (x : X) :
    sqTrail (l ++ [(Sum.inr (Sum.inr x) : SqAct Θ X B)]) = [] := by
  simp [sqTrail, List.foldl_append, sqTrailStep]

/-! ### Encoding -/

variable [Fintype N] (F : SimultaneousGameForm N X B)

/-- The movers `P(h)` in the order in which they move in the associated game. -/
noncomputable def sqMovers (h : List X) : List N := (movers F h).toList

theorem nodup_sqMovers (h : List X) : (sqMovers F h).Nodup := Finset.nodup_toList _

theorem mem_sqMovers {h : List X} {i : N} : i ∈ sqMovers F h ↔ i ∈ F.players h := by
  rw [sqMovers, Finset.mem_toList, mem_movers]

/-- The components `⟨k, xₖ⟩` of `x` for the movers `k` at `g`, in mover order. -/
noncomputable def sqComps (g : List X) (x : X) : List ((i : N) × B i) :=
  (sqMovers F g).map fun k => ⟨k, F.comp k x⟩

theorem length_sqComps (g : List X) (x : X) :
    (sqComps F g x).length = (sqMovers F g).length :=
  List.length_map _

/-- The block of moves by which the movers at `g` choose their components of `x`. -/
noncomputable def sqBlock (g : List X) (x : X) : List (SqAct Θ X B) :=
  (sqComps F g x).map fun e => Sum.inr (Sum.inl e)

theorem sqBlock_eq (g : List X) (x : X) :
    (sqBlock F g x : List (SqAct Θ X B)) =
      (sqMovers F g).map fun k => Sum.inr (Sum.inl ⟨k, F.comp k x⟩) := by
  simp [sqBlock, sqComps, Function.comp_def]

theorem length_sqBlock (g : List X) (x : X) :
    (sqBlock F g x : List (SqAct Θ X B)).length = (sqMovers F g).length := by
  rw [sqBlock, List.length_map, length_sqComps]

/-- The moves of the associated game that play the moves `h` of `Γ` after the history `g`:
each vector `x` is played as the block `sqBlock F g x` followed by the assembly step. -/
noncomputable def sqSteps : List X → List X → List (SqAct Θ X B)
  | _, [] => []
  | g, x :: t => sqBlock F g x ++ [Sum.inr (Sum.inr x)] ++ sqSteps (g ++ [x]) t

theorem sqSteps_append (g h : List X) (x : X) :
    (sqSteps F g (h ++ [x]) : List (SqAct Θ X B)) =
      sqSteps F g h ++ sqBlock F (g ++ h) x ++ [Sum.inr (Sum.inr x)] := by
  induction h generalizing g with
  | nil => simp [sqSteps]
  | cons y t ih => simp [sqSteps, ih]

/-- The history of the associated game in which chance draws `θ` and then `h` is played. -/
noncomputable def sqHist (θ : (i : N) → Θ i) (h : List X) : List (SqAct Θ X B) :=
  Sum.inl θ :: sqSteps F [] h

theorem sqHist_nil (θ : (i : N) → Θ i) :
    sqHist F θ ([] : List X) = ([] : List (SqAct Θ X B)) ++ [Sum.inl θ] :=
  rfl

theorem sqHist_append (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqHist F θ (h ++ [x]) = sqHist F θ h ++ sqBlock F h x ++ [Sum.inr (Sum.inr x)] := by
  simp [sqHist, sqSteps_append]

/-- The history at which the first `r` movers at `h` have chosen their components of `x`. -/
noncomputable def sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    List (SqAct Θ X B) :=
  sqHist F θ h ++ (sqBlock F h x).take r

theorem sqPos_zero (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqPos F θ h x 0 = sqHist F θ h := by
  simp [sqPos]

theorem sqPos_full (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqPos F θ h x (sqMovers F h).length = sqHist F θ h ++ sqBlock F h x := by
  rw [sqPos, List.take_of_length_le (le_of_eq (length_sqBlock F h x))]

theorem sqHist_append_eq_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqHist F θ (h ++ [x]) = sqPos F θ h x (sqMovers F h).length ++ [Sum.inr (Sum.inr x)] := by
  rw [sqPos_full, sqHist_append]

theorem sqPos_succ (θ : (i : N) → Θ i) {h : List X} (x : X) {r : ℕ} {k : N}
    (hk : (sqMovers F h)[r]? = some k) :
    sqPos F θ h x (r + 1) = sqPos F θ h x r ++ [Sum.inr (Sum.inl ⟨k, F.comp k x⟩)] := by
  rw [sqPos, sqPos, List.take_add_one, List.append_assoc]
  simp [sqBlock, sqComps, hk]

theorem sqHead_sqHist_append (θ : (i : N) → Θ i) (h : List X) (l : List (SqAct Θ X B)) :
    sqHead (sqHist F θ h ++ l) = some θ :=
  rfl

theorem sqX_sqHist (θ : (i : N) → Θ i) (h : List X) : sqX (sqHist F θ h) = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [sqHist_append, sqX_append, sqX_append, ih, sqBlock, sqX_map_comp]
    simp [sqX, sqXOf]

theorem sqTrail_sqHist (θ : (i : N) → Θ i) (h : List X) : sqTrail (sqHist F θ h) = [] := by
  rcases List.eq_nil_or_concat h with rfl | ⟨g, y, rfl⟩
  · rfl
  · rw [List.concat_eq_append, sqHist_append]
    exact sqTrail_append_asm _ _

theorem sqX_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqX (sqPos F θ h x r) = h := by
  rw [sqPos, sqX_append, sqX_sqHist, sqBlock, ← List.map_take, sqX_map_comp, List.append_nil]

theorem sqTrail_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqTrail (sqPos F θ h x r) = (sqComps F h x).take r := by
  rw [sqPos, sqBlock, ← List.map_take, sqTrail_append_map_comp, sqTrail_sqHist, List.nil_append]

theorem sqHist_inj {θ θ' : (i : N) → Θ i} {h h' : List X} :
    sqHist F θ h = sqHist F θ' h' ↔ θ = θ' ∧ h = h' := by
  constructor
  · intro e
    have e1 := congrArg sqHead e
    have e2 := congrArg sqX e
    rw [← List.append_nil (sqHist F θ h), ← List.append_nil (sqHist F θ' h'),
      sqHead_sqHist_append, sqHead_sqHist_append] at e1
    rw [sqX_sqHist, sqX_sqHist] at e2
    exact ⟨Option.some_injective _ e1, e2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Taking the first `r` components of `x` or of `x'` gives the same list iff `x` and `x'` agree
on the first `r` movers. -/
theorem take_sqComps_eq_iff {h : List X} {x x' : X} {r : ℕ} :
    (sqComps F h x).take r = (sqComps F h x').take r ↔
      ∀ k ∈ (sqMovers F h).take r, F.comp k x = F.comp k x' := by
  rw [sqComps, sqComps, ← List.map_take, ← List.map_take, List.map_inj_left]
  refine forall₂_congr fun k _ => ?_
  simp

/-- The decoding of `sqPos`: the type profile, the history of `Γ`, the position and the first
`r` components are determined. -/
theorem sqPos_inj {θ θ' : (i : N) → Θ i} {h h' : List X} {x x' : X} {r r' : ℕ}
    (e : sqPos F θ h x r = sqPos F θ' h' x' r') (hr : r ≤ (sqMovers F h).length)
    (hr' : r' ≤ (sqMovers F h').length) :
    θ = θ' ∧ h = h' ∧ r = r' ∧ ∀ k ∈ (sqMovers F h).take r, F.comp k x = F.comp k x' := by
  have e1 := congrArg sqHead e
  rw [sqPos, sqPos, sqHead_sqHist_append, sqHead_sqHist_append] at e1
  have e2 := congrArg sqX e
  rw [sqX_sqPos, sqX_sqPos] at e2
  subst e2
  have e3 := congrArg sqTrail e
  rw [sqTrail_sqPos, sqTrail_sqPos] at e3
  have e4 := congrArg List.length e3
  simp only [List.length_take, length_sqComps] at e4
  have er : r = r' := by omega
  subst er
  exact ⟨Option.some_injective _ e1, rfl, rfl, (take_sqComps_eq_iff F).mp e3⟩

/-- `sqPos` depends on `x` only through the components of the first `r` movers. -/
theorem sqPos_congr (θ : (i : N) → Θ i) {h : List X} {x x' : X} {r : ℕ}
    (hx : ∀ k ∈ (sqMovers F h).take r, F.comp k x = F.comp k x') :
    sqPos F θ h x r = sqPos F θ h x' r := by
  rw [sqPos, sqPos, sqBlock, sqBlock, ← List.map_take, ← List.map_take,
    (take_sqComps_eq_iff F).mpr hx]

omit [Fintype N] in
/-- In a list without duplicates the `r`-th entry is not among the first `r` entries. -/
theorem sq_not_mem_take_of_getElem_opt {L : List N} (hnd : L.Nodup) {r : ℕ} {k : N}
    (hk : L[r]? = some k) : k ∉ L.take r := by
  intro hmem
  obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_take] at hs
  split_ifs at hs with hsr
  · have hsl : s < L.length := (List.getElem?_eq_some_iff.mp hs).1
    have := (List.Nodup.getElem?_inj hsl hnd).mp (hs.trans hk.symm)
    omega

omit [Fintype N] in
/-- In a list without duplicates an entry has one position. -/
theorem sq_eq_of_getElem_opt_eq {L : List N} (hnd : L.Nodup) {r s : ℕ} {k : N}
    (hr : L[r]? = some k) (hs : L[s]? = some k) : r = s :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hr).1 hnd).mp (hr.trans hs.symm)

/-! ### The histories -/

variable (Θ) in
/-- The histories of the associated game: `∅`, the histories `sqHist θ h` (`h ∈ H`), and the
histories `sqPos θ h x r` inside the block of moves at `h` (`(h, x) ∈ H`, `r ≤ |P(h)|`). -/
def sqH : Set (List (SqAct Θ X B)) :=
  {l | l = [] ∨ (∃ θ h, h ∈ F.form.H ∧ l = sqHist F θ h) ∨
    ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ r ≤ (sqMovers F h).length ∧ l = sqPos F θ h x r}

theorem sqHist_eq_append {θ : (i : N) → Θ i} {h : List X} {l : List (SqAct Θ X B)}
    {a : SqAct Θ X B} (e : sqHist F θ h = l ++ [a]) :
    (h = [] ∧ l = [] ∧ a = Sum.inl θ) ∨ ∃ g y, h = g ++ [y] ∧
      l = sqPos F θ g y (sqMovers F g).length ∧ a = Sum.inr (Sum.inr y) := by
  rcases List.eq_nil_or_concat h with rfl | ⟨g, y, hgy⟩
  · rw [sqHist_nil] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    exact Or.inl ⟨rfl, e1.symm, (List.singleton_inj.mp e2).symm⟩
  · rw [List.concat_eq_append] at hgy
    subst hgy
    rw [sqHist_append_eq_sqPos] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    exact Or.inr ⟨g, y, rfl, e1.symm, (List.singleton_inj.mp e2).symm⟩

omit [Fintype N] in
theorem sq_lt_of_getElem_opt_eq_some {L : List N} {r : ℕ} {k : N} (hk : L[r]? = some k) :
    r < L.length :=
  (List.getElem?_eq_some_iff.mp hk).1

/-- One more move in the associated game: chance's draw of types at `∅`; the component of the
`r`-th mover `k` at a history `sqPos θ h x r`; the assembly step after the last mover. -/
theorem sq_append_mem {l : List (SqAct Θ X B)} {a : SqAct Θ X B} :
    l ++ [a] ∈ sqH Θ F ↔ (l = [] ∧ ∃ θ, a = Sum.inl θ) ∨
      (∃ θ h x r k, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k ∧ l = sqPos F θ h x r ∧
        a = Sum.inr (Sum.inl ⟨k, F.comp k x⟩)) ∨
      ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqPos F θ h x (sqMovers F h).length ∧
        a = Sum.inr (Sum.inr x) := by
  constructor
  · have key : ∀ θ h, h ∈ F.form.H → l ++ [a] = sqHist F θ h → (l = [] ∧ ∃ θ, a = Sum.inl θ) ∨
        (∃ θ h x r k, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k ∧
          l = sqPos F θ h x r ∧ a = Sum.inr (Sum.inl ⟨k, F.comp k x⟩)) ∨
        ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqPos F θ h x (sqMovers F h).length ∧
          a = Sum.inr (Sum.inr x) := by
      intro θ h hh he
      rcases sqHist_eq_append F he.symm with ⟨-, rfl, rfl⟩ | ⟨g, y, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, θ, rfl⟩
      · exact Or.inr (Or.inr ⟨θ, g, y, hh, rfl, rfl⟩)
    rintro (he | ⟨θ, h, hh, he⟩ | ⟨θ, h, x, r, hx, hr, he⟩)
    · simp at he
    · exact key θ h hh he
    · rcases r with _ | s
      · rw [sqPos_zero] at he
        exact key θ h (F.form.mem_of_append_mem h [x] hx) he
      · obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[s]? = some k :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [sqPos_succ F θ x hk] at he
        obtain ⟨e1, e2⟩ := List.append_inj' he rfl
        exact Or.inr (Or.inl ⟨θ, h, x, s, k, hx, hk, e1, List.singleton_inj.mp e2⟩)
  · rintro (⟨rfl, θ, rfl⟩ | ⟨θ, h, x, r, k, hx, hk, rfl, rfl⟩ | ⟨θ, h, x, hx, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨θ, [], F.form.nil_mem, rfl⟩)
    · exact Or.inr (Or.inr ⟨θ, h, x, r + 1, hx, sq_lt_of_getElem_opt_eq_some hk,
        (sqPos_succ F θ x hk).symm⟩)
    · exact Or.inr (Or.inl ⟨θ, h ++ [x], hx, (sqHist_append_eq_sqPos F θ h x).symm⟩)

theorem sqPos_mem {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} (hx : h ++ [x] ∈ F.form.H)
    (hr : r ≤ (sqMovers F h).length) : sqPos F θ h x r ∈ sqH Θ F :=
  Or.inr (Or.inr ⟨θ, h, x, r, hx, hr, rfl⟩)

theorem sqH_dropLast {l : List (SqAct Θ X B)} {a : SqAct Θ X B} (hl : l ++ [a] ∈ sqH Θ F) :
    l ∈ sqH Θ F := by
  rcases (sq_append_mem F).mp hl with ⟨rfl, -⟩ | ⟨θ, g, x, r, k, hx, hk, rfl, -⟩ |
    ⟨θ, g, x, hx, rfl, -⟩
  · exact Or.inl rfl
  · exact sqPos_mem F hx (sq_lt_of_getElem_opt_eq_some hk).le
  · exact sqPos_mem F hx le_rfl

theorem sqH_prefix (l l' : List (SqAct Θ X B)) (hl : l ++ l' ∈ sqH Θ F) : l ∈ sqH Θ F := by
  induction l' using List.reverseRecOn with
  | nil => simpa using hl
  | append_singleton l'' a ih =>
    rw [← List.append_assoc] at hl
    exact ih (sqH_dropLast F hl)

/-- The player function: chance (`none`) at `∅`; the `r`-th mover at `h` (if any) after the
`r`-th component at `h`; chance (the assembly step) after the last component. -/
noncomputable def sqPlayer : List (SqAct Θ X B) → Option N
  | [] => none
  | a :: t => (sqMovers F (sqX (a :: t)))[(sqTrail (a :: t)).length]?

variable (Θ) in
/-- The histories and the player function of the associated game. -/
noncomputable def sqExt : ExtensiveGameForm (Option N) (SqAct Θ X B) where
  H := sqH Θ F
  nil_mem := Or.inl rfl
  mem_of_append_mem := sqH_prefix F
  player := sqPlayer F

theorem mem_sqExt {l : List (SqAct Θ X B)} :
    l ∈ (sqExt Θ F).H ↔ l = [] ∨ (∃ θ h, h ∈ F.form.H ∧ l = sqHist F θ h) ∨
      ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ r ≤ (sqMovers F h).length ∧ l = sqPos F θ h x r :=
  Iff.rfl

theorem sqExt_player_nil : (sqExt Θ F).player [] = none := rfl

theorem sqExt_player_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) {r : ℕ}
    (hr : r ≤ (sqMovers F h).length) :
    (sqExt Θ F).player (sqPos F θ h x r) = (sqMovers F h)[r]? := by
  change (sqMovers F (sqX (sqPos F θ h x r)))[(sqTrail (sqPos F θ h x r)).length]? = _
  rw [sqX_sqPos, sqTrail_sqPos, List.length_take, length_sqComps, min_eq_left hr]

theorem sqHist_mem {θ : (i : N) → Θ i} {h : List X} :
    sqHist F θ h ∈ (sqExt Θ F).H ↔ h ∈ F.form.H := by
  refine ⟨fun hm => ?_, fun hh => Or.inr (Or.inl ⟨θ, h, hh, rfl⟩)⟩
  rcases hm with hm | ⟨θ', h', hh', hm⟩ | ⟨θ', h', x, r, hx, -, hm⟩
  · simp [sqHist] at hm
  · rw [((sqHist_inj F).mp hm).2]
    exact hh'
  · have e := congrArg sqX hm
    rw [sqX_sqHist, sqX_sqPos] at e
    rw [e]
    exact F.form.mem_of_append_mem h' [x] hx

/-- The `r`-th mover `k` at `h` can combine any component `b ∈ Aₖ(h)` with the components of
`x ∈ A(h)` chosen by the earlier movers (`A(h) = ×ⱼ Aⱼ(h)`, project 05's `comp_prod`). -/
theorem exists_comp_agree {h : List X} {x z : X} {r : ℕ} {k : N} (hx : h ++ [x] ∈ F.form.H)
    (hz : h ++ [z] ∈ F.form.H) (hk : (sqMovers F h)[r]? = some k) :
    ∃ y, h ++ [y] ∈ F.form.H ∧ (∀ j ∈ (sqMovers F h).take r, F.comp j x = F.comp j y) ∧
      F.comp k y = F.comp k z := by
  classical
  obtain ⟨y, hy, hc⟩ := F.comp_prod h (F.form.isNonterminal_iff.mpr ⟨x, hx⟩)
    (fun j _ => if j ∈ (sqMovers F h).take r then F.comp j x else F.comp j z) (fun j _ => by
      split_ifs
      · exact ⟨x, hx, rfl⟩
      · exact ⟨z, hz, rfl⟩)
  refine ⟨y, hy, fun j hj => ?_, ?_⟩
  · have e := hc j ((mem_sqMovers F).mp (List.mem_of_mem_take hj))
    simp only [hj, ↓reduceIte] at e
    exact e.symm
  · have e := hc k ((mem_sqMovers F).mp (List.mem_of_getElem? hk))
    simp only [sq_not_mem_take_of_getElem_opt (nodup_sqMovers F h) hk, ↓reduceIte] at e
    exact e

/-- The actions after `sqPos θ h x r`, where the `r`-th mover at `h` is `k`: the components
`b ∈ Aₖ(h)` of `k` (whatever the earlier movers chose). -/
theorem sqPos_append_mem_iff {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {k : N}
    (hx : h ++ [x] ∈ F.form.H) (hk : (sqMovers F h)[r]? = some k) {a : SqAct Θ X B} :
    sqPos F θ h x r ++ [a] ∈ sqH Θ F ↔ ∃ b ∈ F.actionSetOf k h, a = Sum.inr (Sum.inl ⟨k, b⟩) := by
  constructor
  · intro ha
    rcases (sq_append_mem F).mp ha with ⟨e, -⟩ | ⟨θ', h', x', r', k', hx', hk', e, rfl⟩ |
      ⟨θ', h', x', -, e, -⟩
    · simp [sqPos, sqHist] at e
    · obtain ⟨-, rfl, rfl, -⟩ :=
        sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
      obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
      exact ⟨F.comp k x', ⟨x', hx', rfl⟩, rfl⟩
    · obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le le_rfl
      exact absurd (sq_lt_of_getElem_opt_eq_some hk) (lt_irrefl _)
  · rintro ⟨b, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨y, hy, hag, hyk⟩ := exists_comp_agree F hx hz hk
    rw [sqPos_congr F θ hag, ← hyk, ← sqPos_succ F θ y hk]
    exact sqPos_mem F hy (sq_lt_of_getElem_opt_eq_some hk)

/-- After the last mover at `h` (`(h, x) ∈ H`), the only action is the assembly step recording
`x`. -/
theorem sqPos_full_append_mem {θ : (i : N) → Θ i} {h : List X} {x : X} {a : SqAct Θ X B}
    (hx : h ++ [x] ∈ F.form.H) :
    sqPos F θ h x (sqMovers F h).length ++ [a] ∈ sqH Θ F ↔ a = Sum.inr (Sum.inr x) := by
  constructor
  · intro ha
    rcases (sq_append_mem F).mp ha with ⟨e, -⟩ | ⟨θ', h', x', r, k, -, hk, e, -⟩ |
      ⟨θ', h', x', hx', e, rfl⟩
    · simp [sqPos, sqHist] at e
    · obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e le_rfl (sq_lt_of_getElem_opt_eq_some hk).le
      exact absurd (sq_lt_of_getElem_opt_eq_some hk) (lt_irrefl _)
    · obtain ⟨-, rfl, -, hag⟩ := sqPos_inj F e le_rfl le_rfl
      rw [List.take_length] at hag
      rw [F.comp_inj h x x' hx hx' fun i hi => hag i ((mem_sqMovers F).mpr hi)]
  · rintro rfl
    exact (sq_append_mem F).mpr (Or.inr (Or.inr ⟨θ, h, x, hx, rfl, rfl⟩))

/-! ### The associated game form with chance moves -/

variable [DecidableEq N] [∀ i, Fintype (Θ i)]

variable {F}

/-- The associated game form with chance moves: chance draws the type profile `θ` at `∅` with
probability `∏ᵢ pᵢ(θᵢ)`; at the other chance histories (after the last mover at `h`) the
assembly step is the only available action, which chance takes with probability one. -/
noncomputable def sqBase (G : BEGOA F Θ) : ChanceGameForm N (SqAct Θ X B) where
  form := sqExt Θ F
  chance l hc := match l, hc with
    | [], _ => (priorPMF G).map Sum.inl
    | _ :: _, hc => PMF.pure hc.1.2.choose
  chance_mem l hc a ha := by
    rcases l with _ | ⟨b, t⟩
    · obtain ⟨θ, -, rfl⟩ :=
        (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr ha)
      exact (sq_append_mem F).mpr (Or.inl ⟨rfl, θ, rfl⟩)
    · have e : a = hc.1.2.choose :=
        (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_iff _ _).mpr ha)
      rw [e]
      exact hc.1.2.choose_spec

variable (G : BEGOA F Θ)

omit [Fintype N] [DecidableEq N] in
include G in
/-- Every type profile exists (the type sets are nonempty). -/
theorem sq_nonempty_profiles : Nonempty ((i : N) → Θ i) :=
  ⟨fun i => Classical.choice (Fintype.card_pos_iff.mp (G.card_types_pos i))⟩

/-- Player `i` moves after the history `l` iff `l = sqPos θ h x r` with `(h, x) ∈ H` and `i`
the `r`-th mover at `h`. -/
theorem movesAt_sq_iff {i : N} {l : List (SqAct Θ X B)} :
    MovesAt (sqBase G) i l ↔ ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some i ∧
      l = sqPos F θ h x r := by
  constructor
  · rintro ⟨hn, hp⟩
    obtain ⟨a, ha⟩ := hn.2
    rcases (sq_append_mem F).mp ha with ⟨rfl, -⟩ | ⟨θ, h, x, r, k, hx, hk, rfl, -⟩ |
      ⟨θ, h, x, hx, rfl, -⟩
    · have h2 : (none : Option N) = some i := hp
      exact absurd h2.symm (Option.some_ne_none i)
    · have hp' : (sqExt Θ F).player (sqPos F θ h x r) = some i := hp
      rw [sqExt_player_sqPos F θ h x (sq_lt_of_getElem_opt_eq_some hk).le] at hp'
      exact ⟨θ, h, x, r, hx, hp', rfl⟩
    · have hp' : (sqExt Θ F).player (sqPos F θ h x (sqMovers F h).length) = some i := hp
      rw [sqExt_player_sqPos F θ h x le_rfl, List.getElem?_eq_none le_rfl] at hp'
      exact absurd hp'.symm (Option.some_ne_none i)
  · rintro ⟨θ, h, x, r, hx, hi, rfl⟩
    refine ⟨⟨sqPos_mem F hx (sq_lt_of_getElem_opt_eq_some hi).le, _, (sq_append_mem F).mpr
      (Or.inr (Or.inl ⟨θ, h, x, r, i, hx, hi, rfl, rfl⟩))⟩, ?_⟩
    exact (sqExt_player_sqPos F θ h x (sq_lt_of_getElem_opt_eq_some hi).le).trans hi

/-- Chance moves at `∅` (the draw of types) and after the last mover at every nonterminal
history `h` of `Γ` (the assembly step). -/
theorem isChanceHistory_sq_iff {l : List (SqAct Θ X B)} :
    (sqBase G).IsChanceHistory l ↔
      l = [] ∨ ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqHist F θ h ++ sqBlock F h x := by
  constructor
  · rintro ⟨hn, hp⟩
    obtain ⟨a, ha⟩ := hn.2
    rcases (sq_append_mem F).mp ha with ⟨rfl, -⟩ | ⟨θ, h, x, r, k, hx, hk, rfl, -⟩ |
      ⟨θ, h, x, hx, rfl, -⟩
    · exact Or.inl rfl
    · have hp' : (sqExt Θ F).player (sqPos F θ h x r) = none := hp
      rw [sqExt_player_sqPos F θ h x (sq_lt_of_getElem_opt_eq_some hk).le, hk] at hp'
      exact absurd hp' (Option.some_ne_none k)
    · exact Or.inr ⟨θ, h, x, hx, sqPos_full F θ h x⟩
  · rintro (rfl | ⟨θ, h, x, hx, rfl⟩)
    · obtain ⟨θ⟩ := sq_nonempty_profiles G
      exact ⟨⟨Or.inl rfl, Sum.inl θ, (sq_append_mem F).mpr (Or.inl ⟨rfl, θ, rfl⟩)⟩, rfl⟩
    · rw [← sqPos_full]
      refine ⟨⟨sqPos_mem F hx le_rfl, Sum.inr (Sum.inr x), (sq_append_mem F).mpr
        (Or.inr (Or.inr ⟨θ, h, x, hx, rfl, rfl⟩))⟩, ?_⟩
      exact (sqExt_player_sqPos F θ h x le_rfl).trans (List.getElem?_eq_none le_rfl)

/-- The chance move at `∅` draws `θ` with probability `∏ᵢ pᵢ(θᵢ)`. -/
theorem sqBase_chance_nil (hc : (sqBase G).IsChanceHistory []) (θ : (i : N) → Θ i) :
    (sqBase G).chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ) := by
  change ((priorPMF G).map Sum.inl) (Sum.inl θ) = _
  rw [PMF.map_apply, tsum_eq_single θ]
  · simp [priorPMF]
  · intro θ' hne
    simp [Ne.symm hne]

theorem sqBase_chance_of_ne_nil {l : List (SqAct Θ X B)} (hc : (sqBase G).IsChanceHistory l)
    (hl : l ≠ []) : (sqBase G).chance l hc = PMF.pure hc.1.2.choose := by
  rcases l with _ | ⟨b, t⟩
  · exact absurd rfl hl
  · rfl

/-- The assembly step after the last mover at `h`, on the way to `(h, x)`, records `x` with
probability one. -/
theorem sqBase_chance_assembly {θ : (i : N) → Θ i} {h : List X} {x : X}
    (hx : h ++ [x] ∈ F.form.H)
    (hc : (sqBase G).IsChanceHistory (sqHist F θ h ++ sqBlock F h x)) :
    (sqBase G).chance _ hc = PMF.pure (Sum.inr (Sum.inr x)) := by
  rw [sqBase_chance_of_ne_nil G hc (by simp [sqHist])]
  have hs := hc.1.2.choose_spec
  generalize hc.1.2.choose = c at hs ⊢
  rw [← sqPos_full] at hs
  rw [(sqPos_full_append_mem F hx).mp hs]

/-- **Claim** (O&R, §12.3, p. 232). The extensive game associated with the Bayesian extensive
game with observable actions `G`, with the simultaneous movers sequentialised: the information
set of the history `sqPos θ h x r` of the `r`-th mover `k` at `h` is
`I(θₖ, h, r) = {sqPos θ' h x' r : θ'ₖ = θₖ, (h, x') ∈ H}`: `k` knows his type and `h`, but
neither the other players' types nor the components chosen by the earlier movers at `h`. -/
noncomputable def sqForm : ImperfectGameForm N (SqAct Θ X B) where
  base := sqBase G
  info l := {l' | ∃ θ θ' h x x' r k, l = sqPos F θ h x r ∧ l' = sqPos F θ' h x' r ∧
    h ++ [x'] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k ∧ θ' k = θ k}
  mem_info i l hm := by
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
    exact ⟨θ, θ, h, x, x, r, i, rfl, rfl, hx, hi, rfl⟩
  info_movesAt i l hm l' hl' := by
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨θa, θb, g, y, y', s, k, e, rfl, hy', hk, -⟩ := hl'
    obtain ⟨-, rfl, rfl, -⟩ :=
      sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hi).le (sq_lt_of_getElem_opt_eq_some hk).le
    exact (movesAt_sq_iff G).mpr ⟨θb, h, y', r, hy', hi, rfl⟩
  info_eq i l hm l' hl' := by
    obtain ⟨θa, θb, h, x, x', r, k, rfl, rfl, hx', hk, hb⟩ := hl'
    ext l''
    constructor
    · rintro ⟨θc, θd, g, y, y', s, k', e, rfl, hy', hk', hd⟩
      obtain ⟨rfl, rfl, rfl, -⟩ :=
        sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
      obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
      exact ⟨θa, θd, h, x, y', r, k, rfl, rfl, hy', hk, hd.trans hb⟩
    · rintro ⟨θc, θd, g, y, y', s, k', e, rfl, hy', hk', hd⟩
      obtain ⟨rfl, rfl, rfl, -⟩ :=
        sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
      obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
      exact ⟨θb, θd, h, x', y', r, k, rfl, rfl, hy', hk, hd.trans hb.symm⟩
  info_actions i l hm l' hl' a := by
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨θa, θb, g, y, y', s, k, e, rfl, hy', hk, -⟩ := hl'
    obtain ⟨-, rfl, rfl, -⟩ :=
      sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hi).le (sq_lt_of_getElem_opt_eq_some hk).le
    exact (sqPos_append_mem_iff F hx hi).trans (sqPos_append_mem_iff F hy' hi).symm

theorem sqForm_base : (sqForm G).base = sqBase G := rfl

/-- The information set `I(θₖ, h, r)` of the `r`-th mover `k` at `h`. -/
theorem info_sqPos {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {k : N}
    (hk : (sqMovers F h)[r]? = some k) :
    (sqForm G).info (sqPos F θ h x r) =
      {l' | ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ θ' k = θ k ∧ l' = sqPos F θ' h x' r} := by
  ext l'
  constructor
  · rintro ⟨θa, θb, g, y, y', s, k', e, rfl, hy', hk', hb⟩
    obtain ⟨rfl, rfl, rfl, -⟩ :=
      sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
    obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
    exact ⟨θb, y', hy', hb, rfl⟩
  · rintro ⟨θ', x', hx', hb, rfl⟩
    exact ⟨θ, θ', h, x, x', r, k, rfl, rfl, hx', hk, hb⟩

/-- The histories of `I(θₖ, h, r)` are exactly the `sqPos θ' h x' r` with `θ'ₖ = θₖ` whose
first `r` components (those of the movers before `k` at `h`) lie in the sets `Aⱼ(h)`. -/
theorem mem_info_sqPos_iff {θ θ' : (i : N) → Θ i} {h : List X} {x x' : X} {r : ℕ} {k : N}
    (hx : h ++ [x] ∈ F.form.H) (hk : (sqMovers F h)[r]? = some k) :
    sqPos F θ' h x' r ∈ (sqForm G).info (sqPos F θ h x r) ↔
      θ' k = θ k ∧ ∀ j ∈ (sqMovers F h).take r, F.comp j x' ∈ F.actionSetOf j h := by
  classical
  rw [info_sqPos G hk]
  constructor
  · rintro ⟨θ'', x'', hx'', hb, e⟩
    obtain ⟨rfl, -, -, hag⟩ := sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le
      (sq_lt_of_getElem_opt_eq_some hk).le
    exact ⟨hb, fun j hj => ⟨x'', hx'', (hag j hj).symm⟩⟩
  · rintro ⟨hb, hcomp⟩
    obtain ⟨y, hy, hc⟩ := F.comp_prod h (F.form.isNonterminal_iff.mpr ⟨x, hx⟩)
      (fun j _ => if j ∈ (sqMovers F h).take r then F.comp j x' else F.comp j x) (fun j _ => by
        split_ifs with hj
        · exact hcomp j hj
        · exact ⟨x, hx, rfl⟩)
    refine ⟨θ', y, hy, hb, sqPos_congr F θ' fun j hj => ?_⟩
    have e := hc j ((mem_sqMovers F).mp (List.mem_of_mem_take hj))
    simp only [hj, ↓reduceIte] at e
    exact e.symm

/-- **Claim** (O&R, §12.3, p. 232), for simultaneous moves. The associated extensive game
(`sqForm G`): its histories are `∅`, the `sqHist θ h` (`h ∈ H`) and the `sqPos θ h x r`
(`(h, x) ∈ H`, `r ≤ |P(h)|`); chance draws the type profile `θ` at `∅` with probability
`∏ᵢ pᵢ(θᵢ)`, and records the action vector `x` (with probability one) after the last mover at
`h`; player `i` moves after `sqPos θ h x r` iff `i` is the `r`-th mover at `h`, choosing a
component `b ∈ Aᵢ(h)`; the information set of such a history is
`I(θᵢ, h, r) = {sqPos θ' h x' r : θ'ᵢ = θᵢ, (h, x') ∈ H}`. -/
theorem claim_12_3_b_general :
    (∀ l, l ∈ (sqForm G).base.form.H ↔ l = [] ∨ (∃ θ h, h ∈ F.form.H ∧ l = sqHist F θ h) ∨
      ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ r ≤ (sqMovers F h).length ∧ l = sqPos F θ h x r) ∧
    (∀ hc θ, (sqForm G).base.chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ)) ∧
    (∀ l, (sqForm G).base.IsChanceHistory l ↔
      l = [] ∨ ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqHist F θ h ++ sqBlock F h x) ∧
    (∀ (θ : (i : N) → Θ i) (h : List X) (x : X)
      (hc : (sqForm G).base.IsChanceHistory (sqHist F θ h ++ sqBlock F h x)),
      h ++ [x] ∈ F.form.H → (sqForm G).base.chance _ hc = PMF.pure (Sum.inr (Sum.inr x))) ∧
    (∀ i l, MovesAt (sqForm G).base i l ↔ ∃ θ h x r, h ++ [x] ∈ F.form.H ∧
      (sqMovers F h)[r]? = some i ∧ l = sqPos F θ h x r) ∧
    (∀ (θ : (i : N) → Θ i) (h : List X) (x : X) r k a, h ++ [x] ∈ F.form.H →
      (sqMovers F h)[r]? = some k → (sqPos F θ h x r ++ [a] ∈ (sqForm G).base.form.H ↔
        ∃ b ∈ F.actionSetOf k h, a = Sum.inr (Sum.inl ⟨k, b⟩))) ∧
    ∀ (θ : (i : N) → Θ i) (h : List X) (x : X) r k, (sqMovers F h)[r]? = some k →
      (sqForm G).info (sqPos F θ h x r) =
        {l' | ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ θ' k = θ k ∧ l' = sqPos F θ' h x' r} :=
  ⟨fun _ => Iff.rfl, sqBase_chance_nil G, fun _ => isChanceHistory_sq_iff G,
    fun _ _ _ hc hx => sqBase_chance_assembly G hx hc, fun _ _ => movesAt_sq_iff G,
    fun _ _ _ _ _ _ hx hk => sqPos_append_mem_iff F hx hk,
    fun _ _ _ _ _ hk => info_sqPos G hk⟩

/-- The associated game is finite when `Γ` is. -/
theorem sq_finite (hfin : F.form.H.Finite) : (sqForm G).base.form.H.Finite := by
  have hP : {p : List X × X | p.1 ++ [p.2] ∈ F.form.H}.Finite := by
    have hinj : Injective fun p : List X × X => p.1 ++ [p.2] := by
      intro p q e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      exact Prod.ext e1 (List.singleton_inj.mp e2)
    exact hfin.preimage hinj.injOn
  refine (((Set.finite_singleton []).union ((Set.finite_univ.prod hfin).image
    fun p : ((i : N) → Θ i) × List X => sqHist F p.1 p.2)).union
    ((Set.finite_univ.prod (hP.prod (Set.finite_Iic (Fintype.card N)))).image
      fun q : ((i : N) → Θ i) × ((List X × X) × ℕ) =>
        sqPos F q.1 q.2.1.1 q.2.1.2 q.2.2)).subset ?_
  rintro l (rfl | ⟨θ, h, hh, rfl⟩ | ⟨θ, h, x, r, hx, hr, rfl⟩)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨(θ, h), ⟨Set.mem_univ _, hh⟩, rfl⟩)
  · refine Or.inr ⟨(θ, (h, x), r), ⟨Set.mem_univ _, hx, ?_⟩, rfl⟩
    have hc : (sqMovers F h).length ≤ Fintype.card N := by
      rw [sqMovers, Finset.length_toList]
      exact Finset.card_le_univ _
    exact hr.trans hc

/-- Chance moves of the associated game have full support (`pᵢ(θᵢ) > 0`, and the assembly step
is the only action after the last mover; a hypothesis of consistency in project 11). -/
theorem sq_chanceFullSupport : ChanceFullSupport (sqForm G) := by
  intro l hc a ha
  rcases (isChanceHistory_sq_iff G).mp hc with rfl | ⟨θ, h, x, hx, rfl⟩
  · rcases (sq_append_mem F).mp ha with ⟨-, θ, rfl⟩ | ⟨θ, h, x, r, k, -, -, e, -⟩ |
      ⟨θ, h, x, -, e, -⟩
    · change (sqBase G).chance [] hc (Sum.inl θ) ≠ 0
      rw [sqBase_chance_nil G hc θ]
      exact (ENNReal.ofReal_pos.mpr (G.jointPrior_pos θ)).ne'
    · simp [sqPos, sqHist] at e
    · simp [sqPos, sqHist] at e
  · change (sqBase G).chance _ hc a ≠ 0
    rw [sqBase_chance_assembly G hx hc]
    have ha' : sqHist F θ h ++ sqBlock F h x ++ [a] ∈ sqH Θ F := ha
    rw [← sqPos_full] at ha'
    rw [(sqPos_full_append_mem F hx).mp ha']
    simp

/-! ### Perfect recall -/

/-- At a history inside the block of moves at `h`, player `i` moves iff `i` is the next mover
at `h`. -/
theorem movesAt_sqPos_iff {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hr : r ≤ (sqMovers F h).length) :
    MovesAt (sqForm G).base i (sqPos F θ h x r) ↔ (sqMovers F h)[r]? = some i := by
  constructor
  · intro hm
    obtain ⟨θ', h', x', r', -, hi, e⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e hr (sq_lt_of_getElem_opt_eq_some hi).le
    exact hi
  · intro hi
    exact (movesAt_sq_iff G).mpr ⟨θ, h, x, r, hx, hi, rfl⟩

/-- Before his own move at `h`, the `r`-th mover `i` at `h` has not moved at `h`: his record of
past moves is the one at `sqHist θ h`. -/
theorem past_sqPos_eq_past_sqHist {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hi : (sqMovers F h)[r]? = some i) :
    ∀ s ≤ r, (sqForm G).past i (sqPos F θ h x s) = (sqForm G).past i (sqHist F θ h) := by
  have hrn := sq_lt_of_getElem_opt_eq_some hi
  intro s hs
  induction s with
  | zero => rw [sqPos_zero]
  | succ s ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[s]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [sqPos_succ F θ x hk, (sqForm G).past_append_singleton_of_not, ih (by omega)]
    intro hm
    obtain ⟨θ', h', x', r', -, hi', e⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e (by omega) (sq_lt_of_getElem_opt_eq_some hi').le
    have := sq_eq_of_getElem_opt_eq (nodup_sqMovers F h) hi' hi
    omega

/-- Along the block of moves at `h`, player `i`'s record of past moves depends on the type
profile only through `θᵢ` (given that it does at `sqHist θ h`). -/
theorem past_sqPos_congr {θ θ' : (i : N) → Θ i} {h : List X} {y : X} {i : N}
    (hy : h ++ [y] ∈ F.form.H) (hθ : θ i = θ' i)
    (hp : (sqForm G).past i (sqHist F θ h) = (sqForm G).past i (sqHist F θ' h)) :
    ∀ s ≤ (sqMovers F h).length,
      (sqForm G).past i (sqPos F θ h y s) = (sqForm G).past i (sqPos F θ' h y s) := by
  intro s hs
  induction s with
  | zero => rw [sqPos_zero, sqPos_zero, hp]
  | succ s ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[s]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [sqPos_succ F θ y hk, sqPos_succ F θ' y hk]
    by_cases hki : k = i
    · subst hki
      have hm : MovesAt (sqForm G).base k (sqPos F θ h y s) :=
        (movesAt_sqPos_iff G hy (by omega)).mpr hk
      have hm' : MovesAt (sqForm G).base k (sqPos F θ' h y s) :=
        (movesAt_sqPos_iff G hy (by omega)).mpr hk
      rw [(sqForm G).past_append_singleton_of_movesAt hm,
        (sqForm G).past_append_singleton_of_movesAt hm', ih (by omega)]
      have hmem : sqPos F θ' h y s ∈ (sqForm G).info (sqPos F θ h y s) :=
        ⟨θ, θ', h, y, y, s, k, rfl, rfl, hy, hk, hθ.symm⟩
      rw [(sqForm G).info_eq k _ hm _ hmem]
    · have hn : ∀ θ'' : (j : N) → Θ j, ¬ MovesAt (sqForm G).base i (sqPos F θ'' h y s) :=
        fun θ'' hm => hki (Option.some_injective _
          (hk.symm.trans ((movesAt_sqPos_iff G hy (by omega)).mp hm)))
      rw [(sqForm G).past_append_singleton_of_not (hn θ),
        (sqForm G).past_append_singleton_of_not (hn θ'), ih (by omega)]

/-- Player `i`'s record of past moves along `sqHist θ h` depends on `θ` only through `θᵢ`. -/
theorem past_sqHist_congr {θ θ' : (i : N) → Θ i} {i : N} (hθ : θ i = θ' i) :
    ∀ h ∈ F.form.H, (sqForm G).past i (sqHist F θ h) = (sqForm G).past i (sqHist F θ' h) := by
  intro h hh
  induction h using List.reverseRecOn with
  | nil =>
    have hn : ¬ MovesAt (sqForm G).base i [] := fun hm => by
      have h2 : (none : Option N) = some i := hm.2
      exact absurd h2.symm (Option.some_ne_none i)
    rw [sqHist_nil, sqHist_nil, (sqForm G).past_append_singleton_of_not hn,
      (sqForm G).past_append_singleton_of_not hn]
  | append_singleton h y ih =>
    have hn : ∀ θ'' : (j : N) → Θ j,
        ¬ MovesAt (sqForm G).base i (sqPos F θ'' h y (sqMovers F h).length) := fun θ'' hm => by
      have e := (movesAt_sqPos_iff G hh le_rfl).mp hm
      rw [List.getElem?_eq_none le_rfl] at e
      exact Option.some_ne_none i e.symm
    rw [sqHist_append_eq_sqPos, sqHist_append_eq_sqPos,
      (sqForm G).past_append_singleton_of_not (hn θ),
      (sqForm G).past_append_singleton_of_not (hn θ')]
    exact past_sqPos_congr G hh hθ (ih (F.form.mem_of_append_mem h [y] hh)) _ le_rfl

/-- The associated game has perfect recall (Definition 203.3): the histories of `I(θᵢ, h, r)`
give player `i` the same experience. Not stated by O&R; needed for project 11's results. -/
theorem sq_hasPerfectRecall : (sqForm G).HasPerfectRecall := by
  intro i l l' hm hl'
  rw [(sqForm G).experience_eq_iff_past hm hl']
  obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
  obtain ⟨θa, θb, g, y, y', s, k, e, rfl, hy', hk, hb⟩ := hl'
  obtain ⟨rfl, rfl, rfl, -⟩ :=
    sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hi).le (sq_lt_of_getElem_opt_eq_some hk).le
  obtain rfl : i = k := Option.some_injective _ (hi.symm.trans hk)
  rw [past_sqPos_eq_past_sqHist G hi r le_rfl, past_sqPos_eq_past_sqHist G hi r le_rfl]
  exact past_sqHist_congr G hb.symm h (F.form.mem_of_append_mem h [x] hx)

/-! ### Claim 12.3.c: candidates and assessments -/

/-- A representative `(θ, h)` of an information set of the associated game. -/
noncomputable def sqInfoRep {j : N} (S : (sqForm G).InfoSet j) : ((i : N) → Θ i) × List X :=
  (((movesAt_sq_iff G).mp S.2.choose_spec.1).choose,
    ((movesAt_sq_iff G).mp S.2.choose_spec.1).choose_spec.choose)

/-- The representative of `I(θⱼ, h, r)` has history `h` and `j`'s type `θⱼ`. -/
theorem sqInfoRep_infoOf {j : N} {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ}
    (hj : (sqMovers F h)[r]? = some j) (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) :
    (sqInfoRep G ((sqForm G).infoOf hm)).2 = h ∧
      (sqInfoRep G ((sqForm G).infoOf hm)).1 j = θ j := by
  have hspec := ((sqForm G).infoOf hm).2.choose_spec
  have hrep := ((movesAt_sq_iff G).mp hspec.1).choose_spec.choose_spec.choose_spec.choose_spec
  have hmem := (sqForm G).mem_info j _ hspec.1
  rw [hspec.2, hrep.2.2] at hmem
  change _ ∈ (sqForm G).info (sqPos F θ h x r) at hmem
  rw [info_sqPos G hj] at hmem
  obtain ⟨θ', x', -, hθ', e⟩ := hmem
  obtain ⟨e1, e2, -, -⟩ :=
    sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hrep.2.1).le (sq_lt_of_getElem_opt_eq_some hj).le
  refine ⟨e2, ?_⟩
  have e3 : (sqInfoRep G ((sqForm G).infoOf hm)).1 =
      ((movesAt_sq_iff G).mp hspec.1).choose := rfl
  rw [e3, e1]
  exact hθ'

/-- The behavioral strategy of player `j` in the associated game given by the type-indexed
strategies `σⱼ`: at `I(θⱼ, h, r)` player `j` chooses the component `b` with probability
`σⱼ(θⱼ)(h)(b)` (O&R, p. 232). -/
noncomputable def sqProfile (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) :
    (sqForm G).InfoSet j → SqAct Θ X B → ℝ :=
  fun S a => Sum.elim (fun _ => 0) (Sum.elim (fun e => if hk : e.1 = j then
    σ j ((sqInfoRep G S).1 j) (sqInfoRep G S).2 (hk ▸ e.2) else 0) (fun _ => 0)) a

/-- `βⱼ(I(θⱼ, h, r))(⟨k, b⟩) = σⱼ(θⱼ)(h)(b)` if `k = j`, and `0` otherwise. -/
theorem sqProfile_infoOf (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N}
    {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} (hj : (sqMovers F h)[r]? = some j)
    (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) (k : N) (b : B k) :
    sqProfile G σ j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨k, b⟩)) =
      if hk : k = j then σ j (θ j) h (hk ▸ b) else 0 := by
  obtain ⟨h1, h2⟩ := sqInfoRep_infoOf G hj hm
  simp only [sqProfile, Sum.elim_inr, Sum.elim_inl, h1, h2]

/-- `βⱼ(θ, h, r)(⟨j, b⟩) = σⱼ(θⱼ)(h)(b)`. -/
theorem behavAt_sqProfile (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N}
    {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} (hj : (sqMovers F h)[r]? = some j)
    (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) (b : B j) :
    (sqForm G).behavAt (sqProfile G σ j) hm (Sum.inr (Sum.inl ⟨j, b⟩)) = σ j (θ j) h b := by
  unfold ImperfectGameForm.behavAt
  rw [sqProfile_infoOf G σ hj hm]
  simp

omit [DecidableEq N] [∀ i, Fintype (Θ i)] in
/-- A sum over the actions of the associated game of a function vanishing off the components
of player `j`. -/
theorem sum_sqAct [Fintype ((i : N) → Θ i)] [Fintype X] [∀ k, Fintype (B k)]
    (f : SqAct Θ X B → ℝ) (j : N) (h1 : ∀ θ, f (Sum.inl θ) = 0)
    (h2 : ∀ x, f (Sum.inr (Sum.inr x)) = 0)
    (h3 : ∀ k b, k ≠ j → f (Sum.inr (Sum.inl ⟨k, b⟩)) = 0) :
    ∑ a, f a = ∑ b, f (Sum.inr (Sum.inl ⟨j, b⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [h1, h2, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    exact Finset.sum_eq_zero fun b _ => h3 k b hk
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The actions at `I(θⱼ, h, r)` are the components `b ∈ Aⱼ(h)` of `j`. -/
theorem mem_actionsAt_sq {j : N} {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ}
    (hx : h ++ [x] ∈ F.form.H) (hj : (sqMovers F h)[r]? = some j)
    (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) {a : SqAct Θ X B} :
    a ∈ (sqForm G).actionsAt ((sqForm G).infoOf hm).1 ↔
      ∃ b ∈ F.actionSetOf j h, a = Sum.inr (Sum.inl ⟨j, b⟩) := by
  change a ∈ (sqForm G).actionsAt ((sqForm G).info _) ↔ _
  rw [(sqForm G).actionsAt_info hm]
  exact sqPos_append_mem_iff F hx hj

/-- **Claim** (O&R, §12.3, p. 232), strategies. `sqProfile G σ j` is a behavioral strategy of
the associated game iff every `σⱼ(θⱼ)` is a behavioral strategy of `j` in `Γ`. -/
theorem isBehavioral_sqProfile [Fintype X] [∀ k, Fintype (B k)]
    (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) :
    (sqForm G).IsBehavioral j (sqProfile G σ j) ↔ ∀ t, IsBehavStrategy F j (σ j t) := by
  constructor
  · intro hβ t h hn hj
    obtain ⟨θ0⟩ := sq_nonempty_profiles G
    obtain ⟨x, hx⟩ := hn.2
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp ((mem_sqMovers F).mpr hj)
    have hm : MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h x r) :=
      (movesAt_sq_iff G).mpr ⟨_, h, x, r, hx, hr, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hβ ((sqForm G).infoOf hm)
    have hv : ∀ b, sqProfile G σ j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, b⟩)) =
        σ j t h b := by
      intro b
      rw [sqProfile_infoOf G σ hr hm]
      simp
    refine ⟨fun b => by rw [← hv b]; exact h0 _, fun b hb => ?_, ?_⟩
    · rw [← hv b]
      refine h1 _ fun hmem => hb ?_
      obtain ⟨b', hb', e⟩ := (mem_actionsAt_sq G hx hr hm).mp hmem
      have e' : b = b' := by simpa using e
      rw [e']
      exact hb'
    · rw [sum_sqAct _ j (fun _ => rfl) (fun _ => rfl) fun k b hk => by
        rw [sqProfile_infoOf G σ hr hm]; simp [hk]] at h2
      simpa only [hv] using h2
  · intro hσ S
    obtain ⟨l, hm, rfl⟩ := exists_eq_infoOf S
    obtain ⟨θ, h, x, r, hx, hj, rfl⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨h0, h1, h2⟩ := hσ (θ j) h (F.form.isNonterminal_iff.mpr ⟨x, hx⟩)
      ((mem_sqMovers F).mp (List.mem_of_getElem? hj))
    have hv := sqProfile_infoOf G σ hj hm
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with θ' | ⟨k, b⟩ | y
      · exact le_rfl
      · rw [hv]
        split_ifs with hk
        · subst hk
          exact h0 b
        · exact le_rfl
      · exact le_rfl
    · rcases a with θ' | ⟨k, b⟩ | y
      · rfl
      · rw [hv]
        split_ifs with hk
        · subst hk
          refine h1 b fun hb => ha ?_
          exact (mem_actionsAt_sq G hx hj hm).mpr ⟨b, hb, rfl⟩
        · rfl
      · rfl
    · rw [sum_sqAct _ j (fun _ => rfl) (fun _ => rfl) fun k b hk => by rw [hv]; simp [hk]]
      simpa [hv] using h2

open Classical in
/-- **Claim** (O&R, §12.3, p. 232), strategies. Every behavioral strategy of `j` in the
associated game is `sqProfile G σ j` for some type-indexed strategies `σ`. -/
theorem exists_sqProfile [Fintype X] [∀ k, Fintype (B k)] {j : N}
    (β : (sqForm G).InfoSet j → SqAct Θ X B → ℝ) (hβ : (sqForm G).IsBehavioral j β) :
    ∃ σ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G σ j = β := by
  obtain ⟨θ0⟩ := sq_nonempty_profiles G
  have hmk : ∀ (t : Θ j) (h : List X)
      (hh : ∃ x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some j),
      MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h hh.choose hh.choose_spec.choose) :=
    fun t h hh => (movesAt_sq_iff G).mpr ⟨_, h, _, _, hh.choose_spec.choose_spec.1,
      hh.choose_spec.choose_spec.2, rfl⟩
  let σj : Θ j → List X → B j → ℝ := fun t h b =>
    if hh : ∃ x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some j then
      β ((sqForm G).infoOf (hmk t h hh)) (Sum.inr (Sum.inl ⟨j, b⟩)) else 0
  refine ⟨update (fun _ _ _ _ => 0) j σj, ?_⟩
  funext S a
  obtain ⟨l, hm, rfl⟩ := exists_eq_infoOf S
  obtain ⟨θ, h, x, r, hx, hj, rfl⟩ := (movesAt_sq_iff G).mp hm
  have hzero := (hβ ((sqForm G).infoOf hm)).2.1
  rcases a with θ' | ⟨k, b⟩ | y
  · refine (hzero _ fun hmem => ?_).symm
    obtain ⟨b, -, e⟩ := (mem_actionsAt_sq G hx hj hm).mp hmem
    simp at e
  · rw [sqProfile_infoOf G _ hj hm]
    split_ifs with hk
    · subst hk
      have hh : ∃ x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k := ⟨x, r, hx, hj⟩
      simp only [update_self, σj, hh, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      change (sqForm G).info _ = (sqForm G).info _
      refine (sqForm G).info_eq k _ hm _ ?_
      have hr' := hh.choose_spec.choose_spec
      rw [info_sqPos G hj]
      refine ⟨update θ0 k (θ k), hh.choose, hr'.1, update_self .., ?_⟩
      rw [sq_eq_of_getElem_opt_eq (nodup_sqMovers F h) hr'.2 hj]
    · refine (hzero _ fun hmem => hk ?_).symm
      obtain ⟨b', -, e⟩ := (mem_actionsAt_sq G hx hj hm).mp hmem
      exact congrArg Sigma.fst (Sum.inl_injective (Sum.inr_injective e))
  · refine (hzero _ fun hmem => ?_).symm
    obtain ⟨b, -, e⟩ := (mem_actionsAt_sq G hx hj hm).mp hmem
    simp at e

/-- The belief system of the associated game given by the common beliefs `µ` and the profile
`σ`: at a history `sqPos θ h x r` of `I(θᵢ, h, r)`, the product `∏_{j ≠ i} µⱼ(h)(θⱼ)` of the
beliefs about the other players' types times the probabilities `σₖ(θₖ)(h)(xₖ)` of the
components already chosen at `h` (what consistency forces inside the block of moves at `h`).
Read from the history: the type profile `sqHead l`, the history `sqX l` of `Γ` and the chosen
components `sqTrail l`. -/
noncomputable def sqBelief (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) (i : N) (_S : (sqForm G).InfoSet i)
    (l : List (SqAct Θ X B)) : ℝ :=
  match sqHead l with
  | some θ => (∏ j ∈ Finset.univ.erase i, μ j (sqX l) (θ j)) *
      ((sqTrail l).map fun e => σ e.1 (θ e.1) (sqX l) e.2).prod
  | none => 0

theorem sqBelief_sqHist_append (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    (h : List X) (cs : List ((k : N) × B k)) :
    sqBelief G σ μ i S (sqHist F θ h ++ cs.map fun e => Sum.inr (Sum.inl e)) =
      (∏ j ∈ Finset.univ.erase i, μ j h (θ j)) *
        (cs.map fun e => σ e.1 (θ e.1) h e.2).prod := by
  unfold sqBelief
  rw [sqHead_sqHist_append]
  simp only
  rw [sqX_append, sqX_sqHist, sqX_map_comp, List.append_nil, sqTrail_append_map_comp,
    sqTrail_sqHist, List.nil_append]

/-- `µ(I(θᵢ, h, r))(sqPos θ' h x' r) = ∏_{j ≠ i} µⱼ(h)(θ'ⱼ) · ∏_{s < r} σₖₛ(θ'ₖₛ)(h)(x'ₖₛ)`. -/
theorem sqBelief_sqPos (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    (h : List X) (x : X) (r : ℕ) :
    sqBelief G σ μ i S (sqPos F θ h x r) = (∏ j ∈ Finset.univ.erase i, μ j h (θ j)) *
      (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod := by
  rw [sqPos, sqBlock, ← List.map_take, sqBelief_sqHist_append, sqComps, ← List.map_take,
    List.map_map]
  rfl

theorem sqBelief_sqPos_append (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    (h : List X) (x : X) (r : ℕ) (k : N) (b : B k) :
    sqBelief G σ μ i S (sqPos F θ h x r ++ [Sum.inr (Sum.inl ⟨k, b⟩)]) =
      sqBelief G σ μ i S (sqPos F θ h x r) * σ k (θ k) h b := by
  have e : sqPos F θ h x r ++ [Sum.inr (Sum.inl ⟨k, b⟩)] = sqHist F θ h ++
      (((sqComps F h x).take r ++ ([⟨k, b⟩] : List ((j : N) × B j))).map
        fun e => Sum.inr (Sum.inl e)) := by
    rw [sqPos, sqBlock, ← List.map_take, List.append_assoc, List.map_append]
    rfl
  rw [e, sqPos, sqBlock, ← List.map_take, sqBelief_sqHist_append, sqBelief_sqHist_append,
    List.map_append, List.prod_append]
  simp [mul_assoc]

open Classical in
/-- The histories `sqPos θ' h x' r` (`(h, x') ∈ H`) whose type profile satisfies `p`, as a
finite set (a layer of the block of moves at `h`). -/
noncomputable def sqLayer (hfin : F.form.H.Finite) (p : ((j : N) → Θ j) → Prop) (h : List X)
    (r : ℕ) : Finset (List (SqAct Θ X B)) :=
  (sq_finite G hfin).toFinset.filter fun l =>
    ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ p θ' ∧ l = sqPos F θ' h x' r

theorem mem_sqLayer (hfin : F.form.H.Finite) {p : ((j : N) → Θ j) → Prop} {h : List X}
    {r : ℕ} (hr : r ≤ (sqMovers F h).length) {l : List (SqAct Θ X B)} :
    l ∈ sqLayer G hfin p h r ↔ ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ p θ' ∧ l = sqPos F θ' h x' r := by
  classical
  simp only [sqLayer, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun hl => hl.2, fun hl => ⟨?_, hl⟩⟩
  obtain ⟨θ', x', hx', -, rfl⟩ := hl
  exact sqPos_mem F hx' hr

open Classical in
theorem sqLayer_zero (hfin : F.form.H.Finite) (p : ((j : N) → Θ j) → Prop) {h : List X}
    {x : X} (hx : h ++ [x] ∈ F.form.H) :
    sqLayer G hfin p h 0 = (Finset.univ.filter p).image fun θ' => sqHist F θ' h := by
  ext l
  rw [mem_sqLayer G hfin (Nat.zero_le _), Finset.mem_image]
  constructor
  · rintro ⟨θ', x', -, hp, rfl⟩
    exact ⟨θ', by simpa using hp, (sqPos_zero F θ' h x').symm⟩
  · rintro ⟨θ', hp, rfl⟩
    exact ⟨θ', x, hx, by simpa using hp, (sqPos_zero F θ' h x).symm⟩

open Classical in
theorem sqLayer_succ [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (p : ((j : N) → Θ j) → Prop) {h : List X} {r : ℕ}
    {k : N} (hk : (sqMovers F h)[r]? = some k) :
    sqLayer G hfin p h (r + 1) = (sqLayer G hfin p h r ×ˢ
      Finset.univ.filter fun b => b ∈ F.actionSetOf k h).image
        fun q => q.1 ++ [Sum.inr (Sum.inl ⟨k, q.2⟩)] := by
  have hr := sq_lt_of_getElem_opt_eq_some hk
  ext l
  rw [mem_sqLayer G hfin hr, Finset.mem_image]
  constructor
  · rintro ⟨θ', x', hx', hp, rfl⟩
    refine ⟨(sqPos F θ' h x' r, F.comp k x'), ?_, (sqPos_succ F θ' x' hk).symm⟩
    rw [Finset.mem_product, mem_sqLayer G hfin hr.le, Finset.mem_filter]
    exact ⟨⟨θ', x', hx', hp, rfl⟩, Finset.mem_univ _, x', hx', rfl⟩
  · rintro ⟨⟨l', b⟩, hq, rfl⟩
    rw [Finset.mem_product, mem_sqLayer G hfin hr.le, Finset.mem_filter] at hq
    obtain ⟨⟨θ', x', hx', hp, rfl⟩, -, z, hz, rfl⟩ := hq
    obtain ⟨y, hy, hag, hyk⟩ := exists_comp_agree F hx' hz hk
    refine ⟨θ', y, hy, hp, ?_⟩
    change sqPos F θ' h x' r ++ [Sum.inr (Sum.inl ⟨k, F.comp k z⟩)] = _
    rw [sqPos_congr F θ' hag, ← hyk, ← sqPos_succ F θ' y hk]

omit [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)] in
open Classical in
/-- A behavioral strategy sums to one over `Aₖ(h)`. -/
theorem sum_actionSetOf_behav [∀ k, Fintype (B k)] {k : N} {s : List X → B k → ℝ}
    (hs : IsBehavStrategy F k s) {h : List X} (hn : F.form.IsNonterminal h)
    (hk : k ∈ F.players h) :
    ∑ b ∈ Finset.univ.filter (fun b => b ∈ F.actionSetOf k h), s h b = 1 := by
  classical
  obtain ⟨-, h1, h2⟩ := hs h hn hk
  rw [Finset.sum_filter, ← h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rfl
  · exact (h1 b hb).symm

open Classical in
/-- Summing the beliefs over a layer: `∑ = ∑_{θ' : p θ'} ∏_{j ≠ i} µⱼ(h)(θ'ⱼ)` when the `σ`s
are behavioral strategies (the components' probabilities sum to one). -/
theorem sum_sqLayer [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (σ : (k : N) → Θ k → List X → B k → ℝ) (hσ : ∀ k t, IsBehavStrategy F k (σ k t))
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i)
    (p : ((j : N) → Θ j) → Prop) {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) :
    ∀ r ≤ (sqMovers F h).length, ∑ l ∈ sqLayer G hfin p h r, sqBelief G σ μ i S l =
      ∑ θ' ∈ Finset.univ.filter p, ∏ j ∈ Finset.univ.erase i, μ j h (θ' j) := by
  have hn : F.form.IsNonterminal h := F.form.isNonterminal_iff.mpr ⟨x, hx⟩
  intro r hr
  induction r with
  | zero =>
    rw [sqLayer_zero G hfin p hx, Finset.sum_image fun θ₁ _ θ₂ _ e => ((sqHist_inj F).mp e).1]
    refine Finset.sum_congr rfl fun θ' _ => ?_
    have e := sqBelief_sqHist_append G σ μ S θ' h []
    simpa using e
  | succ r ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[r]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hinj : ∀ q₁ ∈ sqLayer G hfin p h r ×ˢ
        Finset.univ.filter (fun b => b ∈ F.actionSetOf k h),
        ∀ q₂ ∈ sqLayer G hfin p h r ×ˢ Finset.univ.filter (fun b => b ∈ F.actionSetOf k h),
        (q₁.1 ++ [(Sum.inr (Sum.inl ⟨k, q₁.2⟩) : SqAct Θ X B)] =
          q₂.1 ++ [Sum.inr (Sum.inl ⟨k, q₂.2⟩)]) → q₁ = q₂ := by
      intro q₁ _ q₂ _ e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      exact Prod.ext e1 (by simpa using e2)
    rw [sqLayer_succ G hfin p hk, Finset.sum_image hinj, Finset.sum_product, ← ih (by omega)]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨θ', x', -, -, rfl⟩ := (mem_sqLayer G hfin (by omega)).mp hl
    simp only [sqBelief_sqPos_append]
    rw [← Finset.mul_sum, sum_actionSetOf_behav (hσ k (θ' k)) hn
      ((mem_sqMovers F).mp (List.mem_of_getElem? hk)), mul_one]

open Classical in
/-- The histories of `I(θᵢ, h, r)` form the layer of the type profiles `θ'` with `θ'ᵢ = θᵢ`. -/
theorem infoFinset_sq (hfin : F.form.H.Finite) {i : N} {θ : (j : N) → Θ j} {h : List X}
    {x : X} {r : ℕ} (hi : (sqMovers F h)[r]? = some i)
    (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1 =
      sqLayer G hfin (fun θ' => θ' i = θ i) h r := by
  ext l
  rw [mem_infoFinset (hfin := sq_finite G hfin) ((sqForm G).infoOf hm),
    mem_sqLayer G hfin (sq_lt_of_getElem_opt_eq_some hi).le]
  change l ∈ (sqForm G).info _ ↔ _
  rw [info_sqPos G hi]
  rfl

/-- **Claim** (O&R, §12.3, p. 232), beliefs. The common beliefs `µⱼ(h)` (probability measures
at the nonterminal histories) and behavioral strategies `σ` give the belief system
`sqBelief G σ µ` of the associated game (Definition 222.1). -/
theorem isBeliefs_sqBelief [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (σ : (k : N) → Θ k → List X → B k → ℝ) (hσ : ∀ k t, IsBehavStrategy F k (σ k t))
    (μ : (k : N) → List X → Θ k → ℝ)
    (hμ : ∀ j h, F.form.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) :
    IsBeliefs (sqForm G) (sq_finite G hfin) (sqBelief G σ μ) := by
  classical
  intro i S
  obtain ⟨l, hm, rfl⟩ := exists_eq_infoOf S
  obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
  have hn : F.form.IsNonterminal h := F.form.isNonterminal_iff.mpr ⟨x, hx⟩
  refine ⟨fun l hl => ?_, ?_⟩
  · change l ∈ (sqForm G).info _ at hl
    rw [info_sqPos G hi] at hl
    obtain ⟨θ', x', -, -, rfl⟩ := hl
    rw [sqBelief_sqPos]
    refine mul_nonneg (Finset.prod_nonneg fun j _ => (hμ j h hn).1 _) (List.prod_nonneg ?_)
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact (hσ k (θ' k) h hn ((mem_sqMovers F).mp (List.mem_of_mem_take hk))).1 _
  · rw [infoFinset_sq G hfin hi hm, sum_sqLayer G hfin σ hσ μ _ _ hx r
      (sq_lt_of_getElem_opt_eq_some hi).le, Finset.sum_filter, sum_ite_prod_erase (fun j => μ j h) i
      (θ i)]
    exact Finset.prod_eq_one fun j _ => (hμ j h hn).2

open Classical in
/-- **Claim** (O&R, §12.3, p. 232), beliefs. Summing `sqBelief G σ µ` over the histories of
`I(θᵢ, h, r)` with the type profile `θ'` (`θ'ᵢ = θᵢ`) gives the book's belief
`∏_{j ≠ i} µⱼ(h)(θ'ⱼ)` about the other players' types, when the `σ`s are behavioral. -/
theorem sum_sqBelief_type [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (σ : (k : N) → Θ k → List X → B k → ℝ) (hσ : ∀ k t, IsBehavStrategy F k (σ k t))
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ θ' : (j : N) → Θ j} {h : List X} {x : X}
    {r : ℕ} (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[r]? = some i)
    (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) (hθ' : θ' i = θ i) :
    ∑ l ∈ (infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1).filter
        (fun l => sqHead l = some θ'), sqBelief G σ μ i ((sqForm G).infoOf hm) l =
      ∏ j ∈ Finset.univ.erase i, μ j h (θ' j) := by
  have e : (infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1).filter
      (fun l => sqHead l = some θ') = sqLayer G hfin (fun θ'' => θ'' = θ') h r := by
    rw [infoFinset_sq G hfin hi hm]
    ext l
    rw [Finset.mem_filter, mem_sqLayer G hfin (sq_lt_of_getElem_opt_eq_some hi).le,
      mem_sqLayer G hfin (sq_lt_of_getElem_opt_eq_some hi).le]
    constructor
    · rintro ⟨⟨θ'', x', hx', -, rfl⟩, hh⟩
      rw [sqPos, sqHead_sqHist_append] at hh
      exact ⟨θ'', x', hx', Option.some_injective _ hh, rfl⟩
    · rintro ⟨θ'', x', hx', rfl, rfl⟩
      exact ⟨⟨θ'', x', hx', hθ', rfl⟩, sqHead_sqHist_append F θ'' h _⟩
  rw [e, sum_sqLayer G hfin σ hσ μ _ _ hx r (sq_lt_of_getElem_opt_eq_some hi).le]
  rw [Finset.sum_filter, Finset.sum_eq_single θ']
  · split_ifs with hc
    · rfl
    · exact absurd rfl hc
  · intro b _ hne
    split_ifs with hc
    · exact absurd hc hne
    · rfl
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- **Claim** (O&R, §12.3, p. 232). A candidate `((σᵢ), (µᵢ))` for an equilibrium "is closely
related to an assessment" of the associated game with simultaneous moves: `sqProfile G σ j`
(`j` chooses his component with probability `σⱼ(θⱼ)(h)`) is a behavioral strategy iff every
`σⱼ(θⱼ)` is one; every behavioral strategy of the associated game arises so; and the common
beliefs together with behavioral `σ` give the belief system `sqBelief G σ µ`, whose total weight
on the histories of `I(θᵢ, h, r)` with type profile `θ'` is `∏_{j ≠ i} µⱼ(h)(θ'ⱼ)`. -/
theorem claim_12_3_c_general [Fintype X] [∀ k, Fintype (B k)] (hfin : F.form.H.Finite) :
    (∀ (σ : (k : N) → Θ k → List X → B k → ℝ) j,
      (sqForm G).IsBehavioral j (sqProfile G σ j) ↔ ∀ t, IsBehavStrategy F j (σ j t)) ∧
    (∀ j (β : (sqForm G).InfoSet j → SqAct Θ X B → ℝ), (sqForm G).IsBehavioral j β →
      ∃ σ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G σ j = β) ∧
    (∀ (σ : (k : N) → Θ k → List X → B k → ℝ), (∀ k t, IsBehavStrategy F k (σ k t)) →
      ∀ μ : (k : N) → List X → Θ k → ℝ,
      (∀ j h, F.form.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) →
        IsBeliefs (sqForm G) (sq_finite G hfin) (sqBelief G σ μ)) ∧
    ∀ (σ : (k : N) → Θ k → List X → B k → ℝ) (μ : (k : N) → List X → Θ k → ℝ) i
      (S : (sqForm G).InfoSet i) θ h x r, sqBelief G σ μ i S (sqPos F θ h x r) =
        (∏ j ∈ Finset.univ.erase i, μ j h (θ j)) *
          (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod :=
  ⟨isBehavioral_sqProfile G, fun _ β hβ => exists_sqProfile G β hβ,
    fun σ hσ μ hμ => isBeliefs_sqBelief G hfin σ hσ μ hμ,
    fun σ μ _ S θ h x r => sqBelief_sqPos G σ μ S θ h x r⟩

end OR.PerfectBayesian
