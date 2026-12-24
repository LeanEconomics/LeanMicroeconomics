/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.EnglishStrategies
import KrishnaInterdependentValues.SealedBidGames

/-!
# The English auction with interdependent values: equilibrium

Krishna, *Auction Theory*, §6.3 (pp. 91-94), Proposition 6.2.

* `rivalExit_englishBid`: if the others follow (6.4)-(6.5), a bidder who stays in throughout gets
  the object at the price `u(y₁, y₁, y₂, ..., y_{N-1})`.
* `englishOutcome_englishBid`: if all bidders follow (6.4)-(6.5), the bidder with the highest signal
  wins and pays this price.
* `proposition_6_2_noRegret`: at every profile of signals, no strategy of a bidder, whatever its use
  of the observed exits, does better than (6.4)-(6.5), even if all signals were known.
* `proposition_6_2`: so the strategies form an ex post equilibrium for *every* joint distribution of
  the signals on `[0, ω]^N`. Affiliation and symmetry of the distribution are not needed.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Whatever a bidder does, his profit in the English auction is at most `max(v - p, 0)`, where `p`
is the price at which his last rival drops out if he stays in. -/
theorem englishPayoff_le {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → EnglishStrategy ι)
    (i : ι) (v : ℝ) : englishPayoff σ i v ≤ max (v - rivalExit σ i) 0 := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  have h := english_price σ (Fintype.card ι) hi (by rw [active_englishStart, Finset.card_univ])
  have hw := englishRun_mem_Icc σ (Fintype.card ι) (englishStart ι) i
  unfold englishPayoff englishOutcome
  rcases h with h | h
  · rw [h, zero_mul]; exact le_max_right _ _
  · rw [h]
    change _ * (v - rivalExit σ i) ≤ _
    rcases le_total (v - rivalExit σ i) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hw.1 h0).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h0 hw.2).trans (le_max_left _ _)

theorem rivalExit_update {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → EnglishStrategy ι)
    (i : ι) (τ : EnglishStrategy ι) : rivalExit (Function.update σ i τ) i = rivalExit σ i :=
  rivalExitRun_update σ i τ _ _

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {x : Fin (k + 2) → ℝ}

theorem mem_active_erase {s : ClockState (Fin (k + 2))} {i m : Fin (k + 2)} :
    m ∈ (active s).erase i ↔ s.exit m = none ∧ m ∉ ({i} : Finset (Fin (k + 2))) := by
  rw [Finset.mem_erase, mem_active, Finset.mem_singleton, and_comm]

theorem cutProfile_highestRival (i : Fin (k + 2)) :
    cutProfile {i} x (highestRival x i) = Function.update x i (highestRival x i) := by
  funext m
  by_cases h : m = i
  · subst h; simp [cutProfile]
  · rw [Function.update_of_ne h]
    simp only [cutProfile, Finset.mem_singleton, h, ↓reduceIte]
    exact min_eq_left (le_highestRival x h)

theorem rivalExitRun_onPath (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))} {i : Fin (k + 2)}
    (hσ : ∀ m, m ≠ i → σ m = M.englishBid m (x m)) (n : ℕ) {s : ClockState (Fin (k + 2))}
    (hs : M.OnPath {i} x s) (hn : ((active s).erase i).card ≤ n) :
    rivalExitRun σ i n s = M.val i (Function.update x i (highestRival x i)) := by
  have hσ' : ∀ m, m ∉ ({i} : Finset (Fin (k + 2))) → σ m = M.englishBid m (x m) := fun m hm =>
    hσ m fun h => hm (Finset.mem_singleton.2 h)
  -- the price after all rivals have left
  have hend : (active s).erase i = ∅ →
      s.price = M.val i (Function.update x i (highestRival x i)) := by
    intro he
    have hall : ∀ m, m ≠ i → s.exit m ≠ none := fun m hm h => by
      have : m ∈ (active s).erase i :=
        mem_active_erase.2 ⟨h, fun h' => hm (Finset.mem_singleton.1 h')⟩
      rw [he] at this
      exact Finset.notMem_empty m this
    obtain ⟨m, hm⟩ := exists_ne i
    obtain ⟨l, hl, hmax⟩ := hs.last m (hall m hm)
    have hli : l ≠ i := fun h => by
      rw [h, hs.free i (Finset.mem_singleton_self i)] at hl
      exact absurd hl.symm (Option.some_ne_none _)
    have hy : highestRival x i = x l := le_antisymm
      ((highestRival_le_iff x i _).2 fun j hj => hmax j (hall j hj)) (le_highestRival x hli)
    rw [hs.exited l _ hl, ← cutProfile_highestRival, hy]
    exact M.val_eq_of_eq (by
      rw [cutProfile_self l le_rfl]
      simp [cutProfile])
  induction n generalizing s with
  | zero =>
    exact hend (Finset.card_eq_zero.1 (by omega))
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · rw [rivalExitRun_of_empty σ i _ hr]; exact hend hr
    · have hne := Finset.nonempty_iff_ne_empty.2 hr
      rw [rivalExitRun]
      simp only [hr, ↓reduceIte]
      obtain ⟨l₀, hl₀, -, -, -, hiff, hs'⟩ := hs.step hu hx hσ' (fun m => mem_active_erase) hne
      have hcard : ((active (exitAt σ s ((active s).erase i)
          (lowestExit σ s ((active s).erase i)))).erase i).card < ((active s).erase i).card := by
        refine Finset.card_lt_card ⟨Finset.erase_subset_erase i fun j hj =>
          (mem_active_exitAt.1 hj).1, fun h => ?_⟩
        exact (mem_active_exitAt.1 (Finset.mem_of_mem_erase (h hl₀))).2
          ⟨hl₀, (hiff l₀ hl₀).2 rfl⟩
      refine ih hs' (by omega) fun he => ?_
      have hall : ∀ m, m ≠ i → (exitAt σ s ((active s).erase i)
          (lowestExit σ s ((active s).erase i))).exit m ≠ none := fun m hm h => by
        have := (mem_active_erase (i := i)).2 ⟨h, fun h' => hm (Finset.mem_singleton.1 h')⟩
        rw [he] at this
        exact Finset.notMem_empty m this
      obtain ⟨m, hm⟩ := exists_ne i
      obtain ⟨l, hl, hmax⟩ := hs'.last m (hall m hm)
      have hli : l ≠ i := fun h => by
        rw [h, hs'.free i (Finset.mem_singleton_self i)] at hl
        exact absurd hl.symm (Option.some_ne_none _)
      have hy : highestRival x i = x l := le_antisymm
        ((highestRival_le_iff x i _).2 fun j hj => hmax j (hall j hj)) (le_highestRival x hli)
      rw [hs'.exited l _ hl, ← cutProfile_highestRival, hy]
      exact M.val_eq_of_eq (by
        rw [cutProfile_self l le_rfl]
        simp [cutProfile])

/-- **The price in the English auction** (Krishna, p. 93): if the others follow (6.4)-(6.5), a
bidder who stays in throughout gets the object at the price `u(y₁, y₁, y₂, ..., y_{N-1})`, that is,
at his value if his own signal were `y₁`, the highest signal of the others. He cannot affect this
price. -/
theorem rivalExit_englishBid (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))} {i : Fin (k + 2)}
    (hσ : ∀ m, m ≠ i → σ m = M.englishBid m (x m)) :
    rivalExit σ i = M.val i (Function.update x i (highestRival x i)) :=
  rivalExitRun_onPath hu hx hσ _ (onPath_start _ hx) ((Finset.card_erase_le).trans
    (by rw [active_englishStart, Finset.card_univ]))

theorem englishRun_wins (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))}
    (hσ : ∀ m, σ m = M.englishBid m (x m)) {i : Fin (k + 2)} (hi : ∀ m, m ≠ i → x m < x i) (n : ℕ)
    {s : ClockState (Fin (k + 2))} (hs : M.OnPath {i} x s) (hn : (active s).card ≤ n) :
    (englishRun σ n s).1 i = 1 := by
  have hia : ∀ {s : ClockState (Fin (k + 2))}, M.OnPath {i} x s → i ∈ active s := fun hs =>
    mem_active.2 (hs.free i (Finset.mem_singleton_self i))
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 ⟨i, hia hs⟩) (by omega)
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · have hcard : (active s).card ≤ 1 := by
        have := Finset.card_erase_of_mem (hia hs)
        rw [hr, Finset.card_empty] at this
        omega
      exact (englishRun_of_card_le_one σ n hcard).1 i (hia hs)
    · have hne := Finset.nonempty_iff_ne_empty.2 hr
      obtain ⟨l₀, hl₀, hmin, hθ1, hlow, hiff, hs'⟩ :=
        hs.step hu hx (fun m _ => hσ m) (fun m => mem_active_erase) hne
      have hl₀i := hi l₀ (Finset.ne_of_mem_erase hl₀)
      have hxc := mem_cube.1 hx
      have hb := (hs.bid hu hx (hxc l₀) (hxc i) hθ1 (fun m hm hmD =>
        hmin m (mem_active_erase.2 ⟨hm, hmD⟩)) (hs.free i (Finset.mem_singleton_self i))).2 hl₀i
      have hlt : lowestExit σ s ((active s).erase i) < planned σ s i := by
        rw [hlow, M.val_eq_of_eq (l := l₀) (m := i)
          (by rw [cutProfile_self l₀ le_rfl, cutProfile_self i hl₀i.le])]
        unfold planned
        rw [hσ i]
        exact hb.trans_le (le_max_right _ _)
      rcases english_round σ n (hia hs) hr with ⟨-, heq⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [heq]
        refine ih hs' ?_
        have := card_active_exitAt_lt (σ := σ) (Finset.erase_subset i (active s)) hne
        omega
      · exact absurd h hlt.ne'
      · exact absurd h (not_le.2 hlt)

theorem englishRun_loses (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))}
    (hσ : ∀ m, σ m = M.englishBid m (x m)) {i j : Fin (k + 2)} (hij : x i < x j) (n : ℕ)
    {s : ClockState (Fin (k + 2))} (hs : M.OnPath ∅ x s) : (englishRun σ n s).1 i = 0 := by
  induction n generalizing s with
  | zero => simp [englishRun]
  | succ n ih =>
    by_cases hi : i ∈ active s
    · have hj : j ∈ active s := by
        by_contra hj
        have := hs.order j i (fun h => hj (mem_active.2 h)) (mem_active.1 hi) (Finset.notMem_empty
            i)
        exact lt_asymm this hij
      have hne : i ≠ j := fun h => absurd hij (by rw [h]; exact lt_irrefl _)
      have hcard : 1 < (active s).card := Finset.one_lt_card.2 ⟨i, hi, j, hj, hne⟩
      obtain ⟨l₀, -, -, -, -, hiff, hs'⟩ := hs.step hu hx (fun m _ => hσ m)
        (T := active s) (fun m => by simp [mem_active]) ⟨i, hi⟩
      rw [englishRun_of_some_stay n hcard fun h => hij.ne
        (((hiff i hi).1 (h i hi)).trans ((hiff j hj).1 (h j hj)).symm)]
      exact ih hs'
    · exact englishRun_of_not_active σ _ s hi

/-- The strategies (6.4)-(6.5) of all bidders at the signals `x`. -/
noncomputable def englishProfile (M : SymmetricModel k) (x : Fin (k + 2) → ℝ) :
    Fin (k + 2) → EnglishStrategy (Fin (k + 2)) := fun m => M.englishBid m (x m)

/-- **The outcome of the English auction** (Krishna, p. 93): a bidder whose signal is higher than
the others' gets the object for sure and pays `u(y₁, y₁, y₂, ..., y_{N-1})`; a bidder with a signal
below the highest one does not get it. Whoever has a positive chance to win pays this price. -/
theorem englishOutcome_englishBid (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    (i : Fin (k + 2)) :
    (highestRival x i < x i → (englishOutcome (M.englishProfile x)).1 i = 1) ∧
      (x i < highestRival x i → (englishOutcome (M.englishProfile x)).1 i = 0) ∧
      ((englishOutcome (M.englishProfile x)).1 i ≠ 0 → (englishOutcome (M.englishProfile x)).2 =
        M.val i (Function.update x i (highestRival x i))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact englishRun_wins hu hx (fun _ => rfl) ((highestRival_lt_iff x i _).1 h) _
      (onPath_start _ hx) (by rw [active_englishStart, Finset.card_univ])
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq x i
    exact englishRun_loses hu hx (fun _ => rfl) (hj ▸ h) _ (onPath_start _ hx)
  · have hi : i ∈ active (englishStart (Fin (k + 2))) := by
      rw [active_englishStart]; exact Finset.mem_univ i
    have := (english_price (M.englishProfile x) (Fintype.card (Fin (k + 2))) hi
      (by rw [active_englishStart, Finset.card_univ])).resolve_left h
    exact this.trans (rivalExit_englishBid hu hx fun _ _ => rfl)

/-- The equilibrium payoff in the English auction is `max(v_i(x) - p, 0)`, where `p` is the price at
which the last rival drops out. -/
theorem englishPayoff_englishBid (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    (i : Fin (k + 2)) : englishPayoff (M.englishProfile x) i (M.val i x) =
      max (M.val i x - M.val i (Function.update x i (highestRival x i))) 0 := by
  obtain ⟨h1, h2, h3⟩ := englishOutcome_englishBid hu hx i
  have hy := highestRival_mem hx i
  have hxi := mem_cube.1 hx i
  have e : ∀ t, ownFirst i (Function.update x i t) = Fin.cons t (i.removeNth x) := fun t => by
    unfold ownFirst
    rw [Function.update_self, Fin.removeNth_update]
  have hself : ownFirst i x = Fin.cons (x i) (i.removeNth x) := rfl
  have hmem : ∀ t ∈ closedSupport M.ω,
      (Fin.cons t (i.removeNth x) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := fun t ht =>
    cons_mem_cube.2 ⟨ht, mem_cube.2 fun j => mem_cube.1 hx _⟩
  unfold englishPayoff
  rcases lt_trichotomy (highestRival x i) (x i) with h | h | h
  · rw [h1 h, h3 (by rw [h1 h]; exact one_ne_zero), one_mul]
    refine (max_eq_left (sub_nonneg.2 ?_)).symm
    unfold val
    rw [e, hself]
    exact M.u_mono (hmem _ hy) (hmem _ hxi) (Fin.cons_le_cons.2 ⟨h.le, le_rfl⟩)
  · rw [h, Function.update_eq_self, sub_self, max_self]
    by_cases h0 : (englishOutcome (M.englishProfile x)).1 i = 0
    · rw [h0, zero_mul]
    · rw [h3 h0, h, Function.update_eq_self, sub_self, mul_zero]
  · rw [h2 h, zero_mul]
    refine (max_eq_right (sub_nonpos.2 ?_)).symm
    unfold val
    rw [e, hself]
    exact M.u_mono (hmem _ hxi) (hmem _ hy) (Fin.cons_le_cons.2 ⟨h.le, le_rfl⟩)

/-- **Proposition 6.2, the no-regret property** (Krishna, p. 93): at every profile of signals in
`[0, ω]^N`, when the others follow (6.4)-(6.5), no strategy `τ` gives bidder `i` a higher payoff
than (6.4)-(6.5). This holds even if he knows all signals. -/
theorem proposition_6_2_noRegret (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    (i : Fin (k + 2)) (τ : EnglishStrategy (Fin (k + 2))) :
    englishPayoff (Function.update (M.englishProfile x) i τ) i (M.val i x) ≤
      englishPayoff (M.englishProfile x) i (M.val i x) := by
  refine (englishPayoff_le _ i _).trans (le_of_eq ?_)
  rw [englishPayoff_englishBid hu hx i, rivalExit_update,
    rivalExit_englishBid hu hx (σ := M.englishProfile x) fun _ _ => rfl]

/-- **The English auction with interdependent values** as a game of incomplete information. The
signals lie in `[0, ω]` and have the joint distribution and conditional distributions `S`, which can
be arbitrary; strategies map signals to history-dependent exit plans. -/
noncomputable def englishAuction (M : SymmetricModel k)
    (S : SignalStructure fun _ : Fin (k + 2) => closedSupport M.ω) :
    IncompleteGame (fun _ : Fin (k + 2) => EnglishStrategy (Fin (k + 2)))
      (fun _ : Fin (k + 2) => closedSupport M.ω) where
  signals := S
  payoff i σ x := englishPayoff σ i (M.val i fun j => (x j : ℝ))

/-- The equilibrium strategies (6.4)-(6.5) as strategies of the game. -/
noncomputable def englishStrategies (M : SymmetricModel k) :
    Fin (k + 2) → closedSupport M.ω → EnglishStrategy (Fin (k + 2)) := fun i x => M.englishBid i x

theorem coe_mem_cube {ω : EReal} {n : ℕ} (x : Fin n → closedSupport ω) :
    (fun j => (x j : ℝ)) ∈ cube n ω := mem_cube.2 fun j => (x j).2

/-- **Proposition 6.2** (Krishna, p. 93), in the strong form stated after its proof: the strategies
(6.4)-(6.5) form an ex post equilibrium of the English auction, whatever the joint distribution of
the signals. So they are a Bayesian-Nash equilibrium against all history-dependent strategies, and
nobody regrets his play when the signals become known. The values are only required to have finite
conditional expectations given each signal. -/
theorem proposition_6_2 (hu : M.StrictTogether)
    (S : SignalStructure fun _ : Fin (k + 2) => closedSupport M.ω)
    (hS : ∀ i t, Integrable (fun x : Fin (k + 2) → closedSupport M.ω => M.val i fun j => (x j : ℝ))
      (S.post i t)) :
    (M.englishAuction S).IsExPost M.englishStrategies := by
  have hreg : (M.englishAuction S).NoRegret M.englishStrategies := fun i x τ =>
    proposition_6_2_noRegret hu (coe_mem_cube x) i τ
  refine ⟨fun i t τ => ?_, hreg⟩
  have hc : Measurable fun x : Fin (k + 2) → closedSupport M.ω => fun j => (x j : ℝ) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  have hval : Measurable (M.val i) := M.u_meas.comp (measurable_ownFirst i)
  have hr : Measurable fun x : Fin (k + 2) → ℝ =>
      M.val i (Function.update x i (highestRival x i)) := by
    refine hval.comp (measurable_pi_iff.2 fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      simp only [highestRival_eq_orderStat]
      exact (measurable_orderStat 1).comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)
    · simp only [Function.update_of_ne hj]
      exact measurable_pi_apply j
  have hpay : ∀ x : Fin (k + 2) → closedSupport M.ω, (M.englishAuction S).payoff i
      (playAt M.englishStrategies x) x = max (M.val i (fun j => (x j : ℝ)) -
        M.val i (Function.update (fun j => (x j : ℝ)) i (highestRival (fun j => (x j : ℝ)) i))) 0 :=
    fun x => englishPayoff_englishBid hu (coe_mem_cube x) i
  have hself := (M.englishAuction S).interim_self M.englishStrategies i t
  rw [hself]
  by_cases hint : Integrable ((M.englishAuction S).devPayoff M.englishStrategies i τ)
      ((M.englishAuction S).post i t)
  · refine integral_mono_ae hint ?_ (.of_forall fun x => hreg i x τ)
    refine (hS i t).mono ?_ (.of_forall fun x => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have : (fun x => (M.englishAuction S).payoff i (playAt M.englishStrategies x) x) =
          fun x => max (M.val i (fun j => (x j : ℝ)) - M.val i
            (Function.update (fun j => (x j : ℝ)) i (highestRival (fun j => (x j : ℝ)) i))) 0 :=
        funext hpay
      rw [this]
      exact ((hval.comp hc).sub (hr.comp hc)).max measurable_const
    · rw [hpay]
      have h1 : 0 ≤ M.val i fun j => (x j : ℝ) :=
        M.u_nonneg ((ownFirst_mem_cube i).2 (coe_mem_cube x))
      have h2 : 0 ≤ M.val i (Function.update (fun j => (x j : ℝ)) i
          (highestRival (fun j => (x j : ℝ)) i)) := by
        refine M.u_nonneg ((ownFirst_mem_cube i).2 (mem_cube.2 fun j => ?_))
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact highestRival_mem (coe_mem_cube x) j
        · rw [Function.update_of_ne hj]; exact (x j).2
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg h1]
      exact max_le (sub_le_self _ h2) h1
  · rw [IncompleteGame.interim, integral_undef hint]
    refine integral_nonneg fun x => ?_
    simp only [hpay]
    exact le_max_right _ _

/-- The English auction with the signals of the symmetric model. -/
noncomputable def englishModel (M : SymmetricModel k) :
    IncompleteGame (fun _ : Fin (k + 2) => EnglishStrategy (Fin (k + 2)))
      (fun _ : Fin (k + 2) => ℝ) where
  signals := M.signals
  payoff i σ x := englishPayoff σ i (M.val i x)

/-- **Proposition 6.2 for the signals of the symmetric model** (Krishna, p. 93): (6.4)-(6.5) is a
Bayesian-Nash equilibrium of the English auction. For every type the strategy is optimal against all
history-dependent strategies. No regularity of the densities is needed. -/
theorem proposition_6_2_model (hu : M.StrictTogether) :
    M.englishModel.IsBNEOn (fun _ => M.types) M.englishBid := by
  intro i t ht τ
  have hval : Measurable (M.val i) := M.u_meas.comp (measurable_ownFirst i)
  have hr : Measurable fun x : Fin (k + 2) → ℝ =>
      M.val i (Function.update x i (highestRival x i)) := by
    refine hval.comp (measurable_pi_iff.2 fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      simp only [highestRival_eq_orderStat]
      exact (measurable_orderStat 1).comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)
    · simp only [Function.update_of_ne hj]
      exact measurable_pi_apply j
  have hcube := M.ae_post_mem_cube ht i
  have hpay : ∀ᵐ x ∂(M.signals.post i t), M.englishModel.payoff i (playAt M.englishBid x) x =
      max (M.val i x - M.val i (Function.update x i (highestRival x i))) 0 :=
    hcube.mono fun x hx => englishPayoff_englishBid hu hx i
  have hVi : Integrable (M.val i) (M.signals.post i t) :=
    (M.integrable_post_iff ht i M.u).2 (M.integrable_u_belief ht)
  have hself := M.englishModel.interim_self M.englishBid i t
  have hnn : 0 ≤ ∫ x, M.englishModel.payoff i (playAt M.englishBid x) x ∂(M.signals.post i t) :=
    integral_nonneg_of_ae (hpay.mono fun x hx => by
      simp only [hx]; exact le_max_right _ _)
  refine le_of_le_of_eq ?_ hself.symm
  by_cases hint : Integrable (M.englishModel.devPayoff M.englishBid i τ) (M.signals.post i t)
  · refine integral_mono_ae hint ?_ (hcube.mono fun x hx => proposition_6_2_noRegret hu hx i τ)
    refine Integrable.congr ?_ (hpay.mono fun x hx => hx.symm)
    refine hVi.mono ((hval.sub hr).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [hcube] with x hx
    have h1 : 0 ≤ M.val i x := M.u_nonneg ((ownFirst_mem_cube i).2 hx)
    have h2 : 0 ≤ M.val i (Function.update x i (highestRival x i)) := by
      refine M.u_nonneg ((ownFirst_mem_cube i).2 (mem_cube.2 fun j => ?_))
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact highestRival_mem hx j
      · rw [Function.update_of_ne hj]; exact mem_cube.1 hx j
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg h1]
    exact max_le (sub_le_self _ h2) h1
  · exact (integral_undef hint).trans_le hnn

/-! ### Relation to the second-price auction -/

/-- **Two bidders** (Krishna, pp. 91-93): the English auction is over when the first bidder drops
out, so strategies matter only through the planned exits at the start, and the payoffs are those of
the second-price auction with these plans as bids, whatever the object is worth. The equilibrium
plan is `u(x, x) = v(x, x)`, the equilibrium bid in the second-price auction. -/
theorem english_two_bidders (M : SymmetricModel 0) :
    (∀ (σ : Fin 2 → EnglishStrategy (Fin 2)) (i : Fin 2) (V : ℝ), englishPayoff σ i V =
      (secondPrice (Fin 2) 0).payoff (fun j => max 0 (σ j (englishStart (Fin 2)))) i V) ∧
    ∀ i x, M.englishBid i x (englishStart (Fin 2)) = M.u (Fin.cons x fun _ => x) := by
  refine ⟨fun σ i V => ?_, fun i x => ?_⟩
  · have h1 : englishOutcome σ = englishOutcome fun j _ => max 0 (σ j (englishStart (Fin 2))) :=
      englishOutcome_two (by simp) fun j => by simp [planned, englishStart]
    rw [← (claim_1_d (b := fun j => max 0 (σ j (englishStart (Fin 2))))
      (fun j => le_max_left _ _) i).2.2 V, englishPayoff, h1, englishPayoff]
  · rw [equation_6_4 M i x _ fun _ => rfl]
    exact congrArg M.u (funext fun j => Fin.cases rfl (fun _ => rfl) j)

/-- **Private values** (Krishna, pp. 91 and 98): if `v_i(x) = x_i`, the strategy (6.4)-(6.5) is to
stay in until the price reaches one's value, after every history. -/
theorem englishBid_private (hu : ∀ x : Fin (k + 2) → ℝ, M.u x = x 0) (i : Fin (k + 2)) (x : ℝ)
    (s : ClockState (Fin (k + 2))) (h : s.exit i = none) : M.englishBid i x s = x := by
  rw [equation_6_5 M i x s h, hu, Fin.cons_zero]

end SymmetricModel

end Krishna.InterdependentValues
