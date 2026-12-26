/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.MonotoneMechanisms
import Mathlib.Order.Interval.Finset.Nat

/-!
# Reny's proof: the preference profiles of Figures 8.1-8.9

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.2.3 (pp. 146-149). The
agents are numbered `0, …, N - 1` here (`1, …, N` in the book). In each figure the dots stand for
the other alternatives, ranked by an arbitrary linear order `Q i` that may depend on the agent.

For a monotone mechanism `f` that respects unanimity and two alternatives `a ≠ b`:

* `figure_8_2`: `b` is last and `a` first for all agents; `a` is chosen.
* `figure_8_3` moves `b` just below `a` for one more agent; `a` is still chosen.
* `figure_8_4` exchanges `a` and `b` for that agent; `a` or `b` is chosen.
* `pivotal_agent`: some agent `n` is the first for whom the choice switches from `a`
  (Figure 8.5) to `b` (Figure 8.6).
* `figure_8_8`, `figure_8_7`: `a` is moved down for all agents except `n`; the choices are the
  same as in Figures 8.6 and 8.5.
* `figure_8_9`, with a third alternative `c`: `a` is chosen.
* `figure_8_1`: `a` is first for agent `n`, last for all others, and `a` is chosen.
* `dictator_for`: hence `n` gets `a` whenever `a` is `n`'s best alternative.

The third alternative is used in Figures 8.9 and 8.1 only (Problem 8.6(b); see
`GibbardSatterthwaite`).
-/

namespace Borgers.VotingInterdependence

variable {A : Type*} {N : ℕ}

/-- Priorities that give `a` the value `i` and `b` the value `j`; all others have the value 5. -/
noncomputable def placeTwo (a : A) (i : ℕ) (b : A) (j : ℕ) : A → ℕ := by
  classical exact fun x => if x = a then i else if x = b then j else 5

/-- Priorities that give `a` the value `i`, `b` the value `j` and `c` the value `k`; all others
have the value 5. -/
noncomputable def placeThree (a : A) (i : ℕ) (b : A) (j : ℕ) (c : A) (k : ℕ) : A → ℕ := by
  classical exact fun x => if x = a then i else if x = b then j else if x = c then k else 5

theorem placeTwo_fst (a b : A) (i j : ℕ) : placeTwo a i b j a = i := by simp [placeTwo]

theorem placeTwo_snd {a b : A} (h : a ≠ b) (i j : ℕ) : placeTwo a i b j b = j := by
  simp [placeTwo, h.symm]

theorem placeTwo_other {a b x : A} (ha : x ≠ a) (hb : x ≠ b) (i j : ℕ) :
    placeTwo a i b j x = 5 := by simp [placeTwo, ha, hb]

theorem placeThree_fst (a b c : A) (i j k : ℕ) : placeThree a i b j c k a = i := by
  simp [placeThree]

theorem placeThree_snd {a b : A} (h : a ≠ b) (c : A) (i j k : ℕ) :
    placeThree a i b j c k b = j := by simp [placeThree, h.symm]

theorem placeThree_trd {a b c : A} (ha : a ≠ c) (hb : b ≠ c) (i j k : ℕ) :
    placeThree a i b j c k c = k := by simp [placeThree, ha.symm, hb.symm]

theorem placeThree_other {a b c x : A} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (i j k : ℕ) :
    placeThree a i b j c k x = 5 := by simp [placeThree, ha, hb, hc]

/-- The profile in which the agents before `k` rank `b` first and `a` second, and the others rank
`a` first and `b` last. Figure 8.2 is `k = 0`, Figure 8.4 is `k = 1` and Figure 8.6 is
`k = n + 1`. -/
noncomputable def switchedProfile (a b : A) (Q : PrefProfile (Fin N) A) (k : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < k then tierPref (placeTwo a 1 b 0) (Q i) else tierPref (placeTwo a 0 b 9) (Q i)

/-- The profile in which the agents before `n` rank `b` first and `a` second, agent `n` ranks `a`
first and `b` second, and the others rank `a` first and `b` last. Figure 8.3 is `n = 0`, Figure 8.5
is the general case. -/
noncomputable def raisedProfile (a b : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeTwo a 1 b 0) (Q i)
  else if i.val = n then tierPref (placeTwo a 0 b 1) (Q i)
  else tierPref (placeTwo a 0 b 9) (Q i)

/-- The profile of Figure 8.7: the agents before `n` rank `b` first and `a` last, agent `n` ranks
`a` first and `b` second, and the others rank `a` second to last and `b` last. -/
noncomputable def profile_8_7 (a b : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeTwo a 9 b 0) (Q i)
  else if i.val = n then tierPref (placeTwo a 0 b 1) (Q i)
  else tierPref (placeTwo a 8 b 9) (Q i)

/-- The profile of Figure 8.8: as Figure 8.7, except that agent `n` ranks `b` first and `a`
second. -/
noncomputable def profile_8_8 (a b : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeTwo a 9 b 0) (Q i)
  else if i.val = n then tierPref (placeTwo a 1 b 0) (Q i)
  else tierPref (placeTwo a 8 b 9) (Q i)

/-- The profile of Figure 8.9: agent `n` ranks `a, c, b` at the top; at the bottom the agents
before `n` rank `c, b, a` and those after `n` rank `c, a, b`. -/
noncomputable def profile_8_9 (a b c : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val < n then tierPref (placeThree a 9 b 8 c 7) (Q i)
  else if i.val = n then tierPref (placeThree a 0 b 2 c 1) (Q i)
  else tierPref (placeThree a 8 b 9 c 7) (Q i)

/-- The profile of Figure 8.1: agent `n` ranks `a, c, b` at the top and all others rank `c, b, a`
at the bottom. -/
noncomputable def profile_8_1 (a b c : A) (Q : PrefProfile (Fin N) A) (n : ℕ) :
    PrefProfile (Fin N) A := fun i =>
  if i.val = n then tierPref (placeThree a 0 b 2 c 1) (Q i)
  else tierPref (placeThree a 9 b 8 c 7) (Q i)

variable {f : DirectMechanism (Fin N) A} {a b c : A} (Q : PrefProfile (Fin N) A)

/-- **Figure 8.2** (Börgers, p. 146). Every agent ranks `a` first and `b` last; `a` is chosen. -/
theorem figure_8_2 (hU : RespectsUnanimity f) : f (switchedProfile a b Q 0) = a := by
  refine hU _ a fun i x => ?_
  simp only [switchedProfile, Nat.not_lt_zero, ↓reduceIte, tierPref_iff, placeTwo_fst]
  by_cases hx : x = a
  · subst hx; simp [placeTwo_fst, pref_refl]
  · by_cases hx' : x = b
    · subst hx'; simp [placeTwo_snd (Ne.symm hx)]
    · simp [placeTwo_other hx hx']

/-- **Figures 8.3 and 8.5** (Börgers, pp. 146-148). Moving `b` up to the place just below `a` for
agent `n` does not change the choice `a`. -/
theorem figure_8_3 (hM : IsMonotone f) (hab : a ≠ b) {n : ℕ}
    (h : f (switchedProfile a b Q n) = a) : f (raisedProfile a b Q n) = a := by
  refine hM _ _ a h fun i x => ?_
  simp only [switchedProfile, raisedProfile]
  by_cases hx : x = a
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = b
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_other]

/-- **Figure 8.4** (Börgers, p. 147). Moving `b` above `a` for agent `n`, the choice becomes `b` or
stays `a`, by set-monotonicity for `{a, b}`. -/
theorem figure_8_4 (hS : IsSetMonotone f) (hab : a ≠ b) {n : ℕ}
    (h : f (raisedProfile a b Q n) = a) :
    f (switchedProfile a b Q (n + 1)) = a ∨ f (switchedProfile a b Q (n + 1)) = b := by
  refine hS {a, b} _ _ (Or.inl h) fun i x y hxy => ?_
  simp only [switchedProfile, raisedProfile, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    Nat.lt_succ_iff_lt_or_eq] at hxy ⊢
  by_cases h1 : i.val < n
  · simp [h1]
  by_cases h2 : i.val = n
  · simp only [h2, lt_irrefl, or_true, ↓reduceIte, tierPref_iff]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
      by_cases hyb : y = b <;> simp_all [placeTwo_fst, placeTwo_snd, placeTwo_other]
  · simp [h1, h2]

/-- If all agents rank `b` first, `b` is chosen (Börgers, p. 147). -/
theorem all_switched (hU : RespectsUnanimity f) (hab : a ≠ b) :
    f (switchedProfile a b Q N) = b := by
  refine hU _ b fun i x => ?_
  simp only [switchedProfile, i.isLt, ↓reduceIte, tierPref_iff, placeTwo_snd hab]
  by_cases hx' : x = b
  · subst hx'; simp [placeTwo_snd hab, pref_refl]
  · by_cases hx : x = a
    · subst hx; simp [placeTwo_fst]
    · simp [placeTwo_other hx hx']

/-- **Figures 8.5 and 8.6** (Börgers, pp. 147-148). There is a first agent `n` for whom the choice
switches from `a` to `b` when `b` is moved to the top of that agent's ranking. -/
theorem pivotal_agent (hM : IsMonotone f) (hU : RespectsUnanimity f) (hab : a ≠ b) :
    ∃ n : Fin N, f (raisedProfile a b Q n) = a ∧ f (switchedProfile a b Q (n + 1)) = b := by
  classical
  have hex : ∃ k, f (switchedProfile a b Q k) ≠ a :=
    ⟨N, by rw [all_switched Q hU hab]; exact hab.symm⟩
  have hpos : Nat.find hex ≠ 0 := fun h0 => Nat.find_spec hex (h0 ▸ figure_8_2 Q hU)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hle : Nat.find hex ≤ N := Nat.find_min' hex (by rw [all_switched Q hU hab]; exact hab.symm)
  have h1 : f (switchedProfile a b Q n) = a := not_not.1 (Nat.find_min hex (by omega))
  have h2 := figure_8_3 Q hM hab h1
  refine ⟨⟨n, by omega⟩, h2, ?_⟩
  exact (figure_8_4 Q (proposition_8_3 hM) hab h2).resolve_left
    fun e => Nat.find_spec hex (by rw [hn]; exact e)

/-- **Figure 8.8** (Börgers, p. 148). Moving `a` down for all agents except `n` in Figure 8.6 does
not change the choice `b`. -/
theorem figure_8_8 (hM : IsMonotone f) (hab : a ≠ b) {n : ℕ}
    (h : f (switchedProfile a b Q (n + 1)) = b) : f (profile_8_8 a b Q n) = b := by
  refine hM _ _ b h fun i x => ?_
  simp only [switchedProfile, profile_8_8, Nat.lt_succ_iff_lt_or_eq]
  by_cases hx : x = b
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = a
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_snd, placeTwo_other]

/-- **Figure 8.7** (Börgers, pp. 148-149). The choice is `a`: by set-monotonicity from Figure 8.8 it
is `a` or `b`, and if it were `b` it would be `b` in Figure 8.5. -/
theorem figure_8_7 (hM : IsMonotone f) (hab : a ≠ b) {n : ℕ}
    (h5 : f (raisedProfile a b Q n) = a) (h6 : f (switchedProfile a b Q (n + 1)) = b) :
    f (profile_8_7 a b Q n) = a := by
  have h : f (profile_8_7 a b Q n) = a ∨ f (profile_8_7 a b Q n) = b := by
    refine proposition_8_3 hM {a, b} _ _ (Or.inr (figure_8_8 Q hM hab h6)) fun i x y hxy => ?_
    simp only [profile_8_7, profile_8_8, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      at hxy ⊢
    by_cases h1 : i.val < n
    · simp [h1]
    by_cases h2 : i.val = n
    · simp only [h2, lt_irrefl, ↓reduceIte, tierPref_iff]
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
        by_cases hyb : y = b <;> simp_all [placeTwo_fst, placeTwo_snd, placeTwo_other]
    · simp [h1, h2]
  refine h.resolve_right fun hb => hab ?_
  rw [← h5]
  refine hM _ _ b hb fun i x => ?_
  simp only [raisedProfile, profile_8_7]
  by_cases hx : x = b
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = a
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_snd, placeTwo_other]

/-- **Figure 8.9** (Börgers, p. 149). A third alternative `c` is moved up for agent `n` and down for
the others; the position of `a` relative to the others is unchanged, so `a` is chosen. -/
theorem figure_8_9 (hM : IsMonotone f) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n : ℕ}
    (h : f (profile_8_7 a b Q n) = a) : f (profile_8_9 a b c Q n) = a := by
  refine hM _ _ a h fun i x => ?_
  simp only [profile_8_7, profile_8_9]
  by_cases hx : x = a
  · subst hx; exact fun _ => pref_refl _ _
  by_cases hx' : x = b
  · subst hx'
    split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_snd, placeThree_fst,
      placeThree_snd]
  · split_ifs <;> simp_all [tierPref_iff, placeTwo_fst, placeTwo_other, placeThree_fst]
    by_cases hxc : x = c <;> simp_all [placeThree_trd, placeThree_other]

/-- **Figure 8.1** (Börgers, pp. 146, 149). Agent `n` ranks `a` first, all others rank `a` last, and
`a` is chosen. By set-monotonicity from Figure 8.9 the choice is `a` or `b`; if it were `b`, it
would still be `b` with `c` at the top of all rankings, against unanimity. -/
theorem figure_8_1 (hM : IsMonotone f) (hU : RespectsUnanimity f) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {n : ℕ} (h : f (profile_8_9 a b c Q n) = a) :
    f (profile_8_1 a b c Q n) = a := by
  have h : f (profile_8_1 a b c Q n) = a ∨ f (profile_8_1 a b c Q n) = b := by
    refine proposition_8_3 hM {a, b} _ _ (Or.inl h) fun i x y hxy => ?_
    simp only [profile_8_1, profile_8_9, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      at hxy ⊢
    by_cases h2 : i.val = n
    · simp [h2]
    by_cases h1 : i.val < n
    · simp [h1, h2]
    simp only [h1, h2, ↓reduceIte, tierPref_iff]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
      by_cases hyb : y = b <;> by_cases hxc : x = c <;> by_cases hyc : y = c <;>
      simp_all [placeThree_fst, placeThree_snd, placeThree_trd, placeThree_other]
  refine h.resolve_right fun hb => hbc ?_
  -- move `c` to the top of every ranking
  let R' : PrefProfile (Fin N) A := fun i =>
    if i.val = n then tierPref (placeThree a 1 b 2 c 0) (Q i)
    else tierPref (placeThree a 9 b 8 c 0) (Q i)
  have hc : f R' = c := by
    refine hU _ c fun i x => ?_
    simp only [R']
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> split_ifs <;>
      simp_all [tierPref_iff, placeThree_fst, placeThree_snd, placeThree_trd, placeThree_other,
        pref_refl]
  rw [← hc]
  refine (hM _ R' b hb fun i x => ?_).symm
  simp only [profile_8_1, R']
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> split_ifs <;>
    simp_all [tierPref_iff, placeThree_fst, placeThree_snd, placeThree_trd, placeThree_other]

/-- For every alternative `a` there is a dictator for `a` (Börgers, p. 146): an agent `n` such that
`a` is chosen whenever `n` ranks `a` first. -/
theorem dictator_for (hM : IsMonotone f) (hU : RespectsUnanimity f)
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (a : A) :
    ∃ n : Fin N, ∀ R : PrefProfile (Fin N) A, (∀ x, (R n).1 a x) → f R = a := by
  obtain ⟨b, c, hab, hac, hbc⟩ : ∃ b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hA
    by_cases hx : a = x
    · subst hx; exact ⟨y, z, hxy, hxz, hyz⟩
    · by_cases hy : a = y
      · subst hy; exact ⟨x, z, hx, hyz, hxz⟩
      · exact ⟨x, y, hx, hy, hxy⟩
  let Q : PrefProfile (Fin N) A := fun _ => (exists_linearPref A).some
  obtain ⟨n, h5, h6⟩ := pivotal_agent Q hM hU hab
  have h1 := figure_8_1 Q hM hU hab hac hbc
    (figure_8_9 Q hM hab hac hbc (figure_8_7 Q hM hab h5 h6))
  refine ⟨n, fun R hR => hM _ R a h1 fun i x => ?_⟩
  by_cases hin : i = n
  · subst hin; exact fun _ => hR x
  · have hin' : i.val ≠ n.val := fun e => hin (Fin.ext e)
    by_cases hxa : x = a
    · subst hxa; exact fun _ => pref_refl _ _
    · by_cases hxb : x = b <;> by_cases hxc : x = c <;>
        simp_all [profile_8_1, tierPref_iff, placeThree_fst, placeThree_snd, placeThree_trd,
          placeThree_other]

end Borgers.VotingInterdependence
