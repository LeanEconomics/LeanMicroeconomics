# Third-party notices

Original material is Apache 2.0. Lean and Mathlib retain their upstream licenses.

Seven whole-file prerequisites are attributed local copies of Kreps Chapters 2–3 and MWG
Chapters 2–3 at repository commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.
Headers identify each original file. Namespace/import changes and whitespace wrapping preserve
their bodies, as checked by the root normalized-copy audit.

`GeneralEquilibrium/Basic.lean` is a local copy of the concurrently developed Kreps Chapter 14
foundation. Its header records the exact source SHA256 snapshot. The root copy audit compares
the committed source and destination; no uncommitted source is attributed to the older commit.

`Averaging.lean` contains four selected proofs from
`MicroeconomicTheory/18_CoreFoundations/MWGCoreFoundations/EqualTreatment.lean` at the
same `1d3b13b` revision. `scale_down_improvement` in `QuasiEquilibrium.lean` is adapted from
`exp_exists_scale_down` in MWG Chapter 3 `ExpBasic.lean` at that revision.

`SeparationSupport.lean` adapts three selected results from MWG Chapter 3
`AppendixMG.lean` at the same `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83` revision:
`appendixMG_exists_ne_zero_vec`, `theorem_M_G_3` and `theorem_M_G_2_ii`.
`QuasiOnlyExample.lean` adapts the construction and proof ideas of MWG Chapter 16
`QuasiExample.lean` at that revision to Kreps's inequality feasibility and arbitrary
redistributions. These are selected adaptations, not normalized whole-file copies.

`ReplicaRounding.lean` contains two selected proofs, `exists_rounding` and
`sum_replica_filter`, from MWG Chapter 18 `DebreuScarf.lean` at the same
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83` revision. The elementary sign estimates in
`CoreConvergence.lean` adapt part of that file's separation argument. The resulting Kreps
core-convergence theorems are separate proofs: arbitrary repeated trade occurrences handle
nonconvex preferences, and only aggregate endowment positivity is required for 15.11.

The copied verification scripts retain the unchanged DynamicProgramming baseline identified
in the root `PROVENANCE.md`. The mathematical source is cited by result and printed page;
textbook prose and figures are not redistributed. Human direction and AI assistance follow
the repository's attribution practice; no upstream maintainer review is claimed.

`DifferentialPrerequisites.lean` contains three selected proofs from MWG Chapter 18
`DebreuScarfSpecial.lean` at `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`:
`special_coalition_identity`, `special_nonneg_eventually`, and `exercise_18_B_4`.
The Kreps differential argument is separately proved with inequality feasibility.

`UtilitySeparation.lean` is a whole-file local copy of Chapter 8 `ParetoSeparation.lean`
at `5fcb2da8a5aa77fa9ddbe703e49a407ff5e3c55d`, with its namespace and prerequisite
import adapted. That source attributes its finite-dimensional supporting-weight proof
to MWG Chapter 16 at `1d3b13b`. This ninth normalized mapping is supplied to the root audit.
`efficient_weights` adapts Chapter 8 Proposition 8.10 to the full-allocation utility
predicate of the literal externality example.

The author's public Chapter 15 student guide was consulted to interpret Problem 15.12
and check the boundary cases in Problem 15.11; its prose and figures are not redistributed.
See `docs/exercise-notes.md` for the public source link and independent exact formulas.
