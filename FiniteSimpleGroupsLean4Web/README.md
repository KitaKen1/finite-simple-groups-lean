# FiniteSimpleGroupsLean4Web

Standalone Lean4Web files for this repository.

* `M11Lean4Web.lean`: complete single-file version of the `M11` formalization.
* `M12Lean4Web.lean`: complete single-file version of the `M12`
  formalization, including the full `M11` proof it depends on.
* `M22Lean4Web.lean`: complete single-file version of the `M22`
  formalization, including the `PSL(3,4)` simplicity layer.
* `M23Lean4Web.lean`: complete single-file version of the `M23`
  formalization, including the full `M22` layer it depends on.
* `M24Lean4Web.lean`: complete single-file version of the `M24`
  formalization, including the full `M22` and `M23` layers it depends on.
* `HSLean4Web.lean`: complete single-file version of the `HS`
  (Higman-Sims) formalization, including the full `M22` layer it depends
  on.
* `J2Lean4Web.lean`: complete single-file version of the `J2`
  (Hall-Janko) formalization, self-contained with the `PSU(3,3)`
  simplicity layer (independent of the Mathieu tower).
* `J1Lean4Web.lean`: generated single-file source bundle for the `J1`
  (Janko) formalization, self-contained with the `PSL(2,11)` simplicity
  layer (independent of the Mathieu tower). The structured current-workspace
  sequential check passed on 2026-07-25; a clean-from-empty run and a separate
  check of this standalone bundle remain to be recorded. See
  `FiniteSimpleGroups/Sporadic/J1/README.md`.

The `M23`, `M24`, `HS`, `J2`, and `J1` files are assembled from the library
sources by `scripts/build_lean4web.py` and can be verified locally with
`lake env lean <file>`; the authoritative check is the Lake build of the
structured library, which the single files mirror verbatim.

These files are outside the Lake library root, so they are not built by
`lake build`.  They are meant to be copied into Lean4Web.  The `M12` and
later files are large; the Lean4Web server may exceed its time limits on the
heaviest certificates — the authoritative check is the Lake build of the
structured library.
