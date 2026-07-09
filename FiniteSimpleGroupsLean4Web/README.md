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

The `M23` and `M24` files are assembled from the library sources by
`scripts/build_lean4web.py` and are verified locally with
`lake env lean <file>`.

These files are outside the Lake library root, so they are not built by
`lake build`.  They are meant to be copied into Lean4Web.  The `M12` and
later files are large; the Lean4Web server may exceed its time limits on the
heaviest certificates — the authoritative check is the Lake build of the
structured library.
