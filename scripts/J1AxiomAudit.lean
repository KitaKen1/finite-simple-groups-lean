import FiniteSimpleGroups.Sporadic.J1
import Mathlib.Util.AssertNoSorry

open Lean Meta Elab Command

/--
Fail elaboration unless the named theorem depends only on the three standard
axioms allowed by this repository's verification policy.
-/
elab "assert_only_standard_axioms " n:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless ax == ``propext ||
        ax == ``Classical.choice ||
        ax == ``Quot.sound do
      throwError "{n} has disallowed axiom dependency: {ax}"

assert_only_standard_axioms Sporadic.card_J1
assert_only_standard_axioms Sporadic.simple_J1
assert_only_standard_axioms Sporadic.card_L211
assert_only_standard_axioms Sporadic.simple_L211

#print axioms Sporadic.card_J1
#print axioms Sporadic.simple_J1
#print axioms Sporadic.card_L211
#print axioms Sporadic.simple_L211
