import Tlog

/-!
`#print axioms` for every headline theorem and the spec characterizations.
`scripts/check_axioms.sh` diffs this file's output against
`scripts/axioms.expected`: every entry must depend on `propext`,
`Classical.choice` and `Quot.sound` only (no `sorryAx`, no
`Lean.ofReduceBool`, no native-code axioms).
-/

open Tlog

-- Bits.lean: the spec's English, characterized
#print axioms isPow2_iff
#print axioms bitCeil_spec
#print axioms largestPow2Lt_spec
#print axioms msbIndex_spec
#print axioms clearLowBits_spec
#print axioms highestZeroBelow_spec
#print axioms freeH_injective

-- Theorems.lean
#print axioms subtreeNew_spec
#print axioms selectSubtrees_spec
#print axioms inclusion_complete
#print axioms inclusion_sound
#print axioms inclusion_length
#print axioms evaluateInclusion_pre
#print axioms consistency_complete
#print axioms consistency_sound
#print axioms consistency_length
#print axioms verifyConsistency_pre
#print axioms verifyInclusionProof_complete
#print axioms verifyInclusionProof_sound
#print axioms verifyConsistencyProof_complete
#print axioms verifyConsistencyProof_sound
#print axioms rfcVerifyInclusion_eq
#print axioms rfcVerifyConsistency_eq
#print axioms rfcProof_eq
#print axioms path_eq_subtreeProof
#print axioms isNode_valid
#print axioms isNode_iff
#print axioms isNode_fringe
#print axioms rustSubtreeNew_eq
#print axioms rustSplitInterval_eq
#print axioms inclusionCollision
#print axioms consistencyCollision
