/- SPDX-License-Identifier: Apache-2.0 -/
import D124UpperEndpointClosed
import D124SortedArithmeticEnd
import D124SymAllChecks
import D124SymmetricAssembly
import D124FastTransfer
namespace FiveIntegers.D124
open CutRecognition
open Lower.Symmetric.Data
/-- Any injective integer assignment to this specific label prefix, with no
additive square in the first 8,192 labels, has diameter at least 124. -/
theorem manuscript_theorem_1_1_part_2 (w : Fin 5 → Int) (hw : Function.Injective w)
    (avoid : ∀ i h : Nat, 0<h → i+2*h≤8192 →
      block (fun n=>assignFive w (Concrete.wordLabel n)) i h ≠
      block (fun n=>assignFive w (Concrete.wordLabel n)) (i+h) h) :
    ∃ a b : Fin 5, 124 ≤ w a - w b :=
  Lower.Transfer.manuscript_part_two_of_any
    (any_coverage_of_checked_tables allWitness allSupport allType allNormal allGroup allRow sortedArithmeticCover)
    w hw avoid
#print axioms manuscript_theorem_1_1_part_1
#print axioms manuscript_theorem_1_1_part_2
end FiveIntegers.D124
