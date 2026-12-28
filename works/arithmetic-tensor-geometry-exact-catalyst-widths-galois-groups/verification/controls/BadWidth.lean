-- SPDX-License-Identifier: Apache-2.0
import ATGP8

open ATG.P8.NineField ATG.P8.NineExactWidth
open ATGV3.Realization.OrbitEvaluation (heavyMinimum)

example : heavyMinimum order orderBasis alpha heavy (307 ^ 27) (63 * 307 ^ 8) =
    (20 : WithTop ℕ) :=
  ATG.P8.NineFixedWitness.minimum_with_specific_K.1
