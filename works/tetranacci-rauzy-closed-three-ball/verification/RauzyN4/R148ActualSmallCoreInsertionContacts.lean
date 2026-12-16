import RauzyN4.R148ActualSmallCoreBankWitnesses
import RauzyN4.R148ActualSmallCoreConnectedPairs

/-!
UNCOMPILED workspace candidate, 2026-10-22. Only W was written.
Every selected old contact is an entire actual pair with proved PC.
A closed arithmetic check over ALL 47 actual FQ models proves that no
additional actual old contact is omitted. Every link-tree edge uses the
same actual three-cell point from BankWitnesses. No JSON truth, component
count, clique face, caller coverage or topology assertion is a premise.
The public theorem supplies each REAL finite insertion attachment PC.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualSmallCoreInsertionContacts
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148ActualStoppingPairAdmissionBridge
open R148ActualSmallCoreLabels R148ActualSmallCorePairGeometry
open R148ActualSmallCoreBankWitnesses R148ActualSafeStoppingRemainders
open R148ActualStoppingLayerHit (selectedLayer)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 128000000
set_option maxRecDepth 100000

abbrev SmallPortSlot := Fin 12

structure SmallPortRecord where
  oldCell : SmallCellId
  parent : SmallPortSlot
  tree : SmallTreeId
  model : ModelId
deriving DecidableEq

private def smallPortStart : SmallPatchId → SmallCellId → ℕ :=
  ![![0, 0, 1, 3, 6, 7, 11, 14, 17, 22, 25, 31, 33, 37, 39, 42, 45, 49, 56, 61, 63, 68, 76, 78, 80, 83, 85, 88, 90, 93, 100, 105, 109, 111, 113, 115, 116, 117, 122, 128, 132, 141, 142, 144, 148, 155, 160, 164, 166, 169, 171, 172, 174, 177, 178, 181, 187, 189, 195, 205, 210, 211, 213, 217, 221, 225, 230, 240, 243, 248, 249, 250, 258, 264, 276, 287, 294, 297, 300, 310, 316, 321], ![329, 329, 330, 332, 335, 336, 340, 343, 346, 351, 354, 360, 362, 366, 368, 371, 374, 378, 385, 390, 392, 396, 401, 404, 411, 413, 415, 417, 418, 419, 425, 428, 430, 436, 443, 446, 448, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451], ![451, 451, 452, 454, 457, 458, 462, 465, 468, 473, 476, 482, 484, 488, 490, 493, 496, 500, 505, 512, 514, 518, 523, 525, 532, 534, 536, 538, 539, 540, 546, 549, 551, 557, 564, 567, 569, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572]]

def smallPortCount : SmallPatchId → SmallCellId → ℕ :=
  ![![0, 1, 2, 3, 1, 4, 3, 3, 5, 3, 6, 2, 4, 2, 3, 3, 4, 7, 5, 2, 5, 8, 2, 2, 3, 2, 3, 2, 3, 7, 5, 4, 2, 2, 2, 1, 1, 5, 6, 4, 9, 1, 2, 4, 7, 5, 4, 2, 3, 2, 1, 2, 3, 1, 3, 6, 2, 6, 10, 5, 1, 2, 4, 4, 4, 5, 10, 3, 5, 1, 1, 8, 6, 12, 11, 7, 3, 3, 10, 6, 5, 8], ![0, 1, 2, 3, 1, 4, 3, 3, 5, 3, 6, 2, 4, 2, 3, 3, 4, 7, 5, 2, 4, 5, 3, 7, 2, 2, 2, 1, 1, 6, 3, 2, 6, 7, 3, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 3, 1, 4, 3, 3, 5, 3, 6, 2, 4, 2, 3, 3, 4, 5, 7, 2, 4, 5, 2, 7, 2, 2, 2, 1, 1, 6, 3, 2, 6, 7, 3, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def smallPortRecords : Fin 572 → SmallPortRecord :=
  ![
    ⟨0, 0, 0, .inr 1⟩,
    ⟨0, 0, 0, .inr 17⟩,
    ⟨1, 0, 0, .inr 1⟩,
    ⟨0, 0, 0, .inr 25⟩,
    ⟨1, 0, 1, .inr 17⟩,
    ⟨2, 0, 2, .inr 1⟩,
    ⟨0, 0, 0, .inl 8⟩,
    ⟨0, 0, 0, .inr 18⟩,
    ⟨1, 0, 3, .inr 3⟩,
    ⟨2, 0, 4, .inl 3⟩,
    ⟨4, 0, 5, .inr 17⟩,
    ⟨0, 0, 0, .inl 6⟩,
    ⟨1, 0, 6, .inr 0⟩,
    ⟨3, 0, 7, .inr 24⟩,
    ⟨0, 0, 0, .inr 3⟩,
    ⟨1, 0, 8, .inl 3⟩,
    ⟨6, 0, 9, .inr 1⟩,
    ⟨0, 0, 0, .inr 19⟩,
    ⟨1, 0, 10, .inr 8⟩,
    ⟨3, 0, 11, .inr 14⟩,
    ⟨6, 0, 12, .inr 17⟩,
    ⟨7, 0, 13, .inr 1⟩,
    ⟨6, 0, 0, .inr 25⟩,
    ⟨7, 0, 14, .inr 17⟩,
    ⟨8, 0, 15, .inr 1⟩,
    ⟨0, 0, 0, .inr 4⟩,
    ⟨1, 0, 16, .inl 1⟩,
    ⟨4, 0, 17, .inr 3⟩,
    ⟨6, 0, 18, .inr 2⟩,
    ⟨7, 0, 19, .inl 6⟩,
    ⟨8, 0, 20, .inr 0⟩,
    ⟨0, 0, 0, .inl 3⟩,
    ⟨4, 0, 21, .inl 4⟩,
    ⟨0, 0, 0, .inr 8⟩,
    ⟨2, 0, 22, .inr 14⟩,
    ⟨5, 0, 23, .inr 15⟩,
    ⟨11, 0, 24, .inr 1⟩,
    ⟨11, 0, 0, .inr 17⟩,
    ⟨12, 0, 25, .inr 1⟩,
    ⟨11, 0, 0, .inr 25⟩,
    ⟨12, 0, 26, .inr 17⟩,
    ⟨13, 0, 27, .inr 1⟩,
    ⟨0, 0, 0, .inl 2⟩,
    ⟨4, 0, 28, .inl 3⟩,
    ⟨11, 0, 29, .inl 8⟩,
    ⟨11, 0, 0, .inr 18⟩,
    ⟨12, 0, 30, .inr 3⟩,
    ⟨13, 0, 31, .inl 3⟩,
    ⟨15, 0, 32, .inr 17⟩,
    ⟨0, 0, 0, .inr 10⟩,
    ⟨2, 0, 33, .inr 7⟩,
    ⟨3, 0, 34, .inr 22⟩,
    ⟨6, 0, 35, .inr 8⟩,
    ⟨8, 0, 36, .inr 14⟩,
    ⟨11, 0, 37, .inr 3⟩,
    ⟨12, 0, 38, .inl 3⟩,
    ⟨0, 0, 0, .inr 23⟩,
    ⟨11, 0, 39, .inr 19⟩,
    ⟨12, 0, 40, .inr 8⟩,
    ⟨14, 1, 41, .inr 14⟩,
    ⟨17, 0, 42, .inr 1⟩,
    ⟨17, 0, 0, .inr 17⟩,
    ⟨18, 0, 43, .inr 1⟩,
    ⟨0, 0, 0, .inl 0⟩,
    ⟨4, 0, 44, .inl 1⟩,
    ⟨6, 0, 45, .inl 2⟩,
    ⟨11, 0, 46, .inl 5⟩,
    ⟨15, 0, 47, .inl 6⟩,
    ⟨1, 0, 0, .inr 5⟩,
    ⟨2, 0, 48, .inr 20⟩,
    ⟨3, 0, 49, .inr 26⟩,
    ⟨7, 0, 50, .inr 7⟩,
    ⟨8, 0, 51, .inr 22⟩,
    ⟨9, 3, 52, .inr 27⟩,
    ⟨12, 1, 53, .inr 12⟩,
    ⟨17, 1, 54, .inr 14⟩,
    ⟨4, 0, 0, .inr 20⟩,
    ⟨15, 0, 55, .inr 16⟩,
    ⟨4, 0, 0, .inr 26⟩,
    ⟨22, 0, 56, .inr 1⟩,
    ⟨4, 0, 0, .inr 22⟩,
    ⟨20, 0, 57, .inr 16⟩,
    ⟨23, 0, 58, .inr 14⟩,
    ⟨4, 0, 0, .inr 27⟩,
    ⟨24, 0, 59, .inr 1⟩,
    ⟨4, 0, 0, .inr 12⟩,
    ⟨15, 0, 60, .inr 5⟩,
    ⟨22, 0, 61, .inr 14⟩,
    ⟨15, 0, 0, .inr 20⟩,
    ⟨26, 0, 62, .inr 1⟩,
    ⟨15, 0, 0, .inr 26⟩,
    ⟨26, 0, 63, .inr 17⟩,
    ⟨27, 0, 64, .inr 1⟩,
    ⟨4, 0, 0, .inr 14⟩,
    ⟨15, 0, 65, .inr 7⟩,
    ⟨20, 0, 66, .inr 5⟩,
    ⟨22, 0, 67, .inr 7⟩,
    ⟨23, 3, 68, .inr 22⟩,
    ⟨24, 0, 69, .inr 14⟩,
    ⟨26, 0, 70, .inl 3⟩,
    ⟨15, 0, 0, .inr 22⟩,
    ⟨20, 0, 71, .inr 20⟩,
    ⟨26, 0, 72, .inr 8⟩,
    ⟨28, 0, 73, .inr 14⟩,
    ⟨29, 0, 74, .inr 1⟩,
    ⟨15, 0, 0, .inr 27⟩,
    ⟨20, 0, 75, .inr 26⟩,
    ⟨29, 0, 76, .inr 17⟩,
    ⟨30, 0, 77, .inr 1⟩,
    ⟨1, 0, 0, .inr 15⟩,
    ⟨10, 0, 78, .inr 7⟩,
    ⟨10, 0, 0, .inr 22⟩,
    ⟨32, 0, 79, .inr 1⟩,
    ⟨6, 0, 0, .inr 3⟩,
    ⟨7, 0, 80, .inl 3⟩,
    ⟨34, 0, 0, .inl 12⟩,
    ⟨35, 0, 0, .inr 17⟩,
    ⟨6, 0, 0, .inr 19⟩,
    ⟨7, 0, 81, .inr 8⟩,
    ⟨9, 0, 82, .inr 14⟩,
    ⟨34, 0, 83, .inr 1⟩,
    ⟨35, 3, 84, .inr 3⟩,
    ⟨6, 0, 0, .inr 10⟩,
    ⟨8, 0, 85, .inr 7⟩,
    ⟨9, 0, 86, .inr 22⟩,
    ⟨17, 0, 87, .inl 3⟩,
    ⟨21, 1, 88, .inr 15⟩,
    ⟨37, 0, 89, .inr 14⟩,
    ⟨6, 0, 0, .inr 23⟩,
    ⟨17, 0, 90, .inr 8⟩,
    ⟨19, 1, 91, .inr 14⟩,
    ⟨38, 0, 92, .inr 1⟩,
    ⟨7, 0, 0, .inr 5⟩,
    ⟨8, 0, 93, .inr 20⟩,
    ⟨9, 0, 94, .inr 26⟩,
    ⟨17, 1, 95, .inr 12⟩,
    ⟨21, 0, 96, .inl 6⟩,
    ⟨34, 0, 97, .inr 7⟩,
    ⟨35, 5, 98, .inr 6⟩,
    ⟨37, 0, 99, .inr 22⟩,
    ⟨38, 1, 100, .inr 14⟩,
    ⟨6, 0, 0, .inr 22⟩,
    ⟨6, 0, 0, .inr 27⟩,
    ⟨41, 0, 101, .inr 1⟩,
    ⟨0, 0, 0, .inr 15⟩,
    ⟨6, 0, 102, .inr 14⟩,
    ⟨20, 0, 103, .inr 6⟩,
    ⟨41, 1, 104, .inr 14⟩,
    ⟨4, 0, 0, .inr 15⟩,
    ⟨20, 0, 105, .inr 7⟩,
    ⟨24, 0, 106, .inr 7⟩,
    ⟨25, 2, 107, .inr 22⟩,
    ⟨29, 0, 108, .inl 3⟩,
    ⟨43, 1, 109, .inl 6⟩,
    ⟨41, 5, 110, .inr 12⟩,
    ⟨20, 0, 0, .inr 22⟩,
    ⟨29, 0, 111, .inr 8⟩,
    ⟨31, 0, 112, .inr 14⟩,
    ⟨43, 0, 113, .inr 3⟩,
    ⟨44, 0, 114, .inr 1⟩,
    ⟨7, 0, 0, .inr 14⟩,
    ⟨10, 0, 115, .inr 12⟩,
    ⟨34, 0, 116, .inr 7⟩,
    ⟨40, 0, 117, .inr 16⟩,
    ⟨34, 0, 0, .inr 22⟩,
    ⟨46, 0, 118, .inr 1⟩,
    ⟨34, 0, 0, .inr 14⟩,
    ⟨35, 0, 119, .inr 15⟩,
    ⟨47, 0, 120, .inr 14⟩,
    ⟨11, 0, 0, .inl 3⟩,
    ⟨15, 0, 121, .inl 4⟩,
    ⟨49, 0, 0, .inl 12⟩,
    ⟨49, 0, 0, .inr 0⟩,
    ⟨50, 0, 122, .inr 1⟩,
    ⟨49, 0, 0, .inr 24⟩,
    ⟨50, 0, 123, .inr 25⟩,
    ⟨51, 1, 124, .inr 17⟩,
    ⟨50, 0, 0, .inl 8⟩,
    ⟨50, 0, 0, .inr 18⟩,
    ⟨51, 0, 125, .inr 3⟩,
    ⟨53, 0, 126, .inr 17⟩,
    ⟨11, 0, 0, .inr 8⟩,
    ⟨13, 0, 127, .inr 14⟩,
    ⟨16, 0, 128, .inr 15⟩,
    ⟨49, 0, 129, .inr 1⟩,
    ⟨50, 3, 130, .inr 3⟩,
    ⟨51, 3, 131, .inl 3⟩,
    ⟨49, 0, 0, .inr 25⟩,
    ⟨55, 0, 132, .inr 17⟩,
    ⟨11, 0, 0, .inl 2⟩,
    ⟨15, 0, 133, .inl 3⟩,
    ⟨27, 1, 134, .inr 16⟩,
    ⟨49, 0, 135, .inl 8⟩,
    ⟨50, 3, 136, .inl 5⟩,
    ⟨53, 4, 137, .inl 6⟩,
    ⟨11, 0, 0, .inr 9⟩,
    ⟨13, 0, 138, .inr 12⟩,
    ⟨15, 0, 139, .inr 8⟩,
    ⟨16, 0, 140, .inr 14⟩,
    ⟨49, 0, 141, .inr 2⟩,
    ⟨50, 4, 142, .inr 4⟩,
    ⟨51, 4, 143, .inl 1⟩,
    ⟨53, 5, 144, .inr 3⟩,
    ⟨55, 0, 145, .inl 6⟩,
    ⟨57, 0, 146, .inr 1⟩,
    ⟨12, 0, 0, .inr 7⟩,
    ⟨13, 0, 147, .inr 22⟩,
    ⟨14, 0, 148, .inr 27⟩,
    ⟨55, 1, 149, .inr 14⟩,
    ⟨51, 3, 150, .inr 12⟩,
    ⟨53, 0, 0, .inr 20⟩,
    ⟨53, 0, 0, .inr 26⟩,
    ⟨60, 0, 151, .inr 1⟩,
    ⟨15, 0, 0, .inr 12⟩,
    ⟨27, 0, 152, .inr 14⟩,
    ⟨57, 0, 153, .inr 5⟩,
    ⟨53, 2, 154, .inr 7⟩,
    ⟨53, 0, 0, .inr 22⟩,
    ⟨57, 0, 155, .inr 20⟩,
    ⟨61, 0, 156, .inr 14⟩,
    ⟨62, 0, 157, .inr 1⟩,
    ⟨53, 0, 0, .inr 27⟩,
    ⟨57, 0, 158, .inr 26⟩,
    ⟨62, 0, 159, .inr 17⟩,
    ⟨63, 0, 160, .inr 1⟩,
    ⟨53, 0, 0, .inr 14⟩,
    ⟨57, 0, 161, .inr 12⟩,
    ⟨60, 0, 162, .inr 7⟩,
    ⟨61, 2, 163, .inr 22⟩,
    ⟨63, 0, 164, .inr 14⟩,
    ⟨15, 0, 0, .inl 12⟩,
    ⟨16, 0, 165, .inr 19⟩,
    ⟨26, 0, 166, .inr 7⟩,
    ⟨27, 0, 167, .inr 22⟩,
    ⟨28, 0, 168, .inr 27⟩,
    ⟨57, 0, 169, .inl 17⟩,
    ⟨50, 5, 170, .inl 14⟩,
    ⟨53, 6, 171, .inl 15⟩,
    ⟨58, 0, 172, .inr 10⟩,
    ⟨62, 0, 173, .inr 14⟩,
    ⟨51, 0, 0, .inr 15⟩,
    ⟨58, 0, 174, .inr 7⟩,
    ⟨66, 1, 175, .inr 17⟩,
    ⟨15, 0, 0, .inr 24⟩,
    ⟨16, 0, 176, .inr 14⟩,
    ⟨58, 0, 177, .inr 22⟩,
    ⟨66, 0, 178, .inr 25⟩,
    ⟨67, 2, 179, .inr 1⟩,
    ⟨18, 0, 0, .inr 15⟩,
    ⟨69, 0, 0, .inr 17⟩,
    ⟨11, 0, 0, .inr 10⟩,
    ⟨13, 0, 180, .inr 7⟩,
    ⟨14, 0, 181, .inr 22⟩,
    ⟨18, 0, 182, .inr 14⟩,
    ⟨49, 0, 183, .inr 3⟩,
    ⟨55, 0, 184, .inl 3⟩,
    ⟨59, 1, 185, .inr 15⟩,
    ⟨69, 3, 186, .inl 6⟩,
    ⟨11, 0, 0, .inr 23⟩,
    ⟨49, 0, 187, .inr 19⟩,
    ⟨55, 0, 188, .inr 8⟩,
    ⟨56, 1, 189, .inr 14⟩,
    ⟨71, 0, 190, .inr 1⟩,
    ⟨69, 4, 191, .inr 3⟩,
    ⟨2, 0, 0, .inr 16⟩,
    ⟨12, 0, 192, .inr 5⟩,
    ⟨13, 1, 193, .inr 20⟩,
    ⟨14, 1, 194, .inr 26⟩,
    ⟨17, 0, 195, .inr 7⟩,
    ⟨18, 1, 196, .inr 22⟩,
    ⟨19, 4, 197, .inr 27⟩,
    ⟨21, 0, 198, .inl 3⟩,
    ⟨55, 2, 199, .inr 12⟩,
    ⟨59, 1, 200, .inl 6⟩,
    ⟨69, 5, 201, .inr 13⟩,
    ⟨71, 2, 202, .inr 14⟩,
    ⟨8, 0, 0, .inr 16⟩,
    ⟨17, 0, 203, .inr 5⟩,
    ⟨18, 1, 204, .inr 20⟩,
    ⟨19, 1, 205, .inr 26⟩,
    ⟨21, 0, 206, .inl 1⟩,
    ⟨38, 0, 207, .inr 7⟩,
    ⟨39, 1, 208, .inr 22⟩,
    ⟨40, 0, 209, .inl 3⟩,
    ⟨69, 2, 210, .inr 11⟩,
    ⟨71, 2, 211, .inr 12⟩,
    ⟨73, 1, 212, .inl 6⟩,
    ⟨11, 0, 0, .inr 14⟩,
    ⟨15, 0, 213, .inr 13⟩,
    ⟨20, 0, 214, .inr 11⟩,
    ⟨30, 1, 215, .inr 15⟩,
    ⟨49, 0, 216, .inr 7⟩,
    ⟨57, 0, 217, .inr 6⟩,
    ⟨58, 0, 218, .inl 4⟩,
    ⟨49, 0, 0, .inr 22⟩,
    ⟨57, 0, 219, .inr 21⟩,
    ⟨75, 0, 220, .inr 1⟩,
    ⟨49, 0, 0, .inr 27⟩,
    ⟨75, 0, 221, .inr 17⟩,
    ⟨76, 0, 222, .inr 1⟩,
    ⟨15, 0, 0, .inr 14⟩,
    ⟨20, 0, 223, .inr 12⟩,
    ⟨27, 0, 224, .inr 7⟩,
    ⟨28, 2, 225, .inr 22⟩,
    ⟨30, 0, 226, .inr 14⟩,
    ⟨57, 0, 227, .inr 7⟩,
    ⟨62, 0, 228, .inl 3⟩,
    ⟨66, 0, 229, .inr 15⟩,
    ⟨75, 0, 230, .inl 6⟩,
    ⟨76, 5, 231, .inr 0⟩,
    ⟨57, 0, 0, .inr 22⟩,
    ⟨62, 0, 232, .inr 8⟩,
    ⟨64, 0, 233, .inr 14⟩,
    ⟨75, 0, 234, .inr 3⟩,
    ⟨76, 0, 235, .inl 3⟩,
    ⟨78, 0, 236, .inr 1⟩,
    ⟨49, 0, 0, .inr 14⟩,
    ⟨50, 0, 237, .inr 15⟩,
    ⟨57, 0, 238, .inr 13⟩,
    ⟨76, 0, 239, .inr 14⟩,
    ⟨79, 2, 240, .inr 15⟩,
    ⟨53, 0, 0, .inr 15⟩,
    ⟨57, 0, 241, .inr 14⟩,
    ⟨63, 0, 242, .inr 7⟩,
    ⟨64, 2, 243, .inr 22⟩,
    ⟨65, 0, 244, .inl 3⟩,
    ⟨76, 1, 245, .inr 12⟩,
    ⟨79, 1, 246, .inr 14⟩,
    ⟨80, 1, 247, .inl 6⟩,
    ⟨0, 0, 0, .inr 1⟩,
    ⟨0, 0, 0, .inr 17⟩,
    ⟨1, 0, 248, .inr 1⟩,
    ⟨0, 0, 0, .inr 25⟩,
    ⟨1, 0, 249, .inr 17⟩,
    ⟨2, 0, 250, .inr 1⟩,
    ⟨0, 0, 0, .inl 8⟩,
    ⟨0, 0, 0, .inr 18⟩,
    ⟨1, 0, 251, .inr 3⟩,
    ⟨2, 0, 252, .inl 3⟩,
    ⟨4, 0, 253, .inr 17⟩,
    ⟨0, 0, 0, .inl 6⟩,
    ⟨1, 0, 254, .inr 0⟩,
    ⟨3, 0, 255, .inr 24⟩,
    ⟨0, 0, 0, .inr 3⟩,
    ⟨1, 0, 256, .inl 3⟩,
    ⟨6, 0, 257, .inr 1⟩,
    ⟨0, 0, 0, .inr 19⟩,
    ⟨1, 0, 258, .inr 8⟩,
    ⟨3, 0, 259, .inr 14⟩,
    ⟨6, 0, 260, .inr 17⟩,
    ⟨7, 0, 261, .inr 1⟩,
    ⟨6, 0, 0, .inr 25⟩,
    ⟨7, 0, 262, .inr 17⟩,
    ⟨8, 0, 263, .inr 1⟩,
    ⟨0, 0, 0, .inr 4⟩,
    ⟨1, 0, 264, .inl 1⟩,
    ⟨4, 0, 265, .inr 3⟩,
    ⟨6, 0, 266, .inr 2⟩,
    ⟨7, 0, 267, .inl 6⟩,
    ⟨8, 0, 268, .inr 0⟩,
    ⟨0, 0, 0, .inl 3⟩,
    ⟨4, 0, 269, .inl 4⟩,
    ⟨0, 0, 0, .inr 8⟩,
    ⟨2, 0, 270, .inr 14⟩,
    ⟨5, 0, 271, .inr 15⟩,
    ⟨11, 0, 272, .inr 1⟩,
    ⟨11, 0, 0, .inr 17⟩,
    ⟨12, 0, 273, .inr 1⟩,
    ⟨11, 0, 0, .inr 25⟩,
    ⟨12, 0, 274, .inr 17⟩,
    ⟨13, 0, 275, .inr 1⟩,
    ⟨0, 0, 0, .inl 2⟩,
    ⟨4, 0, 276, .inl 3⟩,
    ⟨11, 0, 277, .inl 8⟩,
    ⟨11, 0, 0, .inr 18⟩,
    ⟨12, 0, 278, .inr 3⟩,
    ⟨13, 0, 279, .inl 3⟩,
    ⟨15, 0, 280, .inr 17⟩,
    ⟨0, 0, 0, .inr 10⟩,
    ⟨2, 0, 281, .inr 7⟩,
    ⟨3, 0, 282, .inr 22⟩,
    ⟨6, 0, 283, .inr 8⟩,
    ⟨8, 0, 284, .inr 14⟩,
    ⟨11, 0, 285, .inr 3⟩,
    ⟨12, 0, 286, .inl 3⟩,
    ⟨0, 0, 0, .inl 0⟩,
    ⟨4, 0, 287, .inl 1⟩,
    ⟨6, 0, 288, .inl 2⟩,
    ⟨11, 0, 289, .inl 5⟩,
    ⟨15, 0, 290, .inl 6⟩,
    ⟨6, 0, 0, .inr 3⟩,
    ⟨7, 0, 291, .inl 3⟩,
    ⟨6, 0, 0, .inr 19⟩,
    ⟨7, 0, 292, .inr 8⟩,
    ⟨9, 0, 293, .inr 14⟩,
    ⟨19, 0, 294, .inr 1⟩,
    ⟨6, 0, 0, .inr 10⟩,
    ⟨8, 0, 295, .inr 7⟩,
    ⟨9, 0, 296, .inr 22⟩,
    ⟨17, 0, 297, .inl 3⟩,
    ⟨20, 0, 298, .inr 14⟩,
    ⟨6, 0, 0, .inr 23⟩,
    ⟨17, 0, 299, .inr 8⟩,
    ⟨21, 0, 300, .inr 1⟩,
    ⟨7, 0, 0, .inr 5⟩,
    ⟨8, 0, 301, .inr 20⟩,
    ⟨9, 0, 302, .inr 26⟩,
    ⟨17, 1, 303, .inr 12⟩,
    ⟨19, 0, 304, .inr 7⟩,
    ⟨20, 0, 305, .inr 22⟩,
    ⟨21, 1, 306, .inr 14⟩,
    ⟨4, 0, 0, .inr 15⟩,
    ⟨18, 0, 307, .inr 7⟩,
    ⟨18, 0, 0, .inr 22⟩,
    ⟨24, 0, 308, .inr 1⟩,
    ⟨11, 0, 0, .inl 2⟩,
    ⟨15, 0, 309, .inl 3⟩,
    ⟨26, 0, 0, .inl 12⟩,
    ⟨27, 0, 0, .inr 17⟩,
    ⟨11, 0, 0, .inr 9⟩,
    ⟨13, 0, 310, .inr 12⟩,
    ⟨15, 0, 311, .inr 8⟩,
    ⟨16, 0, 312, .inr 14⟩,
    ⟨26, 0, 313, .inr 1⟩,
    ⟨27, 4, 314, .inr 3⟩,
    ⟨11, 0, 0, .inr 10⟩,
    ⟨13, 0, 315, .inr 7⟩,
    ⟨14, 0, 316, .inr 22⟩,
    ⟨11, 0, 0, .inr 23⟩,
    ⟨30, 0, 317, .inr 1⟩,
    ⟨2, 0, 0, .inr 16⟩,
    ⟨12, 0, 318, .inr 5⟩,
    ⟨13, 1, 319, .inr 20⟩,
    ⟨14, 1, 320, .inr 26⟩,
    ⟨17, 0, 321, .inr 7⟩,
    ⟨30, 2, 322, .inr 14⟩,
    ⟨8, 0, 0, .inr 16⟩,
    ⟨17, 0, 323, .inr 5⟩,
    ⟨21, 0, 324, .inr 7⟩,
    ⟨22, 1, 325, .inr 22⟩,
    ⟨23, 0, 326, .inl 3⟩,
    ⟨32, 1, 327, .inl 6⟩,
    ⟨30, 5, 328, .inr 12⟩,
    ⟨15, 0, 0, .inr 14⟩,
    ⟨18, 0, 329, .inr 12⟩,
    ⟨26, 0, 330, .inr 7⟩,
    ⟨26, 0, 0, .inr 22⟩,
    ⟨34, 0, 331, .inr 1⟩,
    ⟨26, 0, 0, .inr 14⟩,
    ⟨27, 0, 332, .inr 15⟩,
    ⟨35, 0, 333, .inr 14⟩,
    ⟨0, 0, 0, .inr 1⟩,
    ⟨0, 0, 0, .inr 17⟩,
    ⟨1, 0, 334, .inr 1⟩,
    ⟨0, 0, 0, .inr 25⟩,
    ⟨1, 0, 335, .inr 17⟩,
    ⟨2, 0, 336, .inr 1⟩,
    ⟨0, 0, 0, .inl 8⟩,
    ⟨0, 0, 0, .inr 18⟩,
    ⟨1, 0, 337, .inr 3⟩,
    ⟨2, 0, 338, .inl 3⟩,
    ⟨4, 0, 339, .inr 17⟩,
    ⟨0, 0, 0, .inl 6⟩,
    ⟨1, 0, 340, .inr 0⟩,
    ⟨3, 0, 341, .inr 24⟩,
    ⟨0, 0, 0, .inr 3⟩,
    ⟨1, 0, 342, .inl 3⟩,
    ⟨6, 0, 343, .inr 1⟩,
    ⟨0, 0, 0, .inr 19⟩,
    ⟨1, 0, 344, .inr 8⟩,
    ⟨3, 0, 345, .inr 14⟩,
    ⟨6, 0, 346, .inr 17⟩,
    ⟨7, 0, 347, .inr 1⟩,
    ⟨6, 0, 0, .inr 25⟩,
    ⟨7, 0, 348, .inr 17⟩,
    ⟨8, 0, 349, .inr 1⟩,
    ⟨0, 0, 0, .inr 4⟩,
    ⟨1, 0, 350, .inl 1⟩,
    ⟨4, 0, 351, .inr 3⟩,
    ⟨6, 0, 352, .inr 2⟩,
    ⟨7, 0, 353, .inl 6⟩,
    ⟨8, 0, 354, .inr 0⟩,
    ⟨0, 0, 0, .inl 3⟩,
    ⟨4, 0, 355, .inl 4⟩,
    ⟨0, 0, 0, .inr 8⟩,
    ⟨2, 0, 356, .inr 14⟩,
    ⟨5, 0, 357, .inr 15⟩,
    ⟨11, 0, 358, .inr 1⟩,
    ⟨11, 0, 0, .inr 17⟩,
    ⟨12, 0, 359, .inr 1⟩,
    ⟨11, 0, 0, .inr 25⟩,
    ⟨12, 0, 360, .inr 17⟩,
    ⟨13, 0, 361, .inr 1⟩,
    ⟨0, 0, 0, .inl 2⟩,
    ⟨4, 0, 362, .inl 3⟩,
    ⟨11, 0, 363, .inl 8⟩,
    ⟨11, 0, 0, .inr 18⟩,
    ⟨12, 0, 364, .inr 3⟩,
    ⟨13, 0, 365, .inl 3⟩,
    ⟨15, 0, 366, .inr 17⟩,
    ⟨0, 0, 0, .inl 0⟩,
    ⟨4, 0, 367, .inl 1⟩,
    ⟨6, 0, 368, .inl 2⟩,
    ⟨11, 0, 369, .inl 5⟩,
    ⟨15, 0, 370, .inl 6⟩,
    ⟨1, 0, 0, .inr 5⟩,
    ⟨2, 0, 371, .inr 20⟩,
    ⟨3, 0, 372, .inr 26⟩,
    ⟨7, 0, 373, .inr 7⟩,
    ⟨8, 0, 374, .inr 22⟩,
    ⟨9, 3, 375, .inr 27⟩,
    ⟨12, 1, 376, .inr 12⟩,
    ⟨6, 0, 0, .inr 3⟩,
    ⟨7, 0, 377, .inl 3⟩,
    ⟨6, 0, 0, .inr 19⟩,
    ⟨7, 0, 378, .inr 8⟩,
    ⟨9, 0, 379, .inr 14⟩,
    ⟨19, 0, 380, .inr 1⟩,
    ⟨6, 0, 0, .inr 10⟩,
    ⟨8, 0, 381, .inr 7⟩,
    ⟨9, 0, 382, .inr 22⟩,
    ⟨18, 1, 383, .inr 15⟩,
    ⟨20, 0, 384, .inr 14⟩,
    ⟨6, 0, 0, .inr 23⟩,
    ⟨21, 0, 385, .inr 1⟩,
    ⟨7, 0, 0, .inr 5⟩,
    ⟨8, 0, 386, .inr 20⟩,
    ⟨9, 0, 387, .inr 26⟩,
    ⟨18, 0, 388, .inl 6⟩,
    ⟨19, 0, 389, .inr 7⟩,
    ⟨20, 0, 390, .inr 22⟩,
    ⟨21, 1, 391, .inr 14⟩,
    ⟨4, 0, 0, .inr 15⟩,
    ⟨17, 0, 392, .inr 7⟩,
    ⟨17, 0, 0, .inr 22⟩,
    ⟨24, 0, 393, .inr 1⟩,
    ⟨11, 0, 0, .inl 2⟩,
    ⟨15, 0, 394, .inl 3⟩,
    ⟨26, 0, 0, .inl 12⟩,
    ⟨27, 0, 0, .inr 17⟩,
    ⟨11, 0, 0, .inr 9⟩,
    ⟨13, 0, 395, .inr 12⟩,
    ⟨15, 0, 396, .inr 8⟩,
    ⟨16, 0, 397, .inr 14⟩,
    ⟨26, 0, 398, .inr 1⟩,
    ⟨27, 4, 399, .inr 3⟩,
    ⟨11, 0, 0, .inr 10⟩,
    ⟨13, 0, 400, .inr 7⟩,
    ⟨14, 0, 401, .inr 22⟩,
    ⟨11, 0, 0, .inr 23⟩,
    ⟨30, 0, 402, .inr 1⟩,
    ⟨2, 0, 0, .inr 16⟩,
    ⟨12, 0, 403, .inr 5⟩,
    ⟨13, 1, 404, .inr 20⟩,
    ⟨14, 1, 405, .inr 26⟩,
    ⟨18, 0, 406, .inl 3⟩,
    ⟨30, 2, 407, .inr 14⟩,
    ⟨8, 0, 0, .inr 16⟩,
    ⟨18, 0, 408, .inl 1⟩,
    ⟨21, 0, 409, .inr 7⟩,
    ⟨22, 2, 410, .inr 22⟩,
    ⟨23, 0, 411, .inl 3⟩,
    ⟨32, 1, 412, .inl 6⟩,
    ⟨30, 5, 413, .inr 12⟩,
    ⟨15, 0, 0, .inr 14⟩,
    ⟨17, 0, 414, .inr 12⟩,
    ⟨26, 0, 415, .inr 7⟩,
    ⟨26, 0, 0, .inr 22⟩,
    ⟨34, 0, 416, .inr 1⟩,
    ⟨26, 0, 0, .inr 14⟩,
    ⟨27, 0, 417, .inr 15⟩,
    ⟨35, 0, 418, .inr 14⟩
  ]

def smallPortRecord (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) :
    SmallPortRecord :=
  smallPortRecords ⟨(smallPortStart p v + s.val) % 572, Nat.mod_lt _ (by decide)⟩

def smallBefore (p : SmallPatchId) (k : ℕ) : Finset Blocks :=
  (Finset.univ.filter (fun i : SmallCellId => i.val < k)).image (smallCell p)

def smallActualPort (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) :
    Set stablePlane :=
  planeCell (smallCell p v) ∩ planeCell (smallCell p (smallPortRecord p v s).oldCell)

def smallPortUnion (p : SmallPatchId) (v : SmallCellId) : Set stablePlane :=
  ⋃ s : SmallPortSlot, ⋃ (_hs : s.val < smallPortCount p v), smallActualPort p v s

private def FrameCompatible (b c : Blocks) (m : ModelId) : Prop :=
  (word b).length ≤ (word c).length ∧
    modelGap m = (word c).length - (word b).length ∧
      normalizedOffset (word b) (word c) = modelOffset m

private instance (b c : Blocks) (m : ModelId) : Decidable (FrameCompatible b c m) := by
  unfold FrameCompatible
  infer_instance

private def smallPortShort (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) :
    Blocks :=
  if (word (smallCell p v)).length ≤
      (word (smallCell p (smallPortRecord p v s).oldCell)).length then
    smallCell p v else smallCell p (smallPortRecord p v s).oldCell

private def smallPortLong (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) :
    Blocks :=
  if (word (smallCell p v)).length ≤
      (word (smallCell p (smallPortRecord p v s).oldCell)).length then
    smallCell p (smallPortRecord p v s).oldCell else smallCell p v

private def NativePortCertificate
    (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) : Prop :=
  (smallPortRecord p v s).oldCell.val < v.val ∧
    FrameCompatible (smallPortShort p v s) (smallPortLong p v s)
      (smallPortRecord p v s).model ∧
        NonexceptionalModel (smallPortRecord p v s).model

private instance (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) :
    Decidable (NativePortCertificate p v s) := by
  unfold NativePortCertificate NonexceptionalModel
  infer_instance

private theorem all_actual_port_certificates :
    ∀ (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot),
      v.val < smallPatchCount p → s.val < smallPortCount p v →
        NativePortCertificate p v s := by
  intro p v
  fin_cases p <;> fin_cases v <;> decide +kernel

private theorem all_noninitial_port_counts_positive :
    ∀ (p : SmallPatchId) (v : SmallCellId),
      0 < v.val → v.val < smallPatchCount p → 0 < smallPortCount p v := by
  decide +kernel

private theorem all_port_counts_bounded :
    ∀ (p : SmallPatchId) (v : SmallCellId), smallPortCount p v ≤ 12 := by
  decide +kernel

/-- Exhaustive actual integral-frame exclusion, rather than JSON pair truth. -/
private theorem all_actual_frame_ports_covered :
    ∀ (p : SmallPatchId) (v old : SmallCellId) (m : ModelId),
      v.val < smallPatchCount p → old.val < v.val →
      (FrameCompatible (smallCell p v) (smallCell p old) m ∨
        FrameCompatible (smallCell p old) (smallCell p v) m) →
      ∃ s : SmallPortSlot, s.val < smallPortCount p v ∧
        (smallPortRecord p v s).oldCell = old := by
  intro p v
  fin_cases p <;> fin_cases v <;> decide +kernel

private def NativeTreeCertificate
    (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) : Prop :=
  (smallPortRecord p v s).parent.val < s.val ∧
    smallTreePatch (smallPortRecord p v s).tree = p ∧
    smallTreeVertices (smallPortRecord p v s).tree 0 = v ∧
    smallTreeVertices (smallPortRecord p v s).tree 1 =
      (smallPortRecord p v (smallPortRecord p v s).parent).oldCell ∧
    smallTreeVertices (smallPortRecord p v s).tree 2 =
      (smallPortRecord p v s).oldCell

private instance (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot) :
    Decidable (NativeTreeCertificate p v s) := by
  unfold NativeTreeCertificate
  infer_instance

private theorem all_actual_link_tree_certificates :
    ∀ (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot),
      v.val < smallPatchCount p → s.val < smallPortCount p v → 0 < s.val →
        NativeTreeCertificate p v s := by
  decide +kernel

private theorem all_actual_small_cells_in_I8 :
    ∀ (p : SmallPatchId) (v : SmallCellId), v.val < smallPatchCount p →
      smallCell p v ∈ I8Labels := by
  decide +kernel

theorem actual_small_cell_stops (p : SmallPatchId) (v : SmallCellId)
    (hv : v.val < smallPatchCount p) : StopsAt 8 (smallCell p v) := by
  classical
  have hmem : smallCell p v ∈ safeWords actualU 8 := by
    rw [actual_I8_safeWords_exact]
    exact all_actual_small_cells_in_I8 p v hv
  exact (mem_stoppingWords 8 _).1 (Finset.mem_filter.mp hmem).1

theorem actual_small_port_isPathConnected
    (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot)
    (hv : v.val < smallPatchCount p) (hs : s.val < smallPortCount p v) :
    IsPathConnected (smallActualPort p v s) := by
  obtain ⟨hprev, hframe, hm⟩ := all_actual_port_certificates p v s hv hs
  obtain ⟨hlen, hgap, hoffset⟩ := hframe
  have hwhole := whole_pair_eq_model_image
    (smallPortShort p v s) (smallPortLong p v s) hlen
    (smallPortRecord p v s).model hgap hoffset
  have he : smallActualPort p v s =
      wordHomeomorph (word (smallPortShort p v s)) ''
        modelCarrier (smallPortRecord p v s).model := by
    by_cases h : (word (smallCell p v)).length ≤
        (word (smallCell p (smallPortRecord p v s).oldCell)).length
    · simpa only [smallActualPort, smallPortShort, smallPortLong, if_pos h] using hwhole
    · have hr :
          planeCell (smallCell p (smallPortRecord p v s).oldCell) ∩
            planeCell (smallCell p v) =
          wordHomeomorph (word (smallPortShort p v s)) ''
            modelCarrier (smallPortRecord p v s).model := by
        simpa only [smallPortShort, smallPortLong, if_neg h] using hwhole
      exact (Set.inter_comm _ _).trans hr
  rw [he]
  exact (nonexceptional_model_isPathConnected _ hm).image
    (wordHomeomorph (word (smallPortShort p v s))).continuous_toFun

private theorem small_actual_port_subset_union
    (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot)
    (hs : s.val < smallPortCount p v) : smallActualPort p v s ⊆ smallPortUnion p v :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩

/-- Actual attachment equality: every possible original address is covered. -/
theorem actual_small_attachment_eq_ports
    (p : SmallPatchId) (v : SmallCellId) (hv : v.val < smallPatchCount p) :
    selectedLayer (smallBefore p v.val) ∩ planeCell (smallCell p v) =
      smallPortUnion p v := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx.1
    obtain ⟨old, hold, rfl⟩ := Finset.mem_image.mp hb
    have holdv : old.val < v.val := (Finset.mem_filter.mp hold).2
    have holdcount : old.val < smallPatchCount p := holdv.trans hv
    have hpair : x ∈ planeCell (smallCell p v) ∩ planeCell (smallCell p old) :=
      ⟨hx.2, hxb⟩
    rcases all_threshold_stopping_pair_whole_classified 8
        (smallCell p v) (smallCell p old)
        (actual_small_cell_stops p v hv) (actual_small_cell_stops p old holdcount) with
      hempty | ⟨short, long, m, horient, hlen, hgap, hoffset, _⟩
    · rw [hempty] at hpair
      exact hpair.elim
    · have hframe : FrameCompatible (smallCell p v) (smallCell p old) m ∨
          FrameCompatible (smallCell p old) (smallCell p v) m := by
        rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hlen, hgap, hoffset⟩
        · exact Or.inr ⟨hlen, hgap, hoffset⟩
      obtain ⟨s, hs, hso⟩ := all_actual_frame_ports_covered p v old m hv holdv hframe
      apply Set.mem_iUnion₂.mpr
      refine ⟨s, hs, ?_⟩
      change x ∈ planeCell (smallCell p v) ∩
        planeCell (smallCell p (smallPortRecord p v s).oldCell)
      rw [hso]
      exact hpair
  · intro hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    have hprev := (all_actual_port_certificates p v s hv hs).1
    exact ⟨Set.mem_iUnion₂.mpr ⟨smallCell p (smallPortRecord p v s).oldCell,
      Finset.mem_image.mpr ⟨(smallPortRecord p v s).oldCell,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩, rfl⟩, hxs.2⟩, hxs.1⟩

private theorem actual_small_tree_port_intersection
    (p : SmallPatchId) (v : SmallCellId) (s : SmallPortSlot)
    (hv : v.val < smallPatchCount p) (hs : s.val < smallPortCount p v)
    (hpos : 0 < s.val) :
    (smallPortRecord p v s).parent.val < s.val ∧
      smallTreePoint (smallPortRecord p v s).tree ∈
        smallActualPort p v (smallPortRecord p v s).parent ∩ smallActualPort p v s := by
  obtain ⟨hparent, hpatch, hcenter, hparcell, hchildcell⟩ :=
    all_actual_link_tree_certificates p v s hv hs hpos
  have h0 := actual_small_tree_whole_memberships (smallPortRecord p v s).tree 0
  have h1 := actual_small_tree_whole_memberships (smallPortRecord p v s).tree 1
  have h2 := actual_small_tree_whole_memberships (smallPortRecord p v s).tree 2
  change smallTreePoint (smallPortRecord p v s).tree ∈
    planeCell (smallCell (smallTreePatch (smallPortRecord p v s).tree)
      (smallTreeVertices (smallPortRecord p v s).tree 0)) at h0
  change smallTreePoint (smallPortRecord p v s).tree ∈
    planeCell (smallCell (smallTreePatch (smallPortRecord p v s).tree)
      (smallTreeVertices (smallPortRecord p v s).tree 1)) at h1
  change smallTreePoint (smallPortRecord p v s).tree ∈
    planeCell (smallCell (smallTreePatch (smallPortRecord p v s).tree)
      (smallTreeVertices (smallPortRecord p v s).tree 2)) at h2
  rw [hpatch, hcenter] at h0
  rw [hpatch, hparcell] at h1
  rw [hpatch, hchildcell] at h2
  exact ⟨hparent, ⟨h0, h1⟩, ⟨h0, h2⟩⟩

private theorem actual_small_port_union_isPathConnected
    (p : SmallPatchId) (v : SmallCellId)
    (hv0 : 0 < v.val) (hv : v.val < smallPatchCount p) :
    IsPathConnected (smallPortUnion p v) := by
  have hroot : (0 : SmallPortSlot).val < smallPortCount p v :=
    all_noninitial_port_counts_positive p v hv0 hv
  obtain ⟨x, hx⟩ := (actual_small_port_isPathConnected p v 0 hv hroot).nonempty
  have hj : ∀ n : ℕ, ∀ s : SmallPortSlot, s.val = n →
      s.val < smallPortCount p v → ∀ y : stablePlane, y ∈ smallActualPort p v s →
        JoinedIn (smallPortUnion p v) x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hsn hs y hy
      by_cases hz : s = 0
      · subst s
        exact ((actual_small_port_isPathConnected p v 0 hv hroot).joinedIn
          x hx y hy).mono (small_actual_port_subset_union p v 0 hroot)
      · have hpos : 0 < s.val := by
          apply Nat.pos_of_ne_zero
          intro hvz
          exact hz (Fin.ext hvz)
        have htree := actual_small_tree_port_intersection p v s hv hs hpos
        let par : SmallPortSlot := (smallPortRecord p v s).parent
        let z : stablePlane := smallTreePoint (smallPortRecord p v s).tree
        have hpar : par.val < s.val := htree.1
        have hparcount : par.val < smallPortCount p v := hpar.trans hs
        have hparn : par.val < n := hsn ▸ hpar
        have hxz : JoinedIn (smallPortUnion p v) x z :=
          ih par.val hparn par rfl hparcount z htree.2.1
        have hzy : JoinedIn (smallPortUnion p v) z y :=
          ((actual_small_port_isPathConnected p v s hv hs).joinedIn
            z htree.2.2 y hy).mono (small_actual_port_subset_union p v s hs)
        exact hxz.trans hzy
  refine ⟨x, small_actual_port_subset_union p v 0 hroot hx, ?_⟩
  intro y hy
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp hy
  exact hj s.val s rfl hs y hys

/-- All 81/36/36 TRUE finite insertions: full old carrier, actual PC,
no caller geometry and no point/component-label identification premise. -/
theorem actual_small_step_attachment_isPathConnected
    (p : SmallPatchId) (v : SmallCellId)
    (hv0 : 0 < v.val) (hv : v.val < smallPatchCount p) :
    IsPathConnected
      (selectedLayer (smallBefore p v.val) ∩ planeCell (smallCell p v)) := by
  rw [actual_small_attachment_eq_ports p v hv]
  exact actual_small_port_union_isPathConnected p v hv0 hv

end RauzyN4.R148ActualSmallCoreInsertionContacts
