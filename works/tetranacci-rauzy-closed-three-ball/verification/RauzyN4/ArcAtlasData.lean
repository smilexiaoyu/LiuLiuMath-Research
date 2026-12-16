import RauzyN4.ProjectedFamilies

noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def atlasQ : Fin 44 → Positions := ![![![0,0,0,0],![0,0,0,1],![0,1,-1,0],![0,1,-1,1],![1,0,-1,1],![0,0,0,0]],![![0,0,0,0],![0,0,0,1],![1,-1,0,1],![1,0,-1,1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![0,1,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![0,1,0,-1],![1,0,0,-1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![1,-1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![1,-1,0,0],![1,-1,1,-1],![1,0,0,-1],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![1,-1,0,0],![1,-1,1,0],![1,0,0,-1],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![1,-1,1,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![1,-1,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,1,-1],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,-1],![0,1,0,-1],![1,0,-1,0],![1,0,0,-1],![0,0,0,0]],![![0,0,0,0],![0,1,-1,-1],![1,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,-1],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![0,1,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![0,1,0,-1],![1,0,-1,0],![1,0,0,-1],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![0,1,0,-1],![1,0,-1,0],![1,1,-1,-1],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![0,1,0,-1],![1,0,0,-1],![1,1,-1,-1],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![1,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![1,0,-1,0],![1,0,-1,1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![1,0,-1,0],![1,0,0,-1],![1,1,-1,-1],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![1,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,0],![1,1,-1,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,-1,1],![1,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,0,-1],![1,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,0,-1],![1,0,-1,0],![1,0,0,-1],![1,1,-1,-1],![0,0,0,0]],![![0,0,0,0],![0,1,0,-1],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,1,0,-1],![1,1,-1,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,-1,1],![1,-1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,-1,1],![1,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,0],![1,-1,0,1],![1,0,-1,0],![1,0,-1,1],![0,0,0,0]],![![0,0,0,0],![1,-1,0,0],![1,-1,1,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,0],![1,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,0],![1,0,-1,0],![1,0,0,-1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,0],![1,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,0],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,1],![1,-1,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,1],![1,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,0,1],![1,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,1,-1],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,-1,1,0],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,-1,0],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,-1,0],![1,1,-1,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,0,-1],![1,1,-1,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]]]

def atlasSource : Fin 58 → Fin 44 := ![0,0,1,2,2,2,2,2,3,4,5,6,7,8,9,10,11,12,13,13,13,13,13,14,15,16,17,18,19,20,20,21,22,23,23,24,25,26,27,28,29,30,30,31,32,33,34,34,35,36,37,38,38,39,40,41,42,43]

def atlasTarget : Fin 58 → Fin 44 := ![10,14,33,17,20,23,11,17,3,43,19,25,39,32,2,15,24,4,32,34,37,38,32,16,25,5,26,3,14,11,17,7,28,12,21,27,15,9,29,22,42,5,6,21,35,33,39,40,41,17,29,32,37,31,28,13,24,4]

def atlasLabel : Fin 58 → Z4 := ![![1,0,-1,1],![1,0,-1,1],![1,-1,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![1,0,0,0],![1,0,0,-1],![1,-1,0,0],![1,-1,0,0],![1,-1,0,0],![1,-1,1,-1],![1,-1,1,0],![1,0,0,-1],![1,0,-1,0],![1,0,-1,0],![1,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![1,0,-1,0],![1,0,-1,0],![1,0,0,-1],![1,0,-1,0],![1,0,-1,0],![1,0,-1,0],![1,0,-1,1],![1,0,-1,1],![1,0,0,-1],![1,0,0,0],![1,0,-1,1],![1,0,-1,1],![1,0,-1,0],![1,0,-1,0],![1,0,0,-1],![1,0,0,0],![1,-1,-1,1],![1,-1,-1,1],![1,-1,0,0],![1,-1,0,0],![1,-1,0,0],![1,-1,0,0],![1,-1,0,0],![1,-1,0,0],![1,-1,0,0],![1,-1,0,0],![1,-1,0,1],![1,-1,0,1],![1,-1,0,1],![1,-1,0,1],![1,-1,1,-1],![1,-1,1,0],![1,0,-1,0],![1,0,-1,0],![1,0,0,-1]]

def atlasBits : Fin 58 → DigitChoice := ![![false,true,true,true,false,false],![true,true,true,true,false,true],![true,true,false,false,true,true],![false,false,false,false,false,false],![false,false,true,false,false,false],![false,true,true,false,false,false],![true,false,true,true,true,true],![true,true,true,true,true,true],![true,true,true,false,true,true],![true,true,false,true,true,true],![true,true,false,false,false,true],![true,true,false,false,false,true],![true,true,false,true,true,true],![true,true,false,true,true,true],![true,true,false,true,true,true],![true,true,true,false,false,true],![true,true,false,true,true,true],![true,true,false,true,true,true],![false,false,false,false,false,false],![false,false,true,false,false,false],![false,true,false,false,false,false],![false,true,true,false,false,false],![true,true,true,true,true,true],![true,true,true,false,false,true],![true,true,true,false,false,true],![true,true,true,false,false,true],![true,true,false,true,true,true],![true,true,false,false,true,true],![true,true,false,false,false,true],![false,true,false,false,false,false],![true,true,false,true,true,true],![true,true,false,true,true,true],![true,true,false,true,true,true],![false,true,false,false,false,false],![true,true,false,true,true,true],![true,true,false,true,true,true],![true,true,false,false,false,true],![true,true,false,true,true,true],![true,true,false,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,false,false,false,true],![true,false,false,false,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,false,false,true,true],![true,false,false,true,true,true],![true,false,true,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,true,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true],![true,false,false,true,true,true]]

theorem atlasQ_zero : ∀ s : Fin 44,atlasQ s 0=0 := by decide

theorem atlasQ_pairs : ∀ s : Fin 44,∀ i j : Fin 6,atlasQ s i-atlasQ s j ∈ binaryCarries := by decide

theorem atlasBranch_match : ∀ e : Fin 58,BranchMatch (atlasQ (atlasSource e)) (atlasBits e)
    (atlasQ (atlasTarget e)) (atlasLabel e) := by decide

private theorem atlasComplete_0 : ∀ d : DigitChoice,ValidDigits (atlasQ 0) d →
    ∃ e : Fin 58,atlasSource e=0 ∧ atlasBits e=d := by decide

private theorem atlasComplete_1 : ∀ d : DigitChoice,ValidDigits (atlasQ 1) d →
    ∃ e : Fin 58,atlasSource e=1 ∧ atlasBits e=d := by decide

private theorem atlasComplete_2 : ∀ d : DigitChoice,ValidDigits (atlasQ 2) d →
    ∃ e : Fin 58,atlasSource e=2 ∧ atlasBits e=d := by decide

private theorem atlasComplete_3 : ∀ d : DigitChoice,ValidDigits (atlasQ 3) d →
    ∃ e : Fin 58,atlasSource e=3 ∧ atlasBits e=d := by decide

private theorem atlasComplete_4 : ∀ d : DigitChoice,ValidDigits (atlasQ 4) d →
    ∃ e : Fin 58,atlasSource e=4 ∧ atlasBits e=d := by decide

private theorem atlasComplete_5 : ∀ d : DigitChoice,ValidDigits (atlasQ 5) d →
    ∃ e : Fin 58,atlasSource e=5 ∧ atlasBits e=d := by decide

private theorem atlasComplete_6 : ∀ d : DigitChoice,ValidDigits (atlasQ 6) d →
    ∃ e : Fin 58,atlasSource e=6 ∧ atlasBits e=d := by decide

private theorem atlasComplete_7 : ∀ d : DigitChoice,ValidDigits (atlasQ 7) d →
    ∃ e : Fin 58,atlasSource e=7 ∧ atlasBits e=d := by decide

private theorem atlasComplete_8 : ∀ d : DigitChoice,ValidDigits (atlasQ 8) d →
    ∃ e : Fin 58,atlasSource e=8 ∧ atlasBits e=d := by decide

private theorem atlasComplete_9 : ∀ d : DigitChoice,ValidDigits (atlasQ 9) d →
    ∃ e : Fin 58,atlasSource e=9 ∧ atlasBits e=d := by decide

private theorem atlasComplete_10 : ∀ d : DigitChoice,ValidDigits (atlasQ 10) d →
    ∃ e : Fin 58,atlasSource e=10 ∧ atlasBits e=d := by decide

private theorem atlasComplete_11 : ∀ d : DigitChoice,ValidDigits (atlasQ 11) d →
    ∃ e : Fin 58,atlasSource e=11 ∧ atlasBits e=d := by decide

private theorem atlasComplete_12 : ∀ d : DigitChoice,ValidDigits (atlasQ 12) d →
    ∃ e : Fin 58,atlasSource e=12 ∧ atlasBits e=d := by decide

private theorem atlasComplete_13 : ∀ d : DigitChoice,ValidDigits (atlasQ 13) d →
    ∃ e : Fin 58,atlasSource e=13 ∧ atlasBits e=d := by decide

private theorem atlasComplete_14 : ∀ d : DigitChoice,ValidDigits (atlasQ 14) d →
    ∃ e : Fin 58,atlasSource e=14 ∧ atlasBits e=d := by decide

private theorem atlasComplete_15 : ∀ d : DigitChoice,ValidDigits (atlasQ 15) d →
    ∃ e : Fin 58,atlasSource e=15 ∧ atlasBits e=d := by decide

private theorem atlasComplete_16 : ∀ d : DigitChoice,ValidDigits (atlasQ 16) d →
    ∃ e : Fin 58,atlasSource e=16 ∧ atlasBits e=d := by decide

private theorem atlasComplete_17 : ∀ d : DigitChoice,ValidDigits (atlasQ 17) d →
    ∃ e : Fin 58,atlasSource e=17 ∧ atlasBits e=d := by decide

private theorem atlasComplete_18 : ∀ d : DigitChoice,ValidDigits (atlasQ 18) d →
    ∃ e : Fin 58,atlasSource e=18 ∧ atlasBits e=d := by decide

private theorem atlasComplete_19 : ∀ d : DigitChoice,ValidDigits (atlasQ 19) d →
    ∃ e : Fin 58,atlasSource e=19 ∧ atlasBits e=d := by decide

private theorem atlasComplete_20 : ∀ d : DigitChoice,ValidDigits (atlasQ 20) d →
    ∃ e : Fin 58,atlasSource e=20 ∧ atlasBits e=d := by decide

private theorem atlasComplete_21 : ∀ d : DigitChoice,ValidDigits (atlasQ 21) d →
    ∃ e : Fin 58,atlasSource e=21 ∧ atlasBits e=d := by decide

private theorem atlasComplete_22 : ∀ d : DigitChoice,ValidDigits (atlasQ 22) d →
    ∃ e : Fin 58,atlasSource e=22 ∧ atlasBits e=d := by decide

private theorem atlasComplete_23 : ∀ d : DigitChoice,ValidDigits (atlasQ 23) d →
    ∃ e : Fin 58,atlasSource e=23 ∧ atlasBits e=d := by decide

private theorem atlasComplete_24 : ∀ d : DigitChoice,ValidDigits (atlasQ 24) d →
    ∃ e : Fin 58,atlasSource e=24 ∧ atlasBits e=d := by decide

private theorem atlasComplete_25 : ∀ d : DigitChoice,ValidDigits (atlasQ 25) d →
    ∃ e : Fin 58,atlasSource e=25 ∧ atlasBits e=d := by decide

private theorem atlasComplete_26 : ∀ d : DigitChoice,ValidDigits (atlasQ 26) d →
    ∃ e : Fin 58,atlasSource e=26 ∧ atlasBits e=d := by decide

private theorem atlasComplete_27 : ∀ d : DigitChoice,ValidDigits (atlasQ 27) d →
    ∃ e : Fin 58,atlasSource e=27 ∧ atlasBits e=d := by decide

private theorem atlasComplete_28 : ∀ d : DigitChoice,ValidDigits (atlasQ 28) d →
    ∃ e : Fin 58,atlasSource e=28 ∧ atlasBits e=d := by decide

private theorem atlasComplete_29 : ∀ d : DigitChoice,ValidDigits (atlasQ 29) d →
    ∃ e : Fin 58,atlasSource e=29 ∧ atlasBits e=d := by decide

private theorem atlasComplete_30 : ∀ d : DigitChoice,ValidDigits (atlasQ 30) d →
    ∃ e : Fin 58,atlasSource e=30 ∧ atlasBits e=d := by decide

private theorem atlasComplete_31 : ∀ d : DigitChoice,ValidDigits (atlasQ 31) d →
    ∃ e : Fin 58,atlasSource e=31 ∧ atlasBits e=d := by decide

private theorem atlasComplete_32 : ∀ d : DigitChoice,ValidDigits (atlasQ 32) d →
    ∃ e : Fin 58,atlasSource e=32 ∧ atlasBits e=d := by decide

private theorem atlasComplete_33 : ∀ d : DigitChoice,ValidDigits (atlasQ 33) d →
    ∃ e : Fin 58,atlasSource e=33 ∧ atlasBits e=d := by decide

private theorem atlasComplete_34 : ∀ d : DigitChoice,ValidDigits (atlasQ 34) d →
    ∃ e : Fin 58,atlasSource e=34 ∧ atlasBits e=d := by decide

private theorem atlasComplete_35 : ∀ d : DigitChoice,ValidDigits (atlasQ 35) d →
    ∃ e : Fin 58,atlasSource e=35 ∧ atlasBits e=d := by decide

private theorem atlasComplete_36 : ∀ d : DigitChoice,ValidDigits (atlasQ 36) d →
    ∃ e : Fin 58,atlasSource e=36 ∧ atlasBits e=d := by decide

private theorem atlasComplete_37 : ∀ d : DigitChoice,ValidDigits (atlasQ 37) d →
    ∃ e : Fin 58,atlasSource e=37 ∧ atlasBits e=d := by decide

private theorem atlasComplete_38 : ∀ d : DigitChoice,ValidDigits (atlasQ 38) d →
    ∃ e : Fin 58,atlasSource e=38 ∧ atlasBits e=d := by decide

private theorem atlasComplete_39 : ∀ d : DigitChoice,ValidDigits (atlasQ 39) d →
    ∃ e : Fin 58,atlasSource e=39 ∧ atlasBits e=d := by decide

private theorem atlasComplete_40 : ∀ d : DigitChoice,ValidDigits (atlasQ 40) d →
    ∃ e : Fin 58,atlasSource e=40 ∧ atlasBits e=d := by decide

private theorem atlasComplete_41 : ∀ d : DigitChoice,ValidDigits (atlasQ 41) d →
    ∃ e : Fin 58,atlasSource e=41 ∧ atlasBits e=d := by decide

private theorem atlasComplete_42 : ∀ d : DigitChoice,ValidDigits (atlasQ 42) d →
    ∃ e : Fin 58,atlasSource e=42 ∧ atlasBits e=d := by decide

private theorem atlasComplete_43 : ∀ d : DigitChoice,ValidDigits (atlasQ 43) d →
    ∃ e : Fin 58,atlasSource e=43 ∧ atlasBits e=d := by decide

theorem atlasComplete (s : Fin 44) (d : DigitChoice) (h : ValidDigits (atlasQ s) d) :
    ∃ e : Fin 58,atlasSource e=s ∧ atlasBits e=d := by
  fin_cases s

  · exact atlasComplete_0 d h

  · exact atlasComplete_1 d h

  · exact atlasComplete_2 d h

  · exact atlasComplete_3 d h

  · exact atlasComplete_4 d h

  · exact atlasComplete_5 d h

  · exact atlasComplete_6 d h

  · exact atlasComplete_7 d h

  · exact atlasComplete_8 d h

  · exact atlasComplete_9 d h

  · exact atlasComplete_10 d h

  · exact atlasComplete_11 d h

  · exact atlasComplete_12 d h

  · exact atlasComplete_13 d h

  · exact atlasComplete_14 d h

  · exact atlasComplete_15 d h

  · exact atlasComplete_16 d h

  · exact atlasComplete_17 d h

  · exact atlasComplete_18 d h

  · exact atlasComplete_19 d h

  · exact atlasComplete_20 d h

  · exact atlasComplete_21 d h

  · exact atlasComplete_22 d h

  · exact atlasComplete_23 d h

  · exact atlasComplete_24 d h

  · exact atlasComplete_25 d h

  · exact atlasComplete_26 d h

  · exact atlasComplete_27 d h

  · exact atlasComplete_28 d h

  · exact atlasComplete_29 d h

  · exact atlasComplete_30 d h

  · exact atlasComplete_31 d h

  · exact atlasComplete_32 d h

  · exact atlasComplete_33 d h

  · exact atlasComplete_34 d h

  · exact atlasComplete_35 d h

  · exact atlasComplete_36 d h

  · exact atlasComplete_37 d h

  · exact atlasComplete_38 d h

  · exact atlasComplete_39 d h

  · exact atlasComplete_40 d h

  · exact atlasComplete_41 d h

  · exact atlasComplete_42 d h

  · exact atlasComplete_43 d h

def atlasEndNum : Fin 44 → Fin 2 → Z4 := ![![![1,1,-2,1],![1,1,-2,1]],![![2,-1,-1,2],![2,-1,-1,2]],![![-2,1,1,-2],![0,0,0,-3]],![![0,0,0,-3],![0,0,0,-3]],![![1,-2,1,-2],![1,-2,1,-2]],![![1,-2,1,-2],![1,-2,1,-2]],![![1,-2,1,-2],![1,-2,1,-2]],![![1,-2,1,-2],![1,-2,1,-2]],![![2,-1,2,-1],![1,-2,1,-2]],![![1,-2,1,-2],![0,0,0,-3]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![-1,2,-1,-1],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![0,0,-3,0]],![![0,0,-3,0],![0,0,-3,0]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,1],![0,0,-3,0]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,1],![1,1,-2,1]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![0,0,0,-3]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,-2,-2,1],![1,-2,-2,1]],![![1,-2,-2,1],![1,-2,-2,1]],![![1,-2,-2,1],![1,-2,-2,1]],![![1,-2,1,-2],![1,-2,1,-2]],![![2,-1,-1,-1],![1,-2,-2,1]],![![2,-1,-1,-1],![2,-1,-1,-1]],![![1,-2,-2,1],![1,-2,-2,1]],![![2,-1,-1,-1],![1,-2,1,-2]],![![1,-2,1,1],![0,-3,0,0]],![![1,-2,-2,1],![1,-2,-2,1]],![![2,-1,-1,2],![1,-2,-2,1]],![![1,-2,1,-2],![1,-2,1,-2]],![![1,-2,1,-2],![1,-2,1,-2]],![![2,-1,-1,-1],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]],![![1,1,-2,-2],![1,1,-2,-2]]]

def pointState : Fin 32 → Fin 44 := ![0,1,3,4,5,6,7,10,11,12,14,15,16,18,19,21,22,23,24,25,27,28,29,30,31,33,34,37,39,40,42,43]

def pointTarget : Fin 58 → Fin 32 := ![7,10,25,0,0,17,8,0,2,31,14,19,28,0,0,11,18,3,0,26,27,0,0,12,19,4,0,2,10,8,0,6,21,9,15,20,11,0,22,16,30,4,5,15,0,25,28,29,0,0,22,0,27,24,21,0,18,3]

theorem point_child_target : ∀ s : Fin 32,∀ e : Fin 58,atlasSource e=pointState s →
    atlasTarget e=pointState (pointTarget e) := by decide

theorem point_child_identity : ∀ s : Fin 32,∀ e : Fin 58,atlasSource e=pointState s →
    atlasEndNum (pointState s) 0=(atlasLabel e+atlasLabel e+atlasLabel e)+integerM (atlasEndNum (atlasTarget e) 0) := by decide

def witnessNum : Fin 22 → Z4 := ![![-3,0,-3,0],![-3,0,0,-3],![-3,0,0,0],![-2,-2,1,-2],![-2,-2,1,1],![-2,1,-2,-2],![-2,1,-2,1],![-2,1,1,-2],![-1,-1,-1,2],![-1,-1,2,-1],![-1,2,-1,-1],![0,-3,0,0],![0,0,-3,0],![0,0,0,-3],![1,-2,-2,1],![1,-2,1,-2],![1,-2,1,1],![1,1,-2,-2],![1,1,-2,1],![2,-1,-1,-1],![2,-1,-1,2],![2,-1,2,-1]]

def witnessNext : Fin 22 → Fin 22 := ![11,12,13,6,7,14,15,17,9,10,19,2,11,12,4,6,7,14,16,8,9,10]

def witnessBit : Fin 22 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,true]

theorem witness_identity : ∀ i : Fin 22,witnessNum i=
    (digitVector (witnessBit i)+digitVector (witnessBit i)+digitVector (witnessBit i))+
      integerM (witnessNum (witnessNext i)) := by decide

theorem atlasEnd_witness : ∀ s : Fin 44,∀ k : Fin 2,∀ i : Fin 6,∃ j : Fin 22,
    atlasEndNum s k-(atlasQ s i+atlasQ s i+atlasQ s i)=witnessNum j := by decide

end RauzyN4
