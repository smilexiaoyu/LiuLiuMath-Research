import RauzyN4.InteriorCylinders

/-! Four exact interior cylinders; no finite mesh is substituted for K4. -/
noncomputable section
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def innerWord : Fin 4 → PairWord := ![[(false,false),(false,false),(false,false),(false,false),(false,false),(false,false),(false,false),(false,false)],[(false,false),(false,false),(false,false),(false,false),(true,true),(false,false),(false,false),(true,true)],[(true,true),(false,false),(false,false),(false,false),(false,false),(true,true),(true,true),(true,true)],[(true,true),(false,false),(false,false),(false,false),(false,false),(false,false),(false,false),(false,false)]]

def innerQ : Fin 4 → Z4 := ![![0,0,0,0],![1,-1,0,1],![2,-2,1,0],![2,-3,1,0]]

def innerWitnessA : Fin 3 → Fin 22 := ![11,15,3]

def innerWitnessB : Fin 3 → Fin 22 := ![1,6,7]

theorem innerWord_diagonal : ∀ i,DiagonalWord (innerWord i) := by decide

theorem innerWord_length : ∀ i,(innerWord i).length=8 := by decide

theorem innerWord_observer : ∀ i,observe 0 eighteenShifts (innerWord i)=∅ := by decide

theorem innerWord_shift : ∀ i,wordShift (innerWord i)=(integerM^[8]) (innerQ i) := by decide

theorem innerWord_first_shift : wordShift (innerWord 0)=0 := by decide

theorem innerWord_last_shift : wordShift (innerWord 3)=intE0 := by decide

theorem innerWord_join_identity : ∀ i : Fin 3,witnessNum (innerWitnessA i)-witnessNum (innerWitnessB i)=
  (innerQ i.succ-innerQ i.castSucc)+(innerQ i.succ-innerQ i.castSucc)+(innerQ i.succ-innerQ i.castSucc) := by decide

end RauzyN4
