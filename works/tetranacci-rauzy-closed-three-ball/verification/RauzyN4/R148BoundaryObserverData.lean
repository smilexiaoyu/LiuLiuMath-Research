import RauzyN4.R148CarryInputVectors

noncomputable section
open Set
namespace RauzyN4.R148BoundaryObserverData
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/- Generated from the pinned frozen zero-cylinder artifact. -/
/- source SHA256: 6b2e9755fecd5150ef25417b1d57dfad7a9a02ac8c09cfdf0c878cbef9dad94a -/
structure OuterState where
  carry : Z4
  leftPhase : Fin 4
  rightPhase : Fin 4
deriving DecidableEq

def outerState : Fin 102 → OuterState :=
  ![
    ⟨![-1,-2,-1,0],0,0⟩,
    ⟨![-1,-2,-1,0],0,1⟩,
    ⟨![-1,-2,-1,0],0,2⟩,
    ⟨![-1,-2,-1,0],0,3⟩,
    ⟨![-1,-1,-1,0],0,0⟩,
    ⟨![-1,-1,-1,0],0,1⟩,
    ⟨![-1,-1,-1,0],0,2⟩,
    ⟨![-1,-1,-1,0],0,3⟩,
    ⟨![-1,-1,0,-1],0,1⟩,
    ⟨![-1,-1,0,-1],0,2⟩,
    ⟨![-1,-1,0,-1],0,3⟩,
    ⟨![-1,-1,0,0],0,0⟩,
    ⟨![-1,-1,0,0],0,1⟩,
    ⟨![-1,-1,0,0],1,1⟩,
    ⟨![-1,-1,0,0],1,2⟩,
    ⟨![-1,-1,0,0],1,3⟩,
    ⟨![-1,0,-1,-1],0,2⟩,
    ⟨![-1,0,-1,-1],0,3⟩,
    ⟨![-1,0,-1,0],0,0⟩,
    ⟨![-1,0,-1,0],0,1⟩,
    ⟨![-1,0,-1,0],0,2⟩,
    ⟨![-1,0,-1,0],1,2⟩,
    ⟨![-1,0,-1,0],1,3⟩,
    ⟨![-1,0,0,-1],0,1⟩,
    ⟨![-1,0,0,-1],0,2⟩,
    ⟨![-1,0,0,-1],0,3⟩,
    ⟨![-1,0,0,0],0,0⟩,
    ⟨![-1,0,0,0],0,1⟩,
    ⟨![-1,0,0,0],1,1⟩,
    ⟨![-1,0,0,0],1,2⟩,
    ⟨![-1,0,0,0],2,2⟩,
    ⟨![-1,0,0,0],2,3⟩,
    ⟨![-1,0,1,0],0,0⟩,
    ⟨![-1,0,1,0],1,0⟩,
    ⟨![-1,0,1,0],1,1⟩,
    ⟨![-1,0,1,0],2,1⟩,
    ⟨![0,-1,-1,0],0,0⟩,
    ⟨![0,-1,-1,0],0,1⟩,
    ⟨![0,-1,-1,0],0,2⟩,
    ⟨![0,-1,0,-1],0,1⟩,
    ⟨![0,-1,0,-1],0,2⟩,
    ⟨![0,-1,0,0],0,0⟩,
    ⟨![0,-1,0,0],0,1⟩,
    ⟨![0,-1,0,0],1,1⟩,
    ⟨![0,-1,0,0],1,2⟩,
    ⟨![0,-1,0,1],0,0⟩,
    ⟨![0,-1,0,1],1,0⟩,
    ⟨![0,-1,0,1],2,1⟩,
    ⟨![0,-1,0,1],3,1⟩,
    ⟨![0,0,-1,0],0,0⟩,
    ⟨![0,0,-1,0],0,1⟩,
    ⟨![0,0,1,0],0,0⟩,
    ⟨![0,0,1,0],1,0⟩,
    ⟨![0,1,0,-1],0,0⟩,
    ⟨![0,1,0,-1],0,1⟩,
    ⟨![0,1,0,-1],1,2⟩,
    ⟨![0,1,0,-1],1,3⟩,
    ⟨![0,1,0,0],0,0⟩,
    ⟨![0,1,0,0],1,0⟩,
    ⟨![0,1,0,0],1,1⟩,
    ⟨![0,1,0,0],2,1⟩,
    ⟨![0,1,0,1],1,0⟩,
    ⟨![0,1,0,1],2,0⟩,
    ⟨![0,1,1,0],0,0⟩,
    ⟨![0,1,1,0],1,0⟩,
    ⟨![0,1,1,0],2,0⟩,
    ⟨![1,0,-1,0],0,0⟩,
    ⟨![1,0,-1,0],0,1⟩,
    ⟨![1,0,-1,0],1,1⟩,
    ⟨![1,0,-1,0],1,2⟩,
    ⟨![1,0,0,0],0,0⟩,
    ⟨![1,0,0,0],1,0⟩,
    ⟨![1,0,0,0],1,1⟩,
    ⟨![1,0,0,0],2,1⟩,
    ⟨![1,0,0,0],2,2⟩,
    ⟨![1,0,0,0],3,2⟩,
    ⟨![1,0,0,1],1,0⟩,
    ⟨![1,0,0,1],2,0⟩,
    ⟨![1,0,0,1],3,0⟩,
    ⟨![1,0,1,0],0,0⟩,
    ⟨![1,0,1,0],1,0⟩,
    ⟨![1,0,1,0],2,0⟩,
    ⟨![1,0,1,0],2,1⟩,
    ⟨![1,0,1,0],3,1⟩,
    ⟨![1,0,1,1],2,0⟩,
    ⟨![1,0,1,1],3,0⟩,
    ⟨![1,1,0,0],0,0⟩,
    ⟨![1,1,0,0],1,0⟩,
    ⟨![1,1,0,0],1,1⟩,
    ⟨![1,1,0,0],2,1⟩,
    ⟨![1,1,0,0],3,1⟩,
    ⟨![1,1,0,1],1,0⟩,
    ⟨![1,1,0,1],2,0⟩,
    ⟨![1,1,0,1],3,0⟩,
    ⟨![1,1,1,0],0,0⟩,
    ⟨![1,1,1,0],1,0⟩,
    ⟨![1,1,1,0],2,0⟩,
    ⟨![1,1,1,0],3,0⟩,
    ⟨![1,2,1,0],0,0⟩,
    ⟨![1,2,1,0],1,0⟩,
    ⟨![1,2,1,0],2,0⟩,
    ⟨![1,2,1,0],3,0⟩
  ]

def outerSource : Fin 164 → Fin 102 :=
  ![4,5,6,7,8,8,8,9,9,9,10,10,11,12,13,14,15,0,1,2,3,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,36,36,37,37,37,38,38,38,39,39,39,40,40,40,41,41,41,42,42,42,43,43,43,44,44,44,45,45,46,46,47,48,49,49,49,49,50,50,50,50,51,51,51,51,52,52,52,52,53,53,54,54,55,56,57,57,57,58,58,58,59,59,59,60,60,60,61,61,61,62,62,62,63,63,63,64,64,64,65,65,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,91,91,92,92,92,93,93,94,95,96,97,98,99,100,101]

def outerLeft : Fin 164 → Bool :=
  ![true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false]

def outerRight : Fin 164 → Bool :=
  ![false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true]

def outerTarget : Fin 164 → Fin 102 :=
  ![52,52,52,52,53,58,55,53,58,56,53,58,64,64,65,65,65,33,33,33,33,71,71,80,80,80,81,81,87,87,87,95,95,96,96,97,97,99,100,100,101,11,8,13,11,9,14,11,10,15,18,16,21,18,17,22,26,23,28,26,24,29,26,24,30,26,25,31,32,34,32,35,32,32,41,39,46,43,41,40,46,44,57,54,61,59,57,54,62,60,66,68,66,69,66,66,70,76,72,70,77,73,70,77,74,70,78,75,79,84,82,79,85,83,86,91,88,86,92,89,86,93,90,1,2,2,3,5,5,6,6,7,7,12,12,12,19,19,19,20,20,27,27,37,37,38,38,38,45,42,47,45,42,48,45,42,50,50,50,50,67,67,67,67]

def outerRoot : Fin 18 → Fin 102 :=
  ![98,94,86,79,70,66,63,57,51,49,41,36,32,26,18,11,4,0]

def sourceKey (i : Fin 164) : OuterState := outerState (outerSource i)
def targetKey (i : Fin 164) : OuterState := outerState (outerTarget i)

end RauzyN4.R148BoundaryObserverData

