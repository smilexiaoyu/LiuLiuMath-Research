import RauzyN4.ArcEndpoints
import RauzyN4.RootPointAtlas

noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def rootArcFamily : Fin 24 → Finset (Fin 12) := ![{0,1},{0,2},{0,3},{0,5},{1,2},{1,4},{1,6},{2,7},{2,8},{3,4},{3,5},{3,9},{4,6},{4,9},{5,7},{5,10},{6,8},{6,11},{7,8},{7,10},{8,11},{9,10},{9,11},{10,11}]

def rootArcTarget : Fin 24 → Fin 12 := ![2,6,8,11,4,7,11,7,8,0,3,6,3,4,0,2,0,2,3,4,6,7,8,11]

def rootArcShift : Fin 24 → Z4 := ![![-1,0,0,1],![-1,0,0,1],![-1,0,0,1],![-1,0,0,1],![-1,0,1,0],![-1,0,1,0],![-1,0,1,0],![-1,1,0,0],![-1,1,0,0],![0,-1,0,1],![0,-1,0,1],![0,-1,0,1],![0,-1,1,0],![0,-1,1,0],![0,0,-1,1],![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]

def rootArcEndMask : Fin 24 → Fin 2 → (Fin 4 → Bool) := ![![![false,false,true,true],![false,true,true,true]],![![false,true,false,true],![false,true,true,true]],![![false,false,false,true],![false,false,true,true]],![![false,false,false,true],![false,true,false,true]],![![false,true,true,false],![false,true,true,true]],![![false,false,true,false],![false,false,true,true]],![![false,false,true,false],![false,true,true,false]],![![false,true,false,false],![false,true,false,true]],![![false,true,false,false],![false,true,true,false]],![![false,false,true,true],![true,false,true,true]],![![false,false,false,true],![true,false,false,true]],![![true,false,false,true],![true,false,true,true]],![![false,false,true,false],![true,false,true,false]],![![true,false,true,false],![true,false,true,true]],![![false,true,false,true],![true,true,false,true]],![![true,false,false,true],![true,true,false,true]],![![false,true,true,false],![true,true,true,false]],![![true,false,true,false],![true,true,true,false]],![![false,true,false,false],![true,true,false,false]],![![true,true,false,false],![true,true,false,true]],![![true,true,false,false],![true,true,true,false]],![![true,false,false,false],![true,false,false,true]],![![true,false,false,false],![true,false,true,false]],![![true,false,false,false],![true,true,false,false]]]

theorem rootArcFamily_range : Finset.univ.image rootArcFamily=
    nonpointRootFamilies.filter (fun U => U.card=2) := by decide

theorem rootArcFamily_injective : Function.Injective rootArcFamily := by decide

theorem rootArc_position_identity : ∀ i : Fin 24,rootFamily (rootArcFamily i)=
    Finset.univ.image (fun j : Fin 6 => rootArcShift i+atlasQ (arcState (rootArcTarget i)) j) := by decide

theorem rootArc_end_identity : ∀ i : Fin 24,∀ k : Fin 2,
    (rootArcShift i+rootArcShift i+rootArcShift i)+atlasEndNum (arcState (rootArcTarget i)) k=
      periodNumerator (rootArcEndMask i k) := by decide

theorem rootArc_end_proper : ∀ i : Fin 24,∀ k : Fin 2,rootArcEndMask i k ∈ nontrivialPeriods := by decide

theorem rootArc_ends_distinct : ∀ i : Fin 24,rootArcEndMask i 0 ≠ rootArcEndMask i 1 := by decide

end RauzyN4
