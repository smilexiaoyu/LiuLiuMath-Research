import RauzyN4.R148LiteralMaskSemantics
import RauzyN4.R148FaceBoundaryWitnessData

/-! Entire raw macro-frontiers by the registered pair faces. At the physical
prototype origin the complete finite test needs only the valid elementary
facets that can touch it. The union of registered faces is compared separately
in every literal context, including all points of lower dimension. -/
noncomputable section
open Set
namespace RauzyN4.R148RegisteredFrontierMasks
open Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148OriginalStripTable
open R148CubicalCellSemantics R148LiteralMaskSemantics R148WholeMacroFaces
open R148CompleteMacroContexts R148FaceBoundaryWitnessData
set_option autoImplicit false
set_option maxRecDepth 96000
set_option maxHeartbeats 18000000

def vals : List ℤ := [-2,-1,0,1,2]

def slice (a : ℤ) : List MacroAddress :=
  vals.flatMap fun b => vals.flatMap fun c => vals.flatMap fun d =>
    (List.finRange 4).map fun j => (![a,b,c,d],j)

def near : List MacroAddress := vals.flatMap slice

theorem near_mem (s : MacroAddress) (hs : ∀ j : Fin 4, -2 ≤ s.1 j ∧ s.1 j ≤ 2) :
    s ∈ near := by
  have hv (j : Fin 4) : s.1 j ∈ vals := by
    have h := hs j
    simp [vals]
    omega
  simp only [near,slice,List.mem_flatMap,List.mem_map]
  refine ⟨s.1 0,hv 0,s.1 1,hv 1,s.1 2,hv 2,s.1 3,hv 3,s.2,List.mem_finRange _,?_⟩
  apply Prod.ext
  · funext j
    fin_cases j <;> rfl
  · rfl

def classified (s : MacroAddress) : Bool :=
  validTest s.1 s.2 || positiveTest (0 - s.1) || nonnegativeTest (s.1 - unitVec s.2)

private theorem classifiedSlice (a : ℤ) (ha : a ∈ vals) : (slice a).all classified = true := by
  simp [vals] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide

def pool : List MacroAddress := near.filter fun s => validTest s.1 s.2

theorem pool_sound {s : MacroAddress} (hs : s ∈ pool) : ValidFacet s.1 s.2 :=
  validTest_sound (List.mem_filter.mp hs).2

theorem pool_complete {s : MacroAddress} (hs : s ∈ near) (hv : ValidFacet s.1 s.2) : s ∈ pool := by
  refine List.mem_filter.mpr ⟨hs,?_⟩
  obtain ⟨a,ha,has⟩ := List.mem_flatMap.mp hs
  have h := List.all_eq_true.mp (classifiedSlice a ha) s has
  have hv0 := hv.1
  have hv1 := hv.2
  by_contra hn
  simp [classified, Bool.eq_false_iff.mpr hn] at h
  rcases h with h | h
  · have he : 0 < height ((0 : Z4) - s.1) := by
      simpa only [zero_sub] using (positiveTest_sound h)
    rw [height_subtraction,height_zero] at he
    linarith
  · have he := nonnegativeTest_sound h
    rw [height_subtraction,height_unitVec] at he
    linarith

theorem pool_of_intersection (b : Bool) (i : Fin 4) (x : R4)
    (hc : x ∈ macroCarrier (0,i) (depth b)) (s : MacroAddress)
    (hv : ValidFacet s.1 s.2) (hx : x ∈ facet s.1 s.2) : s ∈ pool := by
  apply pool_complete _ hv
  apply near_mem
  intro j
  obtain ⟨hl,hu⟩ := central_grid b i x hc j
  obtain ⟨ha, hb⟩ := (facet_iff_atom s x).mp hx j
  have ht : cubeTop s j ≤ s.1 j + 1 := by
    unfold cubeTop
    split <;> omega
  omega

def otherUnits (b : Bool) (i : Fin 4) : List MacroAddress :=
  pool.filter fun s => decide (s ∉ proto b i)

def literalBoundary (b : Bool) (i : Fin 4) : Set R4 :=
  macroCarrier (0,i) (depth b) ∩ {x | ∃ t ∈ otherUnits b i, x ∈ facet t.1 t.2}

def centralMask (b : Bool) (i : Fin 4) : ℕ := mask ((proto b i).map cubeCode)

theorem centralMask_spec (b : Bool) (i : Fin 4) (x : R4) (hx : Grid (atom x)) :
    (centralMask b i).testBit (key (atom x)) = true ↔ x ∈ macroCarrier (0,i) (depth b) := by
  rw [centralMask,mask_spec _ _ hx]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    exact ⟨s,by rw [proto_spec]; exact List.mem_toFinset.mpr hs,(cubeCode_spec _ _).mp he⟩
  · rintro ⟨s,hs,he⟩
    rw [proto_spec] at hs
    exact ⟨_,List.mem_map.mpr ⟨s,List.mem_toFinset.mp hs,rfl⟩,(cubeCode_spec _ _).mpr he⟩

def exteriorMask (b : Bool) (i : Fin 4) : ℕ :=
  centralMask b i &&& mask ((otherUnits b i).map cubeCode)

theorem exteriorMask_spec (b : Bool) (i : Fin 4) (x : R4) (hx : Grid (atom x)) :
    (exteriorMask b i).testBit (key (atom x)) = true ↔ x ∈ literalBoundary b i := by
  rw [exteriorMask,Nat.testBit_and,Bool.and_eq_true,centralMask_spec _ _ _ hx,mask_spec _ _ hx]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    exact ⟨s,hs,(cubeCode_spec _ _).mp he⟩
  · rintro ⟨s,hs,he⟩
    exact ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,(cubeCode_spec _ _).mpr he⟩

def faceRoot (f : FaceId) : MacroAddress :=
  (Kernel.carryVector (faceState f).2.1, (faceState f).2.2)

def literalFace (b : Bool) (f : FaceId) : Set R4 :=
  macroCarrier (0,(faceState f).1) (depth b) ∩ macroCarrier (faceRoot f) (depth b)

def faceMask (b : Bool) (f : FaceId) : ℕ := centralMask b (faceState f).1 &&& rawMask b (faceRoot f)

theorem faceMask_spec (b : Bool) (f : FaceId) (x : R4) (hx : Grid (atom x)) :
    (faceMask b f).testBit (key (atom x)) = true ↔ x ∈ literalFace b f := by
  rw [faceMask,Nat.testBit_and,Bool.and_eq_true,centralMask_spec _ _ _ hx,rawMask_spec _ _ _ hx]
  rfl

def active (c : Context) : List FaceId := (List.finRange 76).filter fun f => decide (IsFaceAt c f)
theorem mem_active (c : Context) (f : FaceId) : f ∈ active c ↔ IsFaceAt c f := by simp [active]

noncomputable def joinMasks : List ℕ → ℕ
  | [] => 0
  | a :: l => a ||| joinMasks l

theorem joinMasks_spec (l : List ℕ) (k : ℕ) :
    (joinMasks l).testBit k = true ↔ ∃ a ∈ l, a.testBit k = true := by
  induction l with
  | nil => simp [joinMasks]
  | cons a l ih => simp [joinMasks,Nat.testBit_or,ih]

end RauzyN4.R148RegisteredFrontierMasks
