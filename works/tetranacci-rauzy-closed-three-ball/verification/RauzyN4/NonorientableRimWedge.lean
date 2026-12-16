import RauzyN4.UniformCirclePaths
import RauzyN4.RimBoundaryDescent
import RauzyN4.WedgePortVanKampenPointedWedgeUniversal
import RauzyN4.ClosedRimWords

/-! Uniform geometric model for every positive closed nonorientable rim.
Both maps are built from actual edge paths and the actual raw gluing relation.
No basis of pi1 and no surface classification is assumed. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.NonorientableRimWedge
open CanonicalRim CanonicalRimStandard ClosedRimEdges
open UniformCirclePaths RimBoundaryDescent
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Wedge (p : ℕ) := Hatcher.PointedWedge (fun _ : Fin p => Circle) (fun _ => (1:Circle))
def base (p : ℕ) : Wedge p := Hatcher.PointedWedge.basepoint (fun _ : Fin p => (1:Circle))
def inclusion (p : ℕ) (i : Fin p) : C(Circle,Wedge p) :=
  ⟨Hatcher.PointedWedge.inclusion (fun _ : Fin p => (1:Circle)) i,
    Hatcher.PointedWedge.continuous_inclusion (fun _ : Fin p => (1:Circle)) i⟩
@[simp] theorem inclusion_one (p : ℕ) (i : Fin p) : inclusion p i 1 = base p :=
  Hatcher.PointedWedge.inclusion_basepoint _ i

def edge (p : ℕ) (i : Fin p) : Path (base p) (base p) :=
  ((Hatcher.Circle.loopOfInt 1).map (inclusion p i).continuous).cast
    (inclusion_one p i).symm (inclusion_one p i).symm
@[simp] theorem edge_param (p : ℕ) (i : Fin p) (t : unitInterval) :
    edge p i t = inclusion p i (Real.fourierChar (t:ℝ)) := by
  change inclusion p i (Hatcher.Circle.loopOfInt 1 t) = _
  simp [Hatcher.Circle.loopOfInt,Hatcher.Circle.expMap,Real.fourierChar_apply']

def forward (p : ℕ) : C(Wedge p,NonorientableRim p 0) :=
  Hatcher.PointedWedge.desc (fun _ : Fin p => (1:Circle)) (nBase p)
    (fun i => loopCircleMap (nArc p i 0 1))
    (fun i => loopCircleMap_one (nArc p i 0 1))

@[simp] theorem forward_base (p : ℕ) : forward p (base p) = nBase p := rfl
theorem forward_inclusion (p : ℕ) (i : Fin p) (z : Circle) :
    forward p (inclusion p i z) = loopCircleMap (nArc p i 0 1) z := rfl
theorem forward_inclusion_param (p : ℕ) (i : Fin p) (t : unitInterval) :
    forward p (inclusion p i (Real.fourierChar (t:ℝ))) = nPoint p (2*(i:ℝ)+(t:ℝ)) := by
  rw [forward_inclusion,loopCircleMap_param,nArc_apply]
  congr 1
  norm_num
  ring

def label (p : ℕ) (k : Fin (2*p)) : Fin p := ⟨k.val/2,by have h:=k.isLt; omega⟩
def slot (p : ℕ) (i : Fin p) (j : Fin 2) : Fin (2*p) :=
  ⟨2*i.val+j.val,by have hi:=i.isLt; have hj:=j.isLt; omega⟩
@[simp] theorem label_slot (p : ℕ) (i : Fin p) (j : Fin 2) : label p (slot p i j) = i := by
  apply Fin.ext
  dsimp [label,slot]
  have hj:=j.isLt
  omega

def word (p : ℕ) (hp : 0 < p) : C(Circle,Wedge p) :=
  circularWord (2*p) (by omega) (fun k => edge p (label p k))

@[simp] theorem word_one (p : ℕ) (hp : 0 < p) : word p hp 1 = base p :=
  circularWord_one _ _ _

theorem word_segment (p : ℕ) (hp : 0 < p) (i : Fin p) (j : Fin 2) (t : unitInterval) :
    word p hp (Real.fourierChar ((2*(i:ℝ)+(j:ℝ)+(t:ℝ))/(2*(p:ℝ)))) =
      inclusion p i (Real.fourierChar (t:ℝ)) := by
  have h := circularWord_segment (2*p) (by omega : 0 < 2*p)
    (fun k => edge p (label p k)) (slot p i j) t
  rw [label_slot,edge_param] at h
  have hk : ((slot p i j):ℝ) = 2*(i:ℝ)+(j:ℝ) := by
    simp [slot,Nat.cast_add,Nat.cast_mul]
  rw [hk] at h
  simpa only [word,Nat.cast_mul,Nat.cast_ofNat] using h

theorem word_raw_relation (p : ℕ) (hp : 0 < p) :
    ∀ x y, NonOrientableRel p 0 x y → rawValue (word p hp) (base p) x = rawValue (word p hp) (base p) y := by
  intro x y h
  cases h with
  | a t i =>
    simp only [rawValue_bdy,Nat.cast_zero,mul_zero,add_zero]
    have h := (word_segment p hp i (0:Fin 2) t).trans (word_segment p hp i (1:Fin 2) t).symm
    simpa only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,add_zero] using h
  | c t i => exact Fin.elim0 i

def backward (p : ℕ) (hp : 0 < p) : C(NonorientableRim p 0,Wedge p) :=
  descend (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0)
    (word p hp) (base p) (word_raw_relation p hp)

theorem backward_q (p : ℕ) (hp : 0 < p) (z : Circle) :
    backward p hp (rimCircleMap (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) z) = word p hp z :=
  descend_original_point _ _ _ _ _ z

@[simp] theorem backward_base (p : ℕ) (hp : 0 < p) : backward p hp (nBase p) = base p := by
  change backward p hp (rimCircleMap (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) 1) = _
  rw [backward_q,word_one]

theorem backward_forward_inclusion (p : ℕ) (hp : 0 < p) (i : Fin p) (z : Circle) :
    backward p hp (forward p (inclusion p i z)) = inclusion p i z := by
  obtain ⟨t,rfl⟩ := circle_param_surjective z
  rw [forward_inclusion_param]
  change backward p hp (rimCircleMap (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0)
    (Real.fourierChar ((2*(i:ℝ)+(t:ℝ))/(2*(p:ℝ))))) = _
  rw [backward_q]
  simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using word_segment p hp i (0:Fin 2) t

theorem backward_forward (p : ℕ) (hp : 0 < p) :
    (backward p hp).comp (forward p) = ContinuousMap.id (Wedge p) := by
  apply Hatcher.PointedWedge.continuousMap_ext (fun _ : Fin p => (1:Circle))
  · exact backward_base p hp
  · intro i z
    exact backward_forward_inclusion p hp i z

theorem forward_word (p : ℕ) (hp : 0 < p) :
    (forward p).comp (word p hp) = rimCircleMap (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨k,t,rfl⟩ := circle_segments (2*p) (by omega : 0<2*p) z
  change forward p (circularWord (2*p) (by omega) (fun k => edge p (label p k)) (Real.fourierChar (((k:ℝ)+(t:ℝ))/(2*p:ℕ)))) = _
  rw [circularWord_segment,edge_param,forward_inclusion_param]
  let i := label p k
  have hk : k.val = 2*i.val+k.val%2 := by dsimp [i,label]; omega
  have hj : k.val%2=0 ∨ k.val%2=1 := by omega
  change nPoint p (2*(i:ℝ)+(t:ℝ)) = _
  have hD : ((2*p:ℕ):ℝ) = 2*(p:ℝ) := by push_cast; rfl
  rw [hD]
  change nPoint p (2*(i:ℝ)+(t:ℝ)) = nPoint p ((k:ℝ)+(t:ℝ))
  rcases hj with hj | hj
  · have he : (k:ℝ) = 2*(i:ℝ) := by exact_mod_cast (show k.val=2*i.val by omega)
    rw [he]
  · have he : (k:ℝ) = 2*(i:ℝ)+1 := by exact_mod_cast (show k.val=2*i.val+1 by omega)
    rw [he]
    exact nGlueA p i t

theorem forward_backward (p : ℕ) (hp : 0 < p) (x : NonorientableRim p 0) :
    forward p (backward p hp x) = x := by
  obtain ⟨z,rfl⟩ := rimCircleMap_surjective (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) x
  rw [backward_q]
  exact congrArg (fun f : C(Circle,NonorientableRim p 0) => f z) (forward_word p hp)

/-- Unconditional all-positive-genus topological identification, preserving
the SAME original rim and the whole marked edge parameter. -/
def actualHomeomorph (p : ℕ) (hp : 0 < p) : Wedge p ≃ₜ NonorientableRim p 0 where
  toFun := forward p
  invFun := backward p hp
  left_inv x := congrArg (fun f : C(Wedge p,Wedge p) => f x) (backward_forward p hp)
  right_inv := forward_backward p hp
  continuous_toFun := (forward p).continuous
  continuous_invFun := (backward p hp).continuous

theorem actualHomeomorph_base (p : ℕ) (hp : 0 < p) : actualHomeomorph p hp (base p) = nBase p := rfl
theorem actualHomeomorph_circle (p : ℕ) (hp : 0 < p) (i : Fin p) (z : Circle) :
    actualHomeomorph p hp (inclusion p i z) = loopCircleMap (nArc p i 0 1) z := rfl

end RauzyN4.NonorientableRimWedge
