import RauzyN4.UniformCirclePaths
import RauzyN4.RimBoundaryDescent
import RauzyN4.WedgePortVanKampenPointedWedgeUniversal
import RauzyN4.ClosedRimWords

/-! Uniform actual-rim bouquet for all closed positive orientable genera.
The negative marked edges are reversed paths, not new abstract generators. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.OrientableRimWedge
open CanonicalRim CanonicalRimStandard ClosedRimEdges UniformCirclePaths RimBoundaryDescent
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Alphabet (p : ℕ) := Fin p × Bool
abbrev Wedge (p : ℕ) := Hatcher.PointedWedge (fun _ : Alphabet p => Circle) (fun _ => (1:Circle))
def base (p : ℕ) : Wedge p := Hatcher.PointedWedge.basepoint (fun _ : Alphabet p => (1:Circle))
def inclusion (p : ℕ) (a : Alphabet p) : C(Circle,Wedge p) :=
  ⟨Hatcher.PointedWedge.inclusion (fun _ : Alphabet p => (1:Circle)) a,
    Hatcher.PointedWedge.continuous_inclusion (fun _ : Alphabet p => (1:Circle)) a⟩
@[simp] theorem inclusion_one (p : ℕ) (a : Alphabet p) : inclusion p a 1 = base p :=
  Hatcher.PointedWedge.inclusion_basepoint _ a
def edge (p : ℕ) (a : Alphabet p) : Path (base p) (base p) :=
  ((Hatcher.Circle.loopOfInt 1).map (inclusion p a).continuous).cast
    (inclusion_one p a).symm (inclusion_one p a).symm
@[simp] theorem edge_param (p : ℕ) (a : Alphabet p) (t : unitInterval) :
    edge p a t = inclusion p a (Real.fourierChar (t:ℝ)) := by
  change inclusion p a (Hatcher.Circle.loopOfInt 1 t) = _
  simp [Hatcher.Circle.loopOfInt,Hatcher.Circle.expMap,Real.fourierChar_apply']

def actualPaths (p : ℕ) (a : Alphabet p) : Path (oBase p) (oBase p) :=
  if a.2 then oArc p a.1 1 2 else oArc p a.1 0 1
def forward (p : ℕ) : C(Wedge p,OrientableRim p 0) :=
  Hatcher.PointedWedge.desc (fun _ : Alphabet p => (1:Circle)) (oBase p)
    (fun a => loopCircleMap (actualPaths p a))
    (fun a => loopCircleMap_one (actualPaths p a))
@[simp] theorem forward_base (p : ℕ) : forward p (base p) = oBase p := rfl
theorem forward_inclusion (p : ℕ) (a : Alphabet p) (z : Circle) :
    forward p (inclusion p a z) = loopCircleMap (actualPaths p a) z := rfl
theorem forward_inclusion_param (p : ℕ) (i : Fin p) (a : Bool) (t : unitInterval) :
    forward p (inclusion p (i,a) (Real.fourierChar (t:ℝ))) =
      oPoint p (4*(i:ℝ)+(if a then 1 else 0)+(t:ℝ)) := by
  rw [forward_inclusion,loopCircleMap_param]
  cases a <;> dsimp [actualPaths] <;> rw [oArc_apply] <;> congr 1 <;> norm_num <;> ring

def fourPaths (p : ℕ) (i : Fin p) (j : Fin 4) : Path (base p) (base p) :=
  if j.val=0 then edge p (i,false)
  else if j.val=1 then edge p (i,true)
  else if j.val=2 then (edge p (i,false)).symm
  else (edge p (i,true)).symm
def block (p : ℕ) (k : Fin (4*p)) : Fin p := ⟨k.val/4,by have h:=k.isLt; omega⟩
def slot (p : ℕ) (i : Fin p) (j : Fin 4) : Fin (4*p) :=
  ⟨4*i.val+j.val,by have hi:=i.isLt;have hj:=j.isLt;omega⟩
def family (p : ℕ) (k : Fin (4*p)) : Path (base p) (base p) :=
  fourPaths p (block p k) ⟨k.val%4,Nat.mod_lt _ (by decide)⟩
theorem family_slot (p : ℕ) (i : Fin p) (j : Fin 4) :
    family p (slot p i j) = fourPaths p i j := by
  have hb : block p (slot p i j) = i := by
    apply Fin.ext
    dsimp [block,slot]
    have hj:=j.isLt
    omega
  unfold family
  rw [hb]
  congr 1
  apply Fin.ext
  dsimp [slot]
  have hj:=j.isLt
  omega

theorem forward_fourPaths (p : ℕ) (i : Fin p) (j : Fin 4) (t : unitInterval) :
    forward p (fourPaths p i j t) = oPoint p (4*(i:ℝ)+(j:ℝ)+(t:ℝ)) := by
  fin_cases j
  · simpa [fourPaths,edge_param] using forward_inclusion_param p i false t
  · simpa [fourPaths,edge_param] using forward_inclusion_param p i true t
  · simp only [fourPaths,Fin.val_ofNat,show ¬ (2:ℕ)=0 by decide,show ¬ (2:ℕ)=1 by decide,
      if_false,if_true,Path.symm_apply,Function.comp_apply,edge_param]
    rw [forward_inclusion_param]
    convert oGlueA p i (unitInterval.symm t) using 1 <;> congr 1 <;> simp <;> ring
  · simp only [fourPaths,Fin.val_ofNat,show ¬ (3:ℕ)=0 by decide,show ¬ (3:ℕ)=1 by decide,
      show ¬ (3:ℕ)=2 by decide,if_false,Path.symm_apply,Function.comp_apply,edge_param]
    rw [forward_inclusion_param]
    convert oGlueB p i (unitInterval.symm t) using 1 <;> congr 1 <;> simp <;> ring

def word (p : ℕ) (hp : 0 < p) : C(Circle,Wedge p) :=
  circularWord (4*p) (by omega) (family p)
@[simp] theorem word_one (p : ℕ) (hp : 0 < p) : word p hp 1 = base p :=
  circularWord_one _ _ _

theorem word_segment (p : ℕ) (hp : 0 < p) (i : Fin p) (j : Fin 4) (t : unitInterval) :
    word p hp (Real.fourierChar ((4*(i:ℝ)+(j:ℝ)+(t:ℝ))/(4*(p:ℝ)))) = fourPaths p i j t := by
  have h := circularWord_segment (4*p) (by omega : 0<4*p) (family p) (slot p i j) t
  rw [family_slot] at h
  have hk : ((slot p i j):ℝ) = 4*(i:ℝ)+(j:ℝ) := by simp [slot,Nat.cast_add,Nat.cast_mul]
  rw [hk] at h
  simpa only [word,Nat.cast_mul,Nat.cast_ofNat] using h

theorem word_raw_relation (p : ℕ) (hp : 0 < p) :
    ∀ x y, OrientableRel p 0 x y → rawValue (word p hp) (base p) x = rawValue (word p hp) (base p) y := by
  intro x y h
  cases h with
  | a t i =>
    simp only [rawValue_bdy,Nat.cast_zero,mul_zero,add_zero]
    have h0 := word_segment p hp i (0:Fin 4) t
    have h2 := word_segment p hp i (2:Fin 4) (unitInterval.symm t)
    have hc : (4*(i:ℝ)+(2:ℝ)+(unitInterval.symm t:ℝ))/(4*(p:ℝ)) =
        (4*(i:ℝ)+3-(t:ℝ))/(4*(p:ℝ)) := by rw [unitInterval.coe_symm_eq];ring
    rw [show ((0:Fin 4):ℝ)=0 by norm_num,add_zero] at h0
    rw [show ((2:Fin 4):ℝ)=2 by norm_num] at h2
    rw [hc] at h2
    exact h0.trans (by simpa [fourPaths,Path.symm_apply,Function.comp_apply] using h2.symm)
  | b t i =>
    simp only [rawValue_bdy,Nat.cast_zero,mul_zero,add_zero]
    have h1 := word_segment p hp i (1:Fin 4) t
    have h3 := word_segment p hp i (3:Fin 4) (unitInterval.symm t)
    have hc : (4*(i:ℝ)+(3:ℝ)+(unitInterval.symm t:ℝ))/(4*(p:ℝ)) =
        (4*(i:ℝ)+4-(t:ℝ))/(4*(p:ℝ)) := by rw [unitInterval.coe_symm_eq];ring
    rw [show ((1:Fin 4):ℝ)=1 by norm_num] at h1
    rw [show ((3:Fin 4):ℝ)=3 by norm_num] at h3
    rw [hc] at h3
    exact h1.trans (by simpa [fourPaths,Path.symm_apply,Function.comp_apply] using h3.symm)
  | c t i => exact Fin.elim0 i

def backward (p : ℕ) (hp : 0 < p) : C(OrientableRim p 0,Wedge p) :=
  descend (OrientableRel p 0) (orientable_boundaryOnly p 0) (word p hp) (base p) (word_raw_relation p hp)
theorem backward_q (p : ℕ) (hp : 0 < p) (z : Circle) :
    backward p hp (rimCircleMap (OrientableRel p 0) (orientable_boundaryOnly p 0) z) = word p hp z :=
  descend_original_point _ _ _ _ _ z
@[simp] theorem backward_base (p : ℕ) (hp : 0 < p) : backward p hp (oBase p) = base p := by
  change backward p hp (rimCircleMap (OrientableRel p 0) (orientable_boundaryOnly p 0) 1) = _
  rw [backward_q,word_one]

theorem backward_forward_inclusion (p : ℕ) (hp : 0 < p) (a : Alphabet p) (z : Circle) :
    backward p hp (forward p (inclusion p a z)) = inclusion p a z := by
  obtain ⟨t,rfl⟩ := circle_param_surjective z
  rcases a with ⟨i,a⟩
  rw [forward_inclusion_param]
  change backward p hp (rimCircleMap (OrientableRel p 0) (orientable_boundaryOnly p 0)
    (Real.fourierChar ((4*(i:ℝ)+(if a then 1 else 0)+(t:ℝ))/(4*(p:ℝ))))) = _
  rw [backward_q]
  cases a
  · simpa [fourPaths,edge_param] using word_segment p hp i (0:Fin 4) t
  · simpa [fourPaths,edge_param] using word_segment p hp i (1:Fin 4) t

theorem backward_forward (p : ℕ) (hp : 0 < p) :
    (backward p hp).comp (forward p) = ContinuousMap.id (Wedge p) := by
  apply Hatcher.PointedWedge.continuousMap_ext (fun _ : Alphabet p => (1:Circle))
  · exact backward_base p hp
  · intro a z;exact backward_forward_inclusion p hp a z

theorem forward_word (p : ℕ) (hp : 0 < p) :
    (forward p).comp (word p hp) = rimCircleMap (OrientableRel p 0) (orientable_boundaryOnly p 0) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨k,t,rfl⟩ := circle_segments (4*p) (by omega : 0<4*p) z
  change forward p (circularWord (4*p) (by omega) (family p) _) = _
  rw [circularWord_segment]
  let i := block p k
  let j : Fin 4 := ⟨k.val%4,Nat.mod_lt _ (by decide)⟩
  change forward p (fourPaths p i j t) = _
  rw [forward_fourPaths]
  have hk : (k:ℝ) = 4*(i:ℝ)+(j:ℝ) := by
    have hn : k.val=4*i.val+j.val := by dsimp [i,j,block];omega
    exact_mod_cast hn
  have hD : ((4*p:ℕ):ℝ) = 4*(p:ℝ) := by push_cast;rfl
  rw [hk,hD]
  rfl

theorem forward_backward (p : ℕ) (hp : 0 < p) (x : OrientableRim p 0) :
    forward p (backward p hp x) = x := by
  obtain ⟨z,rfl⟩ := rimCircleMap_surjective (OrientableRel p 0) (orientable_boundaryOnly p 0) x
  rw [backward_q]
  exact congrArg (fun f : C(Circle,OrientableRim p 0) => f z) (forward_word p hp)

def actualHomeomorph (p : ℕ) (hp : 0 < p) : Wedge p ≃ₜ OrientableRim p 0 where
  toFun := forward p
  invFun := backward p hp
  left_inv x := congrArg (fun f : C(Wedge p,Wedge p) => f x) (backward_forward p hp)
  right_inv := forward_backward p hp
  continuous_toFun := (forward p).continuous
  continuous_invFun := (backward p hp).continuous
theorem actualHomeomorph_base (p : ℕ) (hp : 0 < p) : actualHomeomorph p hp (base p) = oBase p := rfl
theorem actualHomeomorph_circle (p : ℕ) (hp : 0 < p) (a : Alphabet p) (z : Circle) :
    actualHomeomorph p hp (inclusion p a z) = loopCircleMap (actualPaths p a) z := rfl

end RauzyN4.OrientableRimWedge
