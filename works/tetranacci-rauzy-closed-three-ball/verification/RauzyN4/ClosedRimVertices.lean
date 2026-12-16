import RauzyN4.RimTraversal
import RauzyN4.CanonicalRimStandard

/-! Actual endpoint identifications from the literal benchmark gluing
constructors. No finite abstract graph or assumed surface presentation. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ClosedRimEdges
open CanonicalRim CanonicalRimStandard RimTraversal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def angleMap (R : Disk → Disk → Prop) (hR : BoundaryOnly R) (D : ℝ) : C(ℝ,↥(rim R hR)) :=
  (rimCircleMap R hR).comp ⟨fun u => Real.fourierChar (u/D),
    Real.continuous_fourierChar.comp (continuous_id.div_const D)⟩
@[simp] theorem angleMap_zero (R : Disk → Disk → Prop) (hR : BoundaryOnly R) (D : ℝ) :
    angleMap R hR D 0 = rimBase R hR := by
  change rimCircleMap R hR (Real.fourierChar (0/D)) = rimCircleMap R hR 1
  simp

abbrev oPoint (p : ℕ) := angleMap (OrientableRel p 0) (orientable_boundaryOnly p 0) (4*(p:ℝ))
abbrev nPoint (p : ℕ) := angleMap (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) (2*(p:ℝ))
abbrev oBase (p : ℕ) := rimBase (OrientableRel p 0) (orientable_boundaryOnly p 0)
abbrev nBase (p : ℕ) := rimBase (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0)

theorem oGlueA (p : ℕ) (i : Fin p) (t : unitInterval) :
    oPoint p (4*(i:ℝ)+(t:ℝ)) = oPoint p (4*(i:ℝ)+3-(t:ℝ)) := by
  apply Subtype.ext
  exact Quot.sound (by simpa only [Nat.cast_zero,mul_zero,add_zero,diskOfCircle,Complex.ClosedUnitDisc.bdyPtOfReal,ContinuousMap.coe_mk] using
    (OrientableRel.a (p := p) (n := 0) t i))
theorem oGlueB (p : ℕ) (i : Fin p) (t : unitInterval) :
    oPoint p (4*(i:ℝ)+1+(t:ℝ)) = oPoint p (4*(i:ℝ)+4-(t:ℝ)) := by
  apply Subtype.ext
  exact Quot.sound (by simpa only [Nat.cast_zero,mul_zero,add_zero,diskOfCircle,Complex.ClosedUnitDisc.bdyPtOfReal,ContinuousMap.coe_mk] using
    (OrientableRel.b (p := p) (n := 0) t i))
theorem nGlueA (p : ℕ) (i : Fin p) (t : unitInterval) :
    nPoint p (2*(i:ℝ)+(t:ℝ)) = nPoint p (2*(i:ℝ)+1+(t:ℝ)) := by
  apply Subtype.ext
  exact Quot.sound (by simpa only [Nat.cast_zero,mul_zero,add_zero,diskOfCircle,Complex.ClosedUnitDisc.bdyPtOfReal,ContinuousMap.coe_mk] using
    (NonOrientableRel.a (p := p) (n := 0) t i))

theorem oBlockVertices (p : ℕ) (i : Fin p) :
    oPoint p (4*(i:ℝ)+1) = oPoint p (4*(i:ℝ)) ∧
    oPoint p (4*(i:ℝ)+2) = oPoint p (4*(i:ℝ)) ∧
    oPoint p (4*(i:ℝ)+3) = oPoint p (4*(i:ℝ)) ∧
    oPoint p (4*(i:ℝ)+4) = oPoint p (4*(i:ℝ)) := by
  have ha0 : oPoint p (4*(i:ℝ)) = oPoint p (4*(i:ℝ)+3) := by
    simpa using oGlueA p i 0
  have ha1 : oPoint p (4*(i:ℝ)+1) = oPoint p (4*(i:ℝ)+2) := by
    convert oGlueA p i 1 using 1 <;> congr 1 <;> norm_num <;> ring
  have hb0 : oPoint p (4*(i:ℝ)+1) = oPoint p (4*(i:ℝ)+4) := by
    simpa using oGlueB p i 0
  have hb1 : oPoint p (4*(i:ℝ)+2) = oPoint p (4*(i:ℝ)+3) := by
    convert oGlueB p i 1 using 1 <;> congr 1 <;> norm_num <;> ring
  exact ⟨ha1.trans (hb1.trans ha0.symm),hb1.trans ha0.symm,ha0.symm,
    hb0.symm.trans (ha1.trans (hb1.trans ha0.symm))⟩

theorem nBlockVertices (p : ℕ) (i : Fin p) :
    nPoint p (2*(i:ℝ)+1) = nPoint p (2*(i:ℝ)) ∧
    nPoint p (2*(i:ℝ)+2) = nPoint p (2*(i:ℝ)) := by
  have h0 : nPoint p (2*(i:ℝ)) = nPoint p (2*(i:ℝ)+1) := by simpa using nGlueA p i 0
  have h1 : nPoint p (2*(i:ℝ)+1) = nPoint p (2*(i:ℝ)+2) := by
    convert nGlueA p i 1 using 1 <;> congr 1 <;> norm_num <;> ring
  exact ⟨h0.symm,(h0.trans h1).symm⟩

theorem oVertexBase (p k : ℕ) (hk : k ≤ p) : oPoint p (4*(k:ℝ)) = oBase p := by
  induction k with
  | zero => simpa using angleMap_zero (OrientableRel p 0) (orientable_boundaryOnly p 0) (4*(p:ℝ))
  | succ k ih =>
    let i : Fin p := ⟨k,by omega⟩
    have h := (oBlockVertices p i).2.2.2
    calc
      oPoint p (4*((k+1:ℕ):ℝ)) = oPoint p (4*(i:ℝ)+4) := by congr 1; dsimp [i]; push_cast; ring
      _ = oPoint p (4*(i:ℝ)) := h
      _ = oBase p := ih (by omega)

theorem nVertexBase (p k : ℕ) (hk : k ≤ p) : nPoint p (2*(k:ℝ)) = nBase p := by
  induction k with
  | zero => simpa using angleMap_zero (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0) (2*(p:ℝ))
  | succ k ih =>
    let i : Fin p := ⟨k,by omega⟩
    have h := (nBlockVertices p i).2
    calc
      nPoint p (2*((k+1:ℕ):ℝ)) = nPoint p (2*(i:ℝ)+2) := by congr 1; dsimp [i]; push_cast; ring
      _ = nPoint p (2*(i:ℝ)) := h
      _ = nBase p := ih (by omega)

theorem oCornerBase (p : ℕ) (i : Fin p) (j : Fin 5) :
    oPoint p (4*(i:ℝ)+(j:ℝ)) = oBase p := by
  have h0 := oVertexBase p i.val (Nat.le_of_lt i.isLt)
  have h := oBlockVertices p i
  fin_cases j
  · simpa using h0
  · simpa using h.1.trans h0
  · simpa using h.2.1.trans h0
  · simpa using h.2.2.1.trans h0
  · simpa using h.2.2.2.trans h0

theorem nCornerBase (p : ℕ) (i : Fin p) (j : Fin 3) :
    nPoint p (2*(i:ℝ)+(j:ℝ)) = nBase p := by
  have h0 := nVertexBase p i.val (Nat.le_of_lt i.isLt)
  have h := nBlockVertices p i
  fin_cases j
  · simpa using h0
  · simpa using h.1.trans h0
  · simpa using h.2.trans h0

end RauzyN4.ClosedRimEdges
