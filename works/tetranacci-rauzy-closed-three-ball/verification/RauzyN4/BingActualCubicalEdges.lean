import RauzyN4.BingActualMacroFaceDisks
import RauzyN4.R148WholeMacroFaceBoundaries

/-! Literal cubical one-cells are actual PL arcs, including the exact
registered edge carriers of every macro-three face. -/
noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualCubicalEdges

open BingActualCubicalCells R148CubicalCellSemantics R148WholeMacroFaces
open R148LiteralMacroVertexOracle R148SteppedSurfaceProjection
open R148FaceBoundaryWitnessData R148WholeMacroFaceBoundaries

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

def axisLinear (k : Fin 4) : ℝ →ₗ[ℝ] R4 where
  toFun t j := if j=k then t else 0
  map_add' s t := by ext j; by_cases h : j=k <;> simp [h]
  map_smul' r t := by ext j; by_cases h : j=k <;> simp [h]

def edgeParam (u : Z4) (k : Fin 4) : ℝ →ᵃ[ℝ] R4 :=
  AffineMap.const ℝ ℝ ((fun j : Fin 4 => ((u j / 2 : ℤ) : ℝ)) : R4) +
    (axisLinear k).toAffineMap

theorem edgeParam_apply (u : Z4) (k j : Fin 4) (t : ℝ) :
    edgeParam u k t j = ((u j/2 : ℤ) : ℝ) + if j=k then t else 0 := rfl

theorem edgeParam_bijOn (u : Z4) (k : Fin 4) (hk : u k % 2 = 1)
    (ho : ∀ j, j ≠ k → u j % 2 = 0) :
    BijOn (edgeParam u k) (Icc (0 : ℝ) 1) (closedCell u) := by
  have hi : (u k+1)/2 = u k/2+1 := by omega
  have hz (j : Fin 4) (hj : j ≠ k) : (u j+1)/2 = u j/2 := by
    have h := ho j hj
    omega
  refine ⟨?_,?_,?_⟩
  · intro t ht j
    change ((u j/2 : ℤ) : ℝ) ≤ edgeParam u k t j ∧
      edgeParam u k t j ≤ (((u j+1)/2 : ℤ) : ℝ)
    rw [edgeParam_apply]
    by_cases hj : j=k
    · subst j
      rw [hi]
      rcases ht with ⟨ht0,ht1⟩
      simp only [ite_true,Int.cast_add,Int.cast_one]
      constructor <;> linarith
    · rw [hz j hj]
      simp [hj]
  · intro s hs t ht hst
    have h : ((u k/2 : ℤ) : ℝ)+s = ((u k/2 : ℤ) : ℝ)+t := by
      simpa [edgeParam_apply] using congrFun hst k
    linarith
  · intro x hx
    have hl := (hx k).1
    have hu := (hx k).2
    rw [hi] at hu
    simp only [Int.cast_add,Int.cast_one] at hu
    refine ⟨x k-((u k/2 : ℤ) : ℝ),⟨by linarith,by linarith⟩,?_⟩
    ext j
    rw [edgeParam_apply]
    by_cases hj : j=k
    · subst j
      simp
    · have hjlo := (hx j).1
      have hjhi := (hx j).2
      rw [hz j hj] at hjhi
      simp only [if_neg hj,add_zero]
      exact (le_antisymm hjhi hjlo).symm

theorem closedCell_isPLBall_one_of_parity (u : Z4) (k : Fin 4) (hk : u k % 2 = 1)
    (ho : ∀ j, j ≠ k → u j % 2 = 0) : IsPLBall 1 (closedCell u) := by
  have hI := isHPolytope_Icc (a := (0 : ℝ)) (b := 1)
  exact (isPLBall_Icc (by norm_num : (0 : ℝ)<1)).of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hI.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope (edgeParam u k) hI)
      (edgeParam_bijOn u k hk ho))

theorem closedCell_isPLBall_one (u : Z4) (hu : degree u = 1) : IsPLBall 1 (closedCell u) := by
  classical
  have hc : ((Finset.univ : Finset (Fin 4)).filter fun k => u k % 2=1).card = 1 := hu
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  have hmem : k ∈ (Finset.univ : Finset (Fin 4)).filter (fun j => u j % 2=1) := by
    rw [hk]
    simp
  have hodd : u k % 2=1 := (Finset.mem_filter.mp hmem).2
  apply closedCell_isPLBall_one_of_parity u k hodd
  intro j hj
  have hnot : u j % 2 ≠ 1 := by
    intro h
    have hm : j ∈ (Finset.univ : Finset (Fin 4)).filter (fun a => u a % 2=1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩
    have he : j=k := by simpa only [hk,Finset.mem_singleton] using hm
    exact hj he
  omega

theorem registered_edge_degree (f : FaceId) {e : Z4} (he : e ∈ faceEdges f) : degree e = 1 := by
  have h := List.all_eq_true.mp (checkedFace f).2.1 e he
  exact of_decide_eq_true (bool_and_true h).1

theorem registered_edge_subset_face (f : FaceId) {e : Z4} (he : e ∈ faceEdges f) :
    closedCell e ⊆ pairBody f := by
  intro x hx
  have h := List.all_eq_true.mp (checkedFace f).2.1 e he
  obtain ⟨u,hu,hinside⟩ := List.any_eq_true.mp (bool_and_true h).2
  rw [whole_face_eq_squares]
  exact mem_iUnion₂.mpr ⟨u,hu,(mem_closedCell x u).mpr
    (smallCell_trans (of_decide_eq_true hinside) ((mem_closedCell x e).mp hx))⟩

theorem registered_edge_isPLBall (f : FaceId) {e : Z4} (he : e ∈ faceEdges f) :
    IsPLBall 1 (closedCell e) := closedCell_isPLBall_one e (registered_edge_degree f he)

theorem physical_registered_edge_isPLBall (f : FaceId) {e : Z4} (he : e ∈ faceEdges f) :
    IsPLBall 1 (physicalProjection '' closedCell e) := by
  have hE := registered_edge_isPLBall f he
  have hs : closedCell e ⊆ surface := by
    intro x hx
    exact macroCarrier_subset_surface (valid_zero (faceState f).1) 3
      (registered_edge_subset_face f he hx).1
  have hinj : InjOn physicalProjection (closedCell e) := physicalProjection_injOn_surface.mono hs
  have hg : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  have hl := hg.mono_of_isPolyhedron hE.isPolyhedron (subset_univ (closedCell e))
  exact hE.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hE.isPolyhedron hl hinj.bijOn_image)

end RauzyN4.BingActualCubicalEdges
