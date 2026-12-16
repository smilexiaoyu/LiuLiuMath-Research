import RauzyN4.OriginalBoundaryANR
import RauzyN4.BoundaryGlobalPaths
import RauzyN4.R148NeighborhoodHomotopy
import Mathlib.Topology.ContinuousMap.Compact

/-! Actual open-target homotopy stability on the original boundary.  The
neighborhood retraction is the already proved original ANR retraction.  No
planar chart, disk, unknown local connector, or local simple connectivity
is a hypothesis. This is the non-collapse control needed for protected loops. -/
noncomputable section
open Set Topology Filter
namespace RauzyN4.R148BoundaryUniformHomotopy
open R148NeighborhoodHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- One actual family of short connections, defined near the open diagonal. -/
structure OpenConnector (O : Set BoundarySpace) where
  near : Set (BoundarySpace × BoundarySpace)
  isOpen_near : IsOpen near
  diagonal : ∀ x ∈ O, (x,x) ∈ near
  join : C(unitInterval × near,O)
  start : ∀ z : near, (join (0,z)).val = z.val.1
  finish : ∀ z : near, (join (1,z)).val = z.val.2
  constant : ∀ x (hx : (x,x) ∈ near) (t : unitInterval),
    (join (t,⟨(x,x),hx⟩)).val = x

/-- Construct the connector from a genuine open Euclidean neighborhood retract. -/
theorem openConnector_nonempty (O : Set BoundarySpace) (hO : IsOpen O) :
    Nonempty (OpenConnector O) := by
  letI := boundarySpace_compactSpace
  let e : C(BoundarySpace,R4) := ⟨boundaryVal,boundaryVal_continuous⟩
  have he : IsClosedEmbedding e :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap
      e.continuous boundaryVal_embedding.injective e.continuous.isClosedMap
  obtain ⟨N,hN,hBN,r,hr⟩ := BoundaryANR.original_boundary_neighborhood_retraction e he
  let W : Set R4 := Subtype.val '' (r ⁻¹' O)
  have hW : IsOpen W := hN.isOpenEmbedding_subtypeVal.isOpenMap _
    (hO.preimage r.continuous)
  have hWN : W ⊆ N := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have hrW (y : W) : r ⟨y.val,hWN y.property⟩ ∈ O := by
    obtain ⟨z,hz,hzy⟩ := y.property
    have heq : (⟨y.val,hWN y.property⟩ : N) = z := Subtype.ext hzy.symm
    rwa [heq]
  let f : C(BoundarySpace × BoundarySpace,R4) := e.comp ContinuousMap.fst
  let g : C(BoundarySpace × BoundarySpace,R4) := e.comp ContinuousMap.snd
  let H := linearHomotopy f g
  let A := trackNeighborhood H.toContinuousMap W
  have hA : IsOpen A := trackNeighborhood_isOpen _ W hW
  have hdiag (x : BoundarySpace) (hx : x ∈ O) : (x,x) ∈ A := by
    intro t
    change H (t,(x,x)) ∈ W
    rw [linearHomotopy_eq_of_eq f g (x,x) rfl t]
    exact ⟨⟨e x,hBN x⟩,by change r ⟨e x,hBN x⟩ ∈ O; rwa [hr],rfl⟩
  let hw : C(unitInterval × A,W) := {
    toFun z := ⟨H (z.1,z.2.val),z.2.property z.1⟩
    continuous_toFun := (H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
  let rn : C(W,N) := ⟨fun y => ⟨y.val,hWN y.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let ro : C(W,O) := ⟨fun y => ⟨r (rn y),hrW y⟩,
    (r.continuous.comp rn.continuous).subtype_mk _⟩
  refine ⟨⟨A,hA,hdiag,ro.comp hw,?_,?_,?_⟩⟩
  · intro z
    change r (rn (hw (0,z))) = z.val.1
    have hh : rn (hw (0,z)) = ⟨e z.val.1,hBN z.val.1⟩ :=
      Subtype.ext (H.apply_zero z.val)
    rw [hh,hr]
  · intro z
    change r (rn (hw (1,z))) = z.val.2
    have hh : rn (hw (1,z)) = ⟨e z.val.2,hBN z.val.2⟩ :=
      Subtype.ext (H.apply_one z.val)
    rw [hh,hr]
  · intro x hx t
    change r (rn (hw (t,⟨(x,x),hx⟩))) = x
    have hh : rn (hw (t,⟨(x,x),hx⟩)) = ⟨e x,hBN x⟩ :=
      Subtype.ext (linearHomotopy_eq_of_eq f g (x,x) rfl t)
    rw [hh,hr]

section CompactSource
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [LocallyCompactSpace T]

/-- A single neighborhood in the ACTUAL mapping space works on every parameter. -/
theorem exists_map_neighborhood_homotopy (O : Set BoundarySpace) (hO : IsOpen O)
    (f : C(T,O)) :
    ∃ A : Set C(T,BoundarySpace), IsOpen A ∧
      (⟨fun t => (f t).val,continuous_subtype_val.comp f.continuous⟩ : C(T,BoundarySpace)) ∈ A ∧
      ∀ g ∈ A, ∃ hg : ∀ t, g t ∈ O,
        f.Homotopic (⟨fun t => ⟨g t,hg t⟩,g.continuous.subtype_mk _⟩ : C(T,O)) := by
  obtain ⟨D⟩ := openConnector_nonempty O hO
  let P : C(T × C(T,BoundarySpace),BoundarySpace × BoundarySpace) := {
    toFun z := ((f z.1).val,z.2 z.1)
    continuous_toFun := (continuous_subtype_val.comp (f.continuous.comp continuous_fst)).prodMk
      (continuous_eval.comp (continuous_snd.prodMk continuous_fst)) }
  let A : Set C(T,BoundarySpace) := {g | ∀ t, (f t |>.val,g t) ∈ D.near}
  have hA : IsOpen A := by
    have hh : A = (Prod.snd '' (P ⁻¹' D.nearᶜ))ᶜ := by
      ext g
      simp only [A,mem_setOf_eq,mem_compl_iff,mem_image,Prod.exists,mem_preimage,P,
        ContinuousMap.coe_mk,exists_and_right,exists_eq_right]
      simp
    rw [hh]
    exact (isClosedMap_snd_of_compactSpace _
      (D.isOpen_near.isClosed_compl.preimage P.continuous)).isOpen_compl
  refine ⟨A,hA,fun t => D.diagonal (f t).val (f t).property,?_⟩
  intro g hg
  let pair : C(T,D.near) := {
    toFun t := ⟨((f t).val,g t),hg t⟩
    continuous_toFun := ((continuous_subtype_val.comp f.continuous).prodMk
      g.continuous).subtype_mk _ }
  have hgO (t : T) : g t ∈ O := by
    have hh := (D.join (1,pair t)).property
    rw [D.finish] at hh
    exact hh
  refine ⟨hgO,⟨{
    toFun z := D.join (z.1,pair z.2)
    continuous_toFun := D.join.continuous.comp (continuous_fst.prodMk
      (pair.continuous.comp continuous_snd))
    map_zero_left := fun t => Subtype.ext (D.start (pair t))
    map_one_left := fun t => Subtype.ext (D.finish (pair t)) }⟩⟩

/-- Uniformly close original maps are homotopic inside the SAME prescribed
open target. In particular that target may exclude an actual boundary point. -/
theorem exists_uniform_homotopy_radius (O : Set BoundarySpace) (hO : IsOpen O)
    (f : C(T,O)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(T,BoundarySpace),
      dist g (⟨fun t => (f t).val,continuous_subtype_val.comp f.continuous⟩ : C(T,BoundarySpace)) < ε →
      ∃ hg : ∀ t, g t ∈ O,
        f.Homotopic (⟨fun t => ⟨g t,hg t⟩,g.continuous.subtype_mk _⟩ : C(T,O)) := by
  obtain ⟨A,hA,hf,h⟩ := exists_map_neighborhood_homotopy O hO f
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hA _ hf
  exact ⟨ε,hε,fun g hg => h g (hball hg)⟩

end CompactSource
end RauzyN4.R148BoundaryUniformHomotopy
