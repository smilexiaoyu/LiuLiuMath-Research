import RauzyN4.EndCollarInterior
import RauzyN4.ActualTerminalBoundaryCollar
import RauzyN4.TerminalCollaredCover
import Mathlib.GroupTheory.Finiteness

/-! Finite generation passes from an actual open PL-core complement to
its closed exterior. The compact boundary collar is produced, not assumed.
No statement about arbitrary subgroups of finitely generated groups is used. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.EndClosedExteriorFG
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem fg_homeomorph {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e:X≃ₜY) (h:∀x:X,Group.FG (FundamentalGroup X x)) (y:Y) :
    Group.FG (FundamentalGroup Y y) := by
  letI:=h (e.symm y)
  let f:=fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv (e.symm y) y (e.apply_symm_apply y)
  exact Group.fg_of_surjective (f:=f.toMonoidHom) f.surjective

theorem fg_homotopyEquiv {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e:X≃ₕY) (h:∀x:X,Group.FG (FundamentalGroup X x)) (y:Y) :
    Group.FG (FundamentalGroup Y y) := by
  letI:=h (e.symm y)
  let f:=fundamentalGroupMulEquivOfHomotopyEquiv e.symm y (e.symm y) rfl
  exact Group.fg_of_surjective (f:=f.symm.toMonoidHom) f.symm.surjective

def subtypeComplement {X:Type*} [TopologicalSpace X] (U A:Set X) :
    ↥(((Subtype.val:U→X) ⁻¹' A)ᶜ)≃ₜ↥(U∩Aᶜ) where
  toFun x:=⟨x.val.val,x.val.property,x.property⟩
  invFun x:=⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem closed_exterior_fg {U:Set E} (hdim:Module.finrank ℝ E=3) (hU:IsOpen U)
    (C:MixedCoreGoal.MultiCoreIn U)
    (hfg:∀x:↥(U∩C.carrierᶜ),Group.FG (FundamentalGroup ↥(U∩C.carrierᶜ) x))
    (x:↥(U∩(interior C.carrier)ᶜ)) :
    Group.FG (FundamentalGroup ↥(U∩(interior C.carrier)ᶜ) x) := by
  let A:Set E:=C.carrier
  let B:Set E:=(interior A)ᶜ
  let P:Set U:=(Subtype.val:U→E) ⁻¹' A
  let Q:Set U:=(Subtype.val:U→E) ⁻¹' B
  have hAc:IsClosed A:=(isPolyhedron_space C.complex).isClosed
  have hregular:closure (interior A)=A:=
    ActualTerminalBoundaryCollar.closure_interior_carrier C.complex C.manifold hdim
  have hAB:A∪B=univ:=by
    apply eq_univ_of_forall
    intro z
    by_cases hz:z∈A
    · exact Or.inl hz
    · exact Or.inr (fun hi=>hz (interior_subset hi))
  have hABmeet:A∩B=(boundaryComplex 3 C.complex).space:=
    hAc.frontier_eq.symm.trans
      (frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold)
  have hAcl:closure (A∩Bᶜ)=A:=by
    change closure (A∩((interior A)ᶜ)ᶜ)=A
    rw [compl_compl,inter_eq_right.mpr interior_subset]
    exact hregular
  have hBcl:closure (B∩Aᶜ)=B:=by
    have hd:B∩Aᶜ=Aᶜ:=by
      apply inter_eq_right.mpr
      intro z hz hi
      exact hz (interior_subset hi)
    rw [hd,closure_compl]
  have hPQ:P∪Q=univ:=by
    change (Subtype.val:U→E) ⁻¹' A∪(Subtype.val:U→E) ⁻¹' B=univ
    rw [←preimage_union,hAB,preimage_univ]
  have hPQmeet:P∩Q=range (ActualTerminalBoundaryCollar.boundaryToAmbient C):=by
    change (Subtype.val:U→E) ⁻¹' A∩(Subtype.val:U→E) ⁻¹' B=_
    rw [←preimage_inter,hABmeet]
    ext z
    constructor
    · intro hz;exact ⟨⟨z.val,hz⟩,rfl⟩
    · rintro ⟨s,rfl⟩;exact s.property
  have hPcl:closure (P∩Qᶜ)=P:=by
    change closure ((Subtype.val:U→E) ⁻¹' (A∩Bᶜ))=_
    rw [←hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val,hAcl]
  have hQcl:closure (Q∩Pᶜ)=Q:=by
    change closure ((Subtype.val:U→E) ⁻¹' (B∩Aᶜ))=_
    rw [←hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val,hBcl]
  have hQP:Q∪P=univ:=(union_comm Q P).trans hPQ
  have hQi:interior Q=Pᶜ:=interior_eq_compl_of_closure_sdiff_eq hQP hPcl
  have hQf:frontier Q=range (ActualTerminalBoundaryCollar.boundaryToAmbient C):=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hPQmeet)
  obtain ⟨c⟩:=ActualTerminalBoundaryCollar.exists_boundary_collar hdim hU C
  obtain ⟨d,_,_,hdQ,_,_⟩:=TerminalCollaredCover.exists_open_cover_of_closed_cover c hPQ hPQmeet hPcl hQcl
  letI:Finite (boundaryComplex 3 C.complex).faces:=(boundaryComplex_faces_finite 3 C.complex).to_subtype
  letI:CompactSpace (boundaryComplex 3 C.complex).space:=isCompact_iff_compactSpace.mp (isPolyhedron_space (boundaryComplex 3 C.complex)).isCompact
  let e:↥(interior Q)≃ₕ↥Q:=
    EndCollarInterior.intermediateDomainHomotopyEquiv d.reverse hQf.subset hdQ subset_rfl interior_subset
  let f:↥(interior Q)≃ₜ↥(U∩Aᶜ):=(Homeomorph.setCongr hQi).trans (subtypeComplement U A)
  have hI:∀b:↥(interior Q),Group.FG (FundamentalGroup ↥(interior Q) b):=fg_homeomorph f.symm hfg
  have hQ:∀b:↥Q,Group.FG (FundamentalGroup ↥Q b):=fg_homotopyEquiv e hI
  exact fg_homeomorph (subtypeComplement U (interior A)) hQ x

end RauzyN4.EndClosedExteriorFG
