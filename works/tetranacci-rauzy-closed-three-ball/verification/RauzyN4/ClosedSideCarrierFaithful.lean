import RauzyN4.OpenRootExtension

/-! The retraction preserves the terminal's literal exterior. This pays
the only missing hypothesis when transferring the accepted open-ambient
carrier-injection theorem to an original CLOSED end. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ClosedSideCarrierFaithful
open MixedCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {U S:Set E}

def exteriorRetraction (d:OpenRootExtension.Data U S)(C:MultiCoreIn U)
    (hS:S⊆frontier C.carrier) :
    C(↥(d.neighborhood∩(interior C.carrier)ᶜ),↥(U∩(interior C.carrier)ᶜ)) where
  toFun x:=⟨(d.retract ⟨x.val,x.property.1⟩).val,
    (d.retract ⟨x.val,x.property.1⟩).property,by
      rcases d.fixed_or_root ⟨x.val,x.property.1⟩ with he|hr
      · exact fun hi=>x.property.2 (he ▸ hi)
      · exact (hS hr).2⟩
  continuous_toFun:=
    (continuous_subtype_val.comp (d.retract.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem exteriorRetraction_fixes (d:OpenRootExtension.Data U S)(C:MultiCoreIn U)
    (hS:S⊆frontier C.carrier)(x:↥(U∩(interior C.carrier)ᶜ)) :
    exteriorRetraction d C hS ⟨x.val,d.contains x.property.1,x.property.2⟩=x := by
  apply Subtype.ext
  change (d.retract ⟨x.val,d.contains x.property.1⟩).val=x.val
  exact congrArg (fun y:U=>y.val) (d.fixes ⟨x.val,x.property.1⟩)

theorem injective_map_of_postcompose
    {A B D:Type*}[TopologicalSpace A][TopologicalSpace B][TopologicalSpace D]
    (f:C(A,B))(g:C(B,D))(h:C(A,D))(heq:g.comp f=h)
    (a:A)(hh:Function.Injective (FundamentalGroup.map h a)) :
    Function.Injective (FundamentalGroup.map f a) := by
  intro u v huv
  apply hh
  rw [←heq]
  change Path.Homotopic.Quotient.map u (g.comp f)=Path.Homotopic.Quotient.map v (g.comp f)
  rw [Path.Homotopic.Quotient.map_comp,Path.Homotopic.Quotient.map_comp]
  exact congrArg (FundamentalGroup.map g (f a)) huv

theorem carrier_injective (d:OpenRootExtension.Data U S)
    (hdim:Module.finrank ℝ E=3)(C:MultiCoreIn U)(h:BiIncompressible hdim C)
    (hS:S⊆frontier C.carrier)(b:C.carrier) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion C.inside) b) := by
  let A:MultiCoreIn d.neighborhood:=⟨C.complex,C.finite_faces,C.manifold,C.inside.trans d.contains⟩
  have hA:BiIncompressible hdim A:=by
    refine ⟨h.1,?_⟩
    intro j x
    let q:=exteriorRetraction d C hS
    let f:=ExteriorBoundaryInjectivity.boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside j
    let fA:=ExteriorBoundaryInjectivity.boundaryComponentExteriorInclusion A.complex A.manifold hdim
      d.neighborhood A.inside j
    have he:q.comp fA=f:=by
      apply ContinuousMap.ext
      intro a
      exact exteriorRetraction_fixes d C hS (f a)
    exact injective_map_of_postcompose fA q f he x (h.2 j x)
  have hi:=ActualTerminalAmbientInjectivity.biIncompressible_injective hdim d.isOpen A hA b
  let j:C(U,d.neighborhood):=ContinuousMap.inclusion d.contains
  intro g z hz
  apply hi
  have ht(w:FundamentalGroup C.carrier b):
      FundamentalGroup.map (ContinuousMap.inclusion A.inside) b w=
        FundamentalGroup.map j (Set.inclusion C.inside b)
          (FundamentalGroup.map (ContinuousMap.inclusion C.inside) b w):=by
    induction w using Path.Homotopic.Quotient.ind with
    | mk p=>rfl
  rw [ht g,ht z,hz]

theorem component_injective (d:OpenRootExtension.Data U S)
    (hdim:Module.finrank ℝ E=3)(C:MultiCoreIn U)(h:BiIncompressible hdim C)
    (hS:S⊆frontier C.carrier)(a:ConnectedComponents C.carrier)
    (x:(connectedComponentComplex C.complex a).space) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion
      ((ActualCoreComponents.component_subset C.complex a).trans C.inside)) x) := by
  let hsub:=ActualCoreComponents.component_subset C.complex a
  let j:C((connectedComponentComplex C.complex a).space,C.carrier):=ContinuousMap.inclusion hsub
  obtain ⟨r,hr⟩:=InteriorHandlePi1.exists_retraction_of_clopen_subcarrier
    hsub (InteriorHandlePi1.isClopen_component_in_carrier C.complex a) x
  have hj:=injective_fundamentalGroup_map_of_leftInverse j r hr x
  have hi:=carrier_injective d hdim C h hS (j x)
  intro g z hz
  apply hj
  apply hi
  have ht(w:FundamentalGroup (connectedComponentComplex C.complex a).space x):
      FundamentalGroup.map (ContinuousMap.inclusion C.inside) (j x) (FundamentalGroup.map j x w)=
        FundamentalGroup.map (ContinuousMap.inclusion (hsub.trans C.inside)) x w:=by
    induction w using Path.Homotopic.Quotient.ind with
    | mk p=>rfl
  rw [ht g,ht z,hz]

end RauzyN4.ClosedSideCarrierFaithful
