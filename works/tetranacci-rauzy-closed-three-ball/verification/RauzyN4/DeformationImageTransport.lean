import RauzyN4.RelativeNeighborhoodConsequences

/-! All deformation data transported into the original image, keeping the
same embedded point sets. No assertion that the original chart is affine. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
namespace RauzyN4.DeformationImageTransport
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]{P N:Set X}

def transport (hPN:P⊆N)(r:StrongDeformationRetract {x:N|x.val∈P})
    (f:X→Y)(hf:Topology.IsEmbedding f):
    StrongDeformationRetract {y:f '' N|y.val∈f '' P}:=by
  let e:N≃ₜf '' N:=hf.homeomorphImage N
  have he:e '' {x:N|x.val∈P}={y:f '' N|y.val∈f '' P}:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,hxy⟩
      refine ⟨⟨x,hPN hx⟩,hx,?_⟩
      apply Subtype.ext
      exact hxy
  exact (r.homeomorphImage e).congr he

end RauzyN4.DeformationImageTransport
