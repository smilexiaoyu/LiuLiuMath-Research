import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Basic

/-! A connected exterior with a prescribed frontier is the SAME component
of the complement of a closed region. This simple fact fixes the filling
side; it does not assume a global Schoenflies homeomorphism. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.FrontierSideIdentity
set_option autoImplicit false
set_option Elab.async false
variable {X:Type*}[TopologicalSpace X]

theorem region_eq_complement {R B:Set X}(hR:IsOpen R)(hc:IsPreconnected Bᶜ)
    (hfr:frontier R⊆B)(hRB:R⊆Bᶜ)(hne:R.Nonempty):R=Bᶜ:=by
  have hcover:Bᶜ⊆R∪(closure R)ᶜ:=by
    intro x hx
    by_cases hr:x∈R
    · exact Or.inl hr
    · right
      intro hcl
      exact hx (hfr ⟨hcl,by rwa [hR.interior_eq]⟩)
  have hd:Disjoint R (closure R)ᶜ:=disjoint_left.mpr (fun _ hr hn=>hn (subset_closure hr))
  rcases hc.subset_or_subset hR isClosed_closure.isOpen_compl hd hcover with hi|ho
  · exact Subset.antisymm hRB hi
  · obtain ⟨x,hx⟩:=hne
    exact (ho (hRB hx) (subset_closure hx)).elim

end RauzyN4.FrontierSideIdentity
