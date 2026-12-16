import DifferentialGeometry.Topology.Connected.Frontier

/-! Regular closed regions with a locally two-sided frontier occupy exactly
one local side. This is the local recognition step, not a global product. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.LocalRegularSide
open DifferentialGeometry.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {X:Type*} [TopologicalSpace X]

theorem local_closed_side (R S C A B:Set X) (p:X)
    (hR:IsClosed R) (hreg:closure (interior R)=R)
    (hp:p∈S) (hS:S⊆frontier R) (hC:C∈𝓝 p)
    (hlocal:C∩frontier R⊆S)
    (hA:IsPreconnected A) (hB:IsPreconnected B)
    (hcover:A∪B=C \ S) (hclcover:closure A∪closure B=C)
    (hclmeet:closure A∩closure B=C∩S) :
    (closure A⊆R ∧ closure A∈𝓝[R] p) ∨
      (closure B⊆R ∧ closure B∈𝓝[R] p) := by
  have hdisA:Disjoint A (frontier R):=by
    apply disjoint_left.mpr
    intro x hx hfr
    have hcS:=hcover.subset (Or.inl hx)
    exact hcS.2 (hlocal ⟨hcS.1,hfr⟩)
  have hdisB:Disjoint B (frontier R):=by
    apply disjoint_left.mpr
    intro x hx hfr
    have hcS:=hcover.subset (Or.inr hx)
    exact hcS.2 (hlocal ⟨hcS.1,hfr⟩)
  have hpR:p∈R:=hR.frontier_subset (hS hp)
  have hpcl:p∈closure (interior R):=hreg.symm ▸ hpR
  obtain ⟨x,hxC,hxint⟩:=mem_closure_iff_nhds.mp hpcl C hC
  have hxS:x∉S:=fun hx=>(hS hx).2 hxint
  have hxab:x∈A∪B:=hcover.symm.subset ⟨hxC,hxS⟩
  have finish (D F:Set X) (hD:IsPreconnected D) (hF:IsPreconnected F)
      (hdD:Disjoint D (frontier R)) (hdF:Disjoint F (frontier R))
      (hc:D∪F=C \ S) (hcc:closure D∪closure F=C)
      (hcm:closure D∩closure F=C∩S) (hxD:x∈D) :
      closure D⊆R ∧ closure D∈𝓝[R] p := by
    have hDin:D⊆interior R:=subset_interior_of_isPreconnected_of_disjoint_frontier hD hdD ⟨x,hxD,hxint⟩
    have hDcl:closure D⊆R:=closure_minimal (hDin.trans interior_subset) hR
    have hFout:F⊆Rᶜ:=by
      intro y hy hyR
      have hyint:y∈interior R:=by
        by_contra hn
        exact disjoint_left.mp hdF hy ⟨subset_closure hyR,hn⟩
      have hFin:F⊆interior R:=subset_interior_of_isPreconnected_of_disjoint_frontier hF hdF ⟨y,hy,hyint⟩
      have hCR:C⊆R:=hcc.symm.subset.trans (union_subset hDcl (closure_minimal (hFin.trans interior_subset) hR))
      exact (hS hp).2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hC hCR))
    refine ⟨hDcl,?_⟩
    apply Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hC) self_mem_nhdsWithin)
    rintro y ⟨hyC,hyR⟩
    by_cases hyS:y∈S
    · exact (hcm.symm.subset ⟨hyC,hyS⟩).1
    · rcases hc.symm.subset ⟨hyC,hyS⟩ with hyD|hyF
      · exact subset_closure hyD
      · exact False.elim (hFout hyF hyR)
  rcases hxab with hxA|hxB
  · exact Or.inl (finish A B hA hB hdisA hdisB hcover hclcover hclmeet hxA)
  · exact Or.inr (finish B A hB hA hdisB hdisA
      ((union_comm _ _).trans hcover) ((union_comm _ _).trans hclcover)
      ((inter_comm _ _).trans hclmeet) hxB)

end RauzyN4.LocalRegularSide
