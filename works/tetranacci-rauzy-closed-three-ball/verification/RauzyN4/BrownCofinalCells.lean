import RauzyN4.BrownLocalEngulfing
import RauzyN4.BrownEngulfingTower

/-! Compact-cofinal genuine open cells imply a global Euclidean chart.
The relative finite homeomorphisms and both stable directions are produced
here; the theorem is not an assumed monotone-union/annulus interface. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.BrownCofinalCells
open BrownLocalEngulfing BrownEngulfingTower
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X E:Type*}[TopologicalSpace X][T2Space X]
  [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

theorem canEngulf_fixed_cell (small:Cell (X:=X) (E:=E))
    (C:Set X)(hC:IsCompact C)(hSC:small.region⊆C)
    (cover:∀K:Set X,IsCompact K → ∃c:Cell (X:=X) (E:=E),K⊆c.region):
    CanEngulf small.region:=by
  intro P K hP hPS hK
  obtain ⟨large,hl⟩:=cover (C∪K) (hC.union hK)
  exact relative_engulf small large (hSC.trans (subset_union_left.trans hl))
    P K hP hPS hK (subset_union_right.trans hl)

theorem exists_homeomorph (small:Cell (X:=X) (E:=E))
    (C:Set X)(hC:IsCompact C)(hSC:small.region⊆C)
    (cover:∀K:Set X,IsCompact K → ∃c:Cell (X:=X) (E:=E),K⊆c.region)
    (A:CompactExhaustion X)(B:CompactExhaustion small.region):
    Nonempty (X≃ₜE):=by
  let e:X≃ₜsmall.region:=BrownEngulfingTower.homeomorph small.region small.coord.open_source
    A B (canEngulf_fixed_cell small C hC hSC cover)
  let f:small.region≃ₜE:={
    toFun:=fun x=>small.coord x.val
    invFun:=fun y=>⟨small.coord.symm y,small.coord.map_target (small.full.symm.subset (mem_univ y))⟩
    left_inv:=fun x=>Subtype.ext (small.coord.left_inv x.property)
    right_inv:=fun y=>small.coord.right_inv (small.full.symm.subset (mem_univ y))
    continuous_toFun:=continuousOn_iff_continuous_restrict.mp small.coord.continuousOn
    continuous_invFun:=(continuousOn_univ.mp (small.full ▸ small.coord.continuousOn_symm)).subtype_mk _ }
  exact ⟨e.trans f⟩

end RauzyN4.BrownCofinalCells
