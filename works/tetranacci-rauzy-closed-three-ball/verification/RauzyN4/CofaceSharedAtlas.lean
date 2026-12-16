import RauzyN4.CofaceSharedGraphCertificates

/-! Every positive coface has one EXACT common graph vertex. Every two
member graphs meet, as shared-key graphs, in a connected trace. These claims
are distinct from geometric intersections caused by crossing extra arcs. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.Cofaces.Shared
open Data OccurrenceData FillingData
set_option maxHeartbeats 4000000

structure Atlas (R : Row) where
  center : Z4
  center_mem : ∀ c ∈ R.members,center ∈ vertexKeys c
  cases : List PairCase
  complete : ∀ a ∈ R.members,∀ b ∈ R.members,a ≠ b →
    ∃ C ∈ cases,C.Matches a b ∨ C.Matches b a

namespace Atlas
variable {R : Row} (A : Atlas R)

theorem center_in_joint : Kernel.rationalPoint A.center ∈ joint R.members := by
  refine ⟨Kernel.rationalPoint_plane _,?_⟩
  intro c hc
  exact vertexKey_in_member (A.center_mem c hc)

include A in
theorem pair_trace_connected (a b : Cell) (ha : a ∈ R.members) (hb : b ∈ R.members) (hne : a ≠ b) :
    IsPathConnected (trace a b) := by
  obtain ⟨C,_,h|h⟩ := A.complete a ha b hb hne
  · exact C.common_trace_pathConnected a b h
  · rw [trace_symm]
    exact C.common_trace_pathConnected b a h

theorem center_in_trace (a b : Cell) (ha : a ∈ R.members) (hb : b ∈ R.members) :
    Kernel.rationalPoint A.center ∈ trace a b :=
  Or.inl ⟨A.center,Finset.mem_inter.mpr ⟨A.center_mem a ha,A.center_mem b hb⟩,rfl⟩

/-- Both paths use actual original values in the same TWO parent carriers.
The starting point may lie in an edge interior, not only in the finite vertex table. -/
theorem shared_trace_path_to_center (a b : Cell) (ha : a ∈ R.members) (hb : b ∈ R.members)
    (hne : a ≠ b) {x : R4} (hx : x ∈ trace a b) :
    ∃ p : Path x (Kernel.rationalPoint A.center),∀ t,
      p t ∈ trace a b ∧ p t ∈ placed a ∧ p t ∈ placed b := by
  obtain ⟨p,hp⟩ := (A.pair_trace_connected a b ha hb hne).joinedIn x hx _ (A.center_in_trace a b ha hb)
  exact ⟨p,fun t => ⟨hp t,trace_subset_intersection a b (hp t)⟩⟩

/-- Exact finite graph labels are enough: no invented path lifting for an
arbitrary path in the geometric union is used in this theorem. -/
theorem shared_vertex_path (a b : Cell) (ha : a ∈ R.members) (hb : b ∈ R.members)
    (hne : a ≠ b) (q : Z4) (hqa : q ∈ vertexKeys a) (hqb : q ∈ vertexKeys b) :
    ∃ p : Path (Kernel.rationalPoint q) (Kernel.rationalPoint A.center),∀ t,
      p t ∈ trace a b ∧ p t ∈ placed a ∧ p t ∈ placed b :=
  A.shared_trace_path_to_center a b ha hb hne (Or.inl ⟨q,Finset.mem_inter.mpr ⟨hqa,hqb⟩,rfl⟩)

end Atlas
end RauzyN4.Coloured.Common.Cofaces.Shared
