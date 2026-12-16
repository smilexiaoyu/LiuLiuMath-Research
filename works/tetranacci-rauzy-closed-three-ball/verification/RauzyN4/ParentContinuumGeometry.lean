import RauzyN4.ParentContinuumData

/-! The complete original 38 coloured parent sets have an exact recurrence
using 62 nonfinite children. All 14 finite exit occurrences are absorbed by
point membership proved from original infinite coloured address recurrences. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Parents
open Data FiniteData OccurrenceData ParentData
set_option maxHeartbeats 4000000

private theorem slots_member {L : Family} {p : Z4} {bs : List BankId}
    (h : MembershipCertificate L p bs) : Kernel.rationalPoint p ∈ realize L := by
  refine ⟨Kernel.rationalPoint_plane _,?_⟩
  have hl : ∀ q ∈ L,∃ b ∈ bs,bankColour b=q.1 ∧ bankNum b=p-(3:ℤ) • q.2 := by
    induction h with
    | nil => simp
    | @cons q b L B hq htail ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,by simp,hq⟩
      · obtain ⟨c,hc,hh⟩ := ih x hx
        exact ⟨c,List.mem_cons_of_mem b hc,hh⟩
  intro q hq
  obtain ⟨b,_,hc,hnum⟩ := hl q hq
  have hb := bankPoint_mem b
  change Kernel.rationalPoint (bankNum b) ∈ tile (bankColour b) at hb
  rwa [hc,hnum,rationalPoint_difference] at hb

def K (p : ParentId) : Set R4 := contact (parentId p)
def label (p : ParentId) (j : Fin 5) : Z4 := integerM (rowShift (childRow p j))
def piece (p : ParentId) (j : Fin 5) : Set R4 := branchAffine (label p j) '' K (childParent p j)

theorem piece_as_row (p : ParentId) (j : Fin 5) :
    piece p j=stepMap (childRow p j) '' contact (rowTarget (childRow p j)) := by
  rw [(child_checks p).1 j |>.2]
  rfl

theorem piece_subset (p : ParentId) (j : Fin 5) : piece p j ⊆ K p := by
  intro x hx
  rw [K,contact_graph]
  exact mem_iUnion₂.mpr ⟨childRow p j,((child_checks p).1 j).1,(piece_as_row p j) ▸ hx⟩

theorem exit_absorbed (i : ExitId) :
    stepMap (exitRow i) (Kernel.rationalPoint (exitNum i)) ∈ piece (exitParent i) (exitChild i) := by
  have cert := (exit_checks i).1
  have hm : Kernel.rationalPoint (exitPreNum i) ∈ K (childParent (exitParent i) (exitChild i)) := by
    have h := slots_member cert
    rwa [((child_checks (exitParent i)).1 (exitChild i)).2] at h
  refine ⟨Kernel.rationalPoint (exitPreNum i),hm,?_⟩
  have he := congrArg Kernel.rationalPoint (exit_checks i).2
  simp only [ArcGeometry.rationalPoint_combo] at he
  exact he.symm

/-- Full equality, including nonperiodic infinite tails and finite exits. -/
theorem K_equation (p : ParentId) : K p=⋃ j : Fin 5,piece p j := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [K,contact_graph] at hx
    obtain ⟨e,he,y,hy,hxy⟩ := mem_iUnion₂.mp hx
    have hr := (original_common_point_nonempty_iff _).mp ⟨y,hy⟩
    rcases ParentData.complete p e he hr with ⟨j,hj⟩|⟨hfin,hexit⟩
    · apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      rw [piece_as_row,hj]
      exact ⟨y,hy,hxy⟩
    · obtain ⟨a,ha,hay⟩ := (finite_contact_membership hfin y).mp hy
      obtain ⟨i,hiP,hiE,hiN⟩ := hexit a ha
      have hm := exit_absorbed i
      rw [hiP,hiE,hiN,hay,hxy] at hm
      exact mem_iUnion.mpr ⟨exitChild i,hm⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact piece_subset p j hj

theorem pieces_join (p : ParentId) (k : Fin 4) :
    (piece p (previous p k) ∩ piece p k.succ).Nonempty := by
  have hl := slots_member ((child_checks p).2 k).2.1
  have hr := slots_member ((child_checks p).2 k).2.2
  refine ⟨H (Kernel.rationalPoint (joinNum p k)),?_,?_⟩
  · rw [piece_as_row,branch_image_as_raw]
    exact ⟨_,hl,rfl⟩
  · rw [piece_as_row,branch_image_as_raw]
    exact ⟨_,hr,rfl⟩

theorem K_compact (p : ParentId) : IsCompact (K p) := contact_compact _
theorem K_nonempty (p : ParentId) : (K p).Nonempty :=
  (original_common_point_nonempty_iff _).mpr (parents_live p)
theorem K_plane (p : ParentId) : K p ⊆ stablePlane := contact_plane _

end RauzyN4.Coloured.Common.Parents
