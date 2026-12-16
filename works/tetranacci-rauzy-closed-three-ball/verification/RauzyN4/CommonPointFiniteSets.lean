import RauzyN4.CommonPointSingletons
import RauzyN4.CommonPointFiniteData

/-! Full original finite common intersections and real counterexamples to
pairwise sufficiency. Counts refer to configurations in the fixed catalogue,
not globally distinct geometric sets or arbitrary coloured translates. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common
open Data FiniteData
set_option maxHeartbeats 4000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def doublePointA : R4 := Kernel.rationalPoint doubleNumA
def doublePointB : R4 := Kernel.rationalPoint doubleNumB

/-- All infinite and finite exits have already been included by contact_graph. -/
theorem contact_double (i : Fin 4) : contact (doubleId i)={doublePointA,doublePointB} := by
  rw [contact_graph,double_outgoing]
  have hA : stepMap (doubleEdgeA i) '' contact (rowTarget (doubleEdgeA i))={doublePointA} := by
    rw [contact_singleton (double_targets_single i).1,image_singleton]
    congr 1
    exact (rationalPoint_affine (double_arithmetic i).1).symm
  have hB : stepMap (doubleEdgeB i) '' contact (rowTarget (doubleEdgeB i))={doublePointB} := by
    rw [contact_singleton (double_targets_single i).2,image_singleton]
    congr 1
    exact (rationalPoint_affine (double_arithmetic i).2).symm
  ext x
  simp only [List.mem_cons,List.not_mem_nil,or_false,mem_iUnion,exists_prop]
  constructor
  · rintro ⟨e,he,hx⟩
    rcases he with rfl|rfl
    · have hxA : x=doublePointA := by simpa only [hA,mem_singleton_iff] using hx
      simp [hxA]
    · have hxB : x=doublePointB := by simpa only [hB,mem_singleton_iff] using hx
      simp [hxB]
  · intro hx
    rcases Set.mem_insert_iff.mp hx with hx|hx
    · subst x
      exact ⟨doubleEdgeA i,Or.inl rfl,by rw [hA]; exact mem_singleton _⟩
    · have hx' : x=doublePointB := hx
      subst x
      exact ⟨doubleEdgeB i,Or.inr rfl,by rw [hB]; exact mem_singleton _⟩

/-- Distinctness is proved in the actual stable projection, not by unequal
integer representatives. The third coordinate detects the difference. -/
theorem doublePoints_ne : doublePointA ≠ doublePointB := by
  intro h
  have hc := congrFun h (2 : Fin 4)
  norm_num [doublePointA,doublePointB,Kernel.rationalPoint,Kernel.witnessDenominator,
    doubleNumA,doubleNumB,proj,P,total,latticeVec,perron,Matrix.vecHead,Matrix.vecTail] at hc
  have hp : 0<b^3 := pow_pos b_pos 3
  nlinarith

theorem contact_double_ncard (i : Fin 4) : (contact (doubleId i)).ncard=2 := by
  rw [contact_double,Set.ncard_pair doublePoints_ne]

theorem finite_contact {s : Data.StateId} (hs : s ∈ finiteIds) : (contact s).Finite := by
  rcases Finset.mem_union.mp hs with hsingle|hdouble
  · have h := List.mem_toFinset.mp hsingle
    rw [contact_singleton h]
    exact finite_singleton _
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hdouble
    rw [contact_double]
    exact (finite_singleton _).insert _

/-- All catalogue contacts of order four or more are finite, not a generic
claim that a pairwise clique is a true intersection. -/
theorem all_high_order_contacts_finite (s : Data.StateId) (hs : 4 ≤ (config s).length) :
    (contact s).Finite := by
  by_cases hz : Data.rank s=0
  · exact finite_contact (fourfold_or_more_finite s hs hz)
  · rw [contact_empty_of_rank s (Nat.pos_of_ne_zero hz)]
    exact finite_empty

/-- Pairwise tests hold, but the actual total intersection is empty. -/
theorem rejected_clique_empty (i : Fin 8) :
    Viable (config (rejectedId i)) ∧ contact (rejectedId i)=∅ :=
  ⟨rejected_are_pairwise_viable i,contact_empty_of_rank _ (rejected_positive i)⟩

theorem viable_pair_has_actual_point {L : Family} (hL : Viable L) {p q : Placement}
    (hp : p ∈ L) (hq : q ∈ L) : (realize [p,q]).Nonempty := by
  have h := hL p hp q hq
  obtain ⟨y,hy⟩ := (Kernel.pair_nonempty_iff_rank_zero (pairId p q)).mpr h.2
  rw [pairId_state h.1] at hy
  refine ⟨proj p.2+y,?_,?_⟩
  · change total (proj p.2+y)=0
    rw [total_add,proj,total_P,originalTile_subset_plane (tile_subset _ hy.1),add_zero]
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simpa only [add_sub_cancel_left] using hy.1
    · have he : r=q := by simpa only [List.mem_singleton] using hr
      subst r
      have hh : proj p.2+y-proj q.2=y-proj (q.2-p.2) := by rw [proj_sub]; abel
      rw [hh]
      exact hy.2

/-- A geometric rather than merely Boolean counterexample for every rejected
candidate. Each selected pair has its own real point; no single point serves
all members. This prevents replacing the common-point graph by a flag nerve. -/
theorem eight_actual_pairwise_counterexamples (i : Fin 8) :
    (∀ p ∈ config (rejectedId i),∀ q ∈ config (rejectedId i),(realize [p,q]).Nonempty) ∧
    realize (config (rejectedId i))=∅ := by
  refine ⟨?_,(rejected_clique_empty i).2⟩
  intro p hp q hq
  exact viable_pair_has_actual_point (rejected_are_pairwise_viable i) hp hq

end RauzyN4.Coloured.Common
