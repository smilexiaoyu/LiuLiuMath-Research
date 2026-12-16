import RauzyN4.MaximumNerveClosedCovers
import RauzyN4.FiniteClosedPasting

/-! Extend prescribed values over the whole overlap skeleton of a finite
closed cover. At least two-member target intersections are absolute
extensors; individual target members are NOT assumed to be extensors.
Descending-cardinality induction prevents incompatible choices on triples
and higher intersections. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace RauzyN4.ClosedCarrier
universe u v w
set_option maxHeartbeats 5000000
variable {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
variable {Y : Type u} [TopologicalSpace Y] [NormalSpace Y] {Z : Type w} [TopologicalSpace Z]
variable (D : V → Set Y) (K : V → Set Z)

def Compatible (E : Set Y) (f : C(E,Z)) : Prop :=
  ∀ (y : E) v,y.val∈D v → f y∈K v

structure Extension (E : Set Y) (f : C(E,Z)) where
  domain : Set Y
  closed : IsClosed domain
  contains : E ⊆ domain
  map : C(domain,Z)
  agrees : ∀ y : E,map ⟨y.val,contains y.property⟩=f y
  compatible : Compatible D K domain map

variable (hD : ∀ v,IsClosed (D v))
include hD

theorem extend_one (s : Finset V) (E : Set Y) (hE : IsClosed E) (f : C(E,Z))
    (hf : Compatible D K E f) (hT : TietzeExtension.{u,w} (joint K s))
    (hnew : ∀ y∈joint D s,∀ v,y∈D v → v∈s ∨ y∈E) :
    ∃ g : C(↥(E∪joint D s),Z),
      (∀ y : E,g ⟨y.val,Or.inl y.property⟩=f y) ∧ Compatible D K (E∪joint D s) g := by
  let B : Set (joint D s) := Subtype.val ⁻¹' E
  have hB : IsClosed B := hE.preimage continuous_subtype_val
  let b : C(B,joint K s) := {
    toFun x := ⟨f ⟨x.val.val,x.property⟩,fun v hv => hf ⟨x.val.val,x.property⟩ v (x.val.property v hv)⟩
    continuous_toFun := (f.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
  letI : NormalSpace (joint D s) := (Topology.IsClosedEmbedding.subtypeVal (joint_closed D hD s)).normalSpace
  letI := hT
  obtain ⟨q,hq⟩ := b.exists_restrict_eq hB
  let g0 : C(joint D s,Z) := ⟨fun x => (q x).val,continuous_subtype_val.comp q.continuous⟩
  have he : ∀ y (hy : y∈E) (hy' : y∈joint D s),f ⟨y,hy⟩=g0 ⟨y,hy'⟩ := by
    intro y hy hy'
    have hh := congrArg (fun k : C(B,joint K s) => (k ⟨⟨y,hy'⟩,hy⟩).val) hq
    exact hh.symm
  let g := ClosedPasting.union E (joint D s) hE (joint_closed D hD s) f g0 he
  refine ⟨g,ClosedPasting.union_left E (joint D s) hE (joint_closed D hD s) f g0 he,?_⟩
  intro y v hyv
  by_cases hyE : y.val∈E
  · have hg : g y=f ⟨y.val,hyE⟩ :=
      ClosedPasting.union_left E (joint D s) hE (joint_closed D hD s) f g0 he ⟨y.val,hyE⟩
    rw [hg]
    exact hf ⟨y.val,hyE⟩ v hyv
  · have hy : y.val∈joint D s := y.property.resolve_left hyE
    have hv : v∈s := (hnew y.val hy v hyv).resolve_right hyE
    have hg : g y=g0 ⟨y.val,hy⟩ :=
      ClosedPasting.union_right E (joint D s) hE (joint_closed D hD s) f g0 he ⟨y.val,hy⟩
    rw [hg]
    exact (q ⟨y.val,hy⟩).property v hv

/-- All maps on pairwise and higher overlaps are chosen simultaneously and
remain compatible with the original prescribed map on its entire domain. -/
theorem extend_overlap_skeleton
    (positive : ∀ s,(joint D s).Nonempty → (joint K s).Nonempty)
    (extensors : ∀ s,2≤s.card → (joint K s).Nonempty → TietzeExtension.{u,w} (joint K s))
    (A : Set Y) (hA : IsClosed A) (f : C(A,Z)) (hf : Compatible D K A f) :
    ∃ E : Extension D K A f,∀ s,2≤s.card → joint D s ⊆ E.domain := by
  let good : Finset (Finset V) := Finset.univ.filter (fun s => 2≤s.card ∧ (joint K s).Nonempty)
  have run : ∀ todo : Finset (Finset V),todo⊆good →
      ∀ (E : Set Y) (hE : IsClosed E) (g : C(E,Z)),Compatible D K E g →
        (∀ s∈good,s∉todo → joint D s ⊆ E) →
        ∃ F : Extension D K E g,∀ s∈good,joint D s ⊆ F.domain := by
    intro todo
    refine Finset.strongInductionOn todo ?_
    intro todo ih htodo E hE g hg hpast
    by_cases hempty : todo=∅
    · refine ⟨⟨E,hE,subset_rfl,g,fun _ => rfl,hg⟩,?_⟩
      intro s hs
      exact hpast s hs (by simp [hempty])
    · obtain ⟨s,hs,hmax⟩ := todo.exists_max_image Finset.card (Finset.nonempty_iff_ne_empty.mpr hempty)
      have hsg : s∈good := htodo hs
      have hsinfo := (Finset.mem_filter.mp hsg).2
      have hnew : ∀ y∈joint D s,∀ v,y∈D v → v∈s ∨ y∈E := by
        intro y hy v hyv
        by_cases hvs : v∈s
        · exact Or.inl hvs
        · right
          have hyp : y∈joint D (insert v s) := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl|hw
            · exact hyv
            · exact hy w hw
          have hcg : insert v s∈good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hsinfo.1.trans (Finset.card_le_card (Finset.subset_insert _ _)),positive _ ⟨y,hyp⟩⟩
          have hn : insert v s∉todo := by
            intro hmem
            have hh := hmax _ hmem
            rw [Finset.card_insert_of_notMem hvs] at hh
            omega
          exact hpast _ hcg hn hyp
      obtain ⟨g1,hg1,hcompat⟩ := extend_one D K hD s E hE g hg (extensors s hsinfo.1 hsinfo.2) hnew
      have hsmaller : todo.erase s ⊂ todo := Finset.erase_ssubset hs
      have hgood : todo.erase s ⊆ good := (Finset.erase_subset _ _).trans htodo
      have hpast1 : ∀ t∈good,t∉todo.erase s → joint D t ⊆ E∪joint D s := by
        intro t ht hn y hy
        by_cases he : t=s
        · subst t;exact Or.inr hy
        · exact Or.inl (hpast t ht (fun hmem => hn (Finset.mem_erase.mpr ⟨he,hmem⟩)) hy)
      obtain ⟨F,hF⟩ := ih _ hsmaller hgood (E∪joint D s) (hE.union (joint_closed D hD s)) g1 hcompat hpast1
      let G : Extension D K E g := {
        domain := F.domain
        closed := F.closed
        contains := subset_union_left.trans F.contains
        map := F.map
        agrees := fun y => (F.agrees ⟨y.val,Or.inl y.property⟩).trans (hg1 y)
        compatible := F.compatible }
      exact ⟨G,hF⟩
  obtain ⟨E,hE⟩ := run good subset_rfl A hA f hf (fun _ hs hn => (hn hs).elim)
  refine ⟨E,?_⟩
  intro s hs y hy
  have hsg : s∈good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,positive s ⟨y,hy⟩⟩
  exact hE s hsg hy

end RauzyN4.ClosedCarrier
