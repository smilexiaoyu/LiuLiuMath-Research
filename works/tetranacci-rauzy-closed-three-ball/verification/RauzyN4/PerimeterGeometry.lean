import RauzyN4.PerimeterData

/-! Twelve actual root-perimeter circles made from the complete original arcs.
These circles are not yet assumed to be the intrinsic boundaries of disks. -/
noncomputable section
open Set Topology
namespace RauzyN4
open ReversingZipper
set_option maxHeartbeats 4000000

def orientationHomeomorph (b : Bool) : Interval ≃ₜ Interval where
  toFun t := if b then flip t else t
  invFun t := if b then flip t else t
  left_inv t := by cases b <;> simp
  right_inv t := by cases b <;> simp
  continuous_toFun := by cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]; exacts [continuous_id,continuous_flip]
  continuous_invFun := by cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]; exacts [continuous_id,continuous_flip]

theorem orientation_endpoint (b : Bool) (p : Fin 2) :
    orientationHomeomorph b (endParam p)=endParam (endpointSwitch b p) := by
  cases b <;> fin_cases p <;> simp [orientationHomeomorph,endpointSwitch,endParam]

def perimeterPiece (r : Fin 12) (k : Fin 4) : Set R4 := rootJointSet (rootArcFamily (perimeterArc r k))
def perimeterVertex (r : Fin 12) (k : Fin 4) : R4 := periodicPoint (perimeterMask r k)
def perimeterHomeomorph (r : Fin 12) (k : Fin 4) : Interval ≃ₜ perimeterPiece r k :=
  (orientationHomeomorph (perimeterReverse r k)).trans (rootArcHomeomorph (perimeterArc r k))

theorem perimeter_left (r : Fin 12) (k : Fin 4) :
    (perimeterHomeomorph r k leftEnd : R4)=perimeterVertex r k := by
  change (rootArcHomeomorph (perimeterArc r k)
    (orientationHomeomorph (perimeterReverse r k) (endParam 0)) : R4)=_
  rw [orientation_endpoint,rootArcHomeomorph_endpoints,perimeter_start_binding]
  rfl

theorem perimeter_right (r : Fin 12) (k : Fin 4) :
    (perimeterHomeomorph r k rightEnd : R4)=perimeterVertex r (FourArcCircle.next k) := by
  change (rootArcHomeomorph (perimeterArc r k)
    (orientationHomeomorph (perimeterReverse r k) (endParam 1)) : R4)=_
  rw [orientation_endpoint,rootArcHomeomorph_endpoints,perimeter_end_binding]
  rfl

theorem rootJointSet_inter (U V : Finset (Fin 12)) : rootJointSet U ∩ rootJointSet V=rootJointSet (U ∪ V) := by
  ext x
  simp only [rootJointSet,jointSet,rootFamily,Finset.image_union,Set.mem_inter_iff,Set.mem_setOf_eq,
    Finset.mem_insert,Finset.mem_union,forall_eq_or_imp]
  constructor
  · rintro ⟨⟨h0,hU⟩,_,hV⟩
    refine ⟨h0,?_⟩
    intro a ha
    exact ha.elim (hU a) (hV a)
  · rintro ⟨h0,h⟩
    exact ⟨⟨h0,fun a ha => h a (Or.inl ha)⟩,h0,fun a ha => h a (Or.inr ha)⟩

theorem perimeter_join_member (r : Fin 12) (k : Fin 4) :
    perimeterVertex r (FourArcCircle.next k) ∈ perimeterPiece r k ∩ perimeterPiece r (FourArcCircle.next k) := by
  refine ⟨?_,?_⟩
  · rw [← perimeter_right r k]
    exact (perimeterHomeomorph r k rightEnd).property
  · rw [← perimeter_left r (FourArcCircle.next k)]
    exact (perimeterHomeomorph r (FourArcCircle.next k) leftEnd).property

theorem perimeter_adjacent (r : Fin 12) (k : Fin 4) :
    perimeterPiece r k ∩ perimeterPiece r (FourArcCircle.next k)={perimeterVertex r (FourArcCircle.next k)} := by
  have hu := perimeter_adjacent_union r k
  have hsub : (perimeterPiece r k ∩ perimeterPiece r (FourArcCircle.next k)).Subsingleton := by
    change (rootJointSet _ ∩ rootJointSet _).Subsingleton
    rw [rootJointSet_inter]
    exact large_root_joint_subsingleton hu.1 (by rw [hu.2])
  ext x
  constructor
  · intro hx
    exact hsub hx (perimeter_join_member r k)
  · rintro rfl
    exact perimeter_join_member r k

theorem perimeter_nonadjacent (r : Fin 12) (k j : Fin 4) (hk : k ≠ j)
    (hn : j ≠ FourArcCircle.next k) (hp : k ≠ FourArcCircle.next j) :
    Disjoint (perimeterPiece r k) (perimeterPiece r j) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  change rootJointSet _ ∩ rootJointSet _=∅
  rw [rootJointSet_inter]
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hN
  have hu : (rootArcFamily (perimeterArc r k) ∪ rootArcFamily (perimeterArc r j)).Nonempty :=
    ⟨r,Finset.mem_union_left _ (perimeter_contains_root r k)⟩
  have ha := (root_joint_nonempty_iff hu).mp hN
  exact perimeter_opposite_union r k j hk hn hp ha

def perimeterCurve (r : Fin 12) (k : Fin 4) : C(Interval,R4) :=
  ⟨fun t => (perimeterHomeomorph r k t : R4),
    continuous_subtype_val.comp (perimeterHomeomorph r k).continuous⟩

theorem perimeterCurve_range (r : Fin 12) (k : Fin 4) : Set.range (perimeterCurve r k)=perimeterPiece r k := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact (perimeterHomeomorph r k t).property
  · intro hx
    obtain ⟨t,ht⟩ := (perimeterHomeomorph r k).surjective ⟨x,hx⟩
    exact ⟨t,congrArg Subtype.val ht⟩

def perimeterCircleData (r : Fin 12) : FourArcCircle.Data R4 where
  arc := perimeterCurve r
  seam k := (perimeter_right r k).trans (perimeter_left r (FourArcCircle.next k)).symm
  separate i j t u ht hu he := by
    have hinj (k : Fin 4) : Function.Injective (perimeterCurve r k) := by
      intro t u h
      exact (perimeterHomeomorph r k).injective (Subtype.ext h)
    have hm : (perimeterCurve r i t) ∈ perimeterPiece r i ∩ perimeterPiece r j :=
      ⟨(perimeterHomeomorph r i t).property,he ▸ (perimeterHomeomorph r j u).property⟩
    by_cases hij : i=j
    · subst j
      exact ⟨rfl,hinj i he⟩
    · by_cases hn : j=FourArcCircle.next i
      · rw [hn,perimeter_adjacent] at hm
        have hx : perimeterCurve r i t=perimeterCurve r i rightEnd :=
          (Set.mem_singleton_iff.mp hm).trans (perimeter_right r i).symm
        exact (ht (hinj i hx)).elim
      · by_cases hp : i=FourArcCircle.next j
        · have hmr : perimeterCurve r j u ∈ perimeterPiece r j ∩ perimeterPiece r i := by
            rw [← he,inter_comm]
            exact hm
          rw [hp,perimeter_adjacent] at hmr
          have hx : perimeterCurve r j u=perimeterCurve r j rightEnd :=
            (Set.mem_singleton_iff.mp hmr).trans (perimeter_right r j).symm
          exact (hu (hinj j hx)).elim
        · exact (Set.disjoint_left.mp (perimeter_nonadjacent r i j hij hn hp) hm.1 hm.2).elim

def rootPerimeter (r : Fin 12) : Set R4 := ⋃ k : Fin 4,perimeterPiece r k

theorem perimeterCircleData_carrier (r : Fin 12) : FourArcCircle.carrier (perimeterCircleData r)=rootPerimeter r := by
  unfold FourArcCircle.carrier
  change (⋃ k : Fin 4,Set.range (perimeterCurve r k))=_
  simp only [perimeterCurve_range]
  rfl

/-- A concrete homeomorphism onto the complete four-arc original perimeter. -/
def rootPerimeterCircle (r : Fin 12) : Circle ≃ₜ rootPerimeter r :=
  (FourArcCircle.homeomorph (perimeterCircleData r)).trans (Homeomorph.setCongr (perimeterCircleData_carrier r))

theorem twelve_original_perimeters_are_circles : ∀ r : Fin 12,Nonempty (Circle ≃ₜ rootPerimeter r) :=
  fun r => ⟨rootPerimeterCircle r⟩

end RauzyN4
