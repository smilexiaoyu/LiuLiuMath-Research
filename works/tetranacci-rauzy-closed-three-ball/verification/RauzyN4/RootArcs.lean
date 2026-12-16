import RauzyN4.RootArcData
import RauzyN4.Goals

/-! All 24 complete, nonpoint pair intersections of original root contacts
are genuine closed intervals, with their actual original periodic endpoints. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

def projectedTranslation (q : Z4) : R4 ≃ₜ R4 where
  toFun x := proj q+x
  invFun x := x-proj q
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := continuous_const.add continuous_id
  continuous_invFun := continuous_id.sub continuous_const

theorem rootFamily_translation {U : Finset (Fin 12)} {Q : Positions} {l : Z4}
    (hid : rootFamily U=Finset.univ.image (fun j : Fin 6 => l+Q j)) :
    rootJointSet U=projectedTranslation l '' familySet Q := by
  ext x
  constructor
  · intro hx
    refine ⟨x-proj l,?_,?_⟩
    · intro j
      have hr : l+Q j ∈ rootFamily U := by rw [hid]; exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      have hk : x-latticeVec (l+Q j) ∈ originalTile := hx (l+Q j) hr
      have hp : proj (l+Q j)=latticeVec (l+Q j) := P_eq_self (latticeVec_mem (rootFamily_a3 U _ hr))
      change (x-proj l)-proj (Q j) ∈ originalTile
      have he : x-latticeVec (l+Q j)=(x-proj l)-proj (Q j) := by rw [← hp,proj_add]; abel
      rwa [he] at hk
    · change proj l+(x-proj l)=x
      abel
  · rintro ⟨y,hy,rfl⟩ q hq
    have hqa := rootFamily_a3 U q hq
    rw [hid] at hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have hp : proj (l+Q j)=latticeVec (l+Q j) := P_eq_self (latticeVec_mem hqa)
    change proj l+y-latticeVec (l+Q j) ∈ originalTile
    rw [← hp,proj_add]
    have he : proj l+y-(proj l+proj (Q j))=y-proj (Q j) := by abel
    rw [he]
    exact hy j

theorem rootArc_set_equation (i : Fin 24) :
    rootJointSet (rootArcFamily i)=projectedTranslation (rootArcShift i) ''
      atlasSet (arcState (rootArcTarget i)) := rootFamily_translation (rootArc_position_identity i)

/-- Explicit topological object: its target is the ENTIRE original intersection. -/
def rootArcHomeomorph (i : Fin 24) :
    ReversingZipper.Interval ≃ₜ rootJointSet (rootArcFamily i) :=
  (atlasArcHomeomorph (rootArcTarget i)).trans
    (((projectedTranslation (rootArcShift i)).image (atlasSet (arcState (rootArcTarget i)))).trans
      (Homeomorph.setCongr (rootArc_set_equation i).symm))

theorem rootArcHomeomorph_endpoints (i : Fin 24) (k : Fin 2) :
    (rootArcHomeomorph i (endParam k) : R4)=periodicPoint (rootArcEndMask i k) := by
  change proj (rootArcShift i)+(atlasArcHomeomorph (rootArcTarget i) (endParam k) : R4)=_
  rw [atlasArc_endpoints,periodicPoint_as_thirdPoint,← rootArc_end_identity,
    thirdPoint_add,thirdPoint_triple]

/-- All 24 required complete root-pair arcs, not a sampled or selected subarc. -/
theorem twenty_four_root_pair_arcs : Goals.TwentyFourRootPairArcs := by
  intro U hU hcard
  have hmem : U ∈ Finset.univ.image rootArcFamily := by
    rw [rootArcFamily_range]
    exact Finset.mem_filter.mpr ⟨hU,hcard⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨rootArcHomeomorph i⟩

theorem rootPair_complete_classification {U : Finset (Fin 12)} (hU : U.card=2) :
    (rootJointSet U=∅) ∨
    (∃ x : R4,rootJointSet U={x}) ∨
    Nonempty (ReversingZipper.Interval ≃ₜ rootJointSet U) := by
  by_cases hN : (rootJointSet U).Nonempty
  · have hU0 : U.Nonempty := Finset.card_pos.mp (by omega)
    have hA := (root_joint_nonempty_iff hU0).mp hN
    by_cases hP : U ∈ pointRootFamilies
    · exact Or.inr (Or.inl (point_root_joint_singleton hP))
    · exact Or.inr (Or.inr (twenty_four_root_pair_arcs U (Finset.mem_sdiff.mpr ⟨hA,hP⟩) hU))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hN)

end RauzyN4
