import RauzyN4.TilePaths
import RauzyN4.ExclusiveObserver

/-! An empty finite boundary observer certifies that the ENTIRE original
infinite-tail cylinder lies in the relative interior of the original tile. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 3000000

def DiagonalWord (w : PairWord) : Prop := ∀ a : Bool × Bool,a ∈ w → a.1=a.2
instance diagonalWordDecidable (w : PairWord) : Decidable (DiagonalWord w) := by
  unfold DiagonalWord
  infer_instance

theorem prefixSides_eq {w : PairWord} (hw : DiagonalWord w) (d : Digits) : prefixLeft w d=prefixRight w d := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hA : a.1=a.2 := hw a (by simp)
    have hW : DiagonalWord w := fun b hb => hw b (by simp [hb])
    rw [prefixLeft,prefixRight,hA,ih hW]

theorem observer_cylinder_interior (w : PairWord) (hw : DiagonalWord w)
    (hO : observe 0 eighteenShifts w=∅) (d : Digits) :
    planeCode (prefixRight w d) ∈ interior (planeTranslate 0) := by
  apply exclusiveRegion_subset_interior
  intro hx
  obtain ⟨q,hq,hq0,hxq⟩ := (mem_otherCover_iff _).mp hx
  obtain ⟨f,_,hf⟩ := hxq
  have hK := binary_code_mem_tile (prefixRight w d)
  have hd : originalCode (prefixRight w d)-originalCode f=latticeVec q := by
    rw [hf]
    change originalCode (prefixRight w d)-(originalCode (prefixRight w d)-latticeVec q)=_
    abel
  have hC : Contact q := ⟨_,hK,originalCode f,binary_code_mem_tile f,hd⟩
  have hN := neighbor_mem_eighteen ⟨hq,hq0,hC⟩
  have hp : originalCode (prefixRight w d)-originalCode f=proj q := by
    rw [proj,P_eq_self (latticeVec_mem hq)]
    exact hd
  have h1 := actual_carry_mem hN hp
  have h2 : ∀ n,intCarry (q-0) f (prefixLeft w d) n ∈ twentyEightCarries := by
    rw [sub_zero,prefixSides_eq hw]
    exact h1
  have hs := observer_sound w 0 q eighteenShifts d d f hN h1 h2
  rw [hO] at hs
  simpa using hs

theorem observer_whole_cylinder_interior (w : PairWord) (hw : DiagonalWord w)
    (hO : observe 0 eighteenShifts w=∅) {x : R4} (hx : x ∈ affineWord w '' originalTile) :
    ∃ y : stablePlane,(y : R4)=x ∧ y ∈ interior (planeTranslate 0) := by
  obtain ⟨z,⟨d,_,rfl⟩,rfl⟩ := hx
  refine ⟨planeCode (prefixRight w d),?_,observer_cylinder_interior w hw hO d⟩
  exact (affineWord_code w d).symm

def wordShift : PairWord → Z4
  | [] => 0
  | a::w => digitVector a.2+integerM (wordShift w)

theorem affineWord_formula (w : PairWord) (x : R4) : affineWord w x=proj (wordShift w)+(H^[w.length]) x := by
  induction w with
  | nil => simp [affineWord,wordShift]
  | cons a w ih =>
    rw [affineWord,ih,wordShift,proj_add,proj_digitVector,proj_integerM,List.length_cons,
      Function.iterate_succ_apply']
    unfold digitMap
    rw [H_add]
    abel

theorem affineWord_at_depth {w : PairWord} {q : Z4} {n : ℕ} (hn : w.length=n)
    (hq : wordShift w=(integerM^[n]) q) (x : R4) : affineWord w x=(H^[n]) (proj q+x) := by
  rw [affineWord_formula,hn,hq]
  have he : proj ((integerM^[n]) q)=(H^[n]) (proj q) := by
    unfold proj
    rw [latticeVec_integerM_iterate,← H_iterate_P]
  rw [he,iterate_add]

def planeCylinder (w : PairWord) : Set stablePlane := Subtype.val ⁻¹' (affineWord w '' originalTile)

theorem planeCylinder_image (w : PairWord) : Subtype.val '' planeCylinder w=affineWord w '' originalTile := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨affineWord w y,originalTile_subset_plane (affineWord_mem hy w)⟩,⟨y,hy,rfl⟩,rfl⟩

theorem planeCylinder_pathConnected (w : PairWord) : IsPathConnected (planeCylinder w) := by
  have h := affineWord_pathConnected w
  rw [← planeCylinder_image] at h
  exact Topology.IsEmbedding.subtypeVal.isPathConnected_iff.mpr h

theorem planeCylinder_subset_interior (w : PairWord) (hw : DiagonalWord w)
    (hO : observe 0 eighteenShifts w=∅) : planeCylinder w ⊆ interior (planeTranslate 0) := by
  intro x hx
  obtain ⟨y,hy,hi⟩ := observer_whole_cylinder_interior w hw hO hx
  have hxy : y=x := Subtype.ext hy
  rwa [hxy] at hi

end RauzyN4
