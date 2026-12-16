import RauzyN4.OriginalOrderedMemberPunctureH0
import RauzyN4.IntrinsicRootCircles
import RauzyN4.ArcTransport

/-!
Actual whole affine-root models for the ten
no-cut member parents, and a kernel finite classification of the marked
points in the original 58 ordered plans.  Every covered marker is the
image of a genuine original perimeter vertex.  The public pointed model
retains an entire root-to-member Homeomorph and its actual subtype point.

No diagnostic JSON, caller root identity, disk map, or perimeter certificate
is an input.  The remaining parent types 32/36/37, whole-interface perimeter
traces, and finite-cover excision are outside this module.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148AffineRootMemberBoundary
open Coloured.Common Coloured.Common.Cofaces
open PunctureGeometry.CompleteHitTower.SeamOrder

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

abbrev RootMemberId := Fin 10

def memberParent : RootMemberId → OccurrenceData.ParentId :=
  ![6,10,13,19,22,25,27,30,31,34]

def memberRoot : RootMemberId → Fin 12 :=
  ![7,9,10,9,9,10,7,9,10,9]

def shift0 : Z4 := ![1,0,0,0]
def shift02 : Z4 := ![1,0,-1,0]
def shift03 : Z4 := ![1,0,0,-1]

/-- Outer branch first.  The empty word is the identity, and [0] is H. -/
def memberWord : RootMemberId → List Z4 :=
  ![[0],[0],[0],[shift0,0],[],[shift02,0],[shift03,0],
    [shift0],[shift0,shift02,0],[shift03,shift0,0]]

def affineWord : List Z4 → R4 → R4
  | [],x => x
  | l::L,x => branchAffine l (affineWord L x)

def numeratorWord : List Z4 → Z4 → Z4
  | [],n => n
  | l::L,n => (l+l+l) + integerM (numeratorWord L n)

private theorem branch_zero : branchAffine (0 : Z4) = H := by
  funext x
  simp only [branchAffine,proj_zero,zero_add]

private theorem affineWord_zero : affineWord [0] = H := by
  funext x
  exact congrFun branch_zero x

theorem affineWord_continuous (L : List Z4) : Continuous (affineWord L) := by
  induction L with
  | nil => exact continuous_id
  | cons l L ih => exact (continuous_branchAffine l).comp ih

private theorem branch_mem_plane (l : Z4) (x : R4) :
    branchAffine l x ∈ stablePlane := by
  change total (proj l + H x) = 0
  rw [total_add]
  have hP : total (proj l) = 0 := total_P _
  have hH : total (H x) = 0 := H_mem_plane x
  rw [hP,hH,zero_add]

theorem affineWord_mem_plane (L : List Z4) {x : R4} (hx : x ∈ stablePlane) :
    affineWord L x ∈ stablePlane := by
  cases L with
  | nil => exact hx
  | cons l L => exact branch_mem_plane l _

theorem affineWord_injOn (L : List Z4) : Set.InjOn (affineWord L) stablePlane := by
  induction L with
  | nil => intro x hx y hy hxy; exact hxy
  | cons l L ih =>
    intro x hx y hy hxy
    exact ih hx hy ((branchAffine_injOn l)
      (affineWord_mem_plane L hx) (affineWord_mem_plane L hy) hxy)

theorem affineWord_thirdPoint (L : List Z4) (n : Z4) :
    affineWord L (thirdPoint n) = thirdPoint (numeratorWord L n) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    change branchAffine l (affineWord L (thirdPoint n)) =
      thirdPoint ((l+l+l) + integerM (numeratorWord L n))
    rw [ih,root_branch_thirdPoint]

private theorem affineWord_cons_image (l : Z4) (L : List Z4) (A : Set R4) :
    affineWord (l::L) '' A = branchAffine l '' (affineWord L '' A) := by
  rw [Set.image_image]
  rfl

theorem rootContact_subset_plane (r : Fin 12) : rootContact r ⊆ stablePlane :=
  fun _ hx => originalTile_subset_plane hx.1

private def singleLabel : Fin 7 → Z4 :=
  ![0,shift0,shift02,shift03,shift0,shift0,shift03]

private theorem singleLabel_eq (k : Fin 7) :
    Parents.label (Parents.singleNoCutParent k) 0 = singleLabel k := by
  fin_cases k <;> decide +kernel

private theorem single_full_image (k : Fin 7) :
    Parents.K (Parents.singleNoCutParent k) =
      branchAffine (singleLabel k) '' Parents.K (Parents.singleNoCutChild k) := by
  rw [← singleLabel_eq]
  exact Parents.singleChild_image _ _
    (Parents.singleNoCut_checks k).1 (Parents.singleNoCut_checks k).2

/-- Whole-set identities, including every infinite address and finite exit. -/
theorem member_full_image (i : RootMemberId) :
    Parents.K (memberParent i) =
      affineWord (memberWord i) '' rootContact (memberRoot i) := by
  have h6 : Parents.K 6 = H '' rootContact 7 := by
    have h : Parents.K 6 = H '' coreSet 1 := Parents.directCore_image 0
    have hc : coreSet 1 = rootContact 7 := Noncut.baseCore_eq_root 1
    rwa [hc] at h
  have h10 : Parents.K 10 = H '' rootContact 9 := by
    have h : Parents.K 10 = H '' coreSet 4 := Parents.directCore_image 1
    have hc : coreSet 4 = rootContact 9 := Noncut.baseCore_eq_root 3
    rwa [hc] at h
  have h13 : Parents.K 13 = H '' rootContact 10 := by
    have h : Parents.K 13 = H '' coreSet 7 := Parents.directCore_image 2
    have hc : coreSet 7 = rootContact 10 := Noncut.baseCore_eq_root 4
    rwa [hc] at h
  have h10child : Parents.K 10 = H '' Parents.K 22 := by
    have h : Parents.K 10 = branchAffine 0 '' Parents.K 22 := single_full_image 0
    rwa [branch_zero] at h
  have h22 : Parents.K 22 = rootContact 9 := by
    have he : H '' Parents.K 22 = H '' rootContact 9 := h10child.symm.trans h10
    apply Subset.antisymm
    · intro x hx
      have hHx : H x ∈ H '' rootContact 9 := he ▸ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hxy⟩ := hHx
      have hyx : y = x := H_injective_on_plane
        (rootContact_subset_plane 9 hy) (Parents.K_plane 22 hx) hxy
      exact hyx ▸ hy
    · intro x hx
      have hHx : H x ∈ H '' Parents.K 22 := he.symm ▸ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hxy⟩ := hHx
      have hyx : y = x := H_injective_on_plane
        (Parents.K_plane 22 hy) (rootContact_subset_plane 9 hx) hxy
      exact hyx ▸ hy
  have h19 : Parents.K 19 = branchAffine shift0 '' Parents.K 10 := single_full_image 1
  have h25 : Parents.K 25 = branchAffine shift02 '' Parents.K 13 := single_full_image 2
  have h27 : Parents.K 27 = branchAffine shift03 '' Parents.K 6 := single_full_image 3
  have h30 : Parents.K 30 = branchAffine shift0 '' Parents.K 22 := single_full_image 4
  have h31 : Parents.K 31 = branchAffine shift0 '' Parents.K 25 := single_full_image 5
  have h34 : Parents.K 34 = branchAffine shift03 '' Parents.K 19 := single_full_image 6
  fin_cases i
  · change Parents.K 6 = affineWord [0] '' rootContact 7
    rw [affineWord_zero]
    exact h6
  · change Parents.K 10 = affineWord [0] '' rootContact 9
    rw [affineWord_zero]
    exact h10
  · change Parents.K 13 = affineWord [0] '' rootContact 10
    rw [affineWord_zero]
    exact h13
  · change Parents.K 19 = affineWord [shift0,0] '' rootContact 9
    rw [affineWord_cons_image,affineWord_zero,← h10]
    exact h19
  · change Parents.K 22 = affineWord [] '' rootContact 9
    simpa only [affineWord,Set.image_id'] using h22
  · change Parents.K 25 = affineWord [shift02,0] '' rootContact 10
    rw [affineWord_cons_image,affineWord_zero,← h13]
    exact h25
  · change Parents.K 27 = affineWord [shift03,0] '' rootContact 7
    rw [affineWord_cons_image,affineWord_zero,← h6]
    exact h27
  · change Parents.K 30 = affineWord [shift0] '' rootContact 9
    rw [affineWord_cons_image]
    simpa only [affineWord,Set.image_id',h22] using h30
  · change Parents.K 31 = affineWord [shift0,shift02,0] '' rootContact 10
    rw [affineWord_cons_image,affineWord_cons_image,affineWord_zero,← h13,← h25]
    exact h31
  · change Parents.K 34 = affineWord [shift03,shift0,0] '' rootContact 9
    rw [affineWord_cons_image,affineWord_cons_image,affineWord_zero,← h10,← h19]
    exact h34

theorem memberParent_mem (i : RootMemberId) :
    memberParent i ∈ Parents.noCutMemberParents := by
  fin_cases i <;> decide +kernel

theorem memberParent_exists (p : OccurrenceData.ParentId)
    (hp : p ∈ Parents.noCutMemberParents) :
    ∃ i : RootMemberId, p = memberParent i := by
  have hall : ∀ p : OccurrenceData.ParentId,
      p ∈ Parents.noCutMemberParents → ∃ i : RootMemberId, p = memberParent i := by
    decide +kernel
  exact hall p hp

/-- A genuine homeomorphism onto the whole parent, with literal affine values. -/
def rootParentHomeomorph (i : RootMemberId) :
    rootContact (memberRoot i) ≃ₜ Parents.K (memberParent i) :=
  (compactImageHomeomorph (rootContact_isCompact (memberRoot i))
    (affineWord (memberWord i)) (affineWord_continuous _)
    ((affineWord_injOn _).mono (rootContact_subset_plane _))).trans
      (Homeomorph.setCongr (member_full_image i).symm)

theorem rootParentHomeomorph_val (i : RootMemberId)
    (q : rootContact (memberRoot i)) :
    (rootParentHomeomorph i q : R4) = affineWord (memberWord i) q := rfl

/-- The actual original placement is retained, not normalized away. -/
def rootPlacedHomeomorph (i : RootMemberId) (w : Z4) :
    rootContact (memberRoot i) ≃ₜ placed (memberParent i,w) :=
  (rootParentHomeomorph i).trans
    ((vectorTranslate (proj w)).image (Parents.K (memberParent i)))

theorem rootPlacedHomeomorph_val (i : RootMemberId) (w : Z4)
    (q : rootContact (memberRoot i)) :
    (rootPlacedHomeomorph i w q : R4) = proj w + affineWord (memberWord i) q := rfl

def actualPlacedRootHomeomorph (i : RootMemberId) (c : Cell)
    (hp : c.1 = memberParent i) : rootContact (memberRoot i) ≃ₜ placed c :=
  (rootPlacedHomeomorph i c.2).trans
    (Homeomorph.setCongr (congrArg placed
      (show c = (memberParent i,c.2) from Prod.ext hp rfl)).symm)

theorem actualPlacedRootHomeomorph_val (i : RootMemberId) (c : Cell)
    (hp : c.1 = memberParent i) (q : rootContact (memberRoot i)) :
    (actualPlacedRootHomeomorph i c hp q : R4) =
      proj c.2 + affineWord (memberWord i) q := rfl

theorem exists_root_homeomorph (c : Cell) (hp : c.1 ∈ Parents.noCutMemberParents) :
    ∃ r : Fin 12, Nonempty (rootContact r ≃ₜ placed c) := by
  obtain ⟨i,hi⟩ := memberParent_exists c.1 hp
  exact ⟨memberRoot i,⟨actualPlacedRootHomeomorph i c hi⟩⟩

abbrev MarkId := Fin 17

def markMember : MarkId → RootMemberId :=
  ![0,1,2,2,3,4,4,4,4,5,5,6,6,7,7,8,9]

def markVertex : MarkId → Fin 4 :=
  ![3,0,3,0,3,2,1,3,0,3,0,3,0,2,1,3,3]

def markNumerator : MarkId → Z4 :=
  ![![-2,1,1,-2],![-1,2,-1,-1],![-2,1,1,-2],![-1,2,-1,-1],
    ![1,-2,1,-2],![0,-3,0,0],![1,-2,-2,1],![1,-2,1,-2],
    ![2,-1,-1,-1],![1,-2,-2,1],![2,-1,-1,-1],![1,-2,1,-2],
    ![2,-1,-1,-1],![0,0,-3,0],![1,1,-2,-2],![1,1,-2,-2],![1,1,-2,-2]]

/-- This finite proposition is checked directly against the actual source
plans, row.common, pointNum, and original member shifts. -/
theorem actual_normalized_marker_classification :
    ∀ D ∈ plans, ∀ a : Index D,
      (D.cell a).1 ∈ Parents.noCutMemberParents →
      ∃ m : MarkId,
        (D.cell a).1 = memberParent (markMember m) ∧
        Data.pointNum D.row.value.common - (3 : ℤ) • (D.cell a).2 = markNumerator m := by
  decide +kernel

/-- Each entry is a finite integer equality, not a geometric sample test. -/
theorem mark_numerator_identity (m : MarkId) :
    numeratorWord (memberWord (markMember m))
      (periodNumerator (perimeterMask (memberRoot (markMember m)) (markVertex m))) =
      markNumerator m := by
  fin_cases m <;> decide +kernel

private theorem rationalPoint_eq_thirdPoint (n : Z4) :
    Coloured.Kernel.rationalPoint n = thirdPoint n := by
  unfold Coloured.Kernel.rationalPoint thirdPoint
  norm_num [Coloured.Kernel.witnessDenominator]

theorem mark_affine_vertex (m : MarkId) :
    affineWord (memberWord (markMember m))
      (perimeterVertex (memberRoot (markMember m)) (markVertex m)) =
      Coloured.Kernel.rationalPoint (markNumerator m) := by
  rw [perimeterVertex,periodicPoint_as_thirdPoint,affineWord_thirdPoint,
    mark_numerator_identity,rationalPoint_eq_thirdPoint]

/-- Membership in the whole four-arc perimeter is witnessed by a genuine
complete arc endpoint, not merely by a vertex label. -/
theorem perimeterVertex_mem_full (r : Fin 12) (k : Fin 4) :
    perimeterVertex r k ∈ rootPerimeter r := by
  apply mem_iUnion.mpr
  refine ⟨k,?_⟩
  rw [← perimeter_left r k]
  exact (perimeterHomeomorph r k ReversingZipper.leftEnd).property

def placedMemberPerimeter (i : RootMemberId) (w : Z4) : Set R4 :=
  vectorTranslate (proj w) '' (affineWord (memberWord i) '' rootPerimeter (memberRoot i))

/-- The complete perimeter image, with both directions of membership. -/
theorem rootPlacedHomeomorph_mem_perimeter_iff (i : RootMemberId) (w : Z4)
    (q : rootContact (memberRoot i)) :
    (rootPlacedHomeomorph i w q : R4) ∈ placedMemberPerimeter i w ↔
      (q : R4) ∈ rootPerimeter (memberRoot i) := by
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,hy⟩
    have he : affineWord (memberWord i) z = affineWord (memberWord i) q := by
      change proj w + affineWord (memberWord i) z =
        proj w + affineWord (memberWord i) q at hy
      exact add_left_cancel hy
    have hzq : z = (q : R4) := (affineWord_injOn _)
      (rootContact_subset_plane _ (rootPerimeter_subset_root _ hz))
      (rootContact_subset_plane _ q.property) he
    exact hzq ▸ hz
  · intro hq
    exact ⟨affineWord (memberWord i) q,⟨q,hq,rfl⟩,rfl⟩

/-- Uniform actual pointed root models for precisely the 198 no-cut
occurrences.  No point, whole-set identity, or perimeter spec is supplied
by the caller.  The root point is the genuine image preimage of memberPoint. -/
theorem exists_marked_root_homeomorph
    (D : Plan) (hD : D ∈ plans) (a : Index D)
    (hp : (D.cell a).1 ∈ Parents.noCutMemberParents) :
    ∃ r : Fin 12, ∃ e : rootContact r ≃ₜ placed (D.cell a),
      ∃ q : rootContact r,
        e q = D.memberPoint hD a ∧ (q : R4) ∈ rootPerimeter r := by
  obtain ⟨m,hm,hn⟩ := actual_normalized_marker_classification D hD a hp
  let i := markMember m
  let e := actualPlacedRootHomeomorph i (D.cell a) hm
  have hper : perimeterVertex (memberRoot i) (markVertex m) ∈ rootPerimeter (memberRoot i) :=
    perimeterVertex_mem_full _ _
  let q : rootContact (memberRoot i) :=
    ⟨perimeterVertex (memberRoot i) (markVertex m),rootPerimeter_subset_root _ hper⟩
  refine ⟨memberRoot i,e,q,?_,hper⟩
  apply Subtype.ext
  change proj (D.cell a).2 +
    affineWord (memberWord (markMember m))
      (perimeterVertex (memberRoot (markMember m)) (markVertex m)) = D.marker
  rw [mark_affine_vertex]
  have ht : Coloured.Kernel.rationalPoint (markNumerator m) =
      D.marker - proj (D.cell a).2 := by
    rw [← hn]
    exact rationalPoint_difference _ _
  rw [ht]
  abel

end RauzyN4.R148AffineRootMemberBoundary
