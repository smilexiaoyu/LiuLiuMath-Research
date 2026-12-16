import RauzyN4.OriginalMarkedCarrierSeamOrder

/-! Removing the marked endpoint from an entire neighboring interface gives
an actual half-open interval. Triple intersections disappear after puncture.
This identifies proper-overlap geometry, not the topology of each member. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

def intervalWithoutLeft : ↥(Ioc (0:ℝ) 1) ≃ₜ
    ↥({VariableZipper.endParam 0}ᶜ : Set ReversingZipper.Interval) where
  toFun t := ⟨⟨t.val,le_of_lt t.property.1,t.property.2⟩,by
    intro h
    have he := congrArg Subtype.val h
    exact (ne_of_gt t.property.1) he⟩
  invFun t := ⟨t.val.val,by
    have hn : t.val.val ≠ 0 := by
      intro he
      exact t.property (Subtype.ext he)
    exact ⟨lt_of_le_of_ne t.val.property.1 (Ne.symm hn),t.val.property.2⟩⟩
  left_inv t := rfl
  right_inv t := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def punctureFlatten (S : Set R4) (q : S) :
    ↥({q}ᶜ : Set S) ≃ₜ ↥(S \ {q.val}) where
  toFun t := ⟨t.val.val,t.val.property,by
    intro he
    exact t.property (Subtype.ext he)⟩
  invFun t := ⟨⟨t.val,t.property.1⟩,by
    intro he
    exact t.property.2 (congrArg Subtype.val he)⟩
  left_inv t := rfl
  right_inv t := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable (D : Plan) (hd : D.Checks)
include hd

theorem Plan.adjacent_arc_left_endpoint (a b : Index D)
    (hne : a ≠ b) (ha : D.adjacent a b) :
    ∃ e : ReversingZipper.Interval ≃ₜ ↥(placed (D.cell a) ∩ placed (D.cell b)),
      (e (VariableZipper.endParam 0) : R4) = D.marker := by
  obtain ⟨k,e,he⟩ := D.adjacent_marked_arc hd a b hne ha
  fin_cases k
  · exact ⟨e,he⟩
  · refine ⟨(orientationHomeomorph true).trans e,?_⟩
    change (e (orientationHomeomorph true (VariableZipper.endParam 0)) : R4) = _
    have ht : orientationHomeomorph true (VariableZipper.endParam 0) =
        VariableZipper.endParam 1 := by
      apply Subtype.ext
      norm_num [orientationHomeomorph,ReversingZipper.flip,VariableZipper.endParam,ReversingZipper.leftEnd,ReversingZipper.rightEnd]
    rw [ht]
    exact he

theorem Plan.adjacent_punctured_arc (a b : Index D)
    (hne : a ≠ b) (ha : D.adjacent a b) :
    Nonempty (↥(Ioc (0:ℝ) 1) ≃ₜ
      ↥((placed (D.cell a) ∩ placed (D.cell b)) \ {D.marker})) := by
  obtain ⟨e,he⟩ := D.adjacent_arc_left_endpoint hd a b hne ha
  let q := e (VariableZipper.endParam 0)
  let E : ↥({VariableZipper.endParam 0}ᶜ : Set ReversingZipper.Interval) ≃ₜ
      ↥({q}ᶜ : Set ↥(placed (D.cell a) ∩ placed (D.cell b))) :=
    e.subtype (fun t => by
      change t ≠ VariableZipper.endParam 0 ↔ e t ≠ e (VariableZipper.endParam 0)
      exact e.injective.ne_iff.symm)
  exact ⟨intervalWithoutLeft.trans (E.trans ((punctureFlatten _ q).trans
    (Homeomorph.setCongr (by rw [show q.val = D.marker from he]))))⟩

theorem Plan.three_adjacent_length (a b c : Index D)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ab : D.adjacent a b) (bc : D.adjacent b c) (ac : D.adjacent a c) :
    D.ordered.length = 3 := by
  have hn := hd.2.2.1
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  unfold Plan.adjacent at ab bc ac
  omega

theorem Plan.triple_intersection (a b c : Index D)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (placed (D.cell a) ∩ placed (D.cell b)) ∩ placed (D.cell c) = {D.marker} := by
  apply Set.Subset.antisymm
  · intro y hy
    by_cases ab : D.adjacent a b
    · by_cases bc : D.adjacent b c
      · by_cases ac : D.adjacent a c
        · have hn := D.three_adjacent_length hd a b c hab hbc hac ab bc ac
          have cover (k : Index D) : k = a ∨ k = b ∨ k = c := by
            have ha := a.isLt
            have hb := b.isLt
            have hc := c.isLt
            have hk := k.isLt
            have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
            have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
            have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
            have he : k.val = a.val ∨ k.val = b.val ∨ k.val = c.val := by omega
            exact he.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext)
          have hj : y ∈ joint D.row.value.members := by
            refine ⟨placed_plane _ hy.1.1,?_⟩
            intro d hdm
            have hdo := (same_mem hd.2.1 d).mpr hdm
            obtain ⟨k,hk⟩ := List.mem_iff_get.mp hdo
            have hk' : D.cell k = d := hk
            rw [← hk']
            rcases cover k with rfl | rfl | rfl
            · exact hy.1.1
            · exact hy.1.2
            · exact hy.2
          rw [D.row.value.full_joint,contact_singleton hd.2.2.2.1] at hj
          exact hj
        · have he : y ∈ placed (D.cell a) ∩ placed (D.cell c) := ⟨hy.1.1,hy.2⟩
          rwa [D.nonadjacent_intersection hd a c hac ac] at he
      · have he : y ∈ placed (D.cell b) ∩ placed (D.cell c) := ⟨hy.1.2,hy.2⟩
        rwa [D.nonadjacent_intersection hd b c hbc bc] at he
    · have he := hy.1
      rwa [D.nonadjacent_intersection hd a b hab ab] at he
  · rintro y rfl
    have hm := D.marker_in_joint hd
    exact ⟨⟨hm.2 _ (D.cell_mem hd a),hm.2 _ (D.cell_mem hd b)⟩,
      hm.2 _ (D.cell_mem hd c)⟩

def Plan.puncturedPiece (a : Index D) : Set R4 := placed (D.cell a) \ {D.marker}

theorem Plan.puncturedPiece_nonempty (a : Index D) : (D.puncturedPiece a).Nonempty := by
  obtain ⟨y,hy,hn⟩ := placed_exists_away (D.cell a) D.marker
  exact ⟨y,hy,hn⟩

theorem Plan.punctured_pair_eq (a b : Index D) :
    D.puncturedPiece a ∩ D.puncturedPiece b =
      (placed (D.cell a) ∩ placed (D.cell b)) \ {D.marker} := by
  ext y
  simp only [Plan.puncturedPiece,mem_inter_iff,mem_sdiff,mem_singleton_iff]
  tauto

theorem Plan.punctured_triple_empty (a b c : Index D)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (D.puncturedPiece a ∩ D.puncturedPiece b) ∩ D.puncturedPiece c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hm : y ∈ (placed (D.cell a) ∩ placed (D.cell b)) ∩ placed (D.cell c) :=
    ⟨⟨hy.1.1.1,hy.1.2.1⟩,hy.2.1⟩
  rw [D.triple_intersection hd a b c hab hbc hac] at hm
  exact hy.2.2 hm

theorem Plan.punctured_pair_nonempty_iff (a b : Index D) (hab : a ≠ b) :
    (D.puncturedPiece a ∩ D.puncturedPiece b).Nonempty ↔ D.adjacent a b := by
  rw [D.punctured_pair_eq hd]
  constructor
  · intro h
    by_contra hn
    rw [D.nonadjacent_intersection hd a b hab hn,sdiff_self] at h
    exact Set.not_nonempty_empty h
  · intro h
    obtain ⟨e⟩ := D.adjacent_punctured_arc hd a b hab h
    exact ⟨e ⟨1,by norm_num⟩,(e ⟨1,by norm_num⟩).property⟩

theorem Plan.punctured_pair_contractible (a b : Index D)
    (hab : a ≠ b) (ha : D.adjacent a b) :
    ContractibleSpace ↥(D.puncturedPiece a ∩ D.puncturedPiece b) := by
  rw [D.punctured_pair_eq hd]
  obtain ⟨e⟩ := D.adjacent_punctured_arc hd a b hab ha
  letI : ContractibleSpace ↥(Ioc (0:ℝ) 1) :=
    (convex_Ioc (𝕜 := ℝ) 0 1).contractibleSpace ⟨1,by norm_num⟩
  exact e.symm.contractibleSpace

theorem Plan.punctured_cover :
    (⋃ a : Index D, D.puncturedPiece a) = carrier D.row.value.members \ {D.marker} := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,hy⟩ := mem_iUnion.mp hy
    exact ⟨mem_iUnion₂.mpr ⟨D.cell a,D.cell_mem hd a,hy.1⟩,hy.2⟩
  · intro hy
    obtain ⟨c,hc,hyc⟩ := mem_iUnion₂.mp hy.1
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp ((same_mem hd.2.1 c).mpr hc)
    apply mem_iUnion.mpr
    refine ⟨a,?_,hy.2⟩
    have he : D.cell a = c := ha
    rwa [he]

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
