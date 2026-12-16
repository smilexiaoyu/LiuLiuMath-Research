import RauzyN4.R148LiteralFrameRealization
import RauzyN4.R148AmbientMacroStages
import RauzyN4.R148MacroTilingFrontier

/-! Extend a given old-root rim homeomorphism preserving its exact old
names. The selected raw rows and the relative prescription are constructed
here; the input carries no ambient or solid extension. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualMarkedRimExtension

open R148AmbientMacroCover R148AmbientMacroStages R148MacroTilingFrontier R148LiteralFrameRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

abbrev RootAddr := R148LiteralMacroVertexOracle.Address

def mixed (J L : Set RootAddr) : Prop := (∃ a ∈ L, a ∈ J) ∧ ∃ b ∈ L, b ∉ J

theorem marked_rim (J : Set RootAddr) (x : stablePlane) : x ∈ frontier (group 3 J) ↔ mixed J (name 3 x) := by
  rw [frontier_group]
  constructor <;> rintro ⟨⟨a,ha,xa⟩,⟨b,hb,xb⟩⟩ <;> exact ⟨⟨a,xa,ha⟩,⟨b,xb,hb⟩⟩

private theorem mixed_mono {J A B : Set RootAddr} (sub : A ⊆ B) (h : mixed J A) : mixed J B := by
  obtain ⟨⟨a,ha,ad⟩,⟨b,hb,bd⟩⟩ := h
  exact ⟨⟨a,sub ha,ad⟩,⟨b,sub hb,bd⟩⟩

theorem advances_names {g : Ambient} (hg : Advances g) (x : stablePlane) : name 4 (g x)=name 3 x := by
  ext t
  change g x ∈ body 4 t ↔ x ∈ body 3 t
  rw [← hg t]
  exact g.injective.mem_set_image

private def rawRow {g : Ambient} (hg : Advances g) (d : ℕ) (i : Row d) : cell 3 d i ≃ₜ cell 4 d i := by
  let u : skeleton 3 (d+1) ≃ₜ skeleton 4 (d+1) :=
    g.subtype (fun x => by change rank (name 3 x)<d+1 ↔ rank (name 4 (g x))<d+1; rw [advances_names hg])
  exact u.subtype (fun x => by change i.val ⊆ name 3 x.val ↔ i.val ⊆ name 4 (g x.val); rw [advances_names hg])

private def liftRow (J : Set RootAddr) (d : ℕ) (i : Row d) (hi : mixed J i.val) :
    cell 3 d i → ↥(frontier (group 3 J)) := fun x =>
      ⟨x.val.val,(marked_rim J _).mpr (mixed_mono x.property hi)⟩

private def mapRow (J : Set RootAddr) (d : ℕ) (i : Row d) (hi : mixed J i.val)
    (u : ↥(frontier (group 3 J)) ≃ₜ ↥(frontier (group 3 J)))
    (keep : ∀ x, name 3 (u x).val = name 3 x.val) : cell 3 d i → cell 3 d i := by
  intro x
  let z := liftRow J d i hi x
  have names : name 3 (u z).val = name 3 x.val.val := keep z
  exact ⟨⟨(u z).val,by change rank (name 3 (u z).val)<d+1; rw [names]; exact x.val.property⟩,
    by change i.val ⊆ name 3 (u z).val; rw [names]; exact x.property⟩

private theorem liftRow_mapRow (J : Set RootAddr) (d : ℕ) (i : Row d) (hi : mixed J i.val)
    (u : ↥(frontier (group 3 J)) ≃ₜ ↥(frontier (group 3 J)))
    (keep : ∀ x, name 3 (u x).val = name 3 x.val) (x : cell 3 d i) :
    liftRow J d i hi (mapRow J d i hi u keep x) = u (liftRow J d i hi x) :=
  Subtype.ext rfl

private theorem cont_mapRow (J : Set RootAddr) (d : ℕ) (i : Row d) (hi : mixed J i.val)
    (u : ↥(frontier (group 3 J)) ≃ₜ ↥(frontier (group 3 J))) (keep : ∀ x, name 3 (u x).val=name 3 x.val) :
    Continuous (mapRow J d i hi u keep) := by
  have cont : Continuous (liftRow J d i hi) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ((continuous_subtype_val.comp (u.continuous.comp cont)).subtype_mk _).subtype_mk _

private def partialRow (J : Set RootAddr) (d : ℕ) (i : Row d) (hi : mixed J i.val)
    (u : ↥(frontier (group 3 J)) ≃ₜ ↥(frontier (group 3 J))) (keep : ∀ x, name 3 (u x).val=name 3 x.val) :
    cell 3 d i ≃ₜ cell 3 d i := by
  have back (x : ↥(frontier (group 3 J))) : name 3 (u.symm x).val=name 3 x.val := by
    simpa only [u.apply_symm_apply] using (keep (u.symm x)).symm
  refine
    { toFun := mapRow J d i hi u keep
      invFun := mapRow J d i hi u.symm back
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := cont_mapRow _ _ _ _ _ _
      continuous_invFun := cont_mapRow _ _ _ _ _ _ }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change (u.symm (liftRow J d i hi (mapRow J d i hi u keep x))).val = (liftRow J d i hi x).val
    rw [liftRow_mapRow,u.symm_apply_apply]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change (u (liftRow J d i hi (mapRow J d i hi u.symm back x))).val = (liftRow J d i hi x).val
    rw [liftRow_mapRow,u.apply_symm_apply]

theorem extend_marked_rim {g : Ambient} (hg : Advances g) (g3 : FrameGeometry 3) (g4 : FrameGeometry 4)
    (J : Set RootAddr) (u : ↥(frontier (group 3 J)) ≃ₜ ↥(frontier (group 3 J)))
    (keep : ∀ x, name 3 (u x).val=name 3 x.val) :
    ∃ H : Ambient, Preserves H ∧ ∀ x : ↥(frontier (group 3 J)), H x.val=(u x).val := by
  classical
  let D := frontier (group 3 J)
  let p : Prescription := {
    domain := D, value := fun x => if h : x ∈ D then g (u ⟨x,h⟩).val else g x,
    marked := fun _ i => mixed J i.val,
    contained := fun d i hi x => (liftRow J d i hi x).property,
    atRank := by
      intro d i x eq hx
      change mixed J i.val
      rw [← eq]
      exact (marked_rim J x).mp hx,
    map := fun d i hi => (partialRow J d i hi u keep).trans (rawRow hg d i),
    point := by
      intro d i hi x
      have hx : x.val.val ∈ D := (liftRow J d i hi x).property
      change g (u (liftRow J d i hi x)).val =
        (if h : x.val.val ∈ D then g (u ⟨x.val.val,h⟩).val else g x.val.val)
      rw [dif_pos hx]
      exact congrArg (fun y : ↥(frontier (group 3 J)) => g (u y).val) (Subtype.ext rfl) }
  obtain ⟨G,names,_,on⟩ := realize g3 g4 p
  let H := G.trans g.symm
  have same (x : stablePlane) : name 3 (H x)=name 3 x := by
    have eq := advances_names hg (H x)
    change name 4 (g (g.symm (G x))) = name 3 (H x) at eq
    rw [g.apply_symm_apply] at eq
    exact eq.symm.trans (names x)
  refine ⟨H,?_,?_⟩
  · intro s
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (same x).symm.subset hx
    · intro hy
      exact ⟨H.symm y,(same (H.symm y)).subset (by rwa [H.apply_symm_apply]),H.apply_symm_apply y⟩
  · intro x
    have eq := on x.property
    change G x.val = (if h : x.val ∈ D then g (u ⟨x.val,h⟩).val else g x.val) at eq
    rw [dif_pos x.property] at eq
    change g.symm (G x.val)=_
    rw [eq,g.symm_apply_apply]

end RauzyN4.R148ActualMarkedRimExtension
