import RauzyN4.R148ActualMarkedRimExtension
import RauzyN4.R148ActualStoppedBallLayer

/-! Read the exact coarse names on the finite stopped skeleton. Its
root-boundary restriction then extends through the entire exterior while
preserving every old coarse cell. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.R148ActualStoppedRimAmbient

open R148AdaptiveBlockCoordinates R148AdaptiveFrozenSequence R148AdaptiveRootPartition
open R148AdaptiveFiniteGeometry R148ActualStoppedBallLayer R148ActualMarkedRimExtension
open R148AmbientMacroCover R148AmbientMacroStages R148MacroTilingFrontier
open R148LiteralFrameRealization R148ColourThreeSourceChart BingPhysicalColouredTileTransport
open R148PhysicalAmbientModelCells R148SteppedSurfaceProjection R148AdaptivePlanarRead

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

theorem image_set_of_mem_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ e x ∈ B) : e '' A = B := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (h x).mp hx
  · intro hy
    exact ⟨e.symm y,(h _).mpr (by rwa [e.apply_symm_apply]),e.apply_symm_apply y⟩

theorem in_set {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (eq : e '' A = B) (x : X) : x ∈ A ↔ e x ∈ B := by
  rw [← eq]
  exact e.injective.mem_set_image.symm

def label (p : Reference) (D : Set E3) : Set E3 := p.A.carrier ∩ p.placement ⁻¹' D
def registeredLabel (p : Reference) (D : Set E3) : Prop := label p D = ∅ ∨ label p D ∈ p.labels

/-- The reference placement need only identify the actual complete union
of stopped walls. These two families of old labels are sets, with no
prescribed map, solid motion or continuity modulus in the input. -/
structure MarkedPatch (S : State) (c : Stops S) (p : Reference) where
  chart : p.A.carrier ≃ₜ ↥(lower c)
  value : ∀ x : p.A.carrier, (chart x).val.val = p.placement x.val
  stop_labels : ∀ i, registeredLabel p ((Subtype.val : Source → E3) '' c.cell i)
  old_labels : ∀ s : ValidAddress, registeredLabel p (S.cell s)

theorem placed_map {S : State} {c : Stops S} {p : Reference} (M : MarkedPatch S c p)
    (h : E3 → E3) (hh : IsPLHomeomorphOn h p.A.carrier p.A.carrier) (keep : ∀ L ∈ p.labels, h '' L=L) :
    ∃ u : ↥(lower c) ≃ₜ ↥(lower c),
      (∀ i (x : lower c), x.val ∈ c.cell i ↔ (u x).val ∈ c.cell i) ∧
      (∀ s : ValidAddress, ∀ x : lower c, x.val.val ∈ S.cell s ↔ (u x).val.val ∈ S.cell s) ∧
      ∀ x : p.A.carrier, (u (M.chart x)).val.val = p.placement (h x.val) := by
  let H := hh.homeomorph
  let u := (M.chart.symm.trans H).trans M.chart
  have value (x : p.A.carrier) : (u (M.chart x)).val.val = p.placement (h x.val) := by
    change (M.chart (H (M.chart.symm (M.chart x)))).val.val=_
    rw [M.chart.symm_apply_apply]
    exact M.value (H x)
  have held (D : Set E3) (reg : registeredLabel p D) (x : lower c) :
      x.val.val ∈ D ↔ (u x).val.val ∈ D := by
    obtain ⟨z,rfl⟩ := M.chart.surjective x
    rw [value,M.value]
    have same : h '' label p D = label p D := by
      rcases reg with empty | old
      · rw [empty,Set.image_empty]
      · exact keep _ old
    constructor
    · intro hz
      exact (same.subset ⟨z.val,⟨z.property,hz⟩,rfl⟩).2
    · intro hz
      obtain ⟨y,hy,ey⟩ := same.symm.subset (show h z.val ∈ label p D from ⟨hh.bijOn.mapsTo z.property,hz⟩)
      exact hh.bijOn.injOn hy.1 z.property ey ▸ hy.2
  refine ⟨u,?_,fun s x => held _ (M.old_labels s) x,value⟩
  intro i x
  simpa only [Subtype.val_injective.mem_set_image] using
    held ((Subtype.val : Source → E3) '' c.cell i) (M.stop_labels i) x

theorem extends_coarse {g : Ambient} (hg : Advances g) (g3 : FrameGeometry 3) (g4 : FrameGeometry 4)
    (S : State) (root : Root S) (c : Stops S) (h : ↥(lower c) ≃ₜ ↥(lower c))
    (coarse : ∀ s : ValidAddress, ∀ x : lower c, x.val.val ∈ S.cell s ↔ (h x).val.val ∈ S.cell s) :
    ∃ Q : E3 ≃ₜ E3, Holds S Q ∧
      (∀ x : lower c, x.val.val ∈ frontier sourceSolid → Q x.val.val = (h x).val.val) := by
  let J := mark S
  have image : S.raw '' sourceSolid = group 3 J := by
    rw [← grouped S root,S.raw.surjective.image_preimage]
  have rimImage := (S.raw.image_frontier sourceSolid).trans (congrArg frontier image)
  have rimMem (x : E3) := in_set S.raw rimImage x
  let Rr := {x : ↥(lower c) | x.val.val∈frontier sourceSolid}
  have rootNames (x : lower c) : x ∈ Rr ↔ h x ∈ Rr := by
    change x.val.val∈frontier sourceSolid ↔ (h x).val.val∈frontier sourceSolid
    rw [boundary_marks S root]
    constructor <;> rintro ⟨⟨s,hs,sx⟩,⟨t,ht,tx⟩⟩
    · exact ⟨⟨s,hs,(coarse s x).mp sx⟩,⟨t,ht,(coarse t x).mp tx⟩⟩
    · exact ⟨⟨s,hs,(coarse s x).mpr sx⟩,⟨t,ht,(coarse t x).mpr tx⟩⟩
  let w : Rr ≃ₜ Rr := h.subtype rootNames
  let D := frontier (group 3 J)
  let toRaw : Rr ≃ₜ D := {
    toFun := fun x => ⟨S.raw x.val.val.val,(rimMem _).mp x.property⟩
    invFun := fun y => by
      let x := S.raw.symm y.val
      have xr : x∈frontier sourceSolid := (rimMem x).mpr (by
        change S.raw (S.raw.symm y.val) ∈ D
        rw [S.raw.apply_symm_apply]
        exact y.property)
      let z : Source := ⟨x,source_compact.isClosed.closure_eq.subset (frontier_subset_closure xr)⟩
      exact ⟨⟨z,root_in_lower c xr⟩,xr⟩
    left_inv x := Subtype.ext (Subtype.ext (Subtype.ext (S.raw.symm_apply_apply _)))
    right_inv y := Subtype.ext (S.raw.apply_symm_apply _)
    continuous_toFun := (S.raw.continuous.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
    continuous_invFun := ((((S.raw.symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _) }
  let rawRim := (toRaw.symm.trans w).trans toRaw
  have val (x : Rr) : rawRim (toRaw x) = toRaw (w x) := by
    change toRaw (w (toRaw.symm (toRaw x)))=_
    rw [toRaw.symm_apply_apply]
  have names (y : D) : name 3 (rawRim y).val = name 3 y.val := by
    obtain ⟨x,rfl⟩ := toRaw.surjective y
    rw [val]
    ext t
    by_cases vt : ValidFacet t.1 t.2
    · exact (coarse ⟨t,vt⟩ x.val).symm
    · constructor <;> intro hit <;> exact (vt ((mem_body_iff 3 t _).mp hit).1).elim
  obtain ⟨H,pres,ev⟩ := extend_marked_rim hg g3 g4 J rawRim names
  let Q := (S.raw.trans H).trans S.raw.symm
  have pass (x : E3) : S.raw (Q x) = H (S.raw x) := S.raw.apply_symm_apply _
  refine ⟨Q,?_,?_⟩
  · intro s
    apply image_set_of_mem_iff
    intro x
    change S.raw x ∈ body 3 s.val ↔ S.raw (Q x) ∈ body 3 s.val
    rw [pass]
    exact in_set H (pres s.val) _
  · intro x hx
    let z : Rr := ⟨x,hx⟩
    have eq := ev (toRaw z)
    rw [val] at eq
    apply S.raw.injective
    exact (pass _).trans eq

end RauzyN4.R148ActualStoppedRimAmbient
