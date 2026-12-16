import RauzyN4.R148ActualMarkedStopping
import RauzyN4.R148ActualRegisteredBodyTrace
import RauzyN4.R148AdaptiveCanonicalTransport

/-! Every stopped physical model cell has its *actual* terminal address
set. Different stopping depths are handled at a common literal level. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualStoppedHierarchy

open R148AmbientMacroCover R148AmbientMacroStages R148MacroTilingFrontier R148GlobalFacetParents
open R148LiteralMacroVertexOracle R148ActualMarkedStopping R148ActualRegisteredBodyTrace
open R148AdaptiveBlockCoordinates R148AdaptiveCanonicalTransport R148AdaptiveFrozenSequence
open R148PhysicalAmbientModelCells R148LiteralPhysicalStageTerminal R148ColourThreeSourceChart
open R148SteppedSurfaceProjection BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

abbrev RootAddr := R148LiteralMacroVertexOracle.Address
def level (g : Ambient) (k : ℕ) := (canonical g k).raw
def cellAt (g : Ambient) (k : ℕ) (s : RootAddr) : Set E3 := level g k ⁻¹' body 3 s

private theorem power_add_apply (g : Ambient) (k n : ℕ) (x : stablePlane) :
    power g (k+n) x = power g n (power g k x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih

theorem level_add (g : Ambient) (k n : ℕ) (x : E3) :
    level g (k+n) x = power g n (level g k x) := power_add_apply g k n (initialState.raw x)

theorem cell_closed (g : Ambient) (k : ℕ) (s : RootAddr) : IsClosed (cellAt g k s) :=
  (isClosed_body 3 s).preimage (level g k).continuous

theorem old_image {g : Ambient} (hg : Advances g) (k n : ℕ) (s : RootAddr) (vs : ValidFacet s.1 s.2) :
    cellAt g k s = level g (k+n) ⁻¹' body (n+3) s := by
  have h := power_bodies hg (⟨s,vs⟩ : ValidAddress) 0 n
  simp only [Nat.zero_add] at h
  ext x
  change level g k x ∈ body 3 s ↔ level g (k+n) x ∈ body (n+3) s
  rw [level_add,← h]
  exact (power g n).injective.mem_set_image.symm

theorem descendants {g : Ambient} (hg : Advances g) (k n : ℕ) (s : RootAddr) (vs : ValidFacet s.1 s.2) (x : E3) :
    x ∈ cellAt g k s ↔ ∃ t ∈ tiles s n, x ∈ cellAt g (k+n) t := by
  rw [old_image hg k n s vs]
  exact body_split s vs n 3 _

theorem first_cell (g : Ambient) : cellAt g 0 colourThree.val = sourceSolid := initial_cell_eq

theorem preliminary_eq (g : Ambient) (k n : ℕ) (t : ValidAddress) :
    preliminary g (canonical g k) n t = cellAt g (k+n) t := by
  ext x
  change power g n (level g k x) ∈ body 3 t.val ↔ level g (k+n) x ∈ body 3 t.val
  rw [level_add]

theorem trace_in_one_chart {g : Ambient} (hg : Advances g) (k n : ℕ)
    (s t : RootAddr) (vs : ValidFacet s.1 s.2) :
    cellAt g (k+n) t ∩ frontier (cellAt g k s) =
      level g (k+n) ⁻¹' (body 3 t ∩ frontier (body (n+3) s)) := by
  rw [old_image hg k n s vs,← (level g (k+n)).preimage_frontier]
  rfl

theorem actual_good_trace {g : Ambient} (hg : Advances g) (k n : ℕ) (s t : RootAddr)
    (vs : ValidFacet s.1 s.2) (good : Good s n t) :
    cellAt g (k+n) t ∩ frontier (cellAt g k s) = ∅ ∨
    (IsPathConnected (cellAt g (k+n) t ∩ frontier (cellAt g k s)) ∧
     IsPathConnected (frontier (cellAt g (k+n) t) \ (cellAt g (k+n) t ∩ frontier (cellAt g k s)))) := by
  obtain ⟨state,reg,hkind⟩ := good
  have tr := trace_in_one_chart hg k n s t vs
  let f := level g (k+n)
  rcases actual_good_contacts s t n state vs reg hkind with empty | ⟨conn,comp⟩
  · left
    rw [tr,empty,Set.preimage_empty]
  · right
    rw [tr]
    have rem : frontier (cellAt g (k+n) t) \ f ⁻¹' (body 3 t ∩ frontier (body (n+3) s)) =
        f ⁻¹' (frontier (body 3 t) \ (body 3 t ∩ frontier (body (n+3) s))) := by
      change frontier (f ⁻¹' body 3 t) \ _ = _
      rw [← f.preimage_frontier]
      rfl
    rw [rem]
    exact ⟨(f.symm.image_eq_preimage_symm _) ▸ conn.image f.symm.continuous,
      (f.symm.image_eq_preimage_symm _) ▸ comp.image f.symm.continuous⟩

def stopCell (g : Ambient) (k m : ℕ) (v : ℕ × RootAddr) : Set E3 := cellAt g (k+(m+v.1)) v.2

private theorem stop_data (root : RootAddr) (m : ℕ) (v : ↥(cut root m)) :
    4 ≤ v.val.1 ∧ v.val.1 ≤ 8 ∧ v.val.2 ∈ tiles root (m+v.val.1) ∧ First root m v.val :=
  (mem_cut_iff root m v.val.1 v.val.2).mp v.property

theorem end_group {g : Ambient} (hg : Advances g) (k m : ℕ) (root : RootAddr)
    (vr : ValidFacet root.1 root.2) (v : ↥(cut root m)) :
    stopCell g k m v.val = level g (k+(m+8)) ⁻¹' group 3 (↑(tiles v.val.2 (8-v.val.1)) : Set RootAddr) := by
  have data := stop_data root m v
  have valid := descendant_valid vr ((mem_tiles_iff _ _ _).mp data.2.2.1)
  rw [← body_group v.val.2 valid (8-v.val.1)]
  have age : k+(m+8)=k+(m+v.val.1)+(8-v.val.1) := by have le := data.2.1; omega
  rw [age]
  exact old_image hg _ _ _ valid

theorem leaf_in_root (root : RootAddr) (m : ℕ) (v : ↥(cut root m)) {t : RootAddr}
    (ht : t ∈ tiles v.val.2 (8-v.val.1)) : t ∈ tiles root (m+8) := by
  have data := stop_data root m v
  have im := (tiles_split root t (m+v.val.1) (8-v.val.1)).mpr ⟨v.val.2,data.2.2.1,ht⟩
  convert im using 2
  have le := data.2.1
  omega

theorem stops_cover {g : Ambient} (hg : Advances g) (k m : ℕ) (root : RootAddr) (vr : ValidFacet root.1 root.2) :
    cellAt g k root = ⋃ v : ↥(cut root m), stopCell g k m v.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,xt⟩ := (descendants hg k (m+8) root vr x).mp hx
    obtain ⟨v,⟨hv,down⟩,_⟩ := unique_stop root vr m t ht
    let u : ↥(cut root m) := ⟨v,hv⟩
    exact mem_iUnion.mpr ⟨u,(end_group hg k m root vr u).symm.subset ⟨t,down,xt⟩⟩
  · intro hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    obtain ⟨t,down,xt⟩ := (end_group hg k m root vr v).subset hv
    exact (descendants hg k (m+8) root vr x).mpr ⟨t,leaf_in_root root m v down,xt⟩

theorem distinct_stops_meet_frontier {g : Ambient} (hg : Advances g) (k m : ℕ)
    (root : RootAddr) (vr : ValidFacet root.1 root.2) (v w : ↥(cut root m)) (different : v ≠ w) :
    stopCell g k m v.val ∩ stopCell g k m w.val ⊆ frontier (stopCell g k m v.val) := by
  let f := level g (k+(m+8))
  intro x hx
  have xv := (end_group hg k m root vr v).subset hx.1
  obtain ⟨t,down,xt⟩ := (end_group hg k m root vr w).subset hx.2
  have outside : t ∉ tiles v.val.2 (8-v.val.1) := by
    intro tv
    have unique := unique_stop root vr m t (leaf_in_root root m w down)
    exact different (Subtype.ext (unique.unique ⟨v.property,tv⟩ ⟨w.property,down⟩))
  rw [end_group hg k m root vr v,← f.preimage_frontier,frontier_group]
  exact ⟨xv,⟨t,outside,xt⟩⟩

theorem stopped_parent_union {g : Ambient} (hg : Advances g) (k m : ℕ) (root : RootAddr)
    (vr : ValidFacet root.1 root.2) (s : RootAddr) (hs : s ∈ tiles root m) :
    cellAt g (k+m) s = ⋃ v : ↥(cut root m), ⋃ (_ : ancestor v.val.2 v.val.1 = s), stopCell g k m v.val := by
  have vs := descendant_valid vr ((mem_tiles_iff _ _ _).mp hs)
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,xt⟩ := (descendants hg (k+m) 8 s vs x).mp hx
    have all := (tiles_split root t m 8).mpr ⟨s,hs,ht⟩
    obtain ⟨v,⟨mem,down⟩,_⟩ := unique_stop root vr m t all
    let w : ↥(cut root m) := ⟨v,mem⟩
    have data := stop_data root m w
    have vv := descendant_valid vr ((mem_tiles_iff _ _ _).mp data.2.2.1)
    have parent := ancestor_of_descendant vv ((mem_tiles_iff _ _ _).mp down)
    have own : ancestor v.2 v.1 = s := by
      rw [← parent,ancestor_add,show 8-v.1+v.1=8 by have le : v.1 ≤ 8 := data.2.1; omega]
      exact ancestor_of_descendant vs ((mem_tiles_iff _ _ _).mp ht)
    have xend : x ∈ cellAt g (k+(m+8)) t := by simpa only [Nat.add_assoc] using xt
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨own,(end_group hg k m root vr w).symm.subset ⟨t,down,xend⟩⟩⟩
  · intro hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    obtain ⟨own,xv⟩ := mem_iUnion.mp hv
    have data := stop_data root m v
    have vv := descendant_valid vr ((mem_tiles_iff _ _ _).mp data.2.2.1)
    have ds : v.val.2 ∈ tiles s v.val.1 := own ▸ ((mem_tiles_iff _ _ _).mpr (ancestor_reaches v.val.2 vv v.val.1))
    apply (descendants hg (k+m) v.val.1 s vs x).mpr
    exact ⟨v.val.2,ds,by simpa only [stopCell,Nat.add_assoc] using xv⟩

end RauzyN4.R148ActualStoppedHierarchy
