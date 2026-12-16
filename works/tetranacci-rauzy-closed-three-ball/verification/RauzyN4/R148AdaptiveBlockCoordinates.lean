import RauzyN4.R148AmbientMacroStages
import RauzyN4.R148PhysicalExteriorCells

/-! Frozen blocks of variable lengths. A single correction at the old
frozen level can be chosen after a whole temporary refinement has been
examined. No temporary intermediate cell is required to be fixed. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148AdaptiveBlockCoordinates

open R148AmbientMacroCover R148AmbientMacroStages R148NormalizedMacroRecursion
open R148PhysicalNormalizedLimits R148PhysicalAmbientModelCells R148PhysicalExteriorCells
open BingPhysicalColouredTileTransport R148SteppedSurfaceProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

structure State where
  depth : ℕ
  raw : E3 ≃ₜ stablePlane

def State.cell (S : State) (s : ValidAddress) : Set E3 := S.raw ⁻¹' body 3 s.val

def State.stage (S : State) : E3 ≃ₜ E3 := S.raw.trans (planeChart (S.depth+3))

def initialState : State := ⟨0,(planeChart 3).symm⟩

theorem initial_stage (x : E3) : initialState.stage x = x := (planeChart 3).apply_symm_apply x

theorem stage_image (S : State) (s : ValidAddress) :
    S.stage '' S.cell s = physicalNormalized s.val 3 S.depth := by
  calc
    _ = planeChart (S.depth+3) '' (S.raw '' (S.raw ⁻¹' body 3 s.val)) :=
      (Set.image_image _ _ _).symm
    _ = _ := by rw [S.raw.surjective.image_preimage,image_body]

theorem stage_cell (S : State) (s : ValidAddress) :
    S.stage ⁻¹' physicalNormalized s.val 3 S.depth = S.cell s := by
  rw [← stage_image S s,S.stage.injective.preimage_image]

noncomputable def power (g : Ambient) : ℕ → Ambient
  | 0 => Homeomorph.refl _
  | n+1 => (power g n).trans g

theorem power_bodies {g : Ambient} (hg : Advances g) (s : ValidAddress) (k r : ℕ) :
    power g r '' body (k+3) s.val = body (k+r+3) s.val := by
  induction r with
  | zero => simp [power]
  | succ r ih =>
    calc
      _ = g '' (power g r '' body (k+3) s.val) := (Set.image_image _ _ _).symm
      _ = body (k+r+4) s.val := by rw [ih,advance_deeper hg s.val s.property (k+r)]
      _ = _ := by rw [show k+r+4=k+(r+1)+3 by omega]

def preliminary (g : Ambient) (S : State) (r : ℕ) (s : ValidAddress) : Set E3 :=
  (S.raw.trans (power g r)) ⁻¹' body 3 s.val

/-- Source sets are preserved setwise, allowing arbitrary ordinary
reparametrization within each previously frozen cell. -/
def Holds (S : State) (e : E3 ≃ₜ E3) : Prop := ∀ s : ValidAddress, e '' S.cell s = S.cell s

structure Step (S : State) where
  length : ℕ
  positive : 0 < length
  edit : E3 ≃ₜ E3
  holds : Holds S edit

def next (g : Ambient) (S : State) (b : Step S) : State :=
  ⟨S.depth+b.length,(b.edit.symm.trans S.raw).trans (power g b.length)⟩

theorem next_cell (g : Ambient) (S : State) (b : Step S) (s : ValidAddress) :
    (next g S b).cell s = b.edit '' preliminary g S b.length s := by
  ext x
  constructor
  · intro hx
    exact ⟨b.edit.symm x,hx,b.edit.apply_symm_apply x⟩
  · rintro ⟨x,hx,rfl⟩
    change power g b.length (S.raw (b.edit.symm (b.edit x))) ∈ body 3 s.val
    rw [b.edit.symm_apply_apply]
    exact hx

private theorem cell_change (S : State) (b : Step S) (s : ValidAddress) (x : E3) :
    b.edit x ∈ S.cell s ↔ x ∈ S.cell s := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := (b.holds s).symm.subset hx
    exact b.edit.injective eq ▸ hy
  · intro hx
    exact (b.holds s).subset ⟨x,hx,rfl⟩

theorem holds_deeper (S : State) (b : Step S) (s : ValidAddress) (k : ℕ) (x : E3) :
    S.raw (b.edit x) ∈ body (k+3) s.val ↔ S.raw x ∈ body (k+3) s.val := by
  rw [body_split s.val s.property k 3,body_split s.val s.property k 3]
  constructor <;> rintro ⟨t,ht,hm⟩
  · have hv := descendant_valid s.property ((R148LiteralMacroVertexOracle.mem_tiles_iff _ _ _).mp ht)
    exact ⟨t,ht,(cell_change S b ⟨t,hv⟩ x).mp hm⟩
  · have hv := descendant_valid s.property ((R148LiteralMacroVertexOracle.mem_tiles_iff _ _ _).mp ht)
    exact ⟨t,ht,(cell_change S b ⟨t,hv⟩ x).mpr hm⟩

/-- Existing raw images of any whole old ancestor are carried through the
new block even when its surface and volume changes moved temporary cells. -/
theorem advance_raw_image {g : Ambient} (hg : Advances g) (S : State) (b : Step S)
    (s : ValidAddress) (k : ℕ) {C : Set E3} (old : S.raw '' C = body (k+3) s.val) :
    (next g S b).raw '' C = body (k+b.length+3) s.val := by
  have same (x : E3) : x ∈ C ↔ S.raw x ∈ body (k+3) s.val := by
    rw [← old]
    exact S.raw.injective.mem_set_image.symm
  have keep : b.edit.symm '' C = C := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      apply (same _).mpr
      apply (holds_deeper S b s k (b.edit.symm y)).mp
      simpa only [b.edit.apply_symm_apply] using (same y).mp hy
    · intro hx
      exact ⟨b.edit x,(same _).mpr ((holds_deeper S b s k x).mpr ((same x).mp hx)),b.edit.symm_apply_apply x⟩
  calc
    _ = power g b.length '' (S.raw '' (b.edit.symm '' C)) := by
      simp only [Set.image_image] <;> rfl
    _ = _ := by rw [keep,old,power_bodies hg]

/-- A source address at a terminal frozen level belongs to precisely its
whole current parent in the finite set-theoretic refinement sense. -/
theorem preliminary_inside (g : Ambient) (hg : Advances g) (S : State)
    (s : ValidAddress) (r : ℕ) (x : E3) :
    x ∈ S.cell s ↔ ∃ t : ValidAddress, t.val ∈ R148LiteralMacroVertexOracle.tiles s.val r ∧
      x ∈ preliminary g S r t := by
  have im := power_bodies hg s 0 r
  simp only [Nat.zero_add] at im
  have eq : x ∈ S.cell s ↔ power g r (S.raw x) ∈ body (r+3) s.val := by
    rw [← im]
    exact (power g r).injective.mem_set_image.symm
  rw [eq,body_split s.val s.property r 3]
  constructor
  · rintro ⟨t,ht,hx⟩
    exact ⟨⟨t,descendant_valid s.property ((R148LiteralMacroVertexOracle.mem_tiles_iff _ _ _).mp ht)⟩,ht,hx⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨t.val,ht,hx⟩

end RauzyN4.R148AdaptiveBlockCoordinates
