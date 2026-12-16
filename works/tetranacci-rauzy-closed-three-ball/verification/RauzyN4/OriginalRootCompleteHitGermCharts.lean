import RauzyN4.OriginalRootHitMultiplicityStabilization
import RauzyN4.OriginalRootSimplyConnectedNeighborhoods

/-! Actual pointed neighborhood charts into the EXISTING complete coface
carriers. These are not plane or half-plane charts, and the normalized
point remains part of the data. No finite classification of germs follows. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.Cofaces.ExactStrata.Renormalization
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 12000000

def rootGermOpen (r : Fin 12) (n : ℕ) (x : rootContact r) : Set (rootContact r) :=
  RootCovers.openLabel r n (exactHitLabel r n x)
def rootGermEnvelope (r : Fin 12) (n : ℕ) (x : rootContact r) : Set (rootContact r) :=
  RootCovers.envelope r n (exactHitLabel r n x)

theorem rootGermOpen_isOpen (r : Fin 12) (n : ℕ) (x : rootContact r) :
    IsOpen (rootGermOpen r n x) :=
  Coface.openSet_isOpen (RootCovers.piece r n) (RootCovers.piece_closed r n) _

theorem rootGermOpen_self (r : Fin 12) (n : ℕ) (x : rootContact r) :
    x ∈ rootGermOpen r n x := exactHitLabel_open r n x

theorem rootGermOpen_subset (r : Fin 12) (n : ℕ) (x : rootContact r) :
    rootGermOpen r n x ⊆ rootGermEnvelope r n x :=
  RootCovers.open_in_envelope r n (exactHitLabel r n x)

theorem exactLabel_cells_hits (r : Fin 12) (n : ℕ) (x : rootContact r) :
    sameCells (RootCovers.cells r n (exactHitLabel r n x)) (hits r n x) := by
  apply Finset.ext
  intro c
  rw [hits_eq_original_hitSet]
  simp only [List.mem_toFinset,RootCovers.cells_mem,Finset.mem_image]
  rfl

variable {r : Fin 12} {n : ℕ} {x : rootContact r}

theorem Position.envelope_image (P : Position r n x) :
    Subtype.val '' rootGermEnvelope r n x = affineCarrier P.index n P.shift := by
  rw [rootGermEnvelope,RootCovers.envelope_image,
    carrier_same (exactLabel_cells_hits r n x),carrier_same P.binding,
    carrier_shift,image_image]
  rfl

theorem Position.affine_mem_root (P : Position r n x) (y : K P.index) :
    affineValue n P.shift y.val ∈ rootContact r := by
  have h : affineValue n P.shift y.val ∈ Subtype.val '' rootGermEnvelope r n x := by
    rw [P.envelope_image]
    exact ⟨y.val,y.property,rfl⟩
  obtain ⟨z,_,hz⟩ := h
  exact hz ▸ z.property

theorem Position.affine_mem_envelope (P : Position r n x) (y : K P.index) :
    (⟨affineValue n P.shift y.val,P.affine_mem_root y⟩ : rootContact r) ∈
      rootGermEnvelope r n x := by
  have h : affineValue n P.shift y.val ∈ Subtype.val '' rootGermEnvelope r n x := by
    rw [P.envelope_image]
    exact ⟨y.val,y.property,rfl⟩
  obtain ⟨z,hz,he⟩ := h
  have heq : z = ⟨affineValue n P.shift y.val,P.affine_mem_root y⟩ := Subtype.ext he
  exact heq ▸ hz

def Position.rowEnvelopeMap (P : Position r n x) :
    C(K P.index,rootGermEnvelope r n x) where
  toFun y := ⟨⟨affineValue n P.shift y.val,P.affine_mem_root y⟩,P.affine_mem_envelope y⟩
  continuous_toFun := (((affineValue_continuous n P.shift).comp
    continuous_subtype_val).subtype_mk _).subtype_mk _

theorem Position.rowEnvelopeMap_bijective (P : Position r n x) :
    Function.Bijective P.rowEnvelopeMap := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact affineValue_injective n P.shift (carrier_plane _ a.property)
      (carrier_plane _ b.property) (congrArg (fun z => z.val.val) h)
  · intro z
    have hz : z.val.val ∈ affineCarrier P.index n P.shift := by
      rw [← P.envelope_image]
      exact ⟨z.val,z.property,rfl⟩
    obtain ⟨a,ha,he⟩ := hz
    exact ⟨⟨a,ha⟩,Subtype.ext (Subtype.ext he)⟩

def Position.rowEnvelopeHomeomorph (P : Position r n x) :
    K P.index ≃ₜ rootGermEnvelope r n x := by
  letI : CompactSpace (K P.index) := isCompact_iff_compactSpace.mp (K_compact P.index)
  exact Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective P.rowEnvelopeMap P.rowEnvelopeMap_bijective)
    P.rowEnvelopeMap.continuous P.rowEnvelopeMap.continuous.isClosedMap

@[simp] theorem Position.rowEnvelopeHomeomorph_value (P : Position r n x) (y : K P.index) :
    (P.rowEnvelopeHomeomorph y).val.val = affineValue n P.shift y.val := rfl

theorem Position.normalizedPoint_mem (P : Position r n x) :
    inversePoint r n x-proj P.shift ∈ K P.index := by
  have hj : inversePoint r n x-proj P.shift ∈ joint (Table.row P.index).members := by
    apply joint_shift_point P.shift (Table.row P.index).members
    rw [← joint_same P.binding]
    exact (hits_exact r n x).1
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (Table.row P.index).nonempty
  exact mem_iUnion₂.mpr ⟨c,hc,hj.2 c hc⟩

def Position.normalizedPoint (P : Position r n x) : K P.index :=
  ⟨inversePoint r n x-proj P.shift,P.normalizedPoint_mem⟩

theorem Position.normalizedPoint_maps (P : Position r n x) :
    P.rowEnvelopeHomeomorph P.normalizedPoint =
      ⟨x,rootGermOpen_subset r n x (rootGermOpen_self r n x)⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  change (H^[n]) (proj P.shift+(inversePoint r n x-proj P.shift)) = x.val
  have h : proj P.shift+(inversePoint r n x-proj P.shift) = inversePoint r n x := by abel
  rw [h,inversePoint_eq]

/-- Exact affine update of the marked point under the already proved
complete-hit table step. The normalized coordinate is never forgotten. -/
theorem Position.normalizedPoint_step (P : Position r n x) :
    H (proj (stepEntry P).2.2+(advance P).normalizedPoint.val) =
      P.normalizedPoint.val := by
  change H (proj (stepEntry P).2.2+(inversePoint r (n+1) x-
    proj (nextShift P.shift+(stepEntry P).2.2))) = inversePoint r n x-proj P.shift
  rw [proj_add]
  have h : proj (stepEntry P).2.2+(inversePoint r (n+1) x-
      (proj (nextShift P.shift)+proj (stepEntry P).2.2)) =
      inversePoint r (n+1) x-proj (nextShift P.shift) := by abel
  rw [h,shifted_inverse_step,inversePoint_succ]

end RauzyN4.PunctureGeometry.CompleteHitTower
