import RauzyN4.R148ActualRecursivePortRootIdentifications
import RauzyN4.R148ActualRecursiveOpenPortGeometry
import RauzyN4.R148OriginalRootCellDisks
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyFinite

/-!
UNVERIFIED_BY_NATIVE_WORKER

Local path control on the literal recursive open port RauzyN4.R148ActualRecursivePortAffine.G.  Every complete
iterated D piece is internally identified with one of the original root
closed disks.  Its restriction to RauzyN4.R148ActualRecursivePortAffine.G is relatively open in that complete
disk, because the whole carrier lies in F and RauzyN4.R148ActualRecursivePortAffine.G = F ∩ interior (A ∪ B).
The actual locally finite closed cover of RauzyN4.R148ActualRecursivePortAffine.G is then a closed quotient of
the disjoint union of those locally path-connected restrictions.

The final metric statement gives actual same-endpoint paths in RauzyN4.R148ActualRecursivePortAffine.G inside
each prescribed small ball.  It does not assert global path connectedness,
finiteness of components, fundamental-group vanishing, frontier-avoiding
disk filling, 1LC, tameness, or a three-ball conclusion.
-/

noncomputable section
open Set Filter Topology
namespace RauzyN4.R148ActualRecursiveOpenPortLocalPaths

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open R148ActualRecursivePortAffine
open R148ActualRecursivePortInvariance
open R148ActualRecursiveOpenPortGeometry

/- A locally finite closed cover has the quotient topology from the
   disjoint union of its entire member subspaces.  No intersection
   connectedness or finite-component premise is needed. -/
theorem locallyPathConnected_of_locallyFinite_closed_cover
    {X : Type*} {ι : Type*} [TopologicalSpace X]
    (C : ι → Set X) (hfinite : LocallyFinite C)
    (hclosed : ∀ i, IsClosed (C i)) (hcover : (⋃ i, C i) = univ)
    (hlocal : ∀ i, LocallyPathConnectedSpace ↥(C i)) :
    LocallyPathConnectedSpace X := by
  classical
  letI : ∀ i, LocallyPathConnectedSpace ↥(C i) := hlocal
  let f : (Σ i, ↥(C i)) → X := fun z => z.2.val
  have hfcontinuous : Continuous f :=
    continuous_sigma fun _ => continuous_subtype_val
  have hfsurjective : Function.Surjective f := by
    intro x
    have hx : x ∈ ⋃ i, C i := by rw [hcover]; exact mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  have hfclosed : IsClosedMap f := by
    intro Z hZ
    let pieces : ι → Set X :=
      fun i => (Subtype.val : ↥(C i) → X) '' ((@Sigma.mk ι (fun j : ι => ↥(C j)) i) ⁻¹' Z)
    have hpieces : ∀ i, pieces i ⊆ C i := by
      intro i x hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    have hpiecesclosed : ∀ i, IsClosed (pieces i) := by
      intro i
      exact (hclosed i).isClosedMap_subtype_val _
        (hZ.preimage continuous_sigmaMk)
    have hwhole : f '' Z = ⋃ i, pieces i := by
      ext x
      constructor
      · rintro ⟨⟨i, y⟩, hy, rfl⟩
        exact mem_iUnion.mpr ⟨i, y, hy, rfl⟩
      · intro hx
        obtain ⟨i, y, hy, hxy⟩ := mem_iUnion.mp hx
        exact ⟨⟨i, y⟩, hy, hxy⟩
    rw [hwhole]
    exact (hfinite.subset hpieces).isClosed_iUnion hpiecesclosed
  exact (hfclosed.isQuotientMap hfcontinuous hfsurjective).locallyPathConnectedSpace

abbrev ClosedDisk2 :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

theorem closedDisk2_locallyPathConnected : LocallyPathConnectedSpace ClosedDisk2 :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).locallyPathConnectedSpace

/- These are genuine whole-domain homeomorphisms, using the accepted root
   disks and the literal four root identifications.  No map is supplied by
   the caller.  The matrix family in RootIdentifications equals portPiece
   by its definition, with roots 9/10/11/10 in the original order. -/
def diskPortPieceHomeomorph (i : Fin 4) : ClosedDisk2 ≃ₜ ↥(portPiece i) :=
  (R148OriginalRootCellDisks.rootClosedDiskHomeomorph
    (R148ActualRecursivePortRootIdentifications.pieceRoot i)).trans
    (R148ActualRecursivePortRootIdentifications.wholeRootPieceHomeomorph i)

theorem g_pow_apply (j : ℕ) (x : stablePlane) :
    (g ^ j) x = (g^[j]) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
      simp only [pow_succ, Homeomorph.mul_apply, ih, Function.iterate_succ_apply]

theorem g_pow_coe (j : ℕ) : (⇑(g ^ j) : stablePlane → stablePlane) = g^[j] :=
  funext (g_pow_apply j)

def iteratedPortCarrier (a : ℕ × Fin 4) : Set stablePlane :=
  (g^[a.1]) '' portPiece a.2

def diskIteratedPortHomeomorph (a : ℕ × Fin 4) :
    ClosedDisk2 ≃ₜ ↥(iteratedPortCarrier a) :=
  (diskPortPieceHomeomorph a.2).trans
    (((g ^ a.1).image (portPiece a.2)).trans
      (Homeomorph.setCongr (by simp only [g_pow_coe, iteratedPortCarrier])))

theorem iteratedPortCarrier_subset_F (a : ℕ × Fin 4) :
    iteratedPortCarrier a ⊆ F :=
  iterate_image_subset_F_of_subset (portPiece_subset_F a.2) a.1

theorem iteratedPortCarrier_locallyPathConnected (a : ℕ × Fin 4) :
    LocallyPathConnectedSpace ↥(iteratedPortCarrier a) := by
  letI : LocallyPathConnectedSpace ClosedDisk2 := closedDisk2_locallyPathConnected
  exact (diskIteratedPortHomeomorph a).isQuotientMap.locallyPathConnectedSpace

/- This open subset of the WHOLE carrier is exactly its restriction to RauzyN4.R148ActualRecursivePortAffine.G.
   The underlying points in the following homeomorphism are unchanged. -/
def portCarrierOpenPart (a : ℕ × Fin 4) : Set ↥(iteratedPortCarrier a) :=
  Subtype.val ⁻¹' interior (A ∪ B)

theorem portCarrierOpenPart_isOpen (a : ℕ × Fin 4) :
    IsOpen (portCarrierOpenPart a) :=
  isOpen_interior.preimage continuous_subtype_val

def openPortPieceHomeomorph (a : ℕ × Fin 4) :
    ↥(openPortPieceFamily a) ≃ₜ ↥(portCarrierOpenPart a) where
  toFun x :=
    ⟨⟨((x : ↥RauzyN4.R148ActualRecursivePortAffine.G) : stablePlane), x.property⟩, (x : ↥RauzyN4.R148ActualRecursivePortAffine.G).property.2⟩
  invFun x :=
    ⟨⟨((x : ↥(iteratedPortCarrier a)) : stablePlane),
      ⟨iteratedPortCarrier_subset_F a (x : ↥(iteratedPortCarrier a)).property,
        x.property⟩⟩,
      (x : ↥(iteratedPortCarrier a)).property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

theorem openPortPieceHomeomorph_value (a : ℕ × Fin 4)
    (x : ↥(openPortPieceFamily a)) :
    (((openPortPieceHomeomorph a x : ↥(iteratedPortCarrier a)) : stablePlane)) =
      ((x : ↥RauzyN4.R148ActualRecursivePortAffine.G) : stablePlane) := rfl

theorem openPortPieceHomeomorph_symm_value (a : ℕ × Fin 4)
    (x : ↥(portCarrierOpenPart a)) :
    (((openPortPieceHomeomorph a).symm x : ↥RauzyN4.R148ActualRecursivePortAffine.G) : stablePlane) =
      ((x : ↥(iteratedPortCarrier a)) : stablePlane) := rfl

theorem open_port_piece_locallyPathConnected (a : ℕ × Fin 4) :
    LocallyPathConnectedSpace ↥(openPortPieceFamily a) := by
  letI : LocallyPathConnectedSpace ↥(iteratedPortCarrier a) :=
    iteratedPortCarrier_locallyPathConnected a
  letI : LocallyPathConnectedSpace ↥(portCarrierOpenPart a) :=
    (portCarrierOpenPart_isOpen a).locallyPathConnectedSpace
  exact (openPortPieceHomeomorph a).symm.isQuotientMap.locallyPathConnectedSpace

/-- The literal actual open port is locally path connected.  Every cover,
closedness, local-finiteness, and root-disk datum is constructed internally. -/
theorem actual_open_port_locallyPathConnected : LocallyPathConnectedSpace ↥RauzyN4.R148ActualRecursivePortAffine.G :=
  locallyPathConnected_of_locallyFinite_closed_cover openPortPieceFamily
    open_port_piece_family_locally_finite open_port_piece_family_isClosed
    open_port_piece_family_cover open_port_piece_locallyPathConnected

instance actualOpenPortLocallyPathConnected : LocallyPathConnectedSpace ↥RauzyN4.R148ActualRecursivePortAffine.G :=
  actual_open_port_locallyPathConnected

/-- One radius works for both endpoints before either endpoint is chosen.
All time values lie in the same prescribed ball about the original p. -/
theorem actual_open_port_small_paths_between (p : ↥RauzyN4.R148ActualRecursivePortAffine.G) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ↥RauzyN4.R148ActualRecursivePortAffine.G, dist x p < δ → dist y p < δ →
      ∃ γ : Path x y, ∀ t, dist (γ t) p < ε := by
  obtain ⟨V, hV, hVball⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp
    (Metric.ball_mem_nhds p hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.1.mem_nhds hV.2.1)
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy
  have hxV : x ∈ V := hδV (Metric.mem_ball.mpr hx)
  have hyV : y ∈ V := hδV (Metric.mem_ball.mpr hy)
  obtain ⟨γ, hγ⟩ := hV.2.2.joinedIn x hxV y hyV
  exact ⟨γ, fun t => Metric.mem_ball.mp (hVball (hγ t))⟩

/-- The small radius is chosen before the endpoint.  The entire actual
path stays in the requested ball in the SAME open-port subtype. -/
theorem actual_open_port_small_paths (p : ↥RauzyN4.R148ActualRecursivePortAffine.G) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥RauzyN4.R148ActualRecursivePortAffine.G, dist y p < δ →
      ∃ γ : Path p y, ∀ t, dist (γ t) p < ε := by
  obtain ⟨V, hV, hVball⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp
    (Metric.ball_mem_nhds p hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.1.mem_nhds hV.2.1)
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hyV : y ∈ V := hδV (Metric.mem_ball.mpr hy)
  obtain ⟨γ, hγ⟩ := hV.2.2.joinedIn p hV.2.1 y hyV
  exact ⟨γ, fun t => Metric.mem_ball.mp (hVball (hγ t))⟩

/-- Ambient stable-plane distances are the literal subtype distances.
The path's carrier remains in RauzyN4.R148ActualRecursivePortAffine.G, including every endpoint and time value. -/
theorem actual_open_port_small_paths_ambient (p : stablePlane) (hp : p ∈ RauzyN4.R148ActualRecursivePortAffine.G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : stablePlane, y ∈ RauzyN4.R148ActualRecursivePortAffine.G → dist y p < δ →
      ∃ γ : Path p y, ∀ t, γ t ∈ RauzyN4.R148ActualRecursivePortAffine.G ∧ dist (γ t) p < ε := by
  obtain ⟨δ, hδ, hpaths⟩ := actual_open_port_small_paths ⟨p, hp⟩ ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  obtain ⟨γ, hγ⟩ := hpaths ⟨y, hy⟩ hdist
  refine ⟨γ.map continuous_subtype_val, ?_⟩
  intro t
  exact ⟨(γ t).property, hγ t⟩

/-- The two-endpoint version also has literal ambient values and full RauzyN4.R148ActualRecursivePortAffine.G
membership at every time, with δ preceding both endpoint quantifiers. -/
theorem actual_open_port_small_paths_between_ambient (p : stablePlane) (hp : p ∈ RauzyN4.R148ActualRecursivePortAffine.G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : stablePlane,
      x ∈ RauzyN4.R148ActualRecursivePortAffine.G → y ∈ RauzyN4.R148ActualRecursivePortAffine.G → dist x p < δ → dist y p < δ →
      ∃ γ : Path x y, ∀ t, γ t ∈ RauzyN4.R148ActualRecursivePortAffine.G ∧ dist (γ t) p < ε := by
  obtain ⟨δ, hδ, hpaths⟩ := actual_open_port_small_paths_between ⟨p, hp⟩ ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy hxp hyp
  obtain ⟨γ, hγ⟩ := hpaths ⟨x, hx⟩ ⟨y, hy⟩ hxp hyp
  refine ⟨γ.map continuous_subtype_val, ?_⟩
  intro t
  exact ⟨(γ t).property, hγ t⟩

end RauzyN4.R148ActualRecursiveOpenPortLocalPaths
