import RauzyN4.R148PlanarRestartGeometry
import RauzyN4.PlanarOriginalRegionalSupport

/-! The parent's original nine-level support in the same fixed planar
square and for all whole old edge rows contained in a restarted disk. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148PlanarRestartSupport
open PlanarMesh PlanarOriginalGlobalPatch PlanarOriginalWallLevels PlanarOriginalRegionalSupport
open PlanarOriginalFixedReference R148RegionalWallDrawing R148PlanarRestartGeometry
open R148LiteralFrameRealization BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
open BingActualInitialPLRealization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def placement (d : ℕ) (H : E3 → E3) (embed : MeshPlane → E3) (y : MeshPlane) : E3 :=
  position d (Function.invFunOn H (A d).carrier (embed y))

abbrev OldEdge (k : ℕ) (φ : MeshPlane → E3) :=
  {e : Row 1 // oldSet g k e.val ⊆ φ '' square}

def edge (k : ℕ) (φ : MeshPlane → E3) (s : OldEdge k φ) : Set MeshPlane :=
  square ∩ φ ⁻¹' oldSet g k s.val.val

theorem full_old_edge (k : ℕ) (φ : MeshPlane → E3) (s : OldEdge k φ) :
    φ '' edge k φ s = oldSet g k s.val.val := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨x,hx,eq⟩ := s.property hy
    refine ⟨x,⟨hx,?_⟩,eq⟩
    change φ x ∈ oldSet g k s.val.val
    rw [eq]
    exact hy

set_option maxRecDepth 4000 in
/-- The two support fields of the table hold on every original old
interval of the region at once. Any subsequent choice of boundary chains
restricts this same support to the selected edges. -/
theorem for_chart (d N r : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (hH : IsPLHomeomorphOn H (A d).carrier T.carrier) (c : T.C)
    (embed : MeshPlane → E3) (ep : IsPLHomeomorphOn embed square (T.X.disk c))
    (draw : E3 → MeshPlane)
    (tileIn : ∀ w : Region d (N+9+r) T H c, draw '' body w.val.val ⊆ square)
    (cell : ∀ w : Region d (N+9+r) T H c,
      embed '' (draw '' body w.val.val) = H '' (A d).closedFace (N+9+r) w.val) :
    let k := d+8+N
    let φ := placement d H embed
    ∃ support : Parent → MeshPlane → Set MeshPlane,
      (∀ w : Region d (N+9+r) T H c, ∃ p : Parent,
        draw '' body w.val.val ⊆ regionalBody g (k+9+r) square φ p ∧
        ∃ v, ∀ x ∈ draw '' body w.val.val, v ∈ support p x) ∧
      ∀ p (s : OldEdge k φ) x, x ∈ regionalBody g (k+9+r) square φ p →
        x ∈ edge k φ s → support p x ⊆ edge k φ s := by
  let k := d+8+N
  let φ := placement d H embed
  let j := N+9+r
  let pull := Function.invFunOn H (A d).carrier
  have embed_in {x : MeshPlane} (hx : x ∈ square) : embed x ∈ T.carrier :=
    subset_iUnion T.X.disk c (ep.bijOn.mapsTo hx)
  have inj : InjOn φ square := by
    intro x hx y hy eq
    have ea : pull (embed x) = pull (embed y) := (position d).injective eq
    exact ep.bijOn.injOn hx hy (hH.symm.bijOn.injOn (embed_in hx) (embed_in hy) ea)
  have actual (w : Region d j T H c) : MapsTo φ (draw '' body w.val.val) (whole g (k+9+r) w.val.val) := by
    intro y hy
    obtain ⟨x,hx,ex⟩ := (cell w).subset (mem_image_of_mem embed hy)
    have pos : pull (embed y) = x := by
      rw [←ex]
      exact hH.bijOn.invOn_invFunOn.1 ((A d).faces_in j w.val hx)
    change position d (pull (embed y)) ∈ whole g (k+9+r) w.val.val
    rw [pos,show k+9+r = d+8+j by dsimp [k,j]; omega]
    exact hx
  exact regional_parent_fields ambientInitial_advances k r square φ inj (edge k φ)
    (fun _ => inter_subset_left) (fun s => s.val.val) (full_old_edge k φ)
    (fun w : Region d j T H c => w.val.val) (fun w => draw '' body w.val.val) tileIn actual

/-- A real planar region and its support with no external planar-chart,
parent-body, old-edge row, or vertex-selection inputs. -/
theorem actual (d N r : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (hH : IsPLHomeomorphOn H (A d).carrier T.carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (c : T.C) :
    let k := d+8+N
    let j := N+9+r
    ∃ (embed : MeshPlane → E3) (draw : E3 → MeshPlane),
      IsPLHomeomorphOn embed square (T.X.disk c) ∧ embed '' frontier square = T.rim c ∧
      (⋃ w : Region d j T H c, draw '' body w.val.val) = square ∧
      (∀ w : Region d j T H c, IsPLBall 2 (draw '' body w.val.val) ∧
        frontier (draw '' body w.val.val) = draw '' (skel 2 ∩ body w.val.val) ∧
        Disjoint (interior (draw '' body w.val.val)) (draw '' (regionalPatch d j T H c).graph)) ∧
      (∀ w : Region d j T H c, embed '' (draw '' body w.val.val) = H '' (A d).closedFace j w.val) ∧
      ∃ support : Parent → MeshPlane → Set MeshPlane,
        (∀ w : Region d j T H c, ∃ p : Parent,
          draw '' body w.val.val ⊆ regionalBody g (k+9+r) square (placement d H embed) p ∧
          ∃ v, ∀ x ∈ draw '' body w.val.val, v ∈ support p x) ∧
        ∀ p (s : OldEdge k (placement d H embed)) x,
          x ∈ regionalBody g (k+9+r) square (placement d H embed) p →
          x ∈ edge k (placement d H embed) s → support p x ⊆ edge k (placement d H embed) s := by
  let j := N+9+r
  obtain ⟨embed,draw,ep,rim,_,cover,faces,_,_,cell⟩ := planar_region d j N
    (by dsimp [j]; omega) T H hH gr c
  have inside (w : Region d j T H c) : draw '' body w.val.val ⊆ square :=
    (subset_iUnion (fun v : Region d j T H c => draw '' body v.val.val) w).trans cover.subset
  exact ⟨embed,draw,ep,rim,cover,faces,cell,for_chart d N r T H hH c embed ep draw inside cell⟩

end RauzyN4.R148PlanarRestartSupport
