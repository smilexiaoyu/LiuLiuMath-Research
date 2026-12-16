import RauzyN4.R148AlternatingMirroredMeshes
import RauzyN4.R148StandardSphereHemispheres
import RauzyN4.R148CrosscutBoundaryExtension
import RauzyN4.Goals

/-!
The standard hemispheres are constructed in the separate Euclidean
module.  No hemisphere chart or sphere homeomorphism is a caller input.

An actual Cell and its reverse have complementary closed sides, with the
WHOLE original circle as intersection.  The two actual closed-domain
homeomorphisms extend the SAME complete boundary homeomorphism into the
SAME genuine planar reference Cell.  They are then composed with ONE
planar closed-disk homeomorphism.  Both directions of the cross-piece
equality are proved before compact-union pasting.

The resulting theorem concerns the complete original relative boundary.
It does not assert the individual root-disk, ambient tameness, local
one-connectedness, or three-ball conclusions.
-/

noncomputable section
open Set Filter Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148BoundarySphereGluing
open R148FiniteJordanProtection R148FiniteMirroredCellCovers
open R148AlternatingMirroredMeshes R148StandardSphereHemispheres

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000

/-- Purely the original Cell closure fields: no recognition theorem is
used to cover the complete BoundarySpace by the two closed sides. -/
theorem complementary_closed_union (P : Cell) :
    P.closed ∪ (R148CellBridges.reverse P).closed = univ := by
  have hP : P.closed = P.outsideᶜ := P.inside_closure
  have hR : (R148CellBridges.reverse P).closed = P.insideᶜ :=
    P.outside_closure
  rw [hP,hR]
  ext x
  constructor
  · intro _
    exact mem_univ x
  · intro _
    by_cases hi : x ∈ P.inside
    · exact Or.inl (fun ho => disjoint_left.mp P.sides_disjoint hi ho)
    · exact Or.inr hi

/-- The two closed sides meet in the ENTIRE original boundary circle. -/
theorem complementary_closed_inter (P : Cell) :
    P.closed ∩ (R148CellBridges.reverse P).closed = range P.circle := by
  have hP : P.closed = P.outsideᶜ := P.inside_closure
  have hR : (R148CellBridges.reverse P).closed = P.insideᶜ :=
    P.outside_closure
  rw [hP,hR]
  ext x
  constructor
  · rintro ⟨ho,hi⟩
    by_contra hc
    have hs : x ∈ P.inside ∪ P.outside := by
      rw [P.sides_cover]
      exact hc
    exact hs.elim hi ho
  · intro hc
    have hs : x ∉ P.inside ∪ P.outside := by
      rw [P.sides_cover]
      exact fun hc' => hc' hc
    exact ⟨fun ho => hs (Or.inr ho),fun hi => hs (Or.inl hi)⟩

/-- A sphere homeomorphism is constructed from ANY original Cell.  Both
closed sides, both whole-boundary extensions, and the common disk model
are constructed internally.  No caller disk or sphere map is an input. -/
theorem exists_boundary_sphere_homeomorph_of_cell (P : Cell) :
    Nonempty (BoundarySpace ≃ₜ ↥unitSphere) := by
  let R := R148CellBridges.reverse P
  let Q := unitCirclePlanarCell
  let e : ↥(range P.circle) ≃ₜ ↥Q.boundary := canonicalBoundaryHomeomorph P Q
  obtain ⟨F,hF⟩ := exists_cell_homeomorph_extending_whole_boundary P Q e
  -- Reverse retains the literal same circle.  The SAME e is used here.
  obtain ⟨G,hG⟩ := exists_cell_homeomorph_extending_whole_boundary R Q e
  let d : ↥Q.closed ≃ₜ ↥unitDisk := R148PlanarDiskModel.closedDiskHomeomorph Q
  let u : ↥P.closed ≃ₜ ↥unitDisk := F.trans d
  let v : ↥R.closed ≃ₜ ↥unitDisk := G.trans d
  let U : ↥P.closed ≃ₜ ↥upperHemisphere := u.trans upperHomeomorph
  let L : ↥R.closed ≃ₜ ↥lowerHemisphere := v.trans lowerHomeomorph
  have hub (x : ↥P.closed) :
      (u x : Plane2) ∈ Metric.sphere (0 : Plane2) 1 ↔
        (x : BoundarySpace) ∈ range P.circle := by
    exact (R148PlanarDiskModel.closedDiskHomeomorph_mem_sphere_iff Q (F x)).trans
      (homeomorph_boundary_mem_iff P Q e F hF x)
  have hcross (x : ↥P.closed) (y : ↥R.closed) :
      (x : BoundarySpace) = (y : BoundarySpace) ↔
        (U x : Space3) = (L y : Space3) := by
    change (x : BoundarySpace) = (y : BoundarySpace) ↔
      (upperHomeomorph (u x) : Space3) = (lowerHomeomorph (v y) : Space3)
    constructor
    · intro hxy
      have hxC : (x : BoundarySpace) ∈ range P.circle := by
        rw [← complementary_closed_inter P]
        exact ⟨x.property,hxy.symm ▸ y.property⟩
      let a : ↥(range P.circle) := ⟨(x : BoundarySpace),hxC⟩
      have hax : Set.inclusion (R148CellBridges.circle_subset_closed P) a = x :=
        Subtype.ext rfl
      have hay : Set.inclusion (R148CellBridges.circle_subset_closed R) a = y :=
        Subtype.ext hxy
      have hf : (F x : Schoenflies.Plane) = (e a : Schoenflies.Plane) := by
        have hh := hF a
        rw [hax] at hh
        exact hh
      have hg : (G y : Schoenflies.Plane) = (e a : Schoenflies.Plane) := by
        have hh := hG a
        rw [hay] at hh
        exact hh
      have hFG : F x = G y := Subtype.ext (hf.trans hg.symm)
      have huv : u x = v y := congrArg d hFG
      exact (upper_lower_eq_iff (u x) (v y)).mpr ⟨huv,(hub x).mpr hxC⟩
    · intro hUL
      obtain ⟨huv,huC⟩ := (upper_lower_eq_iff (u x) (v y)).mp hUL
      have hxC : (x : BoundarySpace) ∈ range P.circle := (hub x).mp huC
      let a : ↥(range P.circle) := ⟨(x : BoundarySpace),hxC⟩
      have hax : Set.inclusion (R148CellBridges.circle_subset_closed P) a = x :=
        Subtype.ext rfl
      have hFG : F x = G y := d.injective huv
      have hf : (F x : Schoenflies.Plane) = (e a : Schoenflies.Plane) := by
        have hh := hF a
        rw [hax] at hh
        exact hh
      have hGy : G (Set.inclusion (R148CellBridges.circle_subset_closed R) a) = G y := by
        apply Subtype.ext
        exact (hG a).trans (hf.symm.trans (congrArg Subtype.val hFG))
      -- This reverse implication uses the WHOLE shared boundary map and
      -- the second actual homeomorphism's injectivity, not membership alone.
      exact congrArg Subtype.val (G.injective hGy)
  obtain ⟨H,_,_⟩ := R148CrosscutBoundaryExtension.glue_compact_union_homeomorph
    P.closed R.closed upperHemisphere lowerHemisphere
    P.closed_isCompact R.closed_isCompact U L hcross
  let source : ↥(P.closed ∪ R.closed) ≃ₜ BoundarySpace :=
    (Homeomorph.setCongr (complementary_closed_union P)).trans
      (Homeomorph.Set.univ BoundarySpace)
  let target : ↥(upperHemisphere ∪ lowerHemisphere) ≃ₜ ↥unitSphere :=
    Homeomorph.setCongr upperHemisphere_union_lower
  exact ⟨source.symm.trans (H.trans target)⟩

/-- The original global path-connectedness theorem already supplies an
actual point.  The proved small-Cell theorem, applied to univ, supplies an
actual Cell without a caller existence certificate. -/
theorem actual_cell_nonempty : Nonempty Cell := by
  obtain ⟨p,_⟩ := boundarySpace_univ_isPathConnected.nonempty
  obtain ⟨P,_,_⟩ := exists_small_cell p univ (Filter.univ_mem)
  exact ⟨P⟩

/-- A chosen full relative-boundary sphere homeomorphism, constructed from
the actual geometry rather than an assumed Cell/disk/sphere witness. -/
def boundarySphereHomeomorph :
    BoundarySpace ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Classical.choice (exists_boundary_sphere_homeomorph_of_cell
    (Classical.choice actual_cell_nonempty))

/-- The requested relative-boundary target has a genuine constructed
witness, with no caller geometric input.
 -/
theorem relative_boundary_sphere : RauzyN4.Goals.RelativeBoundarySphere :=
  ⟨boundarySphereHomeomorph.symm⟩

end RauzyN4.R148BoundarySphereGluing
