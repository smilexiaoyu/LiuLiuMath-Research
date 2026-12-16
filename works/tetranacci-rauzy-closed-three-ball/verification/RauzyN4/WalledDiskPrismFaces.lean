import RauzyN4.WalledDiskPrism

/-!
Exact horizontal and old-wall traces of every band of the same actual
disk prism.  The longitudinal product is obtained by exchanging the
two actual interval coordinates, and it retains both original wall
fibers pointwise.  These identities are the concrete interfaces used
by the finite quarter-cut and its final marked regluing.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism
open RauzyN4.WalledDiskPrism

namespace RauzyN4.WalledDiskPrismFaces

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local instance : DecidableEq E3 := Classical.decEq _

theorem wall_mem_early_iff (D : WalledSurfaceCobordism.Data)
    {x : E3} (hx : x ∈ (boundaryComplex 2 D.early).space) {t : ℝ} (ht : t ∈ I) :
    D.wall (x, t) ∈ D.early.space ↔ t = 0 := by
  constructor
  · intro he
    have hy := D.wall_early.subset ⟨D.wall_product.bijOn.mapsTo ⟨hx, ht⟩, he⟩
    have hh := D.wall_product.bijOn.injOn ⟨hx, ht⟩ ⟨hy, by norm_num⟩
      (D.wall_zero _ hy).symm
    exact congrArg Prod.snd hh
  · intro ht0
    rw [ht0, D.wall_zero x hx]
    exact boundaryComplex_space_subset 2 D.early hx

theorem wall_mem_late_iff (D : WalledSurfaceCobordism.Data)
    {x : E3} (hx : x ∈ (boundaryComplex 2 D.early).space) {t : ℝ} (ht : t ∈ I) :
    D.wall (x, t) ∈ D.late.space ↔ t = 1 := by
  constructor
  · intro hl
    have hy := D.wall_late.subset ⟨D.wall_product.bijOn.mapsTo ⟨hx, ht⟩, hl⟩
    obtain ⟨y, hy, hye⟩ := D.top_wall_parameter.bijOn.surjOn hy
    have hh := D.wall_product.bijOn.injOn ⟨hx, ht⟩ ⟨hy, by norm_num⟩ hye.symm
    exact congrArg Prod.snd hh
  · intro ht1
    rw [ht1]
    exact boundaryComplex_space_subset 2 D.late (D.top_wall_parameter.bijOn.mapsTo hx)

end RauzyN4.WalledDiskPrismFaces

namespace RauzyN4.WalledDiskPrism.Data

local instance prismFacesDecidableEqE3 : DecidableEq E3 := Classical.decEq _

open WalledDiskPrismFaces

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B} (P : Data Q)

theorem cube_mem_early_iff {s t v : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hv : v ∈ I) :
    P.normalMap (squareParameter Q (s, t), v) ∈ D.early.space ↔ t = 0 := by
  constructor
  · intro hx
    have hc := (P.normal_proper ⟨(square_parameter Q).bijOn.mapsTo ⟨hs, ht⟩, hv⟩).mp
      (D.early_boundary hx)
    rcases (square_boundary_iff Q ⟨hs, ht⟩).mp hc with ⟨_, ht0 | ht1⟩ | ⟨hs0 | hs1, _⟩
    · exact ht0
    · have ht1' : t = 1 := ht1
      rw [ht1', P.cube_late hs hv] at hx
      exact (disjoint_left.mp D.disjoint_faces hx
        (P.late_subset (P.late_product.bijOn.mapsTo ⟨hs, hv⟩))).elim
    · have hs0' : s = 0 := hs0
      rw [hs0', P.cube_left ht hv] at hx
      exact (wall_mem_early_iff D (P.end0_boundary hv) ht).mp hx
    · have hs1' : s = 1 := hs1
      rw [hs1', P.cube_right ht hv] at hx
      exact (wall_mem_early_iff D (P.end1_boundary hv) ht).mp hx
  · intro ht0
    rw [ht0, P.cube_early hs hv]
    exact P.early_subset (P.early_product.bijOn.mapsTo ⟨hs, hv⟩)

theorem cube_mem_late_iff {s t v : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hv : v ∈ I) :
    P.normalMap (squareParameter Q (s, t), v) ∈ D.late.space ↔ t = 1 := by
  constructor
  · intro hx
    have hc := (P.normal_proper ⟨(square_parameter Q).bijOn.mapsTo ⟨hs, ht⟩, hv⟩).mp
      (D.late_boundary hx)
    rcases (square_boundary_iff Q ⟨hs, ht⟩).mp hc with ⟨_, ht0 | ht1⟩ | ⟨hs0 | hs1, _⟩
    · have ht0' : t = 0 := ht0
      rw [ht0', P.cube_early hs hv] at hx
      exact (disjoint_left.mp D.disjoint_faces
        (P.early_subset (P.early_product.bijOn.mapsTo ⟨hs, hv⟩)) hx).elim
    · exact ht1
    · have hs0' : s = 0 := hs0
      rw [hs0', P.cube_left ht hv] at hx
      exact (wall_mem_late_iff D (P.end0_boundary hv) ht).mp hx
    · have hs1' : s = 1 := hs1
      rw [hs1', P.cube_right ht hv] at hx
      exact (wall_mem_late_iff D (P.end1_boundary hv) ht).mp hx
  · intro ht1
    rw [ht1, P.cube_late hs hv]
    exact P.late_subset (P.late_product.bijOn.mapsTo ⟨hs, hv⟩)

theorem cube_mem_walls_iff {s t v : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hv : v ∈ I) :
    P.normalMap (squareParameter Q (s, t), v) ∈ D.walls ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro hx
    have hbd := D.boundary_cover.subset (Or.inr hx)
    have hc := (P.normal_proper ⟨(square_parameter Q).bijOn.mapsTo ⟨hs, ht⟩, hv⟩).mp hbd
    rcases (square_boundary_iff Q ⟨hs, ht⟩).mp hc with ⟨_, ht0 | ht1⟩ | ⟨hs0 | hs1, _⟩
    · have ht0' : t = 0 := ht0
      rw [ht0', P.cube_early hs hv] at hx
      have hE : P.earlyNormal (s, v) ∈ D.early.space :=
        P.early_subset (P.early_product.bijOn.mapsTo ⟨hs, hv⟩)
      exact (P.early_proper ⟨hs, hv⟩).mp (D.wall_early.subset ⟨hx, hE⟩)
    · have ht1' : t = 1 := ht1
      rw [ht1', P.cube_late hs hv] at hx
      have hL : P.lateNormal (s, v) ∈ D.late.space :=
        P.late_subset (P.late_product.bijOn.mapsTo ⟨hs, hv⟩)
      exact (P.late_proper ⟨hs, hv⟩).mp (D.wall_late.subset ⟨hx, hL⟩)
    · exact Or.inl hs0
    · exact Or.inr hs1
  · rintro (hs0 | hs1)
    · rw [hs0, P.cube_left ht hv]
      exact D.wall_product.bijOn.mapsTo ⟨P.end0_boundary hv, ht⟩
    · rw [hs1, P.cube_right ht hv]
      exact D.wall_product.bijOn.mapsTo ⟨P.end1_boundary hv, ht⟩

theorem normalBand_inter_early {T : Set ℝ} (hTI : T ⊆ I) :
    (P.normalMap '' (Disk ×ˢ T)) ∩ D.early.space = P.earlyNormal '' (I ×ˢ T) := by
  apply Subset.antisymm
  · rintro x ⟨⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩, hxE⟩
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hθz⟩ := (square_parameter Q).bijOn.surjOn hz
    change s ∈ I at hs
    change t ∈ I at ht
    change v ∈ T at hv
    change squareParameter Q (s, t) = z at hθz
    rw [← hθz] at hxE ⊢
    have ht0 := (P.cube_mem_early_iff hs ht (hTI hv)).mp hxE
    rw [ht0]
    exact ⟨(s, v), ⟨hs, hv⟩, (P.cube_early hs (hTI hv)).symm⟩
  · rintro x ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
    exact ⟨⟨(squareParameter Q (s, 0), v),
      ⟨(square_parameter Q).bijOn.mapsTo ⟨hs, by norm_num⟩, hv⟩,
      P.cube_early hs (hTI hv)⟩,
      P.early_subset (P.early_product.bijOn.mapsTo ⟨hs, hTI hv⟩)⟩

theorem normalBand_inter_late {T : Set ℝ} (hTI : T ⊆ I) :
    (P.normalMap '' (Disk ×ˢ T)) ∩ D.late.space = P.lateNormal '' (I ×ˢ T) := by
  apply Subset.antisymm
  · rintro x ⟨⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩, hxL⟩
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hθz⟩ := (square_parameter Q).bijOn.surjOn hz
    change s ∈ I at hs
    change t ∈ I at ht
    change v ∈ T at hv
    change squareParameter Q (s, t) = z at hθz
    rw [← hθz] at hxL ⊢
    have ht1 := (P.cube_mem_late_iff hs ht (hTI hv)).mp hxL
    rw [ht1]
    exact ⟨(s, v), ⟨hs, hv⟩, (P.cube_late hs (hTI hv)).symm⟩
  · rintro x ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
    exact ⟨⟨(squareParameter Q (s, 1), v),
      ⟨(square_parameter Q).bijOn.mapsTo ⟨hs, by norm_num⟩, hv⟩,
      P.cube_late hs (hTI hv)⟩,
      P.late_subset (P.late_product.bijOn.mapsTo ⟨hs, hTI hv⟩)⟩

theorem normalBand_inter_walls {T : Set ℝ} (hTI : T ⊆ I) :
    (P.normalMap '' (Disk ×ˢ T)) ∩ D.walls =
      D.wall '' ((P.end0 '' T) ×ˢ I) ∪ D.wall '' ((P.end1 '' T) ×ˢ I) := by
  apply Subset.antisymm
  · rintro x ⟨⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩, hxW⟩
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hθz⟩ := (square_parameter Q).bijOn.surjOn hz
    change s ∈ I at hs
    change t ∈ I at ht
    change v ∈ T at hv
    change squareParameter Q (s, t) = z at hθz
    rw [← hθz] at hxW ⊢
    rcases (P.cube_mem_walls_iff hs ht (hTI hv)).mp hxW with hs0 | hs1
    · rw [hs0, P.cube_left ht (hTI hv)]
      exact Or.inl ⟨(P.end0 v, t), ⟨⟨v, hv, rfl⟩, ht⟩, rfl⟩
    · rw [hs1, P.cube_right ht (hTI hv)]
      exact Or.inr ⟨(P.end1 v, t), ⟨⟨v, hv, rfl⟩, ht⟩, rfl⟩
  · rintro x (⟨⟨y, t⟩, ⟨⟨v, hv, rfl⟩, ht⟩, rfl⟩ |
      ⟨⟨y, t⟩, ⟨⟨v, hv, rfl⟩, ht⟩, rfl⟩)
    · exact ⟨⟨(squareParameter Q (0, t), v),
        ⟨(square_parameter Q).bijOn.mapsTo ⟨by norm_num, ht⟩, hv⟩,
        P.cube_left ht (hTI hv)⟩,
        D.wall_product.bijOn.mapsTo ⟨P.end0_boundary (hTI hv), ht⟩⟩
    · exact ⟨⟨(squareParameter Q (1, t), v),
        ⟨(square_parameter Q).bijOn.mapsTo ⟨by norm_num, ht⟩, hv⟩,
        P.cube_right ht (hTI hv)⟩,
        D.wall_product.bijOn.mapsTo ⟨P.end1_boundary (hTI hv), ht⟩⟩

private def interchange (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := ((p.1.1, p.2), p.1.2)

private theorem interchange_product : IsPLHomeomorphOn interchange (Square ×ˢ I) (Square ×ˢ I) := by
  let outer : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ := LinearMap.fst ℝ (ℝ × ℝ) ℝ
  let first : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp outer
  let middle : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp outer
  let last : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let L := (first.prod last).prod middle
  have hpoly : IsPolyhedron (Square ×ˢ I) :=
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron).prod isHPolytope_Icc.isPolyhedron
  have hpa : IsPiecewiseAffineOn interchange (Square ×ˢ I) :=
    (isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron hpoly (subset_univ _)
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly hpa
  refine ⟨fun p hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩, ?_, ?_⟩
  · intro p _ q _ he
    exact congrArg interchange he
  · intro p hp
    exact ⟨interchange p, ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩, rfl⟩

def longitudinalMap (p : E3 × ℝ) : E3 :=
  let q := Function.invFunOn P.earlyNormal Square p.1
  P.normalMap (squareParameter Q (q.1, p.2), q.2)

theorem longitudinal_product :
    IsPLHomeomorphOn P.longitudinalMap (P.earlyRegion ×ˢ I) P.outer.neighborhood.space := by
  have hcube : IsPLHomeomorphOn
      (fun p : (ℝ × ℝ) × ℝ => P.normalMap (squareParameter Q p.1, p.2))
      (Square ×ˢ I) P.outer.neighborhood.space :=
    ((square_parameter Q).prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans P.normal_product
  have hswap : IsPLHomeomorphOn
      (fun p : (ℝ × ℝ) × ℝ => P.normalMap (squareParameter Q (p.1.1, p.2), p.1.2))
      (Square ×ˢ I) P.outer.neighborhood.space := interchange_product.trans hcube
  exact (P.early_product.symm.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hswap

theorem longitudinal_parameter {s v t : ℝ} (hs : s ∈ I) (hv : v ∈ I) (ht : t ∈ I) :
    P.longitudinalMap (P.earlyNormal (s, v), t) = P.normalMap (squareParameter Q (s, t), v) := by
  change P.normalMap (squareParameter Q
    ((Function.invFunOn P.earlyNormal Square (P.earlyNormal (s, v))).1, t),
    (Function.invFunOn P.earlyNormal Square (P.earlyNormal (s, v))).2) = _
  rw [P.early_product.bijOn.invOn_invFunOn.1 ⟨hs, hv⟩]

theorem longitudinal_lower {x : E3} (hx : x ∈ P.earlyRegion) : P.longitudinalMap (x, 0) = x := by
  obtain ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ := P.early_product.bijOn.surjOn hx
  rw [P.longitudinal_parameter hs hv (by norm_num), P.cube_early hs hv]

theorem longitudinal_upper {s v : ℝ} (hs : s ∈ I) (hv : v ∈ I) :
    P.longitudinalMap (P.earlyNormal (s, v), 1) = P.lateNormal (s, v) := by
  rw [P.longitudinal_parameter hs hv (by norm_num), P.cube_late hs hv]

theorem longitudinal_left {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) :
    P.longitudinalMap (P.earlyNormal (0, v), t) = D.wall (P.end0 v, t) := by
  rw [P.longitudinal_parameter (by norm_num) hv ht, P.cube_left ht hv]

theorem longitudinal_right {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) :
    P.longitudinalMap (P.earlyNormal (1, v), t) = D.wall (P.end1 v, t) := by
  rw [P.longitudinal_parameter (by norm_num) hv ht, P.cube_right ht hv]

theorem early_end0 {v : ℝ} (hv : v ∈ I) : P.earlyNormal (0, v) = P.end0 v :=
  P.bicollar.early_end0 (P.transverse v) (P.transverse_mem hv)

theorem early_end1 {v : ℝ} (hv : v ∈ I) : P.earlyNormal (1, v) = P.end1 v :=
  P.bicollar.early_end1 (P.transverse v) (P.transverse_mem hv)

theorem late_end0 {v : ℝ} (hv : v ∈ I) : P.lateNormal (0, v) = D.wall (P.end0 v, 1) :=
  (P.bicollar.strips.end0_top (P.transverse v) (P.transverse_mem hv)).symm

theorem late_end1 {v : ℝ} (hv : v ∈ I) : P.lateNormal (1, v) = D.wall (P.end1 v, 1) :=
  (P.bicollar.strips.end1_top (P.transverse v) (P.transverse_mem hv)).symm

theorem longitudinal_subrectangle_image {T : Set ℝ} (hTI : T ⊆ I) :
    P.longitudinalMap '' ((P.earlyNormal '' (I ×ˢ T)) ×ˢ I) = P.normalMap '' (Disk ×ˢ T) := by
  apply Subset.antisymm
  · rintro x ⟨⟨y, t⟩, ⟨⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩, ht⟩, rfl⟩
    exact ⟨(squareParameter Q (s, t), v), ⟨(square_parameter Q).bijOn.mapsTo ⟨hs, ht⟩, hv⟩,
      (P.longitudinal_parameter hs (hTI hv) ht).symm⟩
  · rintro x ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hθz⟩ := (square_parameter Q).bijOn.surjOn hz
    refine ⟨(P.earlyNormal (s, v), t), ⟨⟨(s, v), ⟨hs, hv⟩, rfl⟩, ht⟩, ?_⟩
    rw [P.longitudinal_parameter hs (hTI hv) ht, hθz]

theorem longitudinal_subrectangle_upper {T : Set ℝ} (hTI : T ⊆ I) :
    P.longitudinalMap '' ((P.earlyNormal '' (I ×ˢ T)) ×ˢ {(1 : ℝ)}) =
      P.lateNormal '' (I ×ˢ T) := by
  apply Subset.antisymm
  · rintro x ⟨⟨y, t⟩, ⟨⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩, ht⟩, rfl⟩
    have ht1 : t = 1 := ht
    rw [ht1, P.longitudinal_upper hs (hTI hv)]
    exact ⟨(s, v), ⟨hs, hv⟩, rfl⟩
  · rintro x ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
    exact ⟨(P.earlyNormal (s, v), 1), ⟨⟨(s, v), ⟨hs, hv⟩, rfl⟩, rfl⟩,
      P.longitudinal_upper hs (hTI hv)⟩

/-- On every retained or removed portion of the original wall, the
longitudinal product is the very same old wall map. -/
theorem longitudinal_old_wall : EqOn P.longitudinalMap D.wall
    ((P.earlyRegion ∩ (boundaryComplex 2 D.early).space) ×ˢ I) := by
  rintro ⟨x, t⟩ ⟨⟨hxP, hxB⟩, ht⟩
  obtain ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ := P.early_product.bijOn.surjOn hxP
  change s ∈ I at hs
  change v ∈ I at hv
  change t ∈ I at ht
  rcases (P.early_proper ⟨hs, hv⟩).mp hxB with hs0 | hs1
  · change s = 0 at hs0
    rw [hs0, P.longitudinal_left ht hv, P.early_end0 hv]
  · change s = 1 at hs1
    rw [hs1, P.longitudinal_right ht hv, P.early_end1 hv]

end RauzyN4.WalledDiskPrism.Data
