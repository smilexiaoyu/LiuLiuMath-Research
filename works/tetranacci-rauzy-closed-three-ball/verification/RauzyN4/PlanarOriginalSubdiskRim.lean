import RauzyN4.PlanarOriginalGridStart
import RauzyN4.PlanarOriginalRegionalRim
import RauzyN4.BingMarkedSquareCharts

/-! Where a whole current disk is contained in a held old face, its
interior is in the old interior. A rim point away from the old rim is
approached from the remaining part of this same old disk. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalSubdiskRim
open PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels
open R148ActualSphereCompactification BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
abbrev square := BingMarkedSquareCharts.square

theorem cases_of_inclusion (P : MeshPatch E) (c : P.C) (T : MeshPatch E) (o : T.C)
    (q : (ℝ × ℝ) → E) (hq : IsPLHomeomorphOn q square (T.X.disk o)) (sub : P.X.disk c⊆T.X.disk o) :
    Disjoint (P.X.disk c \ P.rim c) (T.rim o) ∧
      ∀ y∈P.rim c, y∈T.rim o ∨ y∈closure (T.X.disk o \ P.X.disk c) := by
  let inv := Function.invFunOn q square
  let W := inv '' P.X.disk c
  let a := inv ∘ P.X.chart c
  have poly := (show IsPLBall 2 (P.X.disk c) from ⟨_,P.X.chart_pl c⟩).isPolyhedron
  have hp : IsPLHomeomorphOn a (stdSimplex ℝ (Fin 3)) W := (P.X.chart_pl c).trans (hq.symm.restrict poly sub)
  have ws : W⊆square := by rintro _ ⟨x,hx,rfl⟩; exact hq.symm.bijOn.mapsTo (sub hx)
  have wcl := (show IsPLBall 2 W from ⟨a,hp⟩).isPolyhedron.isClosed
  have scl : IsClosed square := isClosed_Icc.prod isClosed_Icc
  have eqD : q '' W=P.X.disk c := by
    ext y
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,eq⟩
      exact ((hq.bijOn.invOn_invFunOn.2 (sub hv)).symm.trans eq) ▸ hv
    · intro hy
      exact ⟨inv y,⟨y,hy,rfl⟩,hq.bijOn.invOn_invFunOn.2 (sub hy)⟩
  have eqR : q '' frontier W=P.rim c := by
    rw [←BingMarkedSquareCharts.planar_chart_rim hp,←image_comp]
    apply EqOn.image_eq
    intro x hx
    exact hq.bijOn.invOn_invFunOn.2 (sub ((P.X.chart_pl c).bijOn.mapsTo hx.1))
  have coarse : q '' frontier square=T.rim o := BingMarkedSquareCharts.square_chart_boundary (T.X.chart_pl o) hq
  constructor
  · apply disjoint_left.mpr
    rintro y ⟨yd,yn⟩ yr
    obtain ⟨u,wu,eq⟩ := eqD.symm.subset yd
    have uw : u∈interior W := by
      by_contra h
      exact yn (eqR.subset ⟨u,(mem_frontier_iff_notMem_interior wu).mpr h,eq⟩)
    obtain ⟨v,vs,ev⟩ := coarse.symm.subset yr
    have same := hq.bijOn.injOn (ws wu) (scl.frontier_subset vs) (eq.trans ev.symm)
    exact (mem_frontier_iff_notMem_interior (scl.frontier_subset vs)).mp vs (same ▸ interior_mono ws uw)
  · intro y yr
    obtain ⟨u,ur,eq⟩ := eqR.symm.subset yr
    have smem := ws (wcl.frontier_subset ur)
    by_cases us : u∈interior square
    · exact Or.inr (eq ▸ PlanarOriginalRegionalRim.outside_approaches q hq ws eqD us ur)
    · exact Or.inl (coarse.subset ⟨u,(mem_frontier_iff_notMem_interior smem).mpr us,eq⟩)

theorem original_subdisk (d : ℕ) (P : MeshPatch E3) (c : P.C) (o : WallFace g d 0)
    (sub : P.X.disk c ⊆ (A d).closedFace 0 o) :
    Disjoint (P.X.disk c \ P.rim c) ((T d).rim o) ∧
      ∀ y∈P.rim c, y∈(T d).rim o ∨ y∈closure ((A d).closedFace 0 o \ P.X.disk c) := by
  obtain ⟨w,q,chart,_⟩ := PlanarOriginalGridStart.fixed_start d
  rw [←first_disk] at sub ⊢
  exact cases_of_inclusion P c (T d) o (q o) (chart o) sub

theorem restrict_old_rim (d : ℕ) (o : WallFace g d 0) (P : MeshPatch E3) (H : E3 → E3)
    (h : IsPLHomeomorphOn H (A d).carrier P.carrier) (hold : ∀ B∈kept d,H '' B=B) :
    H '' (T d).rim o=(T d).rim o := by
  let C := (T d).X.chart o
  have cPL := (T d).X.chart_pl o
  have inside : (T d).X.disk o⊆(A d).carrier :=
    (subset_iUnion (T d).X.disk o).trans (first_carrier d).subset
  have fixed : H '' (T d).X.disk o=(T d).X.disk o := by rw [first_disk]; exact hold _ (first_face_kept d o)
  have r := h.restrict (show IsPLBall 2 ((T d).X.disk o) from ⟨C,cPL⟩).isPolyhedron inside
  rw [fixed] at r
  change H '' (C '' stdSimplexBoundary 2)=C '' stdSimplexBoundary 2
  rw [←image_comp]
  exact (cPL.trans r).image_stdSimplexBoundary_congr cPL

end RauzyN4.PlanarOriginalSubdiskRim
