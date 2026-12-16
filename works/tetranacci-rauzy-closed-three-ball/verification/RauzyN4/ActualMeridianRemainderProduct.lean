import RauzyN4.ActualMeridianComplementaryWall
import RauzyN4.ActualMarkedBallWallMap

/-!
The same actual meridian-cut remainder has a product retaining its
entire constructed complementary wall and the entire actual cap
return map.  The cap complexes, boundary traces and all hypotheses
of the checked ball extension theorem are supplied internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianRemainderProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Disk : Set (Fin 3 → ℝ) := stdSimplex ℝ (Fin 3)
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}

open ActualMeridianComplementaryWall

private theorem carrier_inter_cap0 (T : ActualMeridianMarkedCut.Data B) :
    carrier T ∩ T.cut.cap0 = T.cut.cap0Map '' Circle := by
  apply Subset.antisymm
  · rintro x ⟨hxW, hxC⟩
    have hxBd := (T.cut.old_boundary_cut.symm.subset hxW).2
    have hxP := (T.cut.seam.symm.subset (Or.inl hxC)).1
    exact T.cut.wall_cap0.subset ⟨T.cut.boundary_trace.subset ⟨hxP, hxBd⟩, hxC⟩
  · intro x hx
    have hwall := (T.cut.wall_cap0.symm.subset hx).1
    have hcap := (T.cut.wall_cap0.symm.subset hx).2
    have hxR := (T.cut.seam.symm.subset (Or.inl hcap)).2
    have hxBd := (T.cut.boundary_trace.symm.subset hwall).2
    exact ⟨T.cut.old_boundary_cut.subset ⟨hxR, hxBd⟩, hcap⟩

private theorem carrier_inter_cap1 (T : ActualMeridianMarkedCut.Data B) :
    carrier T ∩ T.cut.cap1 = T.cut.cap1Map '' Circle := by
  apply Subset.antisymm
  · rintro x ⟨hxW, hxC⟩
    have hxBd := (T.cut.old_boundary_cut.symm.subset hxW).2
    have hxP := (T.cut.seam.symm.subset (Or.inr hxC)).1
    exact T.cut.wall_cap1.subset ⟨T.cut.boundary_trace.subset ⟨hxP, hxBd⟩, hxC⟩
  · intro x hx
    have hwall := (T.cut.wall_cap1.symm.subset hx).1
    have hcap := (T.cut.wall_cap1.symm.subset hx).2
    have hxR := (T.cut.seam.symm.subset (Or.inr hcap)).2
    have hxBd := (T.cut.boundary_trace.symm.subset hwall).2
    exact ⟨T.cut.old_boundary_cut.subset ⟨hxR, hxBd⟩, hcap⟩

theorem capReturn_boundary (T : ActualMeridianMarkedCut.Data B) :
    capReturn T '' (T.cut.cap1Map '' Circle) = T.cut.cap0Map '' Circle := by
  have he : EqOn (capReturn T ∘ T.cut.cap1Map) T.cut.cap0Map Circle :=
    fun _ hz => capReturn_parameter T hz.1
  rw [image_image]
  exact he.image_eq

structure Data (T : ActualMeridianMarkedCut.Data B) where
  wall : ActualMeridianComplementaryWall.Data T
  map : E × ℝ → E
  product : IsPLHomeomorphOn map (T.cut.cap1 ×ˢ I) T.cut.remainder.space
  lower : ∀ x ∈ T.cut.cap1, map (x, 0) = x
  upper : ∀ x ∈ T.cut.cap1, map (x, 1) = capReturn T x
  whole_wall : EqOn map wall.map ((T.cut.cap1Map '' Circle) ×ˢ I)

/-- The checked whole-wall-and-top ball extension is applied to the
actual cap pair of the same actual remainder ball. -/
theorem exists_actual_remainder_product (T : ActualMeridianMarkedCut.Data B) :
    Nonempty (Data T) := by
  letI : Finite T.cut.remainder.faces := T.cut.finite_remainder.to_subtype
  obtain ⟨W⟩ := ActualMeridianComplementaryWall.exists_actual_complementary_wall T
  have hcap1 : IsPLBall 2 T.cut.cap1 := (isPLBall_stdSimplex 2).of_isPLHomeomorphOn T.cut.cap1_product
  have hcap0 : IsPLBall 2 T.cut.cap0 := (isPLBall_stdSimplex 2).of_isPLHomeomorphOn T.cut.cap0_product
  obtain ⟨A, hAfin, hAspace⟩ := hcap1.isPolyhedron.exists_simplicialComplex
  obtain ⟨Z, hZfin, hZspace⟩ := hcap0.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite Z.faces := hZfin.to_subtype
  have hA : IsPLBall 2 A.space := hAspace.symm ▸ hcap1
  have hZ : IsPLBall 2 Z.space := hZspace.symm ▸ hcap0
  have hc1A : IsPLHomeomorphOn T.cut.cap1Map Disk A.space := hAspace.symm ▸ T.cut.cap1_product
  have hc0Z : IsPLHomeomorphOn T.cut.cap0Map Disk Z.space := hZspace.symm ▸ T.cut.cap0_product
  have hAbd : (boundaryComplex 2 A).space = T.cut.cap1Map '' Circle :=
    (hc1A.image_stdSimplexBoundary_eq_boundaryComplex A rfl).symm
  have hZbd : (boundaryComplex 2 Z).space = T.cut.cap0Map '' Circle :=
    (hc0Z.image_stdSimplexBoundary_eq_boundaryComplex Z rfl).symm
  have hdis : Disjoint A.space Z.space := by
    rw [hAspace, hZspace]
    exact T.cut.caps_disjoint.symm
  have hw : IsPLHomeomorphOn W.map ((boundaryComplex 2 A).space ×ˢ I) (carrier T) := by
    rw [hAbd]
    exact W.product
  have hw0 (x : E) (hx : x ∈ (boundaryComplex 2 A).space) : W.map (x, 0) = x :=
    W.lower x (hAbd.subset hx)
  have hw1 : W.map '' ((boundaryComplex 2 A).space ×ˢ {(1 : ℝ)}) =
      (boundaryComplex 2 Z).space := by
    rw [hAbd, hZbd, prod_singleton, image_image]
    have he : EqOn (W.map ∘ fun x : E => (x, (1 : ℝ))) (capReturn T)
        (T.cut.cap1Map '' Circle) := W.upper
    exact he.image_eq.trans (capReturn_boundary T)
  have hWA : carrier T ∩ A.space = (boundaryComplex 2 A).space := by
    rw [hAspace, hAbd]
    exact carrier_inter_cap1 T
  have hWZ : carrier T ∩ Z.space = (boundaryComplex 2 Z).space := by
    rw [hZspace, hZbd]
    exact carrier_inter_cap0 T
  have hcover : (A.space ∪ Z.space) ∪ carrier T = (boundaryComplex 3 T.cut.remainder).space := by
    rw [hAspace, hZspace, T.cut.remainder_boundary]
    ext x
    change ((x ∈ T.cut.cap1 ∨ x ∈ T.cut.cap0) ∨ x ∈ carrier T) ↔
      x ∈ carrier T ∨ x ∈ T.cut.cap0 ∨ x ∈ T.cut.cap1
    tauto
  have hg : IsPLHomeomorphOn (capReturn T) A.space Z.space := by
    rw [hAspace, hZspace]
    exact capReturn_product T
  have hgfix : EqOn (capReturn T) (fun x => W.map (x, 1)) (boundaryComplex 2 A).space :=
    fun x hx => (W.upper x (hAbd.subset hx)).symm
  obtain ⟨F, hF, hF0, hF1, -, hFW⟩ :=
    ActualMarkedBallWallMap.exists_product_preserving_wall_and_top
      T.cut.remainder A Z T.remainder_ball hA hZ hdis W.map hw hw0 hw1 hWA hWZ hcover
      (capReturn T) hg hgfix
  rw [hAspace] at hF hF0 hF1
  rw [hAbd] at hFW
  exact ⟨⟨W, F, hF, hF0, hF1, hFW⟩⟩

namespace Data

variable {T : ActualMeridianMarkedCut.Data B}

def standardMap (R : Data T) : (Fin 3 → ℝ) × ℝ → E :=
  fun p => R.map (T.cut.cap1Map p.1, p.2)

theorem standard_product (R : Data T) :
    IsPLHomeomorphOn R.standardMap (Disk ×ˢ I) T.cut.remainder.space :=
  (T.cut.cap1_product.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans R.product

theorem standard_lower (R : Data T) {z : Fin 3 → ℝ} (hz : z ∈ Disk) :
    R.standardMap (z, 0) = T.cut.cap1Map z := R.lower _ (T.cut.cap1_product.bijOn.mapsTo hz)

theorem standard_upper (R : Data T) {z : Fin 3 → ℝ} (hz : z ∈ Disk) :
    R.standardMap (z, 1) = T.cut.cap0Map z :=
  (R.upper _ (T.cut.cap1_product.bijOn.mapsTo hz)).trans (capReturn_parameter T hz)

theorem standard_wall (R : Data T) {z : Fin 3 → ℝ} (hz : z ∈ Circle)
    {v : ℝ} (hv : v ∈ I) :
    R.standardMap (z, v) = R.wall.map (T.cut.wallMap (D.parameter z, 1), v) := by
  have he : T.cut.cap1Map z = T.cut.wallMap (D.parameter z, 1) :=
    (T.cut.cap1_parameter z hz.1).trans (T.cut.wall_parameter z hz 1 (by norm_num)).symm
  change R.map (T.cut.cap1Map z, v) = _
  rw [R.whole_wall ⟨⟨z, hz, rfl⟩, hv⟩, he]

end Data

end RauzyN4.ActualMeridianRemainderProduct
