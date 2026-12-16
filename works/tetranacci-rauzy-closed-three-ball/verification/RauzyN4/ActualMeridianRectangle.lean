import RauzyN4.ActualMeridianSeamTrace
import RauzyN4.MarkedDiskRectangle

/-!
The actual meridian disk admits a square parameterization with its
four actual boundary pieces fixed pointwise.  The two horizontal
sides are precisely the two seam arcs and the two vertical sides
are the traces on the original boundary annuli.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualAnnularMeridian

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

structure RectangleData (D : Data S) where
  map : ℝ × ℝ → E
  product : IsPLHomeomorphOn map spliceSquare D.disk
  left : ∀ t ∈ Icc (0 : ℝ) 1, map (-1, 2 * t - 1) = D.crossing t
  bottom : ∀ t ∈ Icc (0 : ℝ) 1,
    map (2 * t - 1, -1) = S.complementMap (D.base, S.lowerLevel * t)
  right : ∀ t ∈ Icc (0 : ℝ) 1,
    map (1, 2 * t - 1) =
      S.complementMap (D.base, (S.upperLevel - S.lowerLevel) * t + S.lowerLevel)
  top : ∀ t ∈ Icc (0 : ℝ) 1,
    map (1 - 2 * t, 1) = S.complementMap (D.base, (1 - S.upperLevel) * t + S.upperLevel)

theorem Data.exists_rectangle (D : Data S) : Nonempty (RectangleData D) := by
  let β : ℝ → E := fun t => S.complementMap (D.base, t)
  obtain ⟨hβ, htouch⟩ := S.crossing_arc D.base_mem
  have hinter : D.crossing '' Icc (0 : ℝ) 1 ∩ β '' Icc (0 : ℝ) 1 = {β 0, β 1} := by
    apply Subset.antisymm
    · rintro x ⟨⟨s, hs, hsx⟩, ⟨t, ht, htx⟩⟩
      have hxQ : x ∈ S.trace0.space := hsx ▸ D.crossing_in_trace hs
      have htQ : β t ∈ S.trace0.space := htx.symm ▸ hxQ
      rcases (htouch t ht).mp htQ with ht0 | ht1
      · subst t
        exact Or.inl htx.symm
      · subst t
        exact Or.inr htx.symm
    · intro x hx
      rcases hx with hx0 | hx1
      · have hxe : x = β 0 := hx0
        subst x
        exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, D.crossing_zero⟩,
          ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
      · have hxe : x = β 1 := hx1
        subst x
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, D.crossing_one⟩,
          ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  obtain ⟨G, hG, hleft, hbottom, hright, htop⟩ :=
    MarkedDiskRectangle.exists_marked_square D.disk_homeomorph D.crossing_homeomorph hβ
      D.crossing_zero D.crossing_one hinter D.parameter_boundary
      S.lower_pos S.levels_lt S.upper_lt_one
  exact ⟨⟨G, hG, hleft, hbottom, hright, htop⟩⟩

def RectangleData.diskCoordinates {D : Data S} (Q : RectangleData D) :
    ℝ × ℝ → (Fin 3 → ℝ) :=
  Function.invFunOn D.parameter (stdSimplex ℝ (Fin 3)) ∘ Q.map

theorem RectangleData.diskCoordinates_product {D : Data S} (Q : RectangleData D) :
    IsPLHomeomorphOn Q.diskCoordinates spliceSquare (stdSimplex ℝ (Fin 3)) :=
  Q.product.trans D.disk_homeomorph.symm

theorem RectangleData.diskCoordinates_parameter {D : Data S} (Q : RectangleData D)
    {x : ℝ × ℝ} (hx : x ∈ spliceSquare) : D.parameter (Q.diskCoordinates x) = Q.map x :=
  D.disk_homeomorph.bijOn.invOn_invFunOn.2 (Q.product.bijOn.mapsTo hx)

/-- The square reparameterization also identifies the literal
boundary circles; this is the input for a whole-prism reparameterization. -/
theorem RectangleData.diskCoordinates_boundary {D : Data S} (Q : RectangleData D) :
    Q.diskCoordinates '' spliceSquareBoundary = stdSimplexBoundary 2 := by
  have hξ := Q.diskCoordinates_product
  have hb : Function.invFunOn Q.diskCoordinates spliceSquare '' stdSimplexBoundary 2 =
      spliceSquareBoundary :=
    (MarkedDiskRectangle.image_boundary_eq_frontier hξ.symm).trans
      spliceSquareBoundary_eq_frontier.symm
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hb.symm.subset hx
    rw [← hzx, hξ.bijOn.invOn_invFunOn.2 hz.1]
    exact hz
  · intro z hz
    refine ⟨Function.invFunOn Q.diskCoordinates spliceSquare z,
      hb.subset ⟨z, hz, rfl⟩, hξ.bijOn.invOn_invFunOn.2 hz.1⟩

end RauzyN4.ActualAnnularMeridian
