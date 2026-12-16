import RauzyN4.R148ColourThreeSourceChart
import RauzyN4.BingUniformLimitOpenBallImage

/-! Full ambient conjugation for the literal normalized colour-three source. -/

noncomputable section
open Set Metric Filter Topology

namespace RauzyN4.R148ColourThreeSourceConjugate

open BingPhysicalColouredTileTransport R148ColourThreeSourceChart LocalizedTerminal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def ambientCoordinates : V3 ≃ₜ E3 := coordinates.toHomeomorph

def conjugateStages (f : ℕ → E3 ≃ₜ E3) (n : ℕ) : V3 ≃ₜ V3 :=
  ambientCoordinates.trans ((f n).trans ambientCoordinates.symm)

def conjugateLimit (F : E3 → E3) (x : V3) : V3 :=
  ambientCoordinates.symm (F (ambientCoordinates x))

theorem conjugate_zero (f : ℕ → E3 ≃ₜ E3) (hzero : f 0 = Homeomorph.refl E3) :
    conjugateStages f 0 = Homeomorph.refl V3 := by
  apply Homeomorph.ext
  intro x
  change ambientCoordinates.symm (f 0 (ambientCoordinates x)) = x
  rw [hzero]
  change ambientCoordinates.symm (ambientCoordinates x) = x
  exact ambientCoordinates.symm_apply_apply x

theorem conjugate_uniform (f : ℕ → E3 ≃ₜ E3) (F : E3 → E3)
    (unif : TendstoUniformly (fun n x => f n x) F atTop) :
    TendstoUniformly (fun n x => conjugateStages f n x) (conjugateLimit F) atTop :=
  inverse_coordinates_lipschitz.uniformContinuous.comp_tendstoUniformly (unif.comp ambientCoordinates)

theorem conjugate_move (f : ℕ → E3 ≃ₜ E3) (move : ∀ n, BoundedMove (f n)) (n : ℕ) :
    BoundedMove (conjugateStages f n) := by
  let k := ‖coordinates.symm.toContinuousAffineMap.contLinear‖₊
  obtain ⟨M,hM⟩ := move n
  refine ⟨(k : ℝ)*M,?_⟩
  intro x
  calc
    dist (conjugateStages f n x) x =
        dist (ambientCoordinates.symm (f n (ambientCoordinates x)))
          (ambientCoordinates.symm (ambientCoordinates x)) := by
      change dist (ambientCoordinates.symm (f n (ambientCoordinates x))) x = _
      rw [ambientCoordinates.symm_apply_apply]
    _ ≤ (k : ℝ)*dist (f n (ambientCoordinates x)) (ambientCoordinates x) :=
      inverse_coordinates_lipschitz.dist_le_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM _) k.coe_nonneg

theorem conjugate_image (F : E3 → E3) (U : Set V3) :
    conjugateLimit F '' U = ambientCoordinates.symm '' (F '' (ambientCoordinates '' U)) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩

/-- Only the three stated geometrical properties of the limit on the literal
source root remain inputs. The target is the actual set in the original
four-coordinate development after the already identified Euclidean transport. -/
theorem closed_three_ball_of_colour_three_limit
    (f : ℕ → E3 ≃ₜ E3) (F : E3 → E3)
    (unif : TendstoUniformly (fun n x => f n x) F atTop)
    (move : ∀ n, BoundedMove (f n))
    (image : F '' sourceSolid = BingPhysicalColouredTileTransport.toEuclidean '' Coloured.tile 3)
    (separate : Disjoint (F '' interior sourceSolid) (F '' frontier sourceSolid))
    (injective : InjOn F (frontier sourceSolid)) : Goals.ClosedThreeBall := by
  have sep : Disjoint (conjugateLimit F '' ball (0 : V3) 1) (conjugateLimit F '' sphere 0 1) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    have eq : F (ambientCoordinates y) = F (ambientCoordinates x) := ambientCoordinates.symm.injective h
    exact Set.disjoint_left.mp separate
      ⟨_,coordinates_interior.subset ⟨x,hx,rfl⟩,rfl⟩
      ⟨_,coordinates_frontier.subset ⟨y,hy,rfl⟩,eq⟩
  have inj : InjOn (conjugateLimit F) (sphere (0 : V3) 1) := by
    intro x hx y hy he
    apply ambientCoordinates.injective
    exact injective (coordinates_frontier.subset ⟨x,hx,rfl⟩)
      (coordinates_frontier.subset ⟨y,hy,rfl⟩) (ambientCoordinates.symm.injective he)
  obtain ⟨h⟩ := BingUniformLimitOpenBallImage.closedBall_homeomorph_limit_image
    (conjugateStages f) (conjugateLimit F) (conjugate_uniform f F unif) (conjugate_move f move) sep inj
  have same : conjugateLimit F '' closedBall (0 : V3) 1 =
      ambientCoordinates.symm '' (BingPhysicalColouredTileTransport.toEuclidean '' Coloured.tile 3) := by
    rw [conjugate_image]
    change ambientCoordinates.symm '' (F '' (coordinates.toHomeomorph '' closedBall 0 1)) = _
    rw [coordinates_image,image]
  exact closed_three_ball_of_conjugated_colour 3 ambientCoordinates.symm
    ⟨h.trans (Homeomorph.setCongr same)⟩

end RauzyN4.R148ColourThreeSourceConjugate
