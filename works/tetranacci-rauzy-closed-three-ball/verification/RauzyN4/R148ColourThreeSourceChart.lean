import RauzyN4.R148LiteralMacroVertexOracle
import RauzyN4.R148SteppedGlobalGeometry
import RauzyN4.BingPhysicalColouredTileTransport

/-! The actual normalized colour-three coarse root in the whole stepped tiling. -/

noncomputable section
open Set Metric Topology

namespace RauzyN4.R148ColourThreeSourceChart

open R148LiteralMacroVertexOracle R148SteppedSurfaceProjection
open R148ActualSphereCompactification BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def rootVertex : Z4 := ![0,1,0,0]

theorem root_tiles : tiles (0,3) 3 = {(rootVertex,0)} := by decide

theorem root_macro : macroCarrier (0,3) 3 = facet rootVertex 0 := by
  ext x
  simp only [macroCarrier,Set.mem_setOf_eq,root_tiles,Finset.mem_singleton]
  constructor
  · rintro ⟨_,rfl,h⟩
    exact h
  · intro h
    exact ⟨(rootVertex,0),rfl,h⟩

private def project : R4 →ₗ[ℝ] R4 where
  toFun := P
  map_add' := P_add
  map_smul' := P_smul

private def firstThree : R4 →ₗ[ℝ] V3 where
  toFun x i := x i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tail : V3 →ₗ[ℝ] R4 where
  toFun u := ![0,u 0,u 1,u 2]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' r u := by funext i; fin_cases i <;> simp

/-- The actual original projection, followed by three steps of the stable
action and the same first-three-coordinate Euclidean chart as the tile. -/
def normalizedLinear : R4 →ₗ[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv.toLinearMap.comp
    (firstThree.comp (Hlinear.comp (Hlinear.comp (Hlinear.comp project))))

theorem normalizedLinear_eq_Q (x : R4) :
    normalizedLinear x = planeEuclideanHomeomorph
      ⟨(H^[3]) (P x),H_mem_plane _⟩ := rfl

theorem normalizedLinear_eq_toEuclidean (x : R4) :
    normalizedLinear x = BingPhysicalColouredTileTransport.toEuclidean ((H^[3]) (P x)) :=
  (normalizedLinear_eq_Q x).trans (toEuclidean_on_plane ⟨_,H_mem_plane _⟩).symm

private theorem direction_injective : Function.Injective (normalizedLinear.comp tail) := by
  intro u v eq
  change normalizedLinear (tail u) = normalizedLinear (tail v) at eq
  rw [normalizedLinear_eq_Q,normalizedLinear_eq_Q] at eq
  have h : H (H (H (P (tail u)))) = H (H (H (P (tail v)))) :=
    congrArg Subtype.val (planeEuclideanHomeomorph.injective eq)
  have hh := H_injective_on_plane (H_mem_plane _) (H_mem_plane _) h
  have hp := H_injective_on_plane (H_mem_plane _) (H_mem_plane _) hh
  have hP := H_injective_on_plane (total_P _) (total_P _) hp
  have hz := congrFun hP 0
  change 0 - total (tail u) * perron 0 = 0 - total (tail v) * perron 0 at hz
  have ht : total (tail u) = total (tail v) := by
    apply mul_right_cancel₀ (R148SteppedSurfaceOnto.perron_coordinate_pos 0).ne'
    linarith
  have htail : tail u = tail v := by
    have hj := congrArg (fun w : R4 => w + total (tail v) • perron) hP
    simpa only [P,ht,sub_add_cancel] using hj
  funext k
  fin_cases k
  · exact congrFun htail 1
  · exact congrFun htail 2
  · exact congrFun htail 3

private def direction : V3 →ₗ[ℝ] E3 := (1 / 2 : ℝ) • (normalizedLinear.comp tail)

private theorem half_injective : Function.Injective direction := by
  intro x y he
  apply direction_injective
  have cancel := congrArg (fun z : E3 => (2 : ℝ) • z) he
  simpa only [direction,LinearMap.smul_apply,smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num,one_smul] using cancel

def rawCenter : R4 := ![0,3/2,1/2,1/2]

def rawPoint (u : V3) : R4 := (1/2 : ℝ) • tail u + rawCenter

private def directionEquiv : V3 ≃L[ℝ] E3 :=
  (direction.linearEquivOfInjective half_injective (by simp [V3,E3])).toContinuousLinearEquiv

/-- The affine map is defined on the entire ambient spaces. Its source metric
is the ordinary sup metric on the three real coordinates. -/
def coordinates : V3 ≃ᴬ[ℝ] E3 :=
  directionEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.vaddConst ℝ (normalizedLinear rawCenter))

theorem coordinates_apply (u : V3) : coordinates u = normalizedLinear (rawPoint u) := by
  change (1/2 : ℝ) • normalizedLinear (tail u) + normalizedLinear rawCenter = _
  rw [rawPoint,map_add,map_smul]

private theorem sup_ball (u : V3) :
    u ∈ closedBall (0 : V3) 1 ↔ ∀ i, -1 ≤ u i ∧ u i ≤ 1 := by
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  simp only [Real.norm_eq_abs,abs_le]

private theorem rawPoint_zero (u : V3) : rawPoint u 0 = 0 := by
  change (1/2 : ℝ) * 0 + 0 = 0
  ring

private theorem rawPoint_one (u : V3) : rawPoint u 1 = (1/2 : ℝ)*u 0 + 3/2 := rfl
private theorem rawPoint_two (u : V3) : rawPoint u 2 = (1/2 : ℝ)*u 1 + 1/2 := rfl
private theorem rawPoint_three (u : V3) : rawPoint u 3 = (1/2 : ℝ)*u 2 + 1/2 := rfl

/-- Every point of the original closed facet, including its full boundary. -/
theorem rawPoint_image : rawPoint '' closedBall (0 : V3) 1 = facet rootVertex 0 := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨h0a,h0b⟩ := (sup_ball u).mp hu 0
    obtain ⟨h1a,h1b⟩ := (sup_ball u).mp hu 1
    obtain ⟨h2a,h2b⟩ := (sup_ball u).mp hu 2
    refine ⟨?_,by simpa [rootVertex] using rawPoint_zero u⟩
    intro i
    fin_cases i
    · change (↑(rootVertex 0) : ℝ) ≤ rawPoint u 0 ∧ rawPoint u 0 ≤ ↑(rootVertex 0)+1
      rw [rawPoint_zero]
      norm_num [rootVertex]
    · change (↑(rootVertex 1) : ℝ) ≤ rawPoint u 1 ∧ rawPoint u 1 ≤ ↑(rootVertex 1)+1
      rw [rawPoint_one]
      constructor <;> norm_num [rootVertex] <;> linarith
    · change (↑(rootVertex 2) : ℝ) ≤ rawPoint u 2 ∧ rawPoint u 2 ≤ ↑(rootVertex 2)+1
      rw [rawPoint_two,show rootVertex 2 = (0 : ℤ) by decide,Int.cast_zero]
      constructor <;> linarith
    · change (↑(rootVertex 3) : ℝ) ≤ rawPoint u 3 ∧ rawPoint u 3 ≤ ↑(rootVertex 3)+1
      rw [rawPoint_three,show rootVertex 3 = (0 : ℤ) by decide,Int.cast_zero]
      constructor <;> linarith
  · rintro ⟨bounds,fixed⟩
    have fx : x 0 = 0 := by simpa [rootVertex] using fixed
    have hx1 : (1:ℝ) ≤ x 1 ∧ x 1 ≤ 2 := by
      have hh := bounds 1
      norm_num [rootVertex] at hh
      exact hh
    have hx2 : (0:ℝ) ≤ x 2 ∧ x 2 ≤ 1 := by simpa [rootVertex] using bounds 2
    have hx3 : (0:ℝ) ≤ x 3 ∧ x 3 ≤ 1 := by simpa [rootVertex] using bounds 3
    obtain ⟨hx1a,hx1b⟩ := hx1
    obtain ⟨hx2a,hx2b⟩ := hx2
    obtain ⟨hx3a,hx3b⟩ := hx3
    let u : V3 := ![2*x 1-3,2*x 2-1,2*x 3-1]
    refine ⟨u,(sup_ball u).mpr ?_,?_⟩
    · intro i
      fin_cases i <;> constructor <;> norm_num [u] <;> linarith
    · funext i
      fin_cases i
      · exact (rawPoint_zero u).trans fx.symm
      · change rawPoint u 1 = x 1
        rw [rawPoint_one]
        change (1/2 : ℝ)*(2*x 1-3)+3/2 = x 1
        ring
      · change rawPoint u 2 = x 2
        rw [rawPoint_two]
        change (1/2 : ℝ)*(2*x 2-1)+1/2 = x 2
        ring
      · change rawPoint u 3 = x 3
        rw [rawPoint_three]
        change (1/2 : ℝ)*(2*x 3-1)+1/2 = x 3
        ring

def sourceSolid : Set E3 := BingPhysicalColouredTileTransport.toEuclidean '' ((H^[3]) '' (P '' macroCarrier (0,3) 3))

theorem sourceSolid_eq_Q_image : sourceSolid = planeEuclideanHomeomorph ''
    {y : stablePlane | y.val ∈ (H^[3]) '' (P '' macroCarrier (0,3) 3)} := by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hs : w ∈ stablePlane := by
      obtain ⟨t,_,rfl⟩ := hw
      exact H_mem_plane _
    exact ⟨⟨w,hs⟩,hw,(toEuclidean_on_plane ⟨w,hs⟩).symm⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.val,hw,toEuclidean_on_plane w⟩

theorem coordinates_image : coordinates.toHomeomorph '' closedBall (0 : V3) 1 = sourceSolid := by
  calc
    coordinates.toHomeomorph '' closedBall (0 : V3) 1 =
        normalizedLinear '' (rawPoint '' closedBall (0 : V3) 1) := by
      rw [Set.image_image]
      exact (show Set.EqOn (fun u => coordinates.toHomeomorph u)
        (fun u => normalizedLinear (rawPoint u)) (closedBall (0 : V3) 1) from
        fun u _ => coordinates_apply u).image_eq
    _ = normalizedLinear '' macroCarrier (0,3) 3 := by rw [rawPoint_image,root_macro]
    _ = sourceSolid := by
      unfold sourceSolid
      rw [Set.image_image,Set.image_image]
      exact (show Set.EqOn (fun x => normalizedLinear x)
        (fun x => BingPhysicalColouredTileTransport.toEuclidean ((H^[3]) (P x))) (macroCarrier (0,3) 3) from
        fun x _ => normalizedLinear_eq_toEuclidean x).image_eq

theorem coordinates_interior :
    coordinates.toHomeomorph '' ball (0 : V3) 1 = interior sourceSolid := by
  rw [← coordinates_image,← coordinates.toHomeomorph.image_interior,interior_closedBall _ one_ne_zero]

theorem coordinates_frontier :
    coordinates.toHomeomorph '' sphere (0 : V3) 1 = frontier sourceSolid := by
  rw [← coordinates_image,← coordinates.toHomeomorph.image_frontier,frontier_closedBall _ one_ne_zero]

/-- The constants are the nonnegative operator norms of the two linear parts. -/
private theorem affine_lipschitz {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (p : V ≃ᴬ[ℝ] W) :
    LipschitzWith ‖p.toContinuousAffineMap.contLinear‖₊ p.toHomeomorph := by
  let a := p.toContinuousAffineMap
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  change dist (a x) (a y) ≤ ‖a.contLinear‖ * dist x y
  rw [dist_eq_norm,dist_eq_norm]
  have e : a.contLinear (x-y) = a x - a y := a.contLinear_map_vsub x y
  rw [← e]
  exact a.contLinear.le_opNorm _

theorem coordinates_lipschitz :
    LipschitzWith ‖coordinates.toContinuousAffineMap.contLinear‖₊ coordinates.toHomeomorph :=
  affine_lipschitz coordinates

theorem inverse_coordinates_lipschitz :
    LipschitzWith ‖coordinates.symm.toContinuousAffineMap.contLinear‖₊ coordinates.toHomeomorph.symm :=
  affine_lipschitz coordinates.symm

end RauzyN4.R148ColourThreeSourceChart
