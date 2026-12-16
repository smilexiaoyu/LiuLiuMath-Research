import RauzyN4.BingCubicalCornerFans
set_option Elab.async false

/- BEGIN BingCubicalFrames -/
section OriginBingCubicalFrames

/-! Exact affine placement of the three standard cubical attaching disks.
The finite shelling will supply coordinate permutations and Boolean flips;
no ball or disk conclusion is supplied through those finite parameters. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalFrames

open BingActualCubicalCells BingCubicalCornerFans R148SteppedSurfaceProjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def orient (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

theorem orient_involution (b : Bool) (t : ℝ) : orient b (orient b t) = t := by
  cases b <;> simp [orient]

theorem orient_mem_Icc (b : Bool) (t : ℝ) : orient b t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc 0 1 := by
  cases b
  · rfl
  · change (0 ≤ 1 - t ∧ 1 - t ≤ 1) ↔ (0 ≤ t ∧ t ≤ 1)
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

def signedLinear (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i) (eps : Fin 3 → Bool) :
    CubeSpace →ₗ[ℝ] (FreeCoordinates i → ℝ) where
  toFun u k := (if eps (a.symm k) then -1 else 1) * u (a.symm k)
  map_add' x y := by ext k; simp [mul_add]
  map_smul' r x := by ext k; simp [mul_assoc, mul_comm, mul_left_comm]

def signedCoordinates (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i) (eps : Fin 3 → Bool) :
    CubeSpace →ᵃ[ℝ] (FreeCoordinates i → ℝ) :=
  AffineMap.const ℝ CubeSpace
    (fun k : FreeCoordinates i => if eps (a.symm k) then (1 : ℝ) else 0) +
    (signedLinear i a eps).toAffineMap

theorem signedCoordinates_apply (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) (u : CubeSpace) (k : FreeCoordinates i) :
    signedCoordinates i a eps u k = orient (eps (a.symm k)) (u (a.symm k)) := by
  change (if eps (a.symm k) then 1 else 0) +
    (if eps (a.symm k) then -1 else 1) * u (a.symm k) = _
  cases h : eps (a.symm k) <;> simp [h, orient, sub_eq_add_neg]

theorem signedCoordinates_injective (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) : Function.Injective (signedCoordinates i a eps) := by
  intro x y hxy
  ext j
  have h : orient (eps j) (x j) = orient (eps j) (y j) := by
    simpa only [signedCoordinates_apply, a.symm_apply_apply] using congrFun hxy (a j)
  simpa only [orient_involution] using congrArg (orient (eps j)) h

theorem signedCoordinates_image (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) :
    signedCoordinates i a eps '' unitCube (Fin 3) = unitCube (FreeCoordinates i) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h (k : FreeCoordinates i) :
        signedCoordinates i a eps u k ∈ Icc (0 : ℝ) 1 := by
      rw [signedCoordinates_apply, orient_mem_Icc]
      exact ⟨hu.1 _, hu.2 _⟩
    exact ⟨fun k => (h k).1, fun k => (h k).2⟩
  · intro hy
    let u : CubeSpace := fun j => orient (eps j) (y (a j))
    have hu : u ∈ unitCube (Fin 3) := by
      have h (j : Fin 3) : u j ∈ Icc (0 : ℝ) 1 :=
        (orient_mem_Icc _ _).mpr ⟨hy.1 _, hy.2 _⟩
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    refine ⟨u, hu, ?_⟩
    ext k
    rw [signedCoordinates_apply]
    dsimp [u]
    rw [a.apply_symm_apply, orient_involution]

def cubeFrame (z : Z4) (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) : CubeSpace →ᵃ[ℝ] R4 :=
  (facetParam z i).comp (signedCoordinates i a eps)

theorem cubeFrame_injective (z : Z4) (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) : Function.Injective (cubeFrame z i a eps) :=
  (facetParam_injective z i).comp (signedCoordinates_injective i a eps)

theorem cubeFrame_image (z : Z4) (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) : cubeFrame z i a eps '' unitCube (Fin 3) = facet z i := by
  change ((facetParam z i) ∘ signedCoordinates i a eps) '' unitCube (Fin 3) = _
  rw [image_comp, signedCoordinates_image, facetParam_image]

theorem cubeFrame_apply_axis (z : Z4) (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) (u : CubeSpace) (j : Fin 3) :
    cubeFrame z i a eps u (a j).val = (z (a j).val : ℝ) + orient (eps j) (u j) := by
  change facetParam z i (signedCoordinates i a eps u) (a j).val = _
  rw [facetParam_apply, dif_neg (a j).property, signedCoordinates_apply, a.symm_apply_apply]

theorem cubeFrame_axis_zero_iff (z : Z4) (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) (u : CubeSpace) (j : Fin 3) :
    cubeFrame z i a eps u (a j).val =
      (z (a j).val : ℝ) + (if eps j then 1 else 0) ↔ u j = 0 := by
  rw [cubeFrame_apply_axis]
  cases h : eps j
  · change (z (a j).val : ℝ) + u j = (z (a j).val : ℝ) + 0 ↔ u j = 0
    constructor <;> intro h <;> linarith
  · change (z (a j).val : ℝ) + (1 - u j) = (z (a j).val : ℝ) + 1 ↔ u j = 0
    constructor <;> intro h <;> linarith

def standardFan (k : Fin 3) : Set CubeSpace :=
  {u | u ∈ unitCube (Fin 3) ∧ ∃ j : Fin 3, j ≤ k ∧ u j = 0}

theorem standardFan_isPLBall (k : Fin 3) : IsPLBall 2 (standardFan k) := by
  fin_cases k
  · simpa [standardFan, coordinateFace, Fin.exists_fin_succ] using coordinateFace_zero_isPLBall
  · simpa [standardFan, pairFan, Fin.exists_fin_succ] using pairFan_isPLBall
  · simpa [standardFan, tripleFan, Fin.exists_fin_succ, or_assoc] using tripleFan_isPLBall

def placedFan (z : Z4) (i : Fin 4) (a : Fin 3 ≃ FreeCoordinates i)
    (eps : Fin 3 → Bool) (k : Fin 3) : Set R4 :=
  {x | x ∈ facet z i ∧ ∃ j : Fin 3, j ≤ k ∧
    x (a j).val = (z (a j).val : ℝ) + (if eps j then 1 else 0)}

theorem cubeFrame_image_standardFan (z : Z4) (i : Fin 4)
    (a : Fin 3 ≃ FreeCoordinates i) (eps : Fin 3 → Bool) (k : Fin 3) :
    cubeFrame z i a eps '' standardFan k = placedFan z i a eps k := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(cubeFrame_image z i a eps).subset ⟨u, hu.1, rfl⟩, ?_⟩
    obtain ⟨j, hj, huj⟩ := hu.2
    exact ⟨j, hj, (cubeFrame_axis_zero_iff z i a eps u j).mpr huj⟩
  · intro hx
    obtain ⟨u, hu, he⟩ := (cubeFrame_image z i a eps).symm.subset hx.1
    refine ⟨u, ⟨hu, ?_⟩, he⟩
    obtain ⟨j, hj, hxj⟩ := hx.2
    refine ⟨j, hj, (cubeFrame_axis_zero_iff z i a eps u j).mp ?_⟩
    rw [he]
    exact hxj

theorem placedFan_isPLBall (z : Z4) (i : Fin 4)
    (a : Fin 3 ≃ FreeCoordinates i) (eps : Fin 3 → Bool) (k : Fin 3) :
    IsPLBall 2 (placedFan z i a eps k) := by
  have hf := standardFan_isPLBall k
  have hp := hf.isPolyhedron
  have hglobal : IsPiecewiseAffineOn (cubeFrame z i a eps) (univ : Set CubeSpace) :=
    isPiecewiseAffineOn_of_affine (cubeFrame z i a eps) isOpen_univ
  have hlocal : IsPiecewiseAffineOn (cubeFrame z i a eps) (standardFan k) :=
    hglobal.mono_of_isPolyhedron hp (subset_univ _)
  have hm := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp hlocal
    (cubeFrame_injective z i a eps).injOn.bijOn_image
  rw [cubeFrame_image_standardFan] at hm
  exact hf.of_isPLHomeomorphOn hm

theorem projected_placedFan_isPLBall (z : Z4) (i : Fin 4) (hv : ValidFacet z i)
    (a : Fin 3 ≃ FreeCoordinates i) (eps : Fin 3 → Bool) (k : Fin 3) :
    IsPLBall 2 (physicalProjection '' placedFan z i a eps k) := by
  have hf := placedFan_isPLBall z i a eps k
  have hp := hf.isPolyhedron
  have hsub : placedFan z i a eps k ⊆ surface := by
    intro x hx
    exact ⟨z, i, hv, hx.1⟩
  have hinj : InjOn physicalProjection (placedFan z i a eps k) :=
    physicalProjection_injOn_surface.mono hsub
  have hglobal : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  have hlocal : IsPiecewiseAffineOn physicalProjection (placedFan z i a eps k) :=
    hglobal.mono_of_isPolyhedron hp (subset_univ _)
  exact hf.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp hlocal hinj.bijOn_image)

end RauzyN4.BingCubicalFrames
end
end OriginBingCubicalFrames
/- END BingCubicalFrames -/

/- BEGIN BingCubicalAttachment -/
section OriginBingCubicalAttachment

/-! Integer inequalities below are sufficient certificates for equality of
the actual real cubical intersection with a placed corner fan. They do not
contain any topological conclusion. Literal certificates are discharged by
kernel reduction in `BingActualMacroShelling`. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalAttachment

open BingActualCubicalCells BingCubicalFrames R148SteppedSurfaceProjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Address := Z4 × Fin 4

def upper (a : Address) (k : Fin 4) : ℤ := a.1 k + if k = a.2 then 0 else 1

theorem facet_lower {a : Address} {x : R4} (hx : x ∈ facet a.1 a.2) (k : Fin 4) :
    (a.1 k : ℝ) ≤ x k := (hx.1 k).1

theorem facet_upper {a : Address} {x : R4} (hx : x ∈ facet a.1 a.2) (k : Fin 4) :
    x k ≤ (upper a k : ℝ) := by
  by_cases h : k = a.2
  · subst k
    simpa [upper] using hx.2.le
  · simpa [upper, h] using (hx.1 k).2

theorem mem_facet_of_bounds {a : Address} {x : R4}
    (h : ∀ k, (a.1 k : ℝ) ≤ x k ∧ x k ≤ (upper a k : ℝ)) :
    x ∈ facet a.1 a.2 := by
  constructor
  · intro k
    refine ⟨(h k).1, (h k).2.trans ?_⟩
    have hu : upper a k ≤ a.1 k + 1 := by
      unfold upper
      split_ifs <;> omega
    exact_mod_cast hu
  · apply le_antisymm
    · simpa [upper] using (h a.2).2
    · exact (h a.2).1

def faceLower (a : Address) (r : Fin 4) (b : Bool) (k : Fin 4) : ℤ :=
  if k = r then a.1 k + (if b then 1 else 0) else a.1 k

def faceUpper (a : Address) (r : Fin 4) (b : Bool) (k : Fin 4) : ℤ :=
  if k = r then a.1 k + (if b then 1 else 0) else upper a k

theorem face_bounds {a : Address} {x : R4} (hx : x ∈ facet a.1 a.2)
    (r : Fin 4) (b : Bool) (he : x r = (a.1 r : ℝ) + (if b then 1 else 0)) :
    ∀ k, (faceLower a r b k : ℝ) ≤ x k ∧ x k ≤ (faceUpper a r b k : ℝ) := by
  intro k
  by_cases hk : k = r
  · subst k
    have he' : x r = (a.1 r + (if b then 1 else 0) : ℤ) := by
      cases b <;> simpa using he
    constructor
    · simpa [faceLower] using he'.ge
    · simpa [faceUpper] using he'.le
  · simp only [faceLower, faceUpper, if_neg hk]
    exact ⟨facet_lower hx k, facet_upper hx k⟩

def FaceContained (a d : Address) (r : Fin 4) (b : Bool) : Prop :=
  ∀ k : Fin 4, d.1 k ≤ faceLower a r b k ∧ faceUpper a r b k ≤ upper d k

instance (a d : Address) (r : Fin 4) (b : Bool) : Decidable (FaceContained a d r b) := by
  unfold FaceContained
  infer_instance

theorem mem_facet_of_mem_face {a d : Address} {x : R4}
    (hx : x ∈ facet a.1 a.2) (r : Fin 4) (b : Bool)
    (he : x r = (a.1 r : ℝ) + (if b then 1 else 0))
    (hc : FaceContained a d r b) : x ∈ facet d.1 d.2 := by
  apply mem_facet_of_bounds
  intro k
  have hb := face_bounds hx r b he k
  have hl : (d.1 k : ℝ) ≤ (faceLower a r b k : ℝ) := by exact_mod_cast (hc k).1
  have hu : (faceUpper a r b k : ℝ) ≤ (upper d k : ℝ) := by exact_mod_cast (hc k).2
  exact ⟨hl.trans hb.1, hb.2.trans hu⟩

def IntersectionCovered (d a : Address) (axes : Fin 3 → Fin 4)
    (eps : Fin 3 → Bool) (k : Fin 3) : Prop :=
  (∃ r : Fin 4, upper d r < a.1 r ∨ upper a r < d.1 r) ∨
  ∃ j : Fin 3, j ≤ k ∧
    ((eps j = false ∧ upper d (axes j) ≤ a.1 (axes j)) ∨
      (eps j = true ∧ a.1 (axes j) + 1 ≤ d.1 (axes j)))

instance (d a : Address) (axes : Fin 3 → Fin 4) (eps : Fin 3 → Bool) (k : Fin 3) :
    Decidable (IntersectionCovered d a axes eps k) := by
  unfold IntersectionCovered
  infer_instance

theorem inter_subset_placedFan_of_certificate (d a : Address)
    (axes : Fin 3 ≃ FreeCoordinates a.2) (eps : Fin 3 → Bool) (k : Fin 3)
    (hc : IntersectionCovered d a (fun j => (axes j).val) eps k) :
    facet d.1 d.2 ∩ facet a.1 a.2 ⊆ placedFan a.1 a.2 axes eps k := by
  intro x hx
  refine ⟨hx.2, ?_⟩
  rcases hc with ⟨r, h | h⟩ | ⟨j, hj, h | h⟩
  · have h' : (upper d r : ℝ) < (a.1 r : ℝ) := by exact_mod_cast h
    have hl := facet_lower hx.2 r
    have hu := facet_upper hx.1 r
    linarith
  · have h' : (upper a r : ℝ) < (d.1 r : ℝ) := by exact_mod_cast h
    have hl := facet_lower hx.1 r
    have hu := facet_upper hx.2 r
    linarith
  · refine ⟨j, hj, ?_⟩
    have h' : (upper d (axes j).val : ℝ) ≤ (a.1 (axes j).val : ℝ) := by
      exact_mod_cast h.2
    have he : x (axes j).val = (a.1 (axes j).val : ℝ) :=
      le_antisymm ((facet_upper hx.1 _).trans h') (facet_lower hx.2 _)
    simpa [h.1] using he
  · refine ⟨j, hj, ?_⟩
    have h' : (a.1 (axes j).val : ℝ) + 1 ≤ (d.1 (axes j).val : ℝ) := by
      exact_mod_cast h.2
    have he : x (axes j).val = (a.1 (axes j).val : ℝ) + 1 :=
      le_antisymm (hx.2.1 _).2 (h'.trans (facet_lower hx.1 _))
    simpa [h.1] using he

theorem physicalProjection_inter {C D : Set R4} (hC : C ⊆ surface) (hD : D ⊆ surface) :
    (physicalProjection '' C) ∩ (physicalProjection '' D) =
      physicalProjection '' (C ∩ D) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, ⟨z, hz, hzy⟩⟩
    have he : x = z := physicalProjection_injOn_surface (hC hx) (hD hz)
      (hxy.trans hzy.symm)
    subst z
    exact ⟨x, ⟨hx, hz⟩, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩

end RauzyN4.BingCubicalAttachment
end
end OriginBingCubicalAttachment
/- END BingCubicalAttachment -/

/- BEGIN BingActualMacroShelling -/
section OriginBingActualMacroShelling

/-! Actual ball status of all four burn-in-three and all four burn-in-four
macro carriers. One literal 25-cube shelling, its prefixes, and integer
translations suffice. Every attachment equality is proved for the complete
real carrier, before physical projection. `decide` checks only finite
integer inequalities and equality with the original seven-edge tile rule.
-/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualMacroShelling

open BingActualCubicalCells BingCubicalFrames BingCubicalAttachment
open R148SteppedSurfaceProjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev Address := Z4 × Fin 4

def order : Fin 25 → Address :=
  ![(![0, 0, 0, 0], 0),
    (![0, 0, 0, 0], 1),
    (![0, 0, 0, 0], 2),
    (![0, 0, 0, 0], 3),
    (![0, 0, 0, 1], 0),
    (![0, 0, 0, 1], 1),
    (![0, 0, 0, 1], 2),
    (![0, 0, 1, -1], 2),
    (![0, 0, 1, -1], 0),
    (![0, 0, 1, -1], 1),
    (![0, 0, 1, -1], 3),
    (![0, 0, 1, 0], 0),
    (![0, 0, 1, 0], 1),
    (![0, 1, -1, 0], 1),
    (![0, 1, -1, 0], 0),
    (![0, 1, -1, 0], 2),
    (![0, 1, -1, 0], 3),
    (![0, 1, -1, 1], 1),
    (![0, 1, -1, 1], 0),
    (![0, 1, -1, 1], 2),
    (![0, 1, 0, -1], 1),
    (![0, 1, 0, -1], 2),
    (![0, 1, 0, -1], 0),
    (![0, 1, 0, -1], 3),
    (![0, 1, 0, 0], 0)]

def axesCode : Fin 24 → Fin 3 → Fin 4 :=
  ![![0, 2, 3],
    ![0, 1, 3],
    ![0, 1, 2],
    ![3, 1, 2],
    ![0, 3, 2],
    ![0, 1, 3],
    ![3, 0, 1],
    ![2, 1, 3],
    ![0, 2, 3],
    ![0, 1, 2],
    ![2, 3, 1],
    ![0, 2, 3],
    ![2, 0, 3],
    ![1, 2, 3],
    ![0, 1, 3],
    ![0, 1, 2],
    ![2, 3, 0],
    ![1, 3, 2],
    ![0, 1, 3],
    ![2, 3, 0],
    ![1, 3, 0],
    ![1, 2, 3],
    ![0, 1, 2],
    ![1, 2, 3]]

def flags : Fin 24 → Fin 3 → Bool :=
  ![![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![true, false, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![true, false, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false],
    ![true, false, false],
    ![false, false, false],
    ![false, false, false],
    ![true, true, false],
    ![false, true, false],
    ![false, false, false],
    ![false, false, false],
    ![false, false, false]]

def fanIndex : Fin 24 → Fin 3 :=
  ![0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 0, 1, 2, 1, 1, 2, 1, 1, 1, 2, 2]

theorem axesCode_ne (s : Fin 24) (j : Fin 3) :
    axesCode s j ≠ (order s.succ).2 := by
  fin_cases s <;> fin_cases j <;> decide

def freeAxis (s : Fin 24) (j : Fin 3) : FreeCoordinates (order s.succ).2 :=
  ⟨axesCode s j, axesCode_ne s j⟩

theorem freeAxis_bijective (s : Fin 24) : Function.Bijective (freeAxis s) := by
  fin_cases s <;> decide

def frameAxes (s : Fin 24) : Fin 3 ≃ FreeCoordinates (order s.succ).2 :=
  Equiv.ofBijective (freeAxis s) (freeAxis_bijective s)

theorem frameAxes_apply (s : Fin 24) (j : Fin 3) :
    (frameAxes s j).val = axesCode s j := rfl

theorem order_mem (j : Fin 25) :
    order j ∈ R148LiteralMacroVertexOracle.tiles ((0 : Z4), (0 : Fin 4)) 4 := by
  fin_cases j <;> decide

/-- Normalize the proposition only while all address and depth arguments
are variables.  This opaque theorem prevents the elaborator from comparing
expanded stage-four finite sets when its concrete instance is consumed. -/
private theorem valid_of_literal_tile (s t : Z4 × Fin 4) (n : ℕ)
    (hs : ValidFacet s.1 s.2)
    (ht : t ∈ R148LiteralMacroVertexOracle.tiles s n) : ValidFacet t.1 t.2 := by
  have hd : Descendant s n t :=
    (R148LiteralMacroVertexOracle.mem_tiles_iff s t n).mp ht
  exact descendant_valid hs hd

set_option backward.isDefEq.respectTransparency true in
theorem order_valid (j : Fin 25) : ValidFacet (order j).1 (order j).2 := by
  -- Infer this type directly; annotating the concrete membership caused
  -- a deterministic whnf timeout before the generic implication was used.
  have hm := order_mem j
  have hv := valid_of_literal_tile ((0 : Z4), (0 : Fin 4)) (order j) 4
    (valid_zero (0 : Fin 4)) hm
  exact hv

theorem order_facet_subset_surface (j : Fin 25) :
    facet (order j).1 (order j).2 ⊆ surface := by
  intro x hx
  exact ⟨(order j).1, (order j).2, order_valid j, hx⟩

theorem intersection_certificate (s : Fin 24) :
    ∀ j : Fin 25, j.val < s.val + 1 →
      IntersectionCovered (order j) (order s.succ) (axesCode s) (flags s) (fanIndex s) := by
  fin_cases s <;> decide

theorem face_certificate (s : Fin 24) :
    ∀ r : Fin 3, r ≤ fanIndex s → ∃ j : Fin 25, j.val < s.val + 1 ∧
      FaceContained (order s.succ) (order j) (axesCode s r) (flags s r) := by
  fin_cases s <;> decide

def prefixCarrier (m : ℕ) : Set R4 :=
  {x | ∃ j : Fin 25, j.val < m ∧ x ∈ facet (order j).1 (order j).2}

theorem prefixCarrier_subset_surface (m : ℕ) : prefixCarrier m ⊆ surface := by
  rintro x ⟨j, hj, hx⟩
  exact order_facet_subset_surface j hx

theorem prefixCarrier_one : prefixCarrier 1 = facet (order 0).1 (order 0).2 := by
  ext x
  constructor
  · rintro ⟨j, hj, hx⟩
    have he : j = 0 := Fin.ext (by omega)
    simpa only [he] using hx
  · intro hx
    exact ⟨0, by decide, hx⟩

theorem prefixCarrier_succ (s : Fin 24) :
    prefixCarrier (s.val + 2) = prefixCarrier (s.val + 1) ∪
      facet (order s.succ).1 (order s.succ).2 := by
  ext x
  constructor
  · rintro ⟨j, hj, hx⟩
    by_cases h : j.val < s.val + 1
    · exact Or.inl ⟨j, h, hx⟩
    · have he : j = s.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      exact Or.inr (he ▸ hx)
  · rintro (⟨j, hj, hx⟩ | hx)
    · exact ⟨j, by omega, hx⟩
    · exact ⟨s.succ, by simp only [Fin.val_succ]; omega, hx⟩

theorem attachment_eq (s : Fin 24) :
    prefixCarrier (s.val + 1) ∩ facet (order s.succ).1 (order s.succ).2 =
      placedFan (order s.succ).1 (order s.succ).2 (frameAxes s) (flags s) (fanIndex s) := by
  ext x
  constructor
  · rintro ⟨⟨j, hj, hx⟩, hn⟩
    exact inter_subset_placedFan_of_certificate (order j) (order s.succ)
      (frameAxes s) (flags s) (fanIndex s) (intersection_certificate s j hj) ⟨hx, hn⟩
  · intro hx
    obtain ⟨r, hr, he⟩ := hx.2
    obtain ⟨j, hj, hc⟩ := face_certificate s r hr
    exact ⟨⟨j, hj, mem_facet_of_mem_face hx.1 (axesCode s r) (flags s r) he hc⟩, hx.1⟩

theorem attachment_isPLBall (s : Fin 24) :
    IsPLBall 2 ((physicalProjection '' prefixCarrier (s.val + 1)) ∩
      (physicalProjection '' facet (order s.succ).1 (order s.succ).2)) := by
  rw [physicalProjection_inter (prefixCarrier_subset_surface _) (order_facet_subset_surface _),
    attachment_eq]
  exact projected_placedFan_isPLBall _ _ (order_valid s.succ)
    (frameAxes s) (flags s) (fanIndex s)

theorem prefix_isPLBall (m : ℕ) : 0 < m → m ≤ 25 →
    IsPLBall 3 (physicalProjection '' prefixCarrier m) := by
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hpos hsize
    by_cases hm : m = 0
    · subst m
      rw [prefixCarrier_one]
      exact projected_facet_isPLBall _ _ (order_valid 0)
    · let s : Fin 24 := ⟨m - 1, by omega⟩
      have hs : s.val + 1 = m := by dsimp [s]; omega
      have hs' : s.val + 2 = m + 1 := by omega
      have hp : IsPLBall 3 (physicalProjection '' prefixCarrier (s.val + 1)) := by
        rw [hs]
        exact ih (by omega) (by omega)
      have hnext : IsPLBall 3 (physicalProjection '' prefixCarrier (s.val + 2)) := by
        rw [prefixCarrier_succ, image_union]
        exact isPLBall_union_of_disk_intersection hp
          (projected_facet_isPLBall _ _ (order_valid s.succ)) (attachment_isPLBall s)
      simpa only [hs'] using hnext

def prefixTiles (m : ℕ) : Finset Address :=
  ((Finset.univ : Finset (Fin 25)).filter fun j => j.val < m).image order

theorem mem_prefixTiles_iff (a : Address) (m : ℕ) :
    a ∈ prefixTiles m ↔ ∃ j : Fin 25, j.val < m ∧ order j = a := by
  simp only [prefixTiles, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

def shiftAddress (v : Z4) (a : Address) : Address := (v + a.1, a.2)

theorem facet_translate (v z : Z4) (i : Fin 4) :
    (fun x : R4 => latticeVec v + x) '' facet z i = facet (v + z) i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor
    · intro k
      change (↑(v k + z k) : ℝ) ≤ (v k : ℝ) + x k ∧
        (v k : ℝ) + x k ≤ (↑(v k + z k) : ℝ) + 1
      rw [Int.cast_add]
      constructor <;> linarith [(hx.1 k).1, (hx.1 k).2]
    · change (v i : ℝ) + x i = (↑(v i + z i) : ℝ)
      rw [Int.cast_add, hx.2]
  · intro hy
    refine ⟨y - latticeVec v, ?_, ?_⟩
    · constructor
      · intro k
        have hlo : (v k : ℝ) + (z k : ℝ) ≤ y k := by
          simpa only [Pi.add_apply, Int.cast_add] using (hy.1 k).1
        have hhi : y k ≤ (v k : ℝ) + (z k : ℝ) + 1 := by
          simpa only [Pi.add_apply, Int.cast_add] using (hy.1 k).2
        change (z k : ℝ) ≤ y k - (v k : ℝ) ∧ y k - (v k : ℝ) ≤ (z k : ℝ) + 1
        constructor <;> linarith
      · have he : y i = (v i : ℝ) + (z i : ℝ) := by
          simpa only [Pi.add_apply, Int.cast_add] using hy.2
        change y i - (v i : ℝ) = (z i : ℝ)
        linarith
    · ext k
      change (v k : ℝ) + (y k - (v k : ℝ)) = y k
      ring

theorem carrier_eq_translated_prefix (n : ℕ) (i : Fin 4) (v : Z4) (m : ℕ)
    (ht : R148LiteralMacroVertexOracle.tiles ((0 : Z4), i) n =
      (prefixTiles m).image (shiftAddress v)) :
    generatedCarrier n i = (fun x : R4 => latticeVec v + x) '' prefixCarrier m := by
  rw [← R148LiteralMacroVertexOracle.macroCarrier_zero]
  ext x
  constructor
  · rintro ⟨a, ha, hxa⟩
    rw [ht] at ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := (mem_prefixTiles_iff d m).mp hd
    have hx : x ∈ (fun y : R4 => latticeVec v + y) ''
        facet (order j).1 (order j).2 := by
      rw [facet_translate]
      exact hxa
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, ⟨j, hj, hy⟩, rfl⟩
  · rintro ⟨y, ⟨j, hj, hy⟩, rfl⟩
    refine ⟨shiftAddress v (order j), ?_, ?_⟩
    · rw [ht]
      exact Finset.mem_image.mpr ⟨order j, (mem_prefixTiles_iff _ _).mpr ⟨j, hj, rfl⟩, rfl⟩
    · exact (facet_translate v (order j).1 (order j).2).subset ⟨y, hy, rfl⟩

def euclideanTranslation (v : E3) : E3 →ᵃ[ℝ] E3 :=
  AffineMap.const ℝ E3 v + AffineMap.id ℝ E3

theorem isPLBall_translate {m : ℕ} {C : Set E3} (hC : IsPLBall m C) (v : E3) :
    IsPLBall m ((fun x : E3 => v + x) '' C) := by
  have hglobal : IsPiecewiseAffineOn (euclideanTranslation v) (univ : Set E3) :=
    isPiecewiseAffineOn_of_affine (euclideanTranslation v) isOpen_univ
  have hlocal : IsPiecewiseAffineOn (euclideanTranslation v) C :=
    hglobal.mono_of_isPolyhedron hC.isPolyhedron (subset_univ _)
  have hinj : Function.Injective (euclideanTranslation v) := by
    intro x y h
    change v + x = v + y at h
    exact add_left_cancel h
  exact hC.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hC.isPolyhedron hlocal
      hinj.injOn.bijOn_image)

theorem projected_macro_isPLBall_of_literal_table (n : ℕ) (i : Fin 4) (v : Z4) (m : ℕ)
    (hpos : 0 < m) (hsize : m ≤ 25)
    (ht : R148LiteralMacroVertexOracle.tiles ((0 : Z4), i) n =
      (prefixTiles m).image (shiftAddress v)) :
    IsPLBall 3 (physicalProjection '' generatedCarrier n i) := by
  rw [carrier_eq_translated_prefix n i v m ht]
  have he : physicalProjection '' ((fun x : R4 => latticeVec v + x) '' prefixCarrier m) =
      (fun x : E3 => physicalProjection (latticeVec v) + x) ''
        (physicalProjection '' prefixCarrier m) := by
    simp only [image_image]
    congr 1
    funext x
    exact physicalProjection.map_add _ _
  rw [he]
  exact isPLBall_translate (prefix_isPLBall m hpos hsize) _

/-- Four actual burn-in-three macro prototypes, with no cell-ball premise. -/
theorem macro_three_isPLBall (i : Fin 4) :
    IsPLBall 3 (physicalProjection '' generatedCarrier 3 i) := by
  fin_cases i
  · exact projected_macro_isPLBall_of_literal_table 3 0 0 13 (by decide) (by decide) (by decide)
  · exact projected_macro_isPLBall_of_literal_table 3 1 ![0, 1, -1, 0] 7
      (by decide) (by decide) (by decide)
  · exact projected_macro_isPLBall_of_literal_table 3 2 ![0, 1, 0, -1] 4
      (by decide) (by decide) (by decide)
  · exact projected_macro_isPLBall_of_literal_table 3 3 ![0, 1, 0, 0] 1
      (by decide) (by decide) (by decide)

/-- Four actual burn-in-four macro prototypes, with no cell-ball premise. -/
theorem macro_four_isPLBall (i : Fin 4) :
    IsPLBall 3 (physicalProjection '' generatedCarrier 4 i) := by
  fin_cases i
  · exact projected_macro_isPLBall_of_literal_table 4 0 0 25 (by decide) (by decide) (by decide)
  · exact projected_macro_isPLBall_of_literal_table 4 1 ![1, -1, 0, 0] 13
      (by decide) (by decide) (by decide)
  · exact projected_macro_isPLBall_of_literal_table 4 2 ![1, 0, -1, 0] 7
      (by decide) (by decide) (by decide)
  · exact projected_macro_isPLBall_of_literal_table 4 3 ![1, 0, 0, -1] 4
      (by decide) (by decide) (by decide)

end RauzyN4.BingActualMacroShelling
end
end OriginBingActualMacroShelling
/- END BingActualMacroShelling -/
