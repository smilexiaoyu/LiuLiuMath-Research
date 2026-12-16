import RauzyN4.BingCubicalCornerFans
import DifferentialGeometry.Topology.PiecewiseLinear.BallGluingTwo
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import RauzyN4.BingActualCubicalCells
import RauzyN4.R148CubicalCellSemantics
import RauzyN4.R148WholeMacroFaces
set_option Elab.async false

/- BEGIN BingCubicalStaircaseDisk -/
section OriginBingCubicalStaircaseDisk

/-! A genuine nonconvex four-square frame disk. The finite ambient surface
needed by the paid two-dimensional gluing theorem is constructed inside
this proof, from a containing rectangle; it is not an external premise. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalStaircaseDisk

open BingActualCubicalCells BingCubicalCornerFans

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem rectangle_isPLBall (a b : BingCubicalCornerFans.Plane) (hab : ∀ i, a i < b i) :
    IsPLBall 2 (Icc a b) := by
  let U : Set BingCubicalCornerFans.Plane := {x | a 0 < x 0 ∧ x 0 < b 0} ∩ {x | a 1 < x 1 ∧ x 1 < b 1}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const))
  have hsub : U ⊆ Icc a b := by
    intro x hx
    constructor <;> intro i <;> fin_cases i
    · exact hx.1.1.le
    · exact hx.2.1.le
    · exact hx.1.2.le
    · exact hx.2.2.le
  let c : BingCubicalCornerFans.Plane := fun i => (a i + b i) / 2
  have hc : c ∈ U := by
    change (a 0 < (a 0 + b 0) / 2 ∧ (a 0 + b 0) / 2 < b 0) ∧
      (a 1 < (a 1 + b 1) / 2 ∧ (a 1 + b 1) / 2 < b 1)
    have h0 := hab 0
    have h1 := hab 1
    constructor <;> constructor <;> linarith
  have hci : c ∈ interior (Icc a b) := (interior_maximal hsub hU) hc
  simpa using (box_isHPolytope (Fin 2) a b).isPLBall ⟨c, hci⟩

def leftRectangle : Set BingCubicalCornerFans.Plane := Icc ![0, 0] ![1, 2]

def rightRectangle : Set BingCubicalCornerFans.Plane := Icc ![1, -1] ![2, 1]

def staircase : Set BingCubicalCornerFans.Plane := leftRectangle ∪ rightRectangle

def seamMap : ℝ →ᵃ[ℝ] BingCubicalCornerFans.Plane :=
  AffineMap.const ℝ ℝ (![1, 0] : BingCubicalCornerFans.Plane) +
    ({ toFun := fun t => ![0, t]
       map_add' := by intro s t; ext i; fin_cases i <;> simp
       map_smul' := by intro r t; ext i; fin_cases i <;> simp } : ℝ →ₗ[ℝ] BingCubicalCornerFans.Plane).toAffineMap

theorem seamMap_bijOn : BijOn seamMap (Icc (0 : ℝ) 1) (leftRectangle ∩ rightRectangle) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro i <;> fin_cases i <;>
      simp [seamMap] <;> linarith [ht.1, ht.2]
  · intro s hs t ht hst
    have h := congrFun hst 1
    simpa [seamMap] using h
  · intro x hx
    have hx0 : x 0 = 1 := by
      have h0 : x 0 ≤ 1 := hx.1.2 0
      have h1 : 1 ≤ x 0 := hx.2.1 0
      exact le_antisymm h0 h1
    have hlo : 0 ≤ x 1 := hx.1.1 1
    have hhi : x 1 ≤ 1 := hx.2.2 1
    refine ⟨x 1, ⟨hlo, hhi⟩, ?_⟩
    ext i
    fin_cases i
    · simpa [seamMap] using hx0.symm
    · simp [seamMap]

theorem seam_isPLBall : IsPLBall 1 (leftRectangle ∩ rightRectangle) := by
  have hI := isHPolytope_Icc (a := (0 : ℝ)) (b := 1)
  have hPL := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hI.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope seamMap hI) seamMap_bijOn
  exact (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hPL

theorem staircase_isPLBall : IsPLBall 2 staircase := by
  have hL : IsPLBall 2 leftRectangle :=
    rectangle_isPLBall _ _ (by intro i; fin_cases i <;> norm_num)
  have hR : IsPLBall 2 rightRectangle :=
    rectangle_isPLBall _ _ (by intro i; fin_cases i <;> norm_num)
  let B : Set BingCubicalCornerFans.Plane := Icc ![-1, -2] ![3, 3]
  have hB : IsPLBall 2 B :=
    rectangle_isPLBall _ _ (by intro i; fin_cases i <;> norm_num)
  have hLB : leftRectangle ⊆ B := by
    intro x hx
    constructor <;> intro i <;> fin_cases i
    · have h : 0 ≤ x 0 := hx.1 0
      change -1 ≤ x 0
      linarith
    · have h : 0 ≤ x 1 := hx.1 1
      change -2 ≤ x 1
      linarith
    · have h : x 0 ≤ 1 := hx.2 0
      change x 0 ≤ 3
      linarith
    · have h : x 1 ≤ 2 := hx.2 1
      change x 1 ≤ 3
      linarith
  have hRB : rightRectangle ⊆ B := by
    intro x hx
    constructor <;> intro i <;> fin_cases i
    · have h : 1 ≤ x 0 := hx.1 0
      change -1 ≤ x 0
      linarith
    · have h : -1 ≤ x 1 := hx.1 1
      change -2 ≤ x 1
      linarith
    · have h : x 0 ≤ 2 := hx.2 0
      change x 0 ≤ 3
      linarith
    · have h : x 1 ≤ 1 := hx.2 1
      change x 1 ≤ 3
      linarith
  obtain ⟨K, hfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hfin.to_subtype
  have hK : IsPLBall 2 K.space := hKB.symm ▸ hB
  exact hK.isCombinatorialManifoldWithBoundary.isPLBall_union_of_inter_isPLBall_one
    hL hR (hKB.symm ▸ hLB) (hKB.symm ▸ hRB) seam_isPLBall

end RauzyN4.BingCubicalStaircaseDisk
end
end OriginBingCubicalStaircaseDisk
/- END BingCubicalStaircaseDisk -/

/- BEGIN BingCubicalZigzagDisk -/
section OriginBingCubicalZigzagDisk

/-! A three-square strip is a true PL disk, via a single linear projection
onto a rectangle. This is the non-corner-fan three-square shape occurring
among the original burn-in-three whole faces. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalZigzagDisk

open BingActualCubicalCells BingCubicalCornerFans BingCubicalStaircaseDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def firstSquare : Set CubeSpace := Icc ![0, 0, 0] ![1, 1, 0]
def middleSquare : Set CubeSpace := Icc ![0, 1, -1] ![1, 1, 0]
def lastSquare : Set CubeSpace := Icc ![0, 1, -1] ![1, 2, -1]
def zigzag : Set CubeSpace := firstSquare ∪ middleSquare ∪ lastSquare

theorem zigzag_isPolyhedron : IsPolyhedron zigzag :=
  (((box_isHPolytope (Fin 3) ![0, 0, 0] ![1, 1, 0]).isPolyhedron).union
    (box_isHPolytope (Fin 3) ![0, 1, -1] ![1, 1, 0]).isPolyhedron).union
      (box_isHPolytope (Fin 3) ![0, 1, -1] ![1, 2, -1]).isPolyhedron

theorem zigzag_bounds {x : CubeSpace} (hx : x ∈ zigzag) :
    0 ≤ x 0 ∧ x 0 ≤ 1 ∧
      ((0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0) ∨
        (x 1 = 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 0) ∨
        (1 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 2 = -1)) := by
  rcases hx with (hx | hx) | hx
  · have h0 : 0 ≤ x 0 := hx.1 0
    have h0' : x 0 ≤ 1 := hx.2 0
    have h1 : 0 ≤ x 1 := hx.1 1
    have h1' : x 1 ≤ 1 := hx.2 1
    have h2 : 0 ≤ x 2 := hx.1 2
    have h2' : x 2 ≤ 0 := hx.2 2
    exact ⟨h0, h0', Or.inl ⟨h1, h1', le_antisymm h2' h2⟩⟩
  · have h0 : 0 ≤ x 0 := hx.1 0
    have h0' : x 0 ≤ 1 := hx.2 0
    have h1 : 1 ≤ x 1 := hx.1 1
    have h1' : x 1 ≤ 1 := hx.2 1
    have h2 : -1 ≤ x 2 := hx.1 2
    have h2' : x 2 ≤ 0 := hx.2 2
    exact ⟨h0, h0', Or.inr (Or.inl ⟨le_antisymm h1' h1, h2, h2'⟩)⟩
  · have h0 : 0 ≤ x 0 := hx.1 0
    have h0' : x 0 ≤ 1 := hx.2 0
    have h1 : 1 ≤ x 1 := hx.1 1
    have h1' : x 1 ≤ 2 := hx.2 1
    have h2 : -1 ≤ x 2 := hx.1 2
    have h2' : x 2 ≤ -1 := hx.2 2
    exact ⟨h0, h0', Or.inr (Or.inr ⟨h1, h1', le_antisymm h2' h2⟩)⟩

def projection : CubeSpace →ₗ[ℝ] BingCubicalCornerFans.Plane where
  toFun x := ![x 0, x 1 - x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

def rectangle : Set BingCubicalCornerFans.Plane := Icc ![0, 0] ![1, 3]

theorem projection_bijOn : BijOn projection zigzag rectangle := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h0, h0', h⟩ := zigzag_bounds hx
    have hd : 0 ≤ x 1 - x 2 ∧ x 1 - x 2 ≤ 3 := by
      rcases h with ⟨h1, h1', h2⟩ | ⟨h1, h2, h2'⟩ | ⟨h1, h1', h2⟩ <;>
        constructor <;> linarith
    constructor <;> intro i <;> fin_cases i
    · exact h0
    · exact hd.1
    · exact h0'
    · exact hd.2
  · intro x hx y hy hxy
    have h0 : x 0 = y 0 := congrFun hxy 0
    have hd : x 1 - x 2 = y 1 - y 2 := congrFun hxy 1
    obtain ⟨hx0, hx0', hx⟩ := zigzag_bounds hx
    obtain ⟨hy0, hy0', hy⟩ := zigzag_bounds hy
    have he : x 1 = y 1 ∧ x 2 = y 2 := by
      rcases hx with ⟨hx1, hx1', hx2⟩ | ⟨hx1, hx2, hx2'⟩ | ⟨hx1, hx1', hx2⟩ <;>
        rcases hy with ⟨hy1, hy1', hy2⟩ | ⟨hy1, hy2, hy2'⟩ | ⟨hy1, hy1', hy2⟩ <;>
        constructor <;> linarith
    funext i
    fin_cases i
    · exact h0
    · exact he.1
    · exact he.2
  · intro u hu
    have h0 : 0 ≤ u 0 := hu.1 0
    have h0' : u 0 ≤ 1 := hu.2 0
    have h1 : 0 ≤ u 1 := hu.1 1
    have h1' : u 1 ≤ 3 := hu.2 1
    by_cases hl : u 1 ≤ 1
    · refine ⟨![u 0, u 1, 0], Or.inl (Or.inl ?_), ?_⟩
      · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
      · ext i
        fin_cases i <;> simp [projection]
    · by_cases hm : u 1 ≤ 2
      · refine ⟨![u 0, 1, 1 - u 1], Or.inl (Or.inr ?_), ?_⟩
        · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
        · ext i
          fin_cases i <;> simp [projection]
      · refine ⟨![u 0, u 1 - 1, -1], Or.inr ?_, ?_⟩
        · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
        · ext i
          fin_cases i <;> simp [projection] <;> ring

theorem zigzag_isPLBall : IsPLBall 2 zigzag := by
  have hR : IsPLBall 2 rectangle :=
    rectangle_isPLBall _ _ (by intro i; fin_cases i <;> norm_num)
  have hglobal : IsPiecewiseAffineOn projection (univ : Set CubeSpace) :=
    isPiecewiseAffineOn_of_affine projection.toAffineMap isOpen_univ
  have hlocal : IsPiecewiseAffineOn projection zigzag :=
    hglobal.mono_of_isPolyhedron zigzag_isPolyhedron (subset_univ _)
  have hp := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    zigzag_isPolyhedron hlocal projection_bijOn
  exact hR.of_isPLHomeomorphOn hp.symm

end RauzyN4.BingCubicalZigzagDisk
end
end OriginBingCubicalZigzagDisk
/- END BingCubicalZigzagDisk -/

/- BEGIN BingSignedCubicalCellImages -/
section OriginBingSignedCubicalCellImages

/-! Exact signed affine transport of the original twice-centre cubical
codes. Integer division formulas are proved for all signed integer codes;
no numerical or topological oracle is used. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSignedCubicalCellImages

open BingActualCubicalCells R148CubicalCellSemantics

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def signedLinear (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool) : R4 →ₗ[ℝ] R4 where
  toFun x k := (if eps k then -1 else 1) * x (p k)
  map_add' x y := by ext k; simp [mul_add]
  map_smul' r x := by ext k; simp [mul_assoc, mul_comm, mul_left_comm]

def signedMap (v : Z4) (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool) : R4 →ᵃ[ℝ] R4 :=
  AffineMap.const ℝ R4 (latticeVec v) + (signedLinear p eps).toAffineMap

theorem signedMap_apply (v : Z4) (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool)
    (x : R4) (k : Fin 4) :
    signedMap v p eps x k = (v k : ℝ) + if eps k then -x (p k) else x (p k) := by
  change (v k : ℝ) + (if eps k then -1 else 1) * x (p k) = _
  cases h : eps k <;> simp [h]

theorem signedMap_injective (v : Z4) (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool) :
    Function.Injective (signedMap v p eps) := by
  intro x y hxy
  ext j
  have hk := congrFun hxy (p.symm j)
  simp only [signedMap_apply, p.apply_symm_apply] at hk
  cases h : eps (p.symm j) <;> simp [h] at hk <;> linarith

def mapCode (v : Z4) (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool) (u : Z4) : Z4 :=
  fun k => 2 * v k + if eps k then -u (p k) else u (p k)

theorem mapCode_lower (v : Z4) (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool)
    (u : Z4) (k : Fin 4) :
    mapCode v p eps u k / 2 =
      if eps k then v k - (u (p k) + 1) / 2 else v k + u (p k) / 2 := by
  unfold mapCode
  split_ifs <;> omega

theorem mapCode_upper (v : Z4) (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool)
    (u : Z4) (k : Fin 4) :
    (mapCode v p eps u k + 1) / 2 =
      if eps k then v k - u (p k) / 2 else v k + (u (p k) + 1) / 2 := by
  unfold mapCode
  split_ifs <;> omega

theorem signedMap_image_closedCell (v : Z4) (p : Fin 4 ≃ Fin 4)
    (eps : Fin 4 → Bool) (u : Z4) :
    signedMap v p eps '' closedCell u = closedCell (mapCode v p eps u) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro k
    have hl := (hx (p k)).1
    have hu := (hx (p k)).2
    change ((mapCode v p eps u k / 2 : ℤ) : ℝ) ≤ signedMap v p eps x k ∧
      signedMap v p eps x k ≤ (((mapCode v p eps u k + 1) / 2 : ℤ) : ℝ)
    rw [mapCode_lower, mapCode_upper, signedMap_apply]
    cases h : eps k <;> simp [h] <;> constructor <;> linarith
  · intro hy
    let x : R4 := fun j => if eps (p.symm j)
      then (v (p.symm j) : ℝ) - y (p.symm j)
      else y (p.symm j) - (v (p.symm j) : ℝ)
    have hx : x ∈ closedCell u := by
      intro j
      have hh := hy (p.symm j)
      change ((mapCode v p eps u (p.symm j) / 2 : ℤ) : ℝ) ≤ y (p.symm j) ∧
        y (p.symm j) ≤ (((mapCode v p eps u (p.symm j) + 1) / 2 : ℤ) : ℝ) at hh
      rw [mapCode_lower, mapCode_upper, p.apply_symm_apply] at hh
      change ((u j / 2 : ℤ) : ℝ) ≤ x j ∧ x j ≤ (((u j + 1) / 2 : ℤ) : ℝ)
      dsimp [x]
      cases h : eps (p.symm j) <;> simp [h] at hh ⊢ <;>
        constructor <;> linarith [hh.1, hh.2]
    refine ⟨x, hx, ?_⟩
    ext k
    rw [signedMap_apply]
    dsimp [x]
    rw [p.symm_apply_apply]
    cases h : eps k <;> simp [h] <;> ring

def cellUnion (s : Finset Z4) : Set R4 := ⋃ u ∈ s, closedCell u

theorem signedMap_image_cellUnion (v : Z4) (p : Fin 4 ≃ Fin 4)
    (eps : Fin 4 → Bool) (s : Finset Z4) :
    signedMap v p eps '' cellUnion s = cellUnion (s.image (mapCode v p eps)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hu, hxu⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨mapCode v p eps u, mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    · exact (signedMap_image_closedCell v p eps u).subset ⟨x, hxu, rfl⟩
  · intro hy
    obtain ⟨w, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hw, hyw⟩ := mem_iUnion.mp hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨x, hx, rfl⟩ := (signedMap_image_closedCell v p eps u).symm.subset hyw
    exact ⟨x, mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu, hx⟩⟩, rfl⟩

theorem isPLBall_image_affine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ} {C : Set E} (hC : IsPLBall n C) (A : E →ᵃ[ℝ] F)
    (hA : Function.Injective A) : IsPLBall n (A '' C) := by
  have hglobal : IsPiecewiseAffineOn A (univ : Set E) :=
    isPiecewiseAffineOn_of_affine A isOpen_univ
  have hlocal : IsPiecewiseAffineOn A C :=
    hglobal.mono_of_isPolyhedron hC.isPolyhedron (subset_univ _)
  exact hC.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hC.isPolyhedron hlocal
      hA.injOn.bijOn_image)

theorem isPLBall_signed_cellUnion {n : ℕ} {s : Finset Z4}
    (hs : IsPLBall n (cellUnion s)) (v : Z4) (p : Fin 4 ≃ Fin 4) (eps : Fin 4 → Bool) :
    IsPLBall n (cellUnion (s.image (mapCode v p eps))) := by
  rw [← signedMap_image_cellUnion]
  exact isPLBall_image_affine hs (signedMap v p eps) (signedMap_injective v p eps)

end RauzyN4.BingSignedCubicalCellImages
end
end OriginBingSignedCubicalCellImages
/- END BingSignedCubicalCellImages -/

/- BEGIN BingCubicalFaceModels -/
section OriginBingCubicalFaceModels

/-! Five explicit PL disks, represented in the original closedCell code.
They suffice for all 76 complete burn-in-three pair faces. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalFaceModels

open BingActualCubicalCells BingCubicalCornerFans BingCubicalStaircaseDisk
open BingSignedCubicalCellImages R148CubicalCellSemantics

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def lift2 : BingCubicalCornerFans.Plane →ₗ[ℝ] R4 where
  toFun u := ![u 0, u 1, 0, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

def lift3 : CubeSpace →ₗ[ℝ] R4 where
  toFun u := ![u 0, u 1, u 2, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

theorem lift2_injective : Function.Injective lift2 := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

theorem lift3_injective : Function.Injective lift3 := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2

theorem mem_image_lift2 (S : Set BingCubicalCornerFans.Plane) (x : R4) :
    x ∈ lift2 '' S ↔ ![x 0, x 1] ∈ S ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, rfl, rfl⟩
    change ![u 0, u 1] ∈ S
    have he : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    exact he.symm ▸ hu
  · rintro ⟨hx, h2, h3⟩
    refine ⟨![x 0, x 1], hx, ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm

theorem mem_image_lift3 (S : Set CubeSpace) (x : R4) :
    x ∈ lift3 '' S ↔ ![x 0, x 1, x 2] ∈ S ∧ x 3 = 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, rfl⟩
    change ![u 0, u 1, u 2] ∈ S
    have he : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
    exact he.symm ▸ hu
  · rintro ⟨hx, h3⟩
    refine ⟨![x 0, x 1, x 2], hx, ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact h3.symm

def modelCodes : Fin 5 → Finset Z4 :=
  ![{![1, 1, 0, 0]},
    {![1, 1, 0, 0], ![1, 3, 0, 0]},
    {![0, 1, 1, 0], ![1, 0, 1, 0]},
    {![1, 1, 0, 0], ![1, 2, -1, 0], ![1, 3, -2, 0]},
    {![1, 1, 0, 0], ![1, 3, 0, 0], ![3, -1, 0, 0], ![3, 1, 0, 0]}]

private theorem point_bounds (a t : ℝ) : (a ≤ t ∧ t ≤ a) ↔ t = a :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩

private theorem split_bounds (a c b t : ℝ) (hac : a ≤ c) (hcb : c ≤ b) :
    ((a ≤ t ∧ t ≤ c) ∨ (c ≤ t ∧ t ≤ b)) ↔ (a ≤ t ∧ t ≤ b) := by
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨h0, h1.trans hcb⟩
    · exact ⟨hac.trans h0, h1⟩
  · intro h
    by_cases ht : t ≤ c
    · exact Or.inl ⟨h.1, ht⟩
    · exact Or.inr ⟨(lt_of_not_ge ht).le, h.2⟩

private theorem cell_lift2 (a b : ℤ) :
    R148CubicalCellSemantics.closedCell ![a,b,0,0] =
      lift2 '' Icc
        (![((a/2 : ℤ) : ℝ), ((b/2 : ℤ) : ℝ)] : BingCubicalCornerFans.Plane)
        ![(((a+1)/2 : ℤ) : ℝ), (((b+1)/2 : ℤ) : ℝ)] := by
  ext x
  rw [mem_image_lift2]
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i
      fin_cases i
      · exact (h 0).1
      · exact (h 1).1
    · intro i
      fin_cases i
      · exact (h 0).2
      · exact (h 1).2
    · exact le_antisymm (by simpa using (h 2).2) (by simpa using (h 2).1)
    · exact le_antisymm (by simpa using (h 3).2) (by simpa using (h 3).1)
  · rintro ⟨⟨hl,hu⟩,h2,h3⟩
    intro i
    fin_cases i
    · exact ⟨hl 0,hu 0⟩
    · exact ⟨hl 1,hu 1⟩
    · norm_num
      change (0 : ℝ) ≤ x 2 ∧ x 2 ≤ 0
      exact ⟨h2.ge,h2.le⟩
    · norm_num
      change (0 : ℝ) ≤ x 3 ∧ x 3 ≤ 0
      exact ⟨h3.ge,h3.le⟩

private theorem cell_lift3 (a b c : ℤ) :
    R148CubicalCellSemantics.closedCell ![a,b,c,0] =
      lift3 '' Icc
        (![((a/2 : ℤ) : ℝ), ((b/2 : ℤ) : ℝ), ((c/2 : ℤ) : ℝ)] : CubeSpace)
        ![(((a+1)/2 : ℤ) : ℝ), (((b+1)/2 : ℤ) : ℝ), (((c+1)/2 : ℤ) : ℝ)] := by
  ext x
  rw [mem_image_lift3]
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact (h 0).1
      · exact (h 1).1
      · exact (h 2).1
    · intro i
      fin_cases i
      · exact (h 0).2
      · exact (h 1).2
      · exact (h 2).2
    · exact le_antisymm (by simpa using (h 3).2) (by simpa using (h 3).1)
  · rintro ⟨⟨hl,hu⟩,h3⟩
    intro i
    fin_cases i
    · exact ⟨hl 0,hu 0⟩
    · exact ⟨hl 1,hu 1⟩
    · exact ⟨hl 2,hu 2⟩
    · norm_num
      change (0 : ℝ) ≤ x 3 ∧ x 3 ≤ 0
      exact ⟨h3.ge,h3.le⟩

private theorem unitCube_two_box :
    unitCube (Fin 2) = Icc (![0,0] : BingCubicalCornerFans.Plane) ![1,1] := by
  have z : (![0,0] : BingCubicalCornerFans.Plane) = 0 := by
    funext i
    fin_cases i <;> rfl
  have o : (![1,1] : BingCubicalCornerFans.Plane) = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [z,o]
  rfl

private theorem rectangle_split_y (a b c m d : ℝ) (hcm : c ≤ m) (hmd : m ≤ d) :
    Icc (![a,c] : BingCubicalCornerFans.Plane) ![b,d] =
      Icc ![a,c] ![b,m] ∪ Icc ![a,m] ![b,d] := by
  ext u
  constructor
  · intro h
    by_cases hm : u 1 ≤ m
    · refine Or.inl ⟨h.1,?_⟩
      intro i
      fin_cases i
      · exact h.2 0
      · exact hm
    · refine Or.inr ⟨?_,h.2⟩
      intro i
      fin_cases i
      · exact h.1 0
      · exact (lt_of_not_ge hm).le
  · rintro (h | h)
    · refine ⟨h.1,?_⟩
      intro i
      fin_cases i
      · exact h.2 0
      · exact (h.2 1).trans hmd
    · refine ⟨?_,h.2⟩
      intro i
      fin_cases i
      · exact h.1 0
      · exact hcm.trans (h.1 1)

private theorem pairFan_boxes :
    pairFan = Icc (![0,0,0] : CubeSpace) ![0,1,1] ∪
      Icc ![0,0,0] ![1,0,1] := by
  ext u
  constructor
  · rintro ⟨h,h0 | h1⟩
    · refine Or.inl ⟨?_,?_⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h0.le
        · exact h.2 1
        · exact h.2 2
    · refine Or.inr ⟨?_,?_⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h.2 0
        · exact h1.le
        · exact h.2 2
  · rintro (h | h)
    · refine ⟨⟨?_,?_⟩,Or.inl (le_antisymm (h.2 0) (h.1 0))⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact (h.2 0).trans zero_le_one
        · exact h.2 1
        · exact h.2 2
    · refine ⟨⟨?_,?_⟩,Or.inr (le_antisymm (h.2 1) (h.1 1))⟩
      · intro i
        fin_cases i
        · exact h.1 0
        · exact h.1 1
        · exact h.1 2
      · intro i
        fin_cases i
        · exact h.2 0
        · exact (h.2 1).trans zero_le_one
        · exact h.2 2

theorem model_zero_image : lift2 '' unitCube (Fin 2) = cellUnion (modelCodes 0) := by
  have h := cell_lift2 1 1
  norm_num at h
  rw [unitCube_two_box,← h]
  simp [modelCodes,cellUnion]

theorem model_one_image : lift2 '' Icc (![0, 0] : BingCubicalCornerFans.Plane) ![1, 2] =
    cellUnion (modelCodes 1) := by
  have h0 := cell_lift2 1 1
  have h1 := cell_lift2 1 3
  norm_num at h0 h1
  rw [rectangle_split_y 0 1 0 1 2 (by norm_num) (by norm_num),
    Set.image_union,← h0,← h1]
  simp [modelCodes,cellUnion]

theorem model_two_image : lift3 '' pairFan = cellUnion (modelCodes 2) := by
  have h0 := cell_lift3 0 1 1
  have h1 := cell_lift3 1 0 1
  norm_num at h0 h1
  rw [pairFan_boxes,Set.image_union,← h0,← h1]
  simp [modelCodes,cellUnion,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem model_three_image : lift3 '' BingCubicalZigzagDisk.zigzag = cellUnion (modelCodes 3) := by
  have h0 := cell_lift3 1 1 0
  have h1 := cell_lift3 1 2 (-1)
  have h2 := cell_lift3 1 3 (-2)
  norm_num at h0 h1 h2
  rw [BingCubicalZigzagDisk.zigzag,Set.image_union,Set.image_union]
  change (lift3 '' Icc (![0,0,0] : CubeSpace) ![1,1,0] ∪
    lift3 '' Icc ![0,1,-1] ![1,1,0]) ∪ lift3 '' Icc ![0,1,-1] ![1,2,-1] = _
  rw [← h0,← h1,← h2]
  simp [modelCodes,cellUnion,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
    Set.union_assoc]

theorem model_four_image : lift2 '' staircase = cellUnion (modelCodes 4) := by
  have h0 := cell_lift2 1 1
  have h1 := cell_lift2 1 3
  have h2 := cell_lift2 3 (-1)
  have h3 := cell_lift2 3 1
  norm_num at h0 h1 h2 h3
  rw [staircase,Set.image_union,leftRectangle,rightRectangle,
    rectangle_split_y 0 1 0 1 2 (by norm_num) (by norm_num),
    rectangle_split_y 1 2 (-1) 0 1 (by norm_num) (by norm_num)]
  simp only [Set.image_union]
  rw [← h0,← h1,← h2,← h3]
  simp [modelCodes,cellUnion,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,
    Set.union_assoc]

theorem model_isPLBall (k : Fin 5) : IsPLBall 2 (cellUnion (modelCodes k)) := by
  fin_cases k
  · change IsPLBall 2 (cellUnion (modelCodes (0 : Fin 5)))
    rw [← model_zero_image]
    exact isPLBall_image_affine (unitCube_isPLBall (Fin 2)) lift2.toAffineMap lift2_injective
  · change IsPLBall 2 (cellUnion (modelCodes (1 : Fin 5)))
    rw [← model_one_image]
    exact isPLBall_image_affine
      (rectangle_isPLBall (![0, 0] : BingCubicalCornerFans.Plane) ![1, 2]
        (by intro i; fin_cases i <;> norm_num))
      lift2.toAffineMap lift2_injective
  · change IsPLBall 2 (cellUnion (modelCodes (2 : Fin 5)))
    rw [← model_two_image]
    exact isPLBall_image_affine pairFan_isPLBall lift3.toAffineMap lift3_injective
  · change IsPLBall 2 (cellUnion (modelCodes (3 : Fin 5)))
    rw [← model_three_image]
    exact isPLBall_image_affine BingCubicalZigzagDisk.zigzag_isPLBall
      lift3.toAffineMap lift3_injective
  · change IsPLBall 2 (cellUnion (modelCodes (4 : Fin 5)))
    rw [← model_four_image]
    exact isPLBall_image_affine staircase_isPLBall lift2.toAffineMap lift2_injective

end RauzyN4.BingCubicalFaceModels
end
end OriginBingCubicalFaceModels
/- END BingCubicalFaceModels -/

/- BEGIN BingActualMacroFaceDisks -/
section OriginBingActualMacroFaceDisks

/-! Actual PL disk producers for all complete macro-three pair faces.
No square count, shellability, PL-disk, or finite-table truth is assumed.
All 76 original carriers are reduced to five already constructed disks
by exact signed affine coordinate transport. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualMacroFaceDisks

open BingActualCubicalCells BingSignedCubicalCellImages BingCubicalFaceModels
open R148WholeMacroFaces R148CubicalCellSemantics R148LiteralMacroVertexOracle
open R148SteppedSurfaceProjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure FaceModelData where
  model : Fin 5
  perm : Fin 9
  specialSigns : Bool
  offset : Z4

def permutations : Fin 9 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![0, 2, 1, 3],
    ![0, 2, 3, 1],
    ![0, 3, 1, 2],
    ![2, 0, 1, 3],
    ![2, 0, 3, 1],
    ![2, 3, 0, 1],
    ![3, 0, 1, 2],
    ![3, 2, 0, 1]]

def faceData : FaceId → FaceModelData :=
  ![⟨1, 6, false, ![1, 0, 1, 2]⟩,
    ⟨0, 6, false, ![1, 0, 2, 0]⟩,
    ⟨0, 6, false, ![1, 0, 2, 1]⟩,
    ⟨0, 4, false, ![0, 1, 1, 2]⟩,
    ⟨2, 8, true, ![0, 1, 1, 1]⟩,
    ⟨0, 1, false, ![1, 0, 1, 2]⟩,
    ⟨2, 6, true, ![1, 0, 1, 1]⟩,
    ⟨0, 0, false, ![1, 1, 2, -1]⟩,
    ⟨1, 5, false, ![0, 1, 2, 1]⟩,
    ⟨1, 2, false, ![1, 0, 2, 1]⟩,
    ⟨1, 2, false, ![1, 1, 0, 2]⟩,
    ⟨1, 5, false, ![1, 1, 0, 2]⟩,
    ⟨0, 0, false, ![1, 1, 0, 2]⟩,
    ⟨3, 3, false, ![1, 1, 2, -1]⟩,
    ⟨3, 7, false, ![1, 1, 2, -1]⟩,
    ⟨4, 6, false, ![0, 1, 2, 1]⟩,
    ⟨1, 2, false, ![1, 1, 0, 2]⟩,
    ⟨2, 6, false, ![1, 1, 1, 0]⟩,
    ⟨0, 6, false, ![0, 1, 1, 1]⟩,
    ⟨4, 6, false, ![1, 0, 2, 1]⟩,
    ⟨1, 5, false, ![1, 1, 0, 2]⟩,
    ⟨2, 8, false, ![1, 1, 1, 0]⟩,
    ⟨3, 7, false, ![0, 1, 2, 1]⟩,
    ⟨0, 6, false, ![0, 1, 1, 2]⟩,
    ⟨3, 3, false, ![1, 0, 2, 1]⟩,
    ⟨0, 0, false, ![1, 1, 0, 2]⟩,
    ⟨0, 0, false, ![1, 1, 2, -1]⟩,
    ⟨0, 1, false, ![1, 1, 2, -1]⟩,
    ⟨0, 4, false, ![1, 1, 2, -1]⟩,
    ⟨1, 5, false, ![0, 1, 2, 1]⟩,
    ⟨1, 6, false, ![0, 1, 2, 1]⟩,
    ⟨1, 2, false, ![1, 0, 2, 1]⟩,
    ⟨1, 6, false, ![1, 1, 0, 2]⟩,
    ⟨0, 5, false, ![1, 2, -1, 1]⟩,
    ⟨0, 5, false, ![1, 2, -1, 2]⟩,
    ⟨0, 4, false, ![0, 2, 0, 2]⟩,
    ⟨0, 1, false, ![1, 1, 0, 2]⟩,
    ⟨0, 0, false, ![1, 2, -1, 2]⟩,
    ⟨0, 0, false, ![1, 2, 0, 0]⟩,
    ⟨0, 1, false, ![1, 2, 0, 0]⟩,
    ⟨0, 4, false, ![1, 2, 0, 0]⟩,
    ⟨1, 5, false, ![0, 2, 0, 2]⟩,
    ⟨1, 6, false, ![0, 2, 0, 2]⟩,
    ⟨1, 2, false, ![1, 1, 0, 2]⟩,
    ⟨0, 0, false, ![1, 2, 0, 0]⟩,
    ⟨0, 5, false, ![0, 2, 0, 1]⟩,
    ⟨1, 6, false, ![1, 1, 0, 2]⟩,
    ⟨0, 4, false, ![0, 2, 0, 2]⟩,
    ⟨0, 5, false, ![0, 2, 0, 2]⟩,
    ⟨0, 1, false, ![1, 1, 0, 2]⟩,
    ⟨1, 2, false, ![1, 2, -1, 2]⟩,
    ⟨1, 5, false, ![1, 2, -1, 2]⟩,
    ⟨0, 0, false, ![1, 2, -1, 2]⟩,
    ⟨0, 1, false, ![1, 2, 0, 0]⟩,
    ⟨0, 4, false, ![1, 2, 0, 0]⟩,
    ⟨1, 6, false, ![0, 2, 0, 2]⟩,
    ⟨0, 6, false, ![1, 1, 1, 0]⟩,
    ⟨0, 5, false, ![1, 2, 0, 0]⟩,
    ⟨0, 4, false, ![1, 2, 1, -1]⟩,
    ⟨2, 8, false, ![0, 2, 1, 0]⟩,
    ⟨0, 6, false, ![0, 2, 1, 0]⟩,
    ⟨2, 6, false, ![1, 1, 1, 0]⟩,
    ⟨0, 0, false, ![1, 2, 0, 0]⟩,
    ⟨0, 4, false, ![0, 2, 1, 0]⟩,
    ⟨0, 6, false, ![1, 1, 1, 0]⟩,
    ⟨0, 0, false, ![1, 2, 1, -1]⟩,
    ⟨0, 5, false, ![0, 2, 1, 0]⟩,
    ⟨2, 6, true, ![1, 2, 0, -1]⟩,
    ⟨2, 8, true, ![1, 2, 0, -1]⟩,
    ⟨0, 6, false, ![0, 2, 1, 0]⟩,
    ⟨0, 6, false, ![0, 1, 1, 1]⟩,
    ⟨0, 5, false, ![0, 2, 0, 1]⟩,
    ⟨0, 4, false, ![0, 2, 1, 0]⟩,
    ⟨0, 4, false, ![0, 2, 1, 1]⟩,
    ⟨0, 5, false, ![0, 2, 1, 1]⟩,
    ⟨0, 6, false, ![0, 2, 1, 1]⟩]

theorem permutations_bijective (p : Fin 9) : Function.Bijective (permutations p) := by
  fin_cases p <;> decide

def coordinatePerm (f : FaceId) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (permutations (faceData f).perm) (permutations_bijective _)

def flags (f : FaceId) : Fin 4 → Bool :=
  if (faceData f).specialSigns then ![true, true, false, false] else ![true, true, true, true]

theorem literal_face_binding (f : FaceId) :
    (faceSquares f).toFinset = (modelCodes (faceData f).model).image
      (mapCode (faceData f).offset (coordinatePerm f) (flags f)) := by
  fin_cases f <;> decide

/-- Each entire original pair intersection is a PL disk. -/
theorem whole_face_isPLBall (f : FaceId) : IsPLBall 2 (pairBody f) := by
  have he : pairBody f = cellUnion (faceSquares f).toFinset := by
    rw [whole_face_eq_squares]
    ext x
    simp [cellUnion]
  rw [he, literal_face_binding]
  exact isPLBall_signed_cellUnion (model_isPLBall (faceData f).model)
    (faceData f).offset (coordinatePerm f) (flags f)

/-- Its physical image under the original P and original Euclidean chart is a PL disk. -/
theorem projected_whole_face_isPLBall (f : FaceId) :
    IsPLBall 2 (physicalProjection '' pairBody f) := by
  have hF := whole_face_isPLBall f
  have hsub : pairBody f ⊆ surface := by
    intro x hx
    exact macroCarrier_subset_surface (valid_zero (faceState f).1) 3 hx.1
  have hinj : InjOn physicalProjection (pairBody f) := physicalProjection_injOn_surface.mono hsub
  have hglobal : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  have hlocal : IsPiecewiseAffineOn physicalProjection (pairBody f) :=
    hglobal.mono_of_isPolyhedron hF.isPolyhedron (subset_univ _)
  exact hF.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hF.isPolyhedron hlocal hinj.bijOn_image)

end RauzyN4.BingActualMacroFaceDisks
end
end OriginBingActualMacroFaceDisks
/- END BingActualMacroFaceDisks -/

/- BEGIN BingCubicalSevenSquareDisk -/
section OriginBingCubicalSevenSquareDisk

/-! The seven-square macro-four face is an actual PL disk. A linear
projection embeds it onto a central rectangle with two attached convex
trapezoids. All three pieces and both attaching arcs are constructed here. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalSevenSquareDisk

open BingActualCubicalCells BingCubicalCornerFans BingCubicalStaircaseDisk
open BingSignedCubicalCellImages

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def leftTrapezoid : Set BingCubicalCornerFans.Plane := {u | 0 ≤ u 0 ∧ u 0 ≤ 1 ∧ 0 ≤ u 1 ∧ u 1 ≤ u 0 + 1}
def centerRectangle : Set BingCubicalCornerFans.Plane := Icc ![1, -1] ![2, 3]
def rightTrapezoid : Set BingCubicalCornerFans.Plane := {u | 2 ≤ u 0 ∧ u 0 ≤ 3 ∧ u 0 - 2 ≤ u 1 ∧ u 1 ≤ 2}
def region : Set BingCubicalCornerFans.Plane := leftTrapezoid ∪ centerRectangle ∪ rightTrapezoid

theorem left_isHPolytope : IsHPolytope leftTrapezoid := by
  have hc : IsClosed leftTrapezoid :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le (continuous_apply 0) continuous_const).inter
        ((isClosed_le continuous_const (continuous_apply 1)).inter
          (isClosed_le (continuous_apply 1) ((continuous_apply 0).add continuous_const))))
  have hs : leftTrapezoid ⊆ Icc (![0, 0] : BingCubicalCornerFans.Plane) ![1, 2] := by
    intro u hu
    constructor <;> intro i <;> fin_cases i
    · exact hu.1
    · exact hu.2.2.1
    · exact hu.2.1
    · change u 1 ≤ 2
      linarith [hu.2.1, hu.2.2.2]
  let l0 : BingCubicalCornerFans.Plane →ₗ[ℝ] ℝ := LinearMap.proj 0
  let l1 : BingCubicalCornerFans.Plane →ₗ[ℝ] ℝ := LinearMap.proj 1
  refine ⟨isCompact_Icc.of_isClosed_subset hc hs, Fin 4, inferInstance,
    ![-l0, l0, -l1, l1-l0], ![0, 1, 0, 1], ?_⟩
  ext u
  constructor
  · intro hu i
    fin_cases i <;> dsimp [l0, l1] <;>
      linarith [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  · intro hu
    have h0 : -u 0 ≤ 0 := hu 0
    have h1 : u 0 ≤ 1 := hu 1
    have h2 : -u 1 ≤ 0 := hu 2
    have h3 : u 1-u 0 ≤ 1 := hu 3
    exact ⟨by linarith, h1, by linarith, by linarith⟩

theorem right_isHPolytope : IsHPolytope rightTrapezoid := by
  have hc : IsClosed rightTrapezoid :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le (continuous_apply 0) continuous_const).inter
        ((isClosed_le ((continuous_apply 0).sub continuous_const) (continuous_apply 1)).inter
          (isClosed_le (continuous_apply 1) continuous_const)))
  have hs : rightTrapezoid ⊆ Icc (![2, 0] : BingCubicalCornerFans.Plane) ![3, 2] := by
    intro u hu
    constructor <;> intro i <;> fin_cases i
    · exact hu.1
    · change 0 ≤ u 1
      linarith [hu.1, hu.2.2.1]
    · exact hu.2.1
    · exact hu.2.2.2
  let l0 : BingCubicalCornerFans.Plane →ₗ[ℝ] ℝ := LinearMap.proj 0
  let l1 : BingCubicalCornerFans.Plane →ₗ[ℝ] ℝ := LinearMap.proj 1
  refine ⟨isCompact_Icc.of_isClosed_subset hc hs, Fin 4, inferInstance,
    ![-l0, l0, l0-l1, l1], ![-2, 3, 2, 2], ?_⟩
  ext u
  constructor
  · intro hu i
    fin_cases i <;> dsimp [l0, l1] <;>
      linarith [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  · intro hu
    have h0 : -u 0 ≤ -2 := hu 0
    have h1 : u 0 ≤ 3 := hu 1
    have h2 : u 0-u 1 ≤ 2 := hu 2
    have h3 : u 1 ≤ 2 := hu 3
    exact ⟨by linarith, h1, by linarith, h3⟩

theorem left_isPLBall : IsPLBall 2 leftTrapezoid := by
  let U : Set BingCubicalCornerFans.Plane := {u | 0 < u 0 ∧ u 0 < 1} ∩ {u | 0 < u 1 ∧ u 1 < 1}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const))
  have hs : U ⊆ leftTrapezoid := by
    intro u hu
    exact ⟨hu.1.1.le, hu.1.2.le, hu.2.1.le, by linarith [hu.1.1, hu.2.2]⟩
  have hc : (![1/2, 1/2] : BingCubicalCornerFans.Plane) ∈ interior leftTrapezoid :=
    interior_maximal hs hU (by norm_num [U])
  simpa using left_isHPolytope.isPLBall ⟨_, hc⟩

theorem right_isPLBall : IsPLBall 2 rightTrapezoid := by
  let U : Set BingCubicalCornerFans.Plane := {u | 2 < u 0 ∧ u 0 < 3} ∩ {u | 1 < u 1 ∧ u 1 < 2}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const))
  have hs : U ⊆ rightTrapezoid := by
    intro u hu
    exact ⟨hu.1.1.le, hu.1.2.le, by linarith [hu.1.2, hu.2.1], hu.2.2.le⟩
  have hc : (![5/2, 3/2] : BingCubicalCornerFans.Plane) ∈ interior rightTrapezoid :=
    interior_maximal hs hU (by norm_num [U])
  simpa using right_isHPolytope.isPLBall ⟨_, hc⟩

def verticalSegment (a : ℝ) : Set BingCubicalCornerFans.Plane := {u | u 0 = a ∧ 0 ≤ u 1 ∧ u 1 ≤ 2}

def verticalMap (a : ℝ) : ℝ →ᵃ[ℝ] BingCubicalCornerFans.Plane :=
  AffineMap.const ℝ ℝ (![a, 0] : BingCubicalCornerFans.Plane) +
    ({ toFun := fun t => ![0, t]
       map_add' := by intro s t; ext i; fin_cases i <;> simp
       map_smul' := by intro r t; ext i; fin_cases i <;> simp } : ℝ →ₗ[ℝ] BingCubicalCornerFans.Plane).toAffineMap

theorem vertical_isPLBall (a : ℝ) : IsPLBall 1 (verticalSegment a) := by
  have hb : BijOn (verticalMap a) (Icc (0 : ℝ) 2) (verticalSegment a) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact ⟨by simp [verticalMap], by simpa [verticalMap] using ht.1,
        by simpa [verticalMap] using ht.2⟩
    · intro s hs t ht hst
      simpa [verticalMap] using congrFun hst 1
    · intro u hu
      refine ⟨u 1, ⟨hu.2.1, hu.2.2⟩, ?_⟩
      ext i
      fin_cases i
      · simpa [verticalMap] using hu.1.symm
      · simp [verticalMap]
  have hI := isHPolytope_Icc (a := (0 : ℝ)) (b := 2)
  exact (isPLBall_Icc (by norm_num : (0 : ℝ) < 2)).of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hI.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope (verticalMap a) hI) hb)

theorem left_center_inter : leftTrapezoid ∩ centerRectangle = verticalSegment 1 := by
  ext u
  constructor
  · rintro ⟨hl, hc⟩
    have h0 : 1 ≤ u 0 := hc.1 0
    exact ⟨le_antisymm hl.2.1 h0, hl.2.2.1, by linarith [hl.2.1, hl.2.2.2]⟩
  · intro hu
    refine ⟨⟨by linarith [hu.1], by linarith [hu.1], hu.2.1,
      by linarith [hu.1, hu.2.2]⟩, ?_⟩
    constructor <;> intro i <;> fin_cases i <;> simp <;>
      linarith [hu.1, hu.2.1, hu.2.2]

theorem left_center_right_inter : (leftTrapezoid ∪ centerRectangle) ∩ rightTrapezoid =
    verticalSegment 2 := by
  ext u
  constructor
  · rintro ⟨hl | hc, hr⟩
    · have : False := by linarith [hl.2.1, hr.1]
      exact this.elim
    · have h0 : u 0 ≤ 2 := hc.2 0
      exact ⟨le_antisymm h0 hr.1, by linarith [hr.1, hr.2.2.1], hr.2.2.2⟩
  · intro hu
    refine ⟨Or.inr ?_, ⟨by linarith [hu.1], by linarith [hu.1],
      by linarith [hu.1, hu.2.1], hu.2.2⟩⟩
    constructor <;> intro i <;> fin_cases i <;>
      simp <;> linarith [hu.1, hu.2.1, hu.2.2]

theorem planar_union_in_rectangle {C D : Set BingCubicalCornerFans.Plane} {a b : BingCubicalCornerFans.Plane}
    (hC : IsPLBall 2 C) (hD : IsPLBall 2 D) (hab : ∀ i, a i < b i)
    (hCB : C ⊆ Icc a b) (hDB : D ⊆ Icc a b)
    (hI : IsPLBall 1 (C ∩ D)) : IsPLBall 2 (C ∪ D) := by
  have hB := rectangle_isPLBall a b hab
  obtain ⟨K, hfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hfin.to_subtype
  have hK : IsPLBall 2 K.space := hKB.symm ▸ hB
  exact hK.isCombinatorialManifoldWithBoundary.isPLBall_union_of_inter_isPLBall_one
    hC hD (hKB.symm ▸ hCB) (hKB.symm ▸ hDB) hI

theorem region_isPLBall : IsPLBall 2 region := by
  let B : Set BingCubicalCornerFans.Plane := Icc ![-1, -2] ![4, 4]
  have hab : ∀ i : Fin 2, (![-1, -2] : BingCubicalCornerFans.Plane) i < ![4, 4] i := by
    intro i; fin_cases i <;> norm_num
  have hl : leftTrapezoid ⊆ B := by
    intro u hu
    constructor <;> intro i <;> fin_cases i <;>
      simp <;> linarith [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  have hc : centerRectangle ⊆ B := by
    intro u hu
    have a : 1 ≤ u 0 := hu.1 0
    have b : -1 ≤ u 1 := hu.1 1
    have c : u 0 ≤ 2 := hu.2 0
    have d : u 1 ≤ 3 := hu.2 1
    constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  have hr : rightTrapezoid ⊆ B := by
    intro u hu
    constructor <;> intro i <;> fin_cases i <;>
      simp <;> linarith [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  have hC : IsPLBall 2 centerRectangle :=
    rectangle_isPLBall _ _ (by intro i; fin_cases i <;> norm_num)
  have hLC : IsPLBall 2 (leftTrapezoid ∪ centerRectangle) :=
    planar_union_in_rectangle left_isPLBall hC hab hl hc
      (by rw [left_center_inter]; exact vertical_isPLBall 1)
  exact planar_union_in_rectangle hLC right_isPLBall hab (union_subset hl hc) hr
    (by rw [left_center_right_inter]; exact vertical_isPLBall 2)

def square0 : Set CubeSpace := Icc ![0, 0, 0] ![1, 1, 0]
def square1 : Set CubeSpace := Icc ![0, 1, -1] ![1, 2, -1]
def square2 : Set CubeSpace := Icc ![0, 1, -1] ![1, 1, 0]
def square3 : Set CubeSpace := Icc ![1, -1, 0] ![2, 0, 0]
def square4 : Set CubeSpace := Icc ![1, 0, -1] ![2, 1, -1]
def square5 : Set CubeSpace := Icc ![1, 0, -1] ![2, 0, 0]
def square6 : Set CubeSpace := Icc ![1, 0, -1] ![1, 1, 0]
def sevenPatch : Set CubeSpace := square0 ∪ (square1 ∪ (square2 ∪
  (square3 ∪ (square4 ∪ (square5 ∪ square6)))))

theorem sevenPatch_isPolyhedron : IsPolyhedron sevenPatch :=
  (box_isHPolytope (Fin 3) ![0, 0, 0] ![1, 1, 0]).isPolyhedron.union
    ((box_isHPolytope (Fin 3) ![0, 1, -1] ![1, 2, -1]).isPolyhedron.union
      ((box_isHPolytope (Fin 3) ![0, 1, -1] ![1, 1, 0]).isPolyhedron.union
        ((box_isHPolytope (Fin 3) ![1, -1, 0] ![2, 0, 0]).isPolyhedron.union
          ((box_isHPolytope (Fin 3) ![1, 0, -1] ![2, 1, -1]).isPolyhedron.union
            ((box_isHPolytope (Fin 3) ![1, 0, -1] ![2, 0, 0]).isPolyhedron.union
              (box_isHPolytope (Fin 3) ![1, 0, -1] ![1, 1, 0]).isPolyhedron)))))

theorem sevenPatch_bounds {x : CubeSpace} (hx : x ∈ sevenPatch) :
    (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 0) ∨
    (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 ∧ -1 ≤ x 2 ∧ x 2 ≤ -1) ∨
    (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 0) ∨
    (1 ≤ x 0 ∧ x 0 ≤ 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 0) ∨
    (1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ -1) ∨
    (1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 0 ∧ -1 ≤ x 2 ∧ x 2 ≤ 0) ∨
    (1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 0) := by
  rcases hx with h | h | h | h | h | h | h
  · exact Or.inl ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩
  · exact Or.inr (Or.inl ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h.1 0, h.2 0, h.1 1, h.2 1, h.1 2, h.2 2⟩)))))

def projection : CubeSpace →ₗ[ℝ] BingCubicalCornerFans.Plane where
  toFun x := ![x 0 - x 2, x 1 - x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

theorem projection_mapsTo : MapsTo projection sevenPatch region := by
  intro x hx
  rcases sevenPatch_bounds hx with h | h | h | h | h | h | h
  · exact Or.inl (Or.inl ⟨by dsimp [projection]; linarith [h.1,h.2.2.2.2.1,h.2.2.2.2.2],
      by dsimp [projection]; linarith [h.2.1,h.2.2.2.2.1,h.2.2.2.2.2],
      by dsimp [projection]; linarith [h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2],
      by dsimp [projection]; linarith [h.1,h.2.2.2.1]⟩)
  · apply Or.inl; apply Or.inr
    rcases h with ⟨a,b,c,d,e,f⟩
    constructor <;> intro i <;> fin_cases i <;> simp [projection] <;> linarith
  · rcases h with ⟨a,b,c,d,e,f⟩
    by_cases h0 : x 0 - x 2 ≤ 1
    · apply Or.inl; apply Or.inl
      change 0 ≤ x 0-x 2 ∧ x 0-x 2 ≤ 1 ∧ 0 ≤ x 1-x 2 ∧ x 1-x 2 ≤ x 0-x 2+1
      exact ⟨by linarith,h0,by linarith,by linarith⟩
    · apply Or.inl; apply Or.inr
      constructor <;> intro i <;> fin_cases i <;> simp [projection] <;> linarith
  · apply Or.inl; apply Or.inr
    rcases h with ⟨a,b,c,d,e,f⟩
    constructor <;> intro i <;> fin_cases i <;> simp [projection] <;> linarith
  · apply Or.inr
    rcases h with ⟨a,b,c,d,e,f⟩
    change 2 ≤ x 0-x 2 ∧ x 0-x 2 ≤ 3 ∧ x 0-x 2-2 ≤ x 1-x 2 ∧ x 1-x 2 ≤ 2
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rcases h with ⟨a,b,c,d,e,f⟩
    by_cases h0 : x 0-x 2 ≤ 2
    · apply Or.inl; apply Or.inr
      constructor <;> intro i <;> fin_cases i <;> simp [projection] <;> linarith
    · apply Or.inr
      change 2 ≤ x 0-x 2 ∧ x 0-x 2 ≤ 3 ∧ x 0-x 2-2 ≤ x 1-x 2 ∧ x 1-x 2 ≤ 2
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply Or.inl; apply Or.inr
    rcases h with ⟨a,b,c,d,e,f⟩
    constructor <;> intro i <;> fin_cases i <;> simp [projection] <;> linarith

theorem projection_injOn : InjOn projection sevenPatch := by
  intro x hx y hy hxy
  have h0 : x 0-x 2 = y 0-y 2 := congrFun hxy 0
  have h1 : x 1-x 2 = y 1-y 2 := congrFun hxy 1
  have he : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
    rcases sevenPatch_bounds hx with h | h | h | h | h | h | h <;>
      rcases h with ⟨a,b,c,d,e,f⟩ <;>
      rcases sevenPatch_bounds hy with h | h | h | h | h | h | h <;>
      rcases h with ⟨g,h,i,j,k,l⟩
    all_goals exact ⟨by linarith,by linarith,by linarith⟩
  funext i
  fin_cases i
  · exact he.1
  · exact he.2.1
  · exact he.2.2

theorem projection_surjOn : SurjOn projection sevenPatch region := by
  intro u hu
  have eq_proj (x : CubeSpace) (h0 : x 0-x 2=u 0) (h1 : x 1-x 2=u 1) : projection x=u := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  rcases hu with (hl | hc) | hr
  · by_cases h1 : u 1 ≤ 1
    · refine ⟨![u 0,u 1,0], Or.inl ?_, ?_⟩
      · constructor <;> intro i <;> fin_cases i <;> simp <;>
          linarith [hl.1,hl.2.1,hl.2.2.1]
      · apply eq_proj <;> simp
    · refine ⟨![u 0-u 1+1,1,1-u 1], Or.inr (Or.inr (Or.inl ?_)), ?_⟩
      · constructor <;> intro i <;> fin_cases i <;> simp <;>
          linarith [hl.1,hl.2.1,hl.2.2.1,hl.2.2.2]
      · apply eq_proj <;> simp <;> ring
  · have a : 1 ≤ u 0 := hc.1 0
    have b : -1 ≤ u 1 := hc.1 1
    have c : u 0 ≤ 2 := hc.2 0
    have d : u 1 ≤ 3 := hc.2 1
    by_cases h1 : u 1 ≤ 0
    · refine ⟨![u 0,u 1,0], Or.inr (Or.inr (Or.inr (Or.inl ?_))), ?_⟩
      · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
      · apply eq_proj <;> simp
    · by_cases h2 : u 1 ≤ u 0-1
      · refine ⟨![u 0-u 1,0,-u 1], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))), ?_⟩
        · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
        · apply eq_proj <;> simp
      · by_cases h3 : u 1 ≤ u 0
        · refine ⟨![1,u 1-u 0+1,1-u 0], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))), ?_⟩
          · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
          · apply eq_proj <;> simp <;> ring
        · by_cases h4 : u 1 ≤ 2
          · refine ⟨![u 0-u 1+1,1,1-u 1], Or.inr (Or.inr (Or.inl ?_)), ?_⟩
            · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
            · apply eq_proj <;> simp <;> ring
          · refine ⟨![u 0-1,u 1-1,-1], Or.inr (Or.inl ?_), ?_⟩
            · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
            · apply eq_proj <;> simp
  · by_cases h1 : 1 ≤ u 1
    · refine ⟨![u 0-1,u 1-1,-1], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))), ?_⟩
      · constructor <;> intro i <;> fin_cases i <;> simp <;>
          linarith [hr.1,hr.2.1,hr.2.2.2]
      · apply eq_proj <;> simp
    · refine ⟨![u 0-u 1,0,-u 1], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))), ?_⟩
      · constructor <;> intro i <;> fin_cases i <;> simp <;>
          linarith [hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]
      · apply eq_proj <;> simp

theorem sevenPatch_isPLBall : IsPLBall 2 sevenPatch := by
  have hg : IsPiecewiseAffineOn projection (univ : Set CubeSpace) :=
    isPiecewiseAffineOn_of_affine projection.toAffineMap isOpen_univ
  have hl := hg.mono_of_isPolyhedron sevenPatch_isPolyhedron (subset_univ sevenPatch)
  have hp := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn sevenPatch_isPolyhedron hl
    ⟨projection_mapsTo,projection_injOn,projection_surjOn⟩
  exact region_isPLBall.of_isPLHomeomorphOn hp.symm

end RauzyN4.BingCubicalSevenSquareDisk
end
end OriginBingCubicalSevenSquareDisk
/- END BingCubicalSevenSquareDisk -/
