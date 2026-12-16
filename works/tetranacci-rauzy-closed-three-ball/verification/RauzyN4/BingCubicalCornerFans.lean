import RauzyN4.BingActualCubicalCells
import DifferentialGeometry.Topology.PiecewiseLinear.PLPath

/-!
The three standard cubical attachments are actual PL disks. These are
explicit finite geometric producers, not a shelling oracle. Two faces
project to a rectangle; three faces project to a hexagon. The inverse PL
maps are obtained from the paid injective-piecewise-affine image theorem.
-/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCubicalCornerFans

open BingActualCubicalCells

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

abbrev Plane := Fin 2 → ℝ
abbrev CubeSpace := Fin 3 → ℝ

private theorem cube_lo {x : CubeSpace} (hx : x ∈ unitCube (Fin 3)) (i : Fin 3) :
    (0 : ℝ) ≤ x i := hx.1 i

private theorem cube_hi {x : CubeSpace} (hx : x ∈ unitCube (Fin 3)) (i : Fin 3) :
    x i ≤ (1 : ℝ) := hx.2 i

def coordinateFace (i : Fin 3) : Set CubeSpace :=
  {x | x ∈ unitCube (Fin 3) ∧ x i = 0}

def pairFan : Set CubeSpace :=
  {x | x ∈ unitCube (Fin 3) ∧ (x 0 = 0 ∨ x 1 = 0)}

def tripleFan : Set CubeSpace :=
  {x | x ∈ unitCube (Fin 3) ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0)}

theorem coordinateFace_isHPolytope (i : Fin 3) : IsHPolytope (coordinateFace i) := by
  have h := (unitCube_isHPolytope (Fin 3)).inter_preimage
    (isHPolytope_Icc (a := (0 : ℝ)) (b := 0))
    (LinearMap.proj i : CubeSpace →ₗ[ℝ] ℝ).toAffineMap
  have he : unitCube (Fin 3) ∩
      (LinearMap.proj i : CubeSpace →ₗ[ℝ] ℝ).toAffineMap ⁻¹' Icc (0 : ℝ) 0 =
      coordinateFace i := by
    ext x
    change (x ∈ unitCube (Fin 3) ∧ (0 ≤ x i ∧ x i ≤ 0)) ↔
      (x ∈ unitCube (Fin 3) ∧ x i = 0)
    exact and_congr Iff.rfl (by
      constructor
      · intro h
        exact le_antisymm h.2 h.1
      · intro h
        rw [h]
        exact ⟨le_rfl, le_rfl⟩)
  exact he ▸ h

theorem pairFan_isPolyhedron : IsPolyhedron pairFan := by
  have he : pairFan = coordinateFace 0 ∪ coordinateFace 1 := by
    ext x
    simp only [pairFan, coordinateFace, mem_union, mem_setOf_eq, and_or_left]
  rw [he]
  exact (coordinateFace_isHPolytope 0).isPolyhedron.union
    (coordinateFace_isHPolytope 1).isPolyhedron

theorem tripleFan_isPolyhedron : IsPolyhedron tripleFan := by
  have he : tripleFan = pairFan ∪ coordinateFace 2 := by
    ext x
    simp only [tripleFan, pairFan, coordinateFace, mem_union, mem_setOf_eq,
      and_or_left, or_assoc]
  rw [he]
  exact pairFan_isPolyhedron.union (coordinateFace_isHPolytope 2).isPolyhedron

def singleLift : Plane →ₗ[ℝ] CubeSpace where
  toFun u := ![0, u 0, u 1]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

theorem coordinateFace_zero_isPLBall : IsPLBall 2 (coordinateFace 0) := by
  have bij : BijOn singleLift (unitCube (Fin 2)) (coordinateFace 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro i
        fin_cases i
        · change (0 : ℝ) ≤ 0
          exact le_rfl
        · exact hu.1 0
        · exact hu.1 1
      · intro i
        fin_cases i
        · change (0 : ℝ) ≤ 1
          norm_num
        · exact hu.2 0
        · exact hu.2 1
    · intro u hu v hv huv
      ext i
      fin_cases i
      · exact congrFun huv 1
      · exact congrFun huv 2
    · intro x hx
      refine ⟨![x 1, x 2], ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact cube_lo hx.1 1
        · exact cube_lo hx.1 2
      · intro i
        fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact cube_hi hx.1 1
        · exact cube_hi hx.1 2
      · ext i
        fin_cases i
        · exact hx.2.symm
        · rfl
        · rfl
  exact (unitCube_isPLBall (Fin 2)).of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      (unitCube_isHPolytope (Fin 2)).isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope singleLift.toAffineMap
        (unitCube_isHPolytope (Fin 2))) bij)

theorem box_isHPolytope (ι : Type) [Fintype ι] (a b : ι → ℝ) : IsHPolytope (Icc a b) := by
  classical
  refine ⟨isCompact_Icc, ι × Bool, inferInstance,
    (fun p => if p.2 then LinearMap.proj p.1 else -(LinearMap.proj p.1)),
    (fun p => if p.2 then b p.1 else -a p.1), ?_⟩
  ext x
  constructor
  · rintro ⟨h0, h1⟩ ⟨i, k⟩
    cases k
    · change -x i ≤ -a i
      exact neg_le_neg (h0 i)
    · exact h1 i
  · intro h
    constructor
    · intro i
      have hi := h (i, false)
      change -x i ≤ -a i at hi
      exact neg_le_neg_iff.mp hi
    · intro i
      exact h (i, true)

def pairBox : Set Plane := Icc ![-1, 0] ![1, 1]

theorem pairBox_isPLBall : IsPLBall 2 pairBox := by
  let c : Plane := ![0, 1 / 2]
  have hs : ball c (1 / 4) ⊆ pairBox := by
    intro x hx
    have hh := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp (mem_ball.mp hx).le
    have h0 : |x 0| ≤ (1 / 4 : ℝ) := by simpa [c, Real.dist_eq] using hh 0
    have h1 : |x 1 - 1 / 2| ≤ (1 / 4 : ℝ) := by simpa [c, Real.dist_eq] using hh 1
    have a := abs_le.mp h0
    have b := abs_le.mp h1
    constructor
    · intro i
      fin_cases i
      · change -1 ≤ x 0
        linarith
      · change (0 : ℝ) ≤ x 1
        linarith
    · intro i
      fin_cases i
      · change x 0 ≤ (1 : ℝ)
        linarith
      · change x 1 ≤ (1 : ℝ)
        linarith
  have hc : c ∈ interior pairBox := by
    apply interior_mono hs
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self (by norm_num)
  simpa [pairBox] using (box_isHPolytope (Fin 2) ![-1, 0] ![1, 1]).isPLBall ⟨c, hc⟩

def pairProjection : CubeSpace →ₗ[ℝ] Plane where
  toFun x := ![x 1 - x 0, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

theorem pairProjection_bijOn : BijOn pairProjection pairFan pairBox := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    constructor <;> intro i <;> fin_cases i
    · change -1 ≤ x 1 - x 0
      linarith [cube_lo hx.1 1, cube_hi hx.1 0]
    · exact cube_lo hx.1 2
    · change x 1 - x 0 ≤ 1
      linarith [cube_hi hx.1 1, cube_lo hx.1 0]
    · exact cube_hi hx.1 2
  · intro x hx y hy hxy
    have hd : x 1 - x 0 = y 1 - y 0 := congrFun hxy 0
    have h2 : x 2 = y 2 := congrFun hxy 1
    have h0 : x 0 = y 0 := by
      rcases hx.2 with hx0 | hx1 <;> rcases hy.2 with hy0 | hy1 <;>
        linarith [cube_lo hx.1 0, cube_lo hx.1 1, cube_lo hy.1 0, cube_lo hy.1 1]
    have h1 : x 1 = y 1 := by linarith
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro u hu
    have lo0 : -1 ≤ u 0 := hu.1 0
    have hi0 : u 0 ≤ 1 := hu.2 0
    have lo1 : 0 ≤ u 1 := hu.1 1
    have hi1 : u 1 ≤ 1 := hu.2 1
    by_cases h : 0 ≤ u 0
    · refine ⟨![0, u 0, u 1], ⟨⟨?_, ?_⟩, Or.inl rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp <;> linarith
      · intro i
        fin_cases i <;> simp <;> linarith
      · ext i
        fin_cases i <;> simp [pairProjection]
    · refine ⟨![-u 0, 0, u 1], ⟨⟨?_, ?_⟩, Or.inr rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp <;> linarith
      · intro i
        fin_cases i <;> simp <;> linarith
      · ext i
        fin_cases i <;> simp [pairProjection]

theorem pairFan_isPLBall : IsPLBall 2 pairFan := by
  have hglobal : IsPiecewiseAffineOn pairProjection (univ : Set CubeSpace) :=
    isPiecewiseAffineOn_of_affine pairProjection.toAffineMap isOpen_univ
  have hlocal : IsPiecewiseAffineOn pairProjection pairFan :=
    hglobal.mono_of_isPolyhedron pairFan_isPolyhedron (subset_univ _)
  have hp := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    pairFan_isPolyhedron hlocal pairProjection_bijOn
  exact pairBox_isPLBall.of_isPLHomeomorphOn hp.symm

def hexagon : Set Plane := {u | |u 0| ≤ 1 ∧ |u 1| ≤ 1 ∧ |u 1 - u 0| ≤ 1}

theorem hexagon_isHPolytope : IsHPolytope hexagon := by
  have hc : IsClosed hexagon :=
    (isClosed_le (continuous_apply 0).abs continuous_const).inter
      ((isClosed_le (continuous_apply 1).abs continuous_const).inter
        (isClosed_le ((continuous_apply 1).sub (continuous_apply 0)).abs continuous_const))
  have hs : hexagon ⊆ Icc (-1 : Plane) 1 := by
    intro u hu
    constructor <;> intro i <;> fin_cases i
    · exact (abs_le.mp hu.1).1
    · exact (abs_le.mp hu.2.1).1
    · exact (abs_le.mp hu.1).2
    · exact (abs_le.mp hu.2.1).2
  let l0 : Plane →ₗ[ℝ] ℝ := LinearMap.proj 0
  let l1 : Plane →ₗ[ℝ] ℝ := LinearMap.proj 1
  refine ⟨isCompact_Icc.of_isClosed_subset hc hs, Fin 6, inferInstance,
    ![l0, -l0, l1, -l1, l1 - l0, l0 - l1],
    (fun _ => 1), ?_⟩
  ext u
  constructor
  · intro hu i
    have h0 := abs_le.mp hu.1
    have h1 := abs_le.mp hu.2.1
    have hd := abs_le.mp hu.2.2
    fin_cases i <;> dsimp [l0, l1] <;> linarith
  · intro hu
    have h0 : u 0 ≤ 1 := hu 0
    have h0' : -u 0 ≤ 1 := hu 1
    have h1 : u 1 ≤ 1 := hu 2
    have h1' : -u 1 ≤ 1 := hu 3
    have hd : u 1 - u 0 ≤ 1 := hu 4
    have hd' : u 0 - u 1 ≤ 1 := hu 5
    refine ⟨abs_le.mpr ⟨?_, h0⟩, abs_le.mpr ⟨?_, h1⟩, abs_le.mpr ⟨?_, hd⟩⟩ <;>
      linarith

theorem hexagon_isPLBall : IsPLBall 2 hexagon := by
  have hs : ball (0 : Plane) (1 / 4) ⊆ hexagon := by
    intro u hu
    have hh := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp (mem_ball.mp hu).le
    have h0 : |u 0| ≤ (1 / 4 : ℝ) := by simpa [Real.dist_eq] using hh 0
    have h1 : |u 1| ≤ (1 / 4 : ℝ) := by simpa [Real.dist_eq] using hh 1
    have a := abs_le.mp h0
    have b := abs_le.mp h1
    refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
  have h0 : (0 : Plane) ∈ interior hexagon := by
    apply interior_mono hs
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self (by norm_num)
  simpa using hexagon_isHPolytope.isPLBall ⟨0, h0⟩

def tripleProjection : CubeSpace →ₗ[ℝ] Plane where
  toFun x := ![x 1 - x 0, x 2 - x 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

theorem tripleProjection_bijOn : BijOn tripleProjection tripleFan hexagon := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h0 := cube_lo hx.1 0
    have h1 := cube_lo hx.1 1
    have h2 := cube_lo hx.1 2
    have h0' := cube_hi hx.1 0
    have h1' := cube_hi hx.1 1
    have h2' := cube_hi hx.1 2
    change |x 1 - x 0| ≤ 1 ∧ |x 2 - x 0| ≤ 1 ∧ |(x 2 - x 0) - (x 1 - x 0)| ≤ 1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro x hx y hy hxy
    have h1 : x 1 - x 0 = y 1 - y 0 := congrFun hxy 0
    have h2 : x 2 - x 0 = y 2 - y 0 := congrFun hxy 1
    have diff (k : Fin 3) : x k - y k = x 0 - y 0 := by
      fin_cases k
      · change x 0 - y 0 = x 0 - y 0
        rfl
      · change x 1 - y 1 = x 0 - y 0
        linarith
      · change x 2 - y 2 = x 0 - y 0
        linarith
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i = 0 := by
      rcases hx.2 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, y j = 0 := by
      rcases hy.2 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    have hd : x 0 - y 0 = 0 := by
      linarith [diff i, diff j, cube_lo hx.1 j, cube_lo hy.1 i]
    ext k
    linarith [diff k]
  · intro u hu
    have h0 := abs_le.mp hu.1
    have h1 := abs_le.mp hu.2.1
    have hd := abs_le.mp hu.2.2
    have first (a : 0 ≤ u 0) (b : 0 ≤ u 1) :
        ∃ x ∈ tripleFan, tripleProjection x = u := by
      refine ⟨![0, u 0, u 1], ⟨⟨?_, ?_⟩, Or.inl rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp <;> linarith
      · intro i
        fin_cases i <;> simp <;> linarith
      · ext i
        fin_cases i <;> simp [tripleProjection]
    have second (a : u 0 ≤ 0) (b : u 0 ≤ u 1) :
        ∃ x ∈ tripleFan, tripleProjection x = u := by
      refine ⟨![-u 0, 0, u 1 - u 0], ⟨⟨?_, ?_⟩, Or.inr (Or.inl rfl)⟩, ?_⟩
      · intro i
        fin_cases i <;> simp <;> linarith
      · intro i
        fin_cases i <;> simp <;> linarith
      · ext i
        fin_cases i <;> simp [tripleProjection] <;> ring
    have third (a : u 1 ≤ 0) (b : u 1 ≤ u 0) :
        ∃ x ∈ tripleFan, tripleProjection x = u := by
      refine ⟨![-u 1, u 0 - u 1, 0], ⟨⟨?_, ?_⟩, Or.inr (Or.inr rfl)⟩, ?_⟩
      · intro i
        fin_cases i <;> simp <;> linarith
      · intro i
        fin_cases i <;> simp <;> linarith
      · ext i
        fin_cases i <;> simp [tripleProjection] <;> ring
    by_cases a : 0 ≤ u 0
    · by_cases b : 0 ≤ u 1
      · exact first a b
      · exact third (le_of_lt (lt_of_not_ge b)) (by linarith)
    · by_cases b : u 0 ≤ u 1
      · exact second (le_of_lt (lt_of_not_ge a)) b
      · exact third (by linarith) (le_of_lt (lt_of_not_ge b))

theorem tripleFan_isPLBall : IsPLBall 2 tripleFan := by
  have hglobal : IsPiecewiseAffineOn tripleProjection (univ : Set CubeSpace) :=
    isPiecewiseAffineOn_of_affine tripleProjection.toAffineMap isOpen_univ
  have hlocal : IsPiecewiseAffineOn tripleProjection tripleFan :=
    hglobal.mono_of_isPolyhedron tripleFan_isPolyhedron (subset_univ _)
  have hp := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    tripleFan_isPolyhedron hlocal tripleProjection_bijOn
  exact hexagon_isPLBall.of_isPLHomeomorphOn hp.symm

end RauzyN4.BingCubicalCornerFans
