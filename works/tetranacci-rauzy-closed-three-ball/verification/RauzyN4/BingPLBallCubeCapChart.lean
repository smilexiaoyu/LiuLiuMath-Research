import RauzyN4.BingUnitCubeRelativeCap
import RauzyN4.BingActualCubicalCells
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskExtension
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary

/-!
An existing PL three-ball and any closed PL disk in its boundary give
actual cube coordinates for the boundary-fixed compression. Both closed
disks, including their common rim, are tracked by the chart.
-/

noncomputable section
open Set Filter Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPLBallCubeCapChart

open BingUnitCubeRelativeCap

set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Square := Fin 2 → ℝ

def floorSet : Set X := carrier ∩ {x | x 2 = 0}
def wallSet : Set X :=
  carrier ∩ {x | x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 ∨ x 2 = 1}

private def embedSquare : Square →ₗ[ℝ] X where
  toFun u := ![u 0, u 1, 0]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' s u := by funext i; fin_cases i <;> simp

private theorem square_inj : Function.Injective embedSquare := by
  intro u v h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

private theorem square_image :
    embedSquare '' BingActualCubicalCells.unitCube (Fin 2) = floorSet := by
  ext x
  constructor
  · rintro ⟨u,⟨hl,hu⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,rfl⟩
    · intro i
      fin_cases i
      · exact hl 0
      · exact hl 1
      · exact le_rfl
    · intro i
      fin_cases i
      · exact hu 0
      · exact hu 1
      · exact zero_le_one
  · rintro ⟨⟨hl,hu⟩,hf⟩
    refine ⟨![x 0,x 1], ⟨?_,?_⟩,?_⟩
    · intro i; fin_cases i
      · exact hl 0
      · exact hl 1
    · intro i; fin_cases i
      · exact hu 0
      · exact hu 1
    · funext i
      fin_cases i
      · rfl
      · rfl
      · exact hf.symm

private theorem floor_ball : IsPLBall 2 floorSet := by
  have hsq : IsPLBall 2 (BingActualCubicalCells.unitCube (Fin 2)) := by
    simpa using BingActualCubicalCells.unitCube_isPLBall (Fin 2)
  have hp := BingActualCubicalCells.unitCube_isHPolytope (Fin 2)
  have hm := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope embedSquare.toAffineMap hp) square_inj.injOn.bijOn_image
  change IsPLHomeomorphOn embedSquare _ (embedSquare '' _) at hm
  rw [square_image] at hm
  exact hsq.of_isPLHomeomorphOn hm

private theorem carrier_ball : IsPLBall 3 carrier := by
  simpa only [Fintype.card_fin, BingActualCubicalCells.unitCube, carrier] using
    BingActualCubicalCells.unitCube_isPLBall (Fin 3)

private theorem wall_closed : IsClosed wallSet := by
  have hc (i : Fin 3) (t : ℝ) : IsClosed {x : X | x i = t} :=
    isClosed_eq (continuous_apply i) continuous_const
  exact (show IsClosed carrier from isClosed_Icc).inter
    ((hc 0 0).union ((hc 0 1).union ((hc 1 0).union ((hc 1 1).union (hc 2 1)))))

theorem wallSet_eq_closure : wallSet = closure (frontier carrier \ floorSet) := by
  have cubeClosed : IsClosed carrier := isClosed_Icc
  have hneq0 : (0 : Fin 3) ≠ 2 := by decide
  have hneq1 : (1 : Fin 3) ≠ 2 := by decide
  apply Subset.antisymm _ (closure_minimal ?_ wall_closed)
  · intro x hx
    by_cases h0 : x 2 = 0
    · have hside : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
        rcases hx.2 with he|he|he|he|he
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl he))
        · exact Or.inr (Or.inr (Or.inr he))
        · linarith
      let k (t : ℝ) : X := fun i => if i = 2 then t else x i
      have hk : Continuous k := by
        apply continuous_pi
        intro i
        by_cases h : i = 2
        · have eqfun : (fun t : ℝ => k t i) = (id : ℝ → ℝ) := by
            funext t
            change (if i = 2 then t else x i) = t
            exact if_pos h
          change Continuous (fun t : ℝ => k t i)
          rw [eqfun]
          exact continuous_id
        · simpa [k,h] using (continuous_const : Continuous (fun _ : ℝ => x i))
      have hz : k 0 = x := by
        funext i
        by_cases h : i = 2 <;> simp [k,h,h0]
      have hmem : k '' Ioc (0 : ℝ) 1 ⊆ frontier carrier \ floorSet := by
        rintro _ ⟨t,ht,rfl⟩
        have hc : k t ∈ carrier := by
          constructor <;> intro i <;> by_cases h : i = 2
          · simpa [k,h] using ht.1.le
          · simpa [k,h] using hx.1.1 i
          · simpa [k,h] using ht.2
          · simpa [k,h] using hx.1.2 i
        have hw : (⟨k t,hc⟩ : Cube) ∈ otherFaces := by
          change k t 0 = 0 ∨ k t 0 = 1 ∨ k t 1 = 0 ∨ k t 1 = 1 ∨ k t 2 = 1
          simp only [k,hneq0,hneq1,if_false,if_true]
          tauto
        exact ⟨(cube_frontier _).mpr (Or.inr hw), fun hd => ht.1.ne' (by simpa [k] using hd.2)⟩
      have hh : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]; simp
      exact (closure_mono hmem) ((image_closure_subset_closure_image hk) ⟨0,hh,hz⟩)
    · exact subset_closure ⟨(cube_frontier (⟨x,hx.1⟩ : Cube)).mpr (Or.inr hx.2), fun hd => h0 hd.2⟩
  · intro x hx
    have hc := cubeClosed.frontier_subset hx.1
    refine ⟨hc, ?_⟩
    rcases (cube_frontier (⟨x,hc⟩ : Cube)).mp hx.1 with h | h
    · exact False.elim (hx.2 ⟨hc,h⟩)
    · exact h

/-- The full ambient-coordinate version keeps a separate equality on the original frontier. -/
theorem exists_pl_cube_chart {C D : Set E3} (hC : IsPLBall 3 C) (hD : IsPLBall 2 D)
    (hDC : D ⊆ frontier C) :
    ∃ g : E3 → X, IsPLHomeomorphOn g C carrier ∧ g '' frontier C = frontier carrier ∧
      g '' D = floorSet ∧ g '' closure (frontier C \ D) = wallSet := by
  classical
  letI : DecidableEq E3 := Classical.decEq E3
  letI : DecidableEq X := Classical.decEq X
  obtain ⟨K, hKf, hKC⟩ := hC.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLf, hLK⟩ := carrier_ball.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKf.to_subtype
  letI : Finite L.faces := hLf.to_subtype
  have hk : IsPLBall 3 K.space := hKC.symm ▸ hC
  have hl : IsPLBall 3 L.space := hLK.symm ▸ carrier_ball
  have bdK : (boundaryComplex 3 K).space = frontier C := by
    rw [← hKC]
    exact (frontier_space_eq_boundaryComplex_space_of_finrank (n := 2) (by simp [E3])
      K hk.isCombinatorialManifoldWithBoundary).symm
  have bdL : (boundaryComplex 3 L).space = frontier carrier := by
    rw [← hLK]
    exact (frontier_space_eq_boundaryComplex_space_of_finrank (n := 2) (by simp [X]) L
      hl.isCombinatorialManifoldWithBoundary).symm
  obtain ⟨v,hv⟩ := hD
  obtain ⟨w,hw⟩ := floor_ball
  have hs : floorSet ⊆ frontier carrier := fun x hx => (cube_frontier (⟨x,hx.1⟩ : Cube)).mpr (Or.inl hx.2)
  obtain ⟨f,hf,hfd⟩ := exists_isPLHomeomorphOn_eqOn_disk_of_isPLSphere_two
    (isPLSphere_boundaryComplex_space_of_isPLBall K hk)
    (isPLSphere_boundaryComplex_space_of_isPLBall L hl) (show IsPLBall 2 D from ⟨v,hv⟩)
    (hDC.trans bdK.symm.subset) (hv.symm.trans hw) (hs.trans bdL.symm.subset)
  obtain ⟨g,hg,hgf⟩ := exists_isPLHomeomorphOn_of_boundaryComplex K L hk hl hf
  have hgc : IsPLHomeomorphOn g C carrier := hKC ▸ hLK ▸ hg
  have hgb : g '' frontier C = frontier carrier :=
    bdK ▸ bdL ▸ hgf.image_eq.trans hf.image_eq
  have hgd : g '' D = floorSet :=
    ((hgf.mono (hDC.trans bdK.symm.subset)).trans hfd).image_eq.trans (hv.symm.trans hw).image_eq
  have hfront : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have hgdif : g '' (frontier C \ D) = frontier carrier \ floorSet := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hn⟩,rfl⟩
      refine ⟨hgb.subset ⟨x,hx,rfl⟩,?_⟩
      intro h
      obtain ⟨w,hw,he⟩ := hgd.symm.subset h
      exact hn (hgc.bijOn.injOn (hfront (hDC hw)) (hfront hx) he ▸ hw)
    · rintro ⟨hy,hd⟩
      obtain ⟨x,hx,rfl⟩ := hgb.symm.subset hy
      exact ⟨x,⟨hx,fun hw => hd (hgd.subset ⟨x,hw,rfl⟩)⟩,rfl⟩
  refine ⟨g,hgc,hgb,hgd,?_⟩
  rw [wallSet_eq_closure, ← hgdif]
  have hsub : closure (frontier C \ D) ⊆ C :=
    closure_minimal (sdiff_subset.trans hfront) hC.isPolyhedron.isClosed
  have hcont := hgc.isPiecewiseAffineOn.continuousOn.mono hsub
  exact Subset.antisymm hcont.image_closure
    (closure_minimal (image_mono subset_closure)
      (((hC.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure hsub).image_of_continuousOn hcont).isClosed))

/-- Compression in the original ball. The entire trace of the moving compact on
the boundary lies off the rim of the marked disk. The protected compact may be disconnected. -/
theorem exists_boundary_fixed_compression {C D : Set E3} (hC : IsPLBall 3 C)
    {q : (Fin 3 → ℝ) → E3} (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D)
    (hDC : D ⊆ frontier C) (U K : Set C) (hU : IsCompact U) (hK : IsCompact K)
    (hu : ∀ x ∈ U, x.val ∈ frontier C → x.val ∈ D \ q '' stdSimplexBoundary 2)
    (hk : ∀ x ∈ K, x.val ∉ D) :
    ∃ H : C ≃ₜ C, (∀ x : C, x.val ∈ frontier C → H x = x) ∧ Disjoint (H '' U) K := by
  obtain ⟨g,hg,hgb,hgd,hgw⟩ := exists_pl_cube_chart hC ⟨q,hq⟩ hDC
  let e : C ≃ₜ Cube := hg.homeomorph
  have eDef (x : C) : (e x).val = g x.val := rfl
  have hs : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have hwall : closure (frontier C \ D) ⊆ C :=
    closure_minimal (sdiff_subset.trans hs) hC.isPolyhedron.isClosed
  have Uok : Disjoint (e '' U) otherFaces := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ he
    have hw : g x.val ∈ wallSet := ⟨(e x).property,he⟩
    obtain ⟨z,hz,heq⟩ := hgw.symm.subset hw
    have heq' := hg.bijOn.injOn (hwall hz) x.property heq
    have hz' : x.val ∈ closure (frontier C \ D) := heq' ▸ hz
    rw [hC.isPLSphere_frontier.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hq hDC] at hz'
    exact hz'.2 (hu x hx hz'.1)
  have Kok : Disjoint (e '' K) bottom := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ he
    have hw : g x.val ∈ floorSet := ⟨(e x).property,he⟩
    obtain ⟨z,hz,heq⟩ := hgd.symm.subset hw
    exact hk x hx (hg.bijOn.injOn (hs (hDC hz)) x.property heq ▸ hz)
  obtain ⟨F, hfixed, hdis⟩ := exists_relative_cap_disjoint (e '' U) (e '' K)
    (hU.image e.continuous) (hK.image e.continuous) Uok Kok
  let H := (e.trans F).trans e.symm
  have conjugate (x : C) : e (H x) = F (e x) := e.apply_symm_apply _
  refine ⟨H, ?_, Set.disjoint_left.mpr ?_⟩
  · intro x hx
    apply e.injective
    exact (conjugate x).trans (hfixed (e x) (hgb.subset ⟨x.val,hx,(eDef x).symm⟩))
  · rintro _ ⟨x,hx,rfl⟩ hk'
    exact Set.disjoint_left.mp hdis ⟨e x, ⟨x,hx,rfl⟩,rfl⟩ ⟨H x,hk',conjugate x⟩

end RauzyN4.BingPLBallCubeCapChart
