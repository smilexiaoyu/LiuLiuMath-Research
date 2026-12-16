import RauzyN4.WalledLateCircle
import RauzyN4.ActualBoundaryEpimorphismAnnulus
import RauzyN4.ActualAnnulusHomologyTransfer

/-!
The annular hierarchy branch produces its own actual embedded annulus
from the original current data.  The late circle, rational detector,
early representative, homotopy and annular surgery are all internal.
The original late parameter is fixed pointwise and the entire annulus
misses every old wall.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledAnnulusProducer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open WalledSurfaceCobordism

local instance : DecidableEq E3 := Classical.decEq _

abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

def lateMap (D : WalledSurfaceCobordism.Data) {J : Set E3}
    {γ : (Fin 3 → ℝ) → E3} (hγ : IsPLHomeomorphOn γ Circle J)
    (hJL : J ⊆ D.late.space) : C(Circle, D.late.space) :=
  (ContinuousMap.inclusion hJL).comp ⟨hγ.homeomorph, hγ.homeomorph.continuous⟩

structure Data (D : WalledSurfaceCobordism.Data) where
  circle : Set E3
  parameter : (Fin 3 → ℝ) → E3
  parameter_product : IsPLHomeomorphOn parameter Circle circle
  circle_late : circle ⊆ D.late.space
  circle_boundary_disjoint : Disjoint circle (boundaryComplex 2 D.late).space
  circle_nonseparating : IsPreconnected (D.late.space \ circle)
  point : Circle
  loop : Path point point
  homology_detector : fieldLoopHomologyClass (k := ℚ)
    (loop.map (lateMap D parameter_product circle_late).continuous) ≠ 0
  carrier_injective : ∀ z : Circle, Function.Injective (FundamentalGroup.map
    ((ContinuousMap.inclusion D.late_subset).comp
      (lateMap D parameter_product circle_late)) z)
  map : (Fin 3 → ℝ) × ℝ → E3
  embedding : IsPLHomeomorphOn map Cylinder (map '' Cylinder)
  mapsTo_carrier : MapsTo map Cylinder D.carrier.space
  late_fixed : ∀ z ∈ Circle, map (z, 1) = parameter z
  early_face : MapsTo map (Circle ×ˢ {(0 : ℝ)}) (D.early.space \ D.walls)
  avoids_old_walls : Disjoint (map '' Cylinder) D.walls
  proper : ∀ z ∈ Cylinder,
    map z ∈ (boundaryComplex 3 D.carrier).space ↔ z.2 = 0 ∨ z.2 = 1

private theorem map_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

private theorem homeomorph_injective {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) (x : S) :
    Function.Injective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(S, T)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) rfl
  have hm : FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(S, T)) rfl =
      FundamentalGroup.map (⟨e, e.continuous⟩ : C(S, T)) x := by
    apply MonoidHom.ext
    intro p
    simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(S, T)) rfl) at h
  rw [hm] at h
  exact h.1

/-- No chosen circle or annulus is supplied to this producer. -/
theorem exists_actual_annulus (D : WalledSurfaceCobordism.Data)
    (hbd : IsPreconnected (boundaryComplex 2 D.late).space)
    (hnot : ¬ IsPLBall 2 D.late.space) : Nonempty (Data D) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces :=
    (boundaryComplex_faces_finite 2 D.early).to_subtype
  obtain ⟨J, hJL, hJ, hJB, hnonsep, y, p, hp, hinj⟩ :=
    WalledLateCircle.exists_actual_detected_circle D hbd hnot
  obtain ⟨γ, hγ⟩ := hJ
  let l : C(Circle, D.late.space) := lateMap D hγ hJL
  obtain ⟨z, q, hq⟩ := ActualAnnulusHomologyTransfer.exists_detected_loop_of_homotopyEquiv
    (k := ℚ) hγ.homeomorph.toHomotopyEquiv (ContinuousMap.inclusion hJL) p hp
  change fieldLoopHomologyClass (k := ℚ) (q.map l.continuous) ≠ 0 at hq
  let c : C(Circle, D.carrier.space) := (ContinuousMap.inclusion D.late_subset).comp l
  have hc : ∀ z : Circle, Function.Injective (FundamentalGroup.map c z) := by
    intro z
    let e : C(Circle, J) := ⟨hγ.homeomorph, hγ.homeomorph.continuous⟩
    let j : C(J, D.carrier.space) := ContinuousMap.inclusion (hJL.trans D.late_subset)
    have hj : Function.Injective (FundamentalGroup.map (j.comp e) z) := by
      rw [← map_comp]
      exact (hinj (e z)).comp (homeomorph_injective hγ.homeomorph z)
    exact hj
  have hnonnull : ¬ (q.map c.continuous).Homotopic (Path.refl (c z)) := by
    intro hnull
    have hnullL : (q.map l.continuous).Homotopic (Path.refl (l z)) := by
      apply Path.Homotopic.Quotient.eq.mp
      apply D.late_injective (l z)
      exact Path.Homotopic.Quotient.eq.mpr hnull
    apply hq
    apply (AnnularHomologicalGraphCycle.pathClass_eq_zero_iff _).mp
    exact (AnnularHomologicalGraphCycle.pathClass_homotopic hnullL).trans
      (AnnularHomologicalGraphCycle.pathClass_refl _)
  let L := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite L.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hLspace : L.space = Circle := simplexBoundary_stdVertices_space 1
  have hLcircle : IsPLSphere 1 L.space := isPLSphere_simplexBoundary_std 1
  obtain ⟨e₀⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hLcircle
  have he : IsPLHomeomorphOn (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) Circle L.space := by
    rw [hLspace]
    exact (hLspace ▸ hLcircle.isPolyhedron).isPLHomeomorphOn_id
  have hb : IsPiecewiseAffineOn γ L.space := by
    rw [hLspace]
    exact hγ.isPiecewiseAffineOn
  have hbBd : MapsTo γ L.space (boundaryComplex 3 D.carrier).space := by
    intro x hx
    exact D.late_boundary (hJL (hγ.bijOn.mapsTo (hLspace.subset hx)))
  have hbinj : InjOn γ L.space := hγ.bijOn.injOn.mono hLspace.subset
  have hsame : (ActualHomotopyAnnulus.boundaryMap D.carrier L γ hb hbBd).comp
      (AnnularTowerTopEmbedding.circleMap L id he) = c := by
    apply ContinuousMap.ext
    intro x
    rfl
  have hnonnull' : ¬ (q.map ((ActualHomotopyAnnulus.boundaryMap D.carrier L γ hb hbBd).comp
      (AnnularTowerTopEmbedding.circleMap L id he)).continuous).Homotopic
      (Path.refl ((ActualHomotopyAnnulus.boundaryMap D.carrier L γ hb hbBd)
        (AnnularTowerTopEmbedding.circleMap L id he z))) := by
    exact Eq.mpr
      (congrArg (fun m : C(Circle, D.carrier.space) =>
        ¬ (q.map m.continuous).Homotopic (Path.refl (m z))) hsame)
      hnonnull
  have hwallpoly : IsPolyhedron D.walls := by
    rw [← D.wall_product.image_eq]
    exact D.wall_product.isPiecewiseAffineOn.isPolyhedron_image
      ((isPolyhedron_space (boundaryComplex 2 D.early)).prod isHPolytope_Icc.isPolyhedron)
  have hlate : MapsTo γ L.space (D.late.space \ D.walls) := by
    intro x hx
    have hxJ := hγ.bijOn.mapsTo (hLspace.subset hx)
    refine ⟨hJL hxJ, ?_⟩
    intro hxW
    exact disjoint_left.mp hJB hxJ (D.wall_late.subset ⟨hxW, hJL hxJ⟩)
  obtain ⟨x₀, hx₀⟩ := D.early_connected.nonempty
  obtain ⟨f, hf, hfK, hflate, hfearly, hfwall, hfproper⟩ :=
    ActualBoundaryEpimorphismAnnulus.exists_actual_annulus
      D.carrier D.early D.manifold D.connected D.early_manifold D.early_boundary
      ⟨x₀, hx₀⟩ (D.early_bijective ⟨x₀, hx₀⟩).2
      L e₀ id he γ hb hbBd hbinj q hnonnull'
      D.late.space D.walls (isPolyhedron_space D.late).isClosed hwallpoly.isClosed
      D.disjoint_faces D.boundary_cover.symm.subset
      (subset_union_right.trans D.boundary_cover.subset)
      (fun _ hx => D.wall_early.subset ⟨hx.2, hx.1⟩) hlate
  exact ⟨{
    circle := J
    parameter := γ
    parameter_product := hγ
    circle_late := hJL
    circle_boundary_disjoint := hJB
    circle_nonseparating := hnonsep
    point := z
    loop := q
    homology_detector := hq
    carrier_injective := hc
    map := f
    embedding := hf
    mapsTo_carrier := hfK
    late_fixed := hflate
    early_face := hfearly
    avoids_old_walls := hfwall
    proper := hfproper
  }⟩

end RauzyN4.WalledAnnulusProducer
