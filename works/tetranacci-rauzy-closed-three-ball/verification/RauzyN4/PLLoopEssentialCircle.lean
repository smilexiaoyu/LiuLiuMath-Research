import RauzyN4.SimplicialWalkTransport
import RauzyN4.GraphCyclePLCircle

/-!
Extract an actual essential PL circle from the image of an actual PL
map of a circle.  Source and target subdivisions are produced by the
paid exact PL-map triangulation theorem; the image subcomplex is also
produced internally.  The resulting circle lies in the ORIGINAL image
of the map, not merely somewhere in its ambient surface.
-/
noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PLLoopEssentialCircle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {A : Geometry.SimplicialComplex ℝ E} {K : Geometry.SimplicialComplex ℝ F}

def mapInto {T : Set F} (g : E → F) (hg : IsPiecewiseAffineOn g A.space)
    (hmap : MapsTo g A.space T) : C(A.space, T) :=
  { toFun := fun x => ⟨g x, hmap x.property⟩
    continuous_toFun :=
      (continuousOn_iff_continuous_restrict.mp hg.continuousOn).subtype_mk _ }

/-- A PL circle map which carries a non-null loop has an essential
embedded PL circle in its literal image.  Essentiality is tested in
the actual ambient `T`, via any continuous map from `T` to the original
target.  Thus the result applies to a tower boundary projected to the
original three-manifold. -/
theorem exists_essential_circle_in_actual_image [Finite A.faces] [Finite K.faces]
    (hA : IsCombinatorialManifold 1 A) (hconn : IsConnected A.space)
    (g : E → F) (hg : IsPiecewiseAffineOn g A.space)
    (hmap : MapsTo g A.space K.space)
    (T : Set F) (hKT : K.space ⊆ T)
    {X : Type*} [TopologicalSpace X] (f : C(T, X))
    {y : A.space} (q : Path y y)
    (hq : ¬ (q.map (f.comp (mapInto g hg (fun _ hx => hKT (hmap hx)))).continuous).Homotopic
      (Path.refl (f (mapInto g hg (fun _ hx => hKT (hmap hx)) y)))) :
    ∃ J : Set F, IsPLSphere 1 J ∧ J ⊆ g '' A.space ∧
      ¬ ∃ (D : Set F) (r : (Fin 3 → ℝ) → F),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
        D ⊆ T ∧ r '' stdSimplexBoundary 2 = J := by
  obtain ⟨A', L, hA'fin, hLfin, hA', hL, hfaces, heq⟩ :=
    hg.exists_isSubdivision_simplicialMap A K hmap
  letI : Finite A'.faces := hA'fin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  obtain ⟨C, hCfin, hCL, hCfaces, hCspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap A' L g hfaces
  letI : Finite C.faces := hCfin.to_subtype
  have hfacesC : ∀ s ∈ A'.faces, s.image g ∈ C.faces := by
    intro s hs
    rw [hCfaces]
    exact ⟨s, hs, rfl⟩
  have hCactual : C.space = g '' A.space := by
    calc
      C.space = simplicialMap A' g '' A'.space := hCspace
      _ = g '' A'.space := (heq.mono hA'.space_eq.subset).image_eq
      _ = g '' A.space := by rw [hA'.space_eq]
  have hCT : C.space ⊆ T := by
    rw [hCactual]
    rintro z ⟨x, hx, rfl⟩
    exact hKT (hmap hx)
  have hconn' : IsConnected A'.space := by rw [hA'.space_eq]; exact hconn
  let e : C(A.space, A'.space) :=
    ⟨inclusion hA'.space_eq.symm.subset, continuous_inclusion hA'.space_eq.symm.subset⟩
  let fC : C(C.space, X) := f.comp ⟨inclusion hCT, continuous_inclusion hCT⟩
  let G : C(A'.space, X) := fC.comp (SimplicialWalkTransport.mapSpace g hfacesC)
  have hcomm : G.comp e = f.comp (mapInto g hg (fun _ hx => hKT (hmap hx))) := by
    apply ContinuousMap.ext
    intro x
    apply congrArg f
    apply Subtype.ext
    exact heq x.property
  have hq' : ¬ ((q.map e.continuous).map G.continuous).Homotopic
      (Path.refl (G (e y))) := by
    intro hnull
    have hnull' : (q.map (G.comp e).continuous).Homotopic
        (Path.refl ((G.comp e) y)) := by
      simpa only [Path.map_map, ContinuousMap.comp_apply, ContinuousMap.coe_comp] using hnull
    rw [hcomm] at hnull'
    exact hq hnull'
  obtain ⟨u, p, hp⟩ := SimplicialWalkTransport.exists_nonnull_closedWalk
    (hA.of_isSubdivision hA') hconn' g hfacesC fC (q.map e.continuous) hq'
  obtain ⟨J, hJ, hJC, hessential⟩ :=
    GraphCyclePLCircle.exists_essential_isPLSphere_one_of_not_homotopic_refl
      T hCT f p hp
  exact ⟨J, hJ, hJC.trans hCactual.subset, hessential⟩

end RauzyN4.PLLoopEssentialCircle
