import RauzyN4.SurfaceBoundaryPush
import RauzyN4.OriginalFaithfulSlabPLLoopTransfer

/-!
Surjectivity from an actual compact horizontal subsurface produces a
PL representative away from every boundary circle of that subsurface.
The intrinsic inward push and the small PL approximation are internal;
the specified target loop and its parametrization remain unchanged.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceInteriorPLLoop

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E F X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [PathConnectedSpace X]

/-- An actual epimorphism suffices; neither an early loop, its
avoidance of old boundary circles, nor a homotopy is supplied. -/
theorem exists_interior_pl_representative
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hA : IsCombinatorialManifoldWithBoundary 2 A) (hAK : A.space ⊆ K.space)
    (c : C(A.space, X)) (x₀ : A.space)
    (hsurj : Function.Surjective (FundamentalGroup.map c x₀))
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (e : loopCircle ≃ₜ J.space) (γ : C(J.space, X)) :
    ∃ (a : F → E) (ha : IsPiecewiseAffineOn a J.space)
      (hmap : MapsTo a J.space A.space),
      (∀ x ∈ J.space, a x ∉ (boundaryComplex 2 A).space) ∧
      ∃ H : C(I × J.space, X),
        (∀ x : J.space, H (0, x) = c ⟨a x, hmap x.property⟩) ∧
        (∀ x : J.space, H (1, x) = γ x) := by
  obtain ⟨β, hβ⟩ := BoundaryLoopHomotopy.exists_free_loop_of_surjective_fundamentalGroup
    c x₀ hsurj (γ.comp (e : C(loopCircle, J.space)))
  let c₀ : C(J.space, A.space) := β.comp (e.symm : C(J.space, loopCircle))
  have hsource := hβ.comp (ContinuousMap.Homotopic.refl (e.symm : C(J.space, loopCircle)))
  have hright : (γ.comp (e : C(loopCircle, J.space))).comp
      (e.symm : C(J.space, loopCircle)) = γ := by
    apply ContinuousMap.ext
    intro x
    change γ (e (e.symm x)) = γ x
    rw [e.apply_symm_apply]
  change (c.comp c₀).Homotopic ((γ.comp (e : C(loopCircle, J.space))).comp
    (e.symm : C(J.space, loopCircle))) at hsource
  rw [hright] at hsource
  obtain ⟨r, hr₀, hrpos⟩ := SurfaceBoundaryPush.exists_positive_push K A hK hor hA hAK
  let Φ : C(J.space, A.space) :=
    ⟨fun x => r (1, c₀ x), r.continuous.comp (continuous_const.prodMk c₀.continuous)⟩
  have hpush : c₀.Homotopic Φ := by
    refine ⟨{ toFun := fun q => r (q.1, c₀ q.2)
              continuous_toFun := r.continuous.comp
                (continuous_fst.prodMk (c₀.continuous.comp continuous_snd))
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      exact hr₀ (c₀ x)
    · intro x
      rfl
  let f : F → E := fun x => if h : x ∈ J.space then (Φ ⟨x, h⟩).val else 0
  have hfval (x : J.space) : f x = (Φ x).val := by simp only [f, dif_pos x.property]
  have hf : ContinuousOn f J.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : J.space.domRestrict f = fun x => (Φ x).val := funext hfval
    rw [heq]
    exact continuous_subtype_val.comp Φ.continuous
  have hfmap : MapsTo f J.space A.space := by
    intro x hx
    rw [hfval ⟨x, hx⟩]
    exact (Φ ⟨x, hx⟩).property
  have hfavoid : f '' J.space ⊆ ((boundaryComplex 2 A).space)ᶜ := by
    rintro y ⟨x, hx, rfl⟩
    rw [hfval ⟨x, hx⟩]
    exact hrpos 1 zero_lt_one (c₀ ⟨x, hx⟩)
  letI : Finite (boundaryComplex 2 A).faces := (boundaryComplex_faces_finite 2 A).to_subtype
  have hfc : IsCompact (f '' J.space) := (isPolyhedron_space J).isCompact.image_of_continuousOn hf
  obtain ⟨ε, hε, hεavoid⟩ := hfc.exists_thickening_subset_open
    (isPolyhedron_space (boundaryComplex 2 A)).isClosed.isOpen_compl hfavoid
  obtain ⟨a, ha, hamap, hdist, hhom⟩ :=
    exists_isPiecewiseAffineOn_mapsTo_dist_lt_homotopic J A hf hfmap hε
  have haavoid (x : F) (hx : x ∈ J.space) : a x ∉ (boundaryComplex 2 A).space :=
    hεavoid (Metric.mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx, hdist x hx⟩)
  let G : C(J.space, A.space) :=
    ⟨fun x => ⟨a x, hamap x.property⟩, ha.continuousOn.domRestrict.subtype_mk _⟩
  have hfΦ : (⟨fun x : J.space => (⟨f x, hfmap x.property⟩ : A.space),
      hf.domRestrict.subtype_mk _⟩ : C(J.space, A.space)) = Φ := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (hfval x)
  rw [hfΦ] at hhom
  change Φ.Homotopic G at hhom
  have htarget : (c.comp G).Homotopic γ :=
    ((ContinuousMap.Homotopic.refl c).comp (hpush.trans hhom)).symm.trans hsource
  obtain ⟨H⟩ := htarget
  exact ⟨a, ha, hamap, haavoid, H.toContinuousMap, H.apply_zero, H.apply_one⟩

end RauzyN4.SurfaceInteriorPLLoop
