import RauzyN4.AnnularTowerTermination
import RauzyN4.AnnularEndNontriviality
import RauzyN4.AnnularTopEmbedding
import RauzyN4.PLCollaredCylinder

/-!
The actual finite annular tower reaches an actual embedded top annulus.
Only the specified late loop is assumed non-null after the original
projection.  Its early counterpart is obtained from the same cylinder.
The actual finite covering chain is retained for subsequent descent;
no two-sheet assertion is made about its composite projection.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularTowerTopEmbedding

open AnnularLiftRelativeGeometry AnnularEndNontriviality AnnularTowerTermination

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The actual PL circle parameter, restricted to its literal carrier. -/
def circleMap (J : Geometry.SimplicialComplex ℝ F) (e : (Fin 3 → ℝ) → F)
    (he : IsPLHomeomorphOn e (stdSimplexBoundary 2) J.space) :
    C(stdSimplexBoundary 2, J.space) :=
  ⟨fun z => ⟨e z, he.bijOn.mapsTo z.property⟩,
    he.2.1.continuousOn.domRestrict.subtype_mk _⟩

theorem end_isPiecewiseAffineOn
    {N : Geometry.SimplicialComplex ℝ E}
    {J : Geometry.SimplicialComplex ℝ F} [Finite J.faces]
    {A : Geometry.SimplicialComplex ℝ (F × ℝ)} [Finite A.faces]
    {φ : F × ℝ → E} (R : SimplicialAnnulusData N J A φ) (t : I) :
    IsPiecewiseAffineOn (fun x : F => simplicialMap A φ (x, (t : ℝ))) J.space := by
  have hid : IsPiecewiseAffineOn (id : F → F) J.space :=
    (isPolyhedron_space J).isPLHomeomorphOn_id.isPiecewiseAffineOn
  have hc : IsPiecewiseAffineOn (fun _ : F => (t : ℝ)) J.space :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ F (t : ℝ)) isOpen_univ).mono_of_isPolyhedron
      (isPolyhedron_space J) (subset_univ _)
  exact PLCollaredCylinder.piecewiseAffine_comp_mapsTo
    (f := fun x : F => (x, (t : ℝ))) (g := simplicialMap A φ)
    (hid.prod_mk hc) (isPiecewiseAffineOn_simplicialMap A φ)
    (fun x hx => R.space_eq.symm.subset ⟨hx, t.property⟩)

theorem low_betti_exists_relative_embedding
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hconn : IsConnected N.space)
    (hor : IsOrientable 3 N)
    (hlow : DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of N.space) 1 ≤ 1)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (φ : F × ℝ → E) (R : SimplicialAnnulusData N J A φ)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e (stdSimplexBoundary 2) J.space)
    {X : Type*} [TopologicalSpace X] (P : C(N.space, X))
    {b : stdSimplexBoundary 2} (q : Path b b)
    (hlate : ¬ (q.map (((P.comp (actualEnd R 1)).comp (circleMap J e he)).continuous)).Homotopic
      (Path.refl (P (actualEnd R 1 (circleMap J e he b))))) :
    ∃ (W : Set E) (k : (Fin 3 → ℝ) × ℝ → E),
      IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) W ∧ W ⊆ N.space ∧
      k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ⊆
        (fun x : F => simplicialMap A φ (x, 0)) '' J.space ∧
      (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = simplicialMap A φ (e z, 1)) ∧
      (∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1,
        k z ∈ (boundaryComplex 3 N).space ↔ z.2 = 0 ∨ z.2 = 1) := by
  let g : F → E := fun x => simplicialMap A φ (x, 0)
  let γ : (Fin 3 → ℝ) → E := fun z => simplicialMap A φ (e z, 1)
  have hJ : IsPLSphere 1 J.space := ⟨e, he⟩
  have hJman : IsCombinatorialManifold 1 J := hJ.isCombinatorialManifold
  have hJconn : IsConnected J.space := IsPLSphere.isConnected (n := 0) hJ
  have hg : IsPiecewiseAffineOn g J.space := end_isPiecewiseAffineOn R 0
  have hγpl : IsPiecewiseAffineOn γ (stdSimplexBoundary 2) :=
    PLCollaredCylinder.piecewiseAffine_comp_mapsTo
      (f := e) (g := fun x : F => simplicialMap A φ (x, 1))
      he.isPiecewiseAffineOn (end_isPiecewiseAffineOn R 1) he.bijOn.mapsTo
  have hγinj : InjOn γ (stdSimplexBoundary 2) := by
    intro x hx y hy hxy
    exact he.bijOn.injOn hx hy
      (R.late_injective (he.bijOn.mapsTo hx) (he.bijOn.mapsTo hy) hxy)
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) (γ '' stdSimplexBoundary 2) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      hstd.isPolyhedron hγpl hγinj.bijOn_image
  have hend (x : F) (hx : x ∈ J.space) (t : ℝ) (ht : t = 0 ∨ t = 1) :
      simplicialMap A φ (x, t) ∈ (boundaryComplex 3 N).space :=
    (R.proper.superset (show (x, t) ∈ J.space ×ˢ ({0, 1} : Set ℝ) from ⟨hx, ht⟩)).2
  have hgbd : MapsTo g J.space (boundaryComplex 3 N).space :=
    fun x hx => hend x hx 0 (Or.inl rfl)
  have hγbd : γ '' stdSimplexBoundary 2 ⊆ (boundaryComplex 3 N).space := by
    rintro y ⟨z, hz, rfl⟩
    exact hend (e z) (he.bijOn.mapsTo hz) 1 (Or.inr rfl)
  have hdisj : Disjoint (g '' J.space) (γ '' stdSimplexBoundary 2) :=
    R.ends_disjoint.mono_right (by
      rintro y ⟨z, hz, rfl⟩
      exact ⟨e z, he.bijOn.mapsTo hz, rfl⟩)
  let f : C((boundaryComplex 3 N).space, X) :=
    P.comp (ContinuousMap.inclusion (boundaryComplex_space_subset 3 N))
  let q₀ := q.map (circleMap J e he).continuous
  have hlate₀ : ¬ (q₀.map (P.comp (actualEnd R 1)).continuous).Homotopic
      (Path.refl (P (actualEnd R 1 (circleMap J e he b)))) := by
    intro h
    apply hlate
    exact h
  have hearly₀ := projected_early_nonnull_of_late R P q₀ hlate₀
  have h₀ : ¬ (q₀.map (f.comp (PLLoopEssentialCircle.mapInto g hg hgbd)).continuous).Homotopic
      (Path.refl (f (PLLoopEssentialCircle.mapInto g hg hgbd (circleMap J e he b)))) := by
    exact hearly₀
  have h₁ : ¬ (q.map (f.comp
      (AnnularTopEmbedding.carrierMap γ hγ.2.1.continuousOn
        (fun _ hz => hγbd (hγ.bijOn.mapsTo hz)))).continuous).Homotopic
      (Path.refl (f (AnnularTopEmbedding.carrierMap γ hγ.2.1.continuousOn
        (fun _ hz => hγbd (hγ.bijOn.mapsTo hz)) b))) := by
    exact hlate
  rcases AnnularTopEmbedding.large_betti_or_exists_relative_annulus N hN hconn hor
    J hJman hJconn g hg hgbd hγ hγbd hdisj f q₀ h₀ q h₁ with hhigh | htop
  · omega
  · exact htop

/-- Starting with the actual proper annulus, a non-null specified late
loop, and no tower or top-surface assumptions, this constructs the
actual finite chain, its PL composite, and a proper embedded annulus
at its actual terminal stage. -/
theorem exists_actual_tower_with_embedded_top
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (hAconn : IsConnected A.space)
    (hQ : (restrict A (J.space ×ˢ ({0, 1} : Set ℝ))).space =
      J.space ×ˢ ({0, 1} : Set ℝ))
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ (TowerAmbient E n)) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (φ : F × ℝ → TowerAmbient E n) (R : SimplicialAnnulusData K J A φ)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e (stdSimplexBoundary 2) J.space)
    {X : Type*} [TopologicalSpace X] (f : C(K.space, X))
    {b : stdSimplexBoundary 2} (q : Path b b)
    (hlate : ¬ (q.map (((f.comp (actualEnd R 1)).comp (circleMap J e he)).continuous)).Homotopic
      (Path.refl (f (actualEnd R 1 (circleMap J e he b))))) :
    ∃ (m : ℕ) (N : Geometry.SimplicialComplex ℝ (TowerAmbient E m)) (hNfin : N.faces.Finite),
      letI : Finite N.faces := hNfin.to_subtype
      ∃ (ψ : F × ℝ → TowerAmbient E m) (R' : SimplicialAnnulusData N J A ψ)
        (π : TowerAmbient E m → TowerAmbient E n)
        (W : Set (TowerAmbient E m)) (k : (Fin 3 → ℝ) × ℝ → TowerAmbient E m),
        IsCombinatorialManifoldWithBoundary 3 N ∧ IsConnected N.space ∧ IsOrientable 3 N ∧
        DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of N.space) 1 ≤ 1 ∧
        IsPiecewiseAffineOn π N.space ∧ MapsTo π N.space K.space ∧
        MapsTo π (N.space \ (boundaryComplex 3 N).space)
          (K.space \ (boundaryComplex 3 K).space) ∧
        EqOn (π ∘ simplicialMap A ψ) (simplicialMap A φ) A.space ∧
        R'.cleanLevel = R.cleanLevel ∧
        ActualTower J A ⟨n, K, φ, R⟩ ⟨m, N, ψ, R'⟩ π ∧
        IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) W ∧ W ⊆ N.space ∧
        k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ⊆
          (fun x : F => simplicialMap A ψ (x, 0)) '' J.space ∧
        (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = simplicialMap A ψ (e z, 1)) ∧
        (∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1,
          k z ∈ (boundaryComplex 3 N).space ↔ z.2 = 0 ∨ z.2 = 1) ∧
        (π ∘ k) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ⊆
          (fun x : F => simplicialMap A φ (x, 0)) '' J.space ∧
        (∀ z ∈ stdSimplexBoundary 2, π (k (z, 1)) = simplicialMap A φ (e z, 1)) := by
  obtain ⟨m, N, hNfin, ψ, R', π, hN, hNconn, horN, hlow, hπ, hπmap, hπint,
      hproj, hlevel, _, htower⟩ :=
    AnnularTowerTermination.exists_low_betti_target J A hAconn hQ n K hK hor φ R
  letI : Finite N.faces := hNfin.to_subtype
  let P : C(N.space, X) := f.comp (projectionMap π hπ hπmap)
  have hlateMap : (P.comp (actualEnd R' 1)).comp (circleMap J e he) =
      (f.comp (actualEnd R 1)).comp (circleMap J e he) := by
    ext z
    apply congrArg f
    apply Subtype.ext
    change π (simplicialMap A ψ (e z, 1)) = simplicialMap A φ (e z, 1)
    exact hproj (R.space_eq.symm.subset ⟨he.bijOn.mapsTo z.property, by norm_num⟩)
  have hlate' : ¬ (q.map (((P.comp (actualEnd R' 1)).comp (circleMap J e he)).continuous)).Homotopic
      (Path.refl (P (actualEnd R' 1 (circleMap J e he b)))) := by
    change ¬ (q.map (((P.comp (actualEnd R' 1)).comp (circleMap J e he)).continuous)).Homotopic
      (Path.refl (((P.comp (actualEnd R' 1)).comp (circleMap J e he)) b))
    rw [hlateMap]
    exact hlate
  obtain ⟨W, k, hk, hWN, hk₀, hk₁, hkproper⟩ :=
    low_betti_exists_relative_embedding N hN hNconn horN hlow J A ψ R' e he P q hlate'
  refine ⟨m, N, hNfin, ψ, R', π, W, k, hN, hNconn, horN, hlow,
    hπ, hπmap, hπint, hproj, hlevel, htower, hk, hWN, hk₀, hk₁, hkproper, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    obtain ⟨x, hx, heq⟩ := hk₀ (mem_image_of_mem k hz)
    refine ⟨x, hx, ?_⟩
    have hxA : (x, (0 : ℝ)) ∈ A.space := R.space_eq.symm.subset ⟨hx, by norm_num⟩
    exact (hproj hxA).symm.trans (congrArg π heq)
  · intro z hz
    rw [hk₁ z hz]
    exact hproj (R.space_eq.symm.subset ⟨he.bijOn.mapsTo hz, by norm_num⟩)

end RauzyN4.AnnularTowerTopEmbedding
