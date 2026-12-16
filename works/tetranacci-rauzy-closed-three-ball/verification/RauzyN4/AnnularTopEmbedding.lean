import RauzyN4.TopBoundaryLowBetti
import RauzyN4.PLLoopEssentialCircle
import RauzyN4.ChiZeroProperAnnulus

/-!
The actual low-rank top stage of the annular tower.  Its inputs are the
finite three-manifold, the original early PL image, the specified late
PL circle, and nontriviality of their loops after projection to the
original target.  The rank split, common Euler-zero boundary component,
essential circle inside the early image, and relative embedded annulus
are all produced internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularTopEmbedding

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The actual continuous map on a carrier, without changing any values. -/
def carrierMap {P : Set F} {T : Set E} (g : F → E)
    (hg : ContinuousOn g P) (hmap : MapsTo g P T) : C(P, T) :=
  ⟨fun x => ⟨g x, hmap x.property⟩,
    (continuousOn_iff_continuous_restrict.mp hg).subtype_mk _⟩

/-- A loop whose whole actual image lies in a simply connected subset
is null after projection to any target. -/
theorem mapped_path_null_of_image_subset
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {T D : Set E} (f : C(T, X)) (g : C(Y, T))
    (hDT : D ⊆ T) (hgD : ∀ y, (g y : E) ∈ D)
    [SimplyConnectedSpace D] {b : Y} (q : Path b b) :
    (q.map (f.comp g).continuous).Homotopic (Path.refl (f (g b))) := by
  let gD : C(Y, D) :=
    ⟨fun y => ⟨(g y : E), hgD y⟩,
      (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  let F : C(D, X) := f.comp ⟨inclusion hDT, continuous_inclusion hDT⟩
  have heq : (q.map gD.continuous).map F.continuous =
      q.map (f.comp g).continuous := by
    apply Path.ext
    funext t
    rfl
  have hnull := (SimplyConnectedSpace.paths_homotopic
    (q.map gD.continuous) (Path.refl (gD b))).map F
  rw [heq] at hnull
  exact hnull

/-- The connected image selects its actual geometric boundary component. -/
theorem exists_component_containing_connected
    (B : Geometry.SimplicialComplex ℝ E) {P : Set E}
    (hP : IsConnected P) (hPB : P ⊆ B.space) :
    ∃ c : ConnectedComponents B.space,
      P ⊆ (connectedComponentComplex B c).space := by
  obtain ⟨x, hx⟩ := hP.nonempty
  let c : ConnectedComponents B.space := ConnectedComponents.mk ⟨x, hPB hx⟩
  have hxC : x ∈ (connectedComponentComplex B c).space := by
    rw [connectedComponentComplex_space]
    exact ⟨⟨x, hPB hx⟩, rfl, rfl⟩
  refine ⟨c, ?_⟩
  rw [connectedComponentComplex_space_eq_connectedComponentIn B c hxC]
  exact hP.isPreconnected.subset_connectedComponentIn hx hPB

local instance boundaryFacesFinite
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] :
    Finite (boundaryComplex 3 N).faces := (boundaryComplex_faces_finite 3 N).to_subtype

local instance componentFacesFinite
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (c : ConnectedComponents B.space) : Finite (connectedComponentComplex B c).faces :=
  (connectedComponentComplex_faces_finite B c).to_subtype

/-- No low-rank, boundary-component, simple early circle, or annulus
assumption is added.  The alternative is decided from the actual first
Betti number; the low-rank branch constructs the relative PL embedding.
Its early circle lies inside the original early image, while its late
parameterization is exactly the prescribed `γ`.
-/
theorem large_betti_or_exists_relative_annulus
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hNconn : IsConnected N.space) (hNor : IsOrientable 3 N)
    (A : Geometry.SimplicialComplex ℝ F) [Finite A.faces]
    (hA : IsCombinatorialManifold 1 A) (hAconn : IsConnected A.space)
    (g : F → E) (hg : IsPiecewiseAffineOn g A.space)
    (hgbd : MapsTo g A.space (boundaryComplex 3 N).space)
    {J : Set E} {γ : (Fin 3 → ℝ) → E}
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    (hJbd : J ⊆ (boundaryComplex 3 N).space)
    (hdisj : Disjoint (g '' A.space) J)
    {X : Type*} [TopologicalSpace X]
    (f : C((boundaryComplex 3 N).space, X))
    {b₀ : A.space} (q₀ : Path b₀ b₀)
    (h₀ : ¬ (q₀.map (f.comp
      (PLLoopEssentialCircle.mapInto g hg hgbd)).continuous).Homotopic
        (Path.refl (f (PLLoopEssentialCircle.mapInto g hg hgbd b₀))))
    {b₁ : stdSimplexBoundary 2} (q₁ : Path b₁ b₁)
    (h₁ : ¬ (q₁.map (f.comp
      (carrierMap γ hγ.2.1.continuousOn (fun _ hz => hJbd (hγ.bijOn.mapsTo hz)))).continuous).Homotopic
        (Path.refl (f
          (carrierMap γ hγ.2.1.continuousOn (fun _ hz => hJbd (hγ.bijOn.mapsTo hz)) b₁)))) :
    2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of N.space) 1 ∨
      ∃ (W : Set E) (k : (Fin 3 → ℝ) × ℝ → E),
        IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) W ∧
        W ⊆ N.space ∧
        k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ⊆ g '' A.space ∧
        (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = γ z) ∧
        (∀ p ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1,
          k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) := by
  rcases TopBoundaryLowBetti.boundary_rank_or_unique_nonsphere N hN hNconn hNor with
    hlarge | ⟨_, hunique⟩
  · exact Or.inl hlarge
  right
  let B := boundaryComplex 3 N
  let C := fun c : ConnectedComponents B.space => connectedComponentComplex B c
  have hCbd (c : ConnectedComponents B.space) : (C c).space ⊆ B.space :=
    space_mono_of_faces_subset (by intro s hs; exact hs.1)
  have hJ : IsPLSphere 1 J := ⟨γ, hγ⟩
  obtain ⟨c₀, hc₀⟩ := exists_component_containing_connected B
    (hAconn.image g hg.continuousOn) (image_subset_iff.mpr hgbd)
  obtain ⟨c₁, hc₁⟩ := exists_component_containing_connected B
    (IsPLSphere.isConnected (n := 0) hJ) hJbd
  have hc₀not : ¬ IsPLSphere 2 (C c₀).space := by
    intro hsphere
    letI : SimplyConnectedSpace (C c₀).space := hsphere.twoSimplyConnectedSpace
    apply h₀
    exact mapped_path_null_of_image_subset f (PLLoopEssentialCircle.mapInto g hg hgbd)
      (hCbd c₀) (fun z => hc₀ (mem_image_of_mem g z.property)) q₀
  have hc₁not : ¬ IsPLSphere 2 (C c₁).space := by
    intro hsphere
    letI : SimplyConnectedSpace (C c₁).space := hsphere.twoSimplyConnectedSpace
    apply h₁
    exact mapped_path_null_of_image_subset f
      (carrierMap γ hγ.2.1.continuousOn (fun _ hz => hJbd (hγ.bijOn.mapsTo hz)))
      (hCbd c₁) (fun z => hc₁ (hγ.bijOn.mapsTo z.property)) q₁
  obtain ⟨hc₀χ, hother⟩ := hunique c₀ hc₀not
  have hc : c₁ = c₀ := by
    by_contra hne
    exact hc₁not (hother c₁ hne)
  have hJK : J ⊆ (C c₀).space := by simpa only [hc] using hc₁
  have hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ (C c₀).space ∧
        r '' stdSimplexBoundary 2 = J := by
    rintro ⟨D, r, hr, hDK, hrJ⟩
    have hD : IsPLBall 2 D := ⟨r, hr⟩
    letI : SimplyConnectedSpace D := hD.simplyConnectedSpace
    have hJD : J ⊆ D := by
      rw [← hrJ]
      rintro _ ⟨x, hx, rfl⟩
      exact hr.bijOn.mapsTo hx.1
    apply h₁
    exact mapped_path_null_of_image_subset f
      (carrierMap γ hγ.2.1.continuousOn (fun _ hz => hJbd (hγ.bijOn.mapsTo hz)))
      (hDK.trans (hCbd c₀)) (fun z => hJD (hγ.bijOn.mapsTo z.property)) q₁
  obtain ⟨L, hL, hLimage, hLessBd⟩ :=
    PLLoopEssentialCircle.exists_essential_circle_in_actual_image
      hA hAconn g hg hgbd B.space (subset_refl _) f q₀ h₀
  have hLK : L ⊆ (C c₀).space := hLimage.trans hc₀
  have hLess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ (C c₀).space ∧
        r '' stdSimplexBoundary 2 = L := by
    rintro ⟨D, r, hr, hDK, hrL⟩
    exact hLessBd ⟨D, r, hr, hDK.trans (hCbd c₀), hrL⟩
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex N hN
  have hK : IsCombinatorialManifold 2 (C c₀) := hB.connectedComponentComplex c₀
  have hKconn : IsConnected (C c₀).space :=
    isConnected_connectedComponentComplex_space B c₀
  have hBor : IsOrientable 2 B := IsOrientable.boundary N hN hNor
  have hKor : IsOrientable 2 (C c₀) :=
    IsOrientable.of_le B (C c₀) (by intro s hs; exact hs.1)
      hB.isCombinatorialManifoldWithBoundary hK.isCombinatorialManifoldWithBoundary hBor
  obtain ⟨W, k, hk, hWN, hk₀, hk₁, hkbd⟩ :=
    ChiZeroCircleAnnulus.exists_relative_annulus_in_finite_three_manifold
      N hN (C c₀) hK hKconn hKor hc₀χ (hCbd c₀)
      hJ hL hJK hLK (hdisj.symm.mono_right hLimage) hJess hLess hγ
  refine ⟨W, k, hk, hWN, ?_, hk₁, hkbd⟩
  rw [hk₀]
  exact hLimage

end RauzyN4.AnnularTopEmbedding
