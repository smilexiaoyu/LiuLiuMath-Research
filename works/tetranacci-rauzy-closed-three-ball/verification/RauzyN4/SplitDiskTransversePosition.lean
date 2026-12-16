import RauzyN4.DiskTwoEndpointFoldRepair
import RauzyN4.TwoEndpointIntersectionRecognition

/-!
An original proper marked disk in an actual split three-ball is moved
to transverse position.  Both endpoint links, their true folds, the
protecting sets, the ambient general-position move, and the finite
intersection complex are produced internally.  The same ball and every
point of its boundary are retained.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SplitDiskTransversePosition

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

structure Data (K F : Geometry.SimplicialComplex ℝ E3) (Q : Set E3)
    (r : (Fin 3 → ℝ) → E3) (x y : E3) where
  motion : E3 ≃ₜ E3
  motion_pl : IsPLHomeomorphOn motion univ univ
  carrier_pl : IsPLHomeomorphOn motion K.space K.space
  boundary_fixed : EqOn motion id (boundaryComplex 3 K).space
  embedding : IsPLHomeomorphOn (motion ∘ r) (stdSimplex ℝ (Fin 3)) (motion '' Q)
  subset : motion '' Q ⊆ K.space
  rim_fixed : ∀ t ∈ stdSimplexBoundary 2, motion (r t) = r t
  proper : (motion '' Q) ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2
  intersection : Geometry.SimplicialComplex ℝ E3
  finite_intersection : intersection.faces.Finite
  intersection_space : intersection.space = (motion '' Q) ∩ F.space
  intersection_manifold : IsCombinatorialManifoldWithBoundary 1 intersection
  intersection_boundary : (boundaryComplex 1 intersection).space = {x, y}
  crossing : ∀ z ∈ (motion '' Q) ∩ F.space, z ≠ x → z ≠ y →
    HasPLCrossingAt (motion '' Q) F.space z

/-- All inputs are properties of the original disk, original split
carrier, and original marked rim.  In a derived coordinate ball the
boundary containment is supplied by `CoordinateSeamBoundaryContainment`.
No repaired intersection or normal-position input is required. -/
theorem exists_actual_transverse_position
    (K F : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite F.faces]
    (hKball : IsPLBall 3 K.space)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    (hFbd : (boundaryComplex 2 F).space ⊆ (boundaryComplex 3 K).space)
    {X Y : Set E3} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    (hcover : K.space = X ∪ Y) (hmeet : X ∩ Y = F.space)
    {Q : Set E3} {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    {A B : Set E3} {α β : ℝ → E3}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) A)
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) B)
    (hrim : r '' stdSimplexBoundary 2 = A ∪ B)
    (hAX : A ⊆ X) (hBY : B ⊆ Y)
    {x y : E3} (hxy : x ≠ y)
    (hα0 : α 0 = x) (hα1 : α 1 = y) (hβ0 : β 0 = x) (hβ1 : β 1 = y)
    (hAF : A ∩ F.space = {x, y}) (hBF : B ∩ F.space = {x, y})
    (hxFbd : x ∈ (boundaryComplex 2 F).space)
    (hyFbd : y ∈ (boundaryComplex 2 F).space)
    (hxproper : ∀ᶠ z in 𝓝 x,
      (z ∈ F.space ∧ z ∈ (boundaryComplex 3 K).space) ↔
        z ∈ (boundaryComplex 2 F).space)
    (hyproper : ∀ᶠ z in 𝓝 y,
      (z ∈ F.space ∧ z ∈ (boundaryComplex 3 K).space) ↔
        z ∈ (boundaryComplex 2 F).space) :
    Nonempty (Data K F Q r x y) := by
  have hK : IsCombinatorialManifoldWithBoundary 3 K :=
    hKball.isCombinatorialManifoldWithBoundary
  have hfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  obtain ⟨R⟩ := DiskTwoEndpointFoldRepair.exists_actual_two_endpoint_fold_repair
    K F hK hF hX hY hcover hmeet hr hQK hQproper hα hβ hrim hAX hBY hxy
    hα0 hα1 hβ0 hβ1 hAF hBF hxFbd hyFbd hxproper hyproper
  obtain ⟨hr₁, hQ₁K, hmark₁, hproper₁⟩ :=
    R.toTwoEndpointData.toData.preserves_disk hr hQK hQproper
  have hQ₁ball : IsPLBall 2 (R.motion '' Q) := ⟨R.motion ∘ r, hr₁⟩
  obtain ⟨S, hSfin, hSspace⟩ := hQ₁ball.isPolyhedron.exists_simplicialComplex
  letI : Finite S.faces := hSfin.to_subtype
  have hSball : IsPLBall 2 S.space := hSspace.symm ▸ hQ₁ball
  have hS : IsCombinatorialManifoldWithBoundary 2 S :=
    hSball.isCombinatorialManifoldWithBoundary
  have hSK : S.space ⊆ K.space := hSspace.subset.trans hQ₁K
  have hxB : x ∈ frontier K.space := by
    rw [hfront]
    exact hFbd hxFbd
  have hyB : y ∈ frontier K.space := by
    rw [hfront]
    exact hFbd hyFbd
  have hxg : ∀ᶠ z in 𝓝 x, z ∈ S.space ∩ F.space ↔ z ∈ segment ℝ x R.endpoint := by
    rw [hSspace]
    exact R.intersection_germ
  have hyg : ∀ᶠ z in 𝓝 y, z ∈ S.space ∩ F.space ↔ z ∈ segment ℝ y R.otherEndpoint := by
    rw [hSspace]
    exact R.other_intersection_germ
  have hxfold : ∀ z ∈ segment ℝ x R.endpoint, z ≠ x → z ≠ R.endpoint →
      TwoEndpointProtectedTransversality.HasFoldGerm S.space F.space z := by
    rw [hSspace]
    exact R.first_fold
  have hyfold : ∀ z ∈ segment ℝ y R.otherEndpoint, z ≠ y → z ≠ R.otherEndpoint →
      TwoEndpointProtectedTransversality.HasFoldGerm S.space F.space z := by
    rw [hSspace]
    exact R.second_fold
  obtain ⟨g, hg, hgK, -, hgfix, hgsub, hgS, -, hgtrace, hg0, hg1, hgcross⟩ :=
    TwoEndpointProtectedTransversality.exists_actual_two_endpoint_crossing hKball S F hS hF
      hSK R.endpoint_ne.symm R.otherEndpoint_ne.symm hxB hyB hxg hyg hxfold hyfold
      (show (0 : ℝ) < 1 by norm_num)
  let gHome : E3 ≃ₜ E3 := (Homeomorph.Set.univ E3).symm.trans
    (hg.homeomorph.trans (Homeomorph.Set.univ E3))
  let h : E3 ≃ₜ E3 := R.motion.trans gHome
  have hh : IsPLHomeomorphOn h univ univ := R.motion_pl.trans hg
  have hhK : IsPLHomeomorphOn h K.space K.space := R.carrier_pl.trans hgK
  have himage : h '' Q = g '' S.space := by
    rw [hSspace, image_image]
    rfl
  have hfix : EqOn h id (boundaryComplex 3 K).space := by
    intro z hz
    change g (R.motion z) = z
    rw [R.boundary_fixed hz]
    exact hgfix (hfront.symm.subset hz)
  have hnewsub : h '' Q ⊆ K.space := himage.subset.trans hgsub
  have hmark (t : Fin 3 → ℝ) (ht : t ∈ stdSimplexBoundary 2) : h (r t) = r t :=
    hfix (hQproper.symm.subset (mem_image_of_mem r ht)).2
  have hproper : (h '' Q) ∩ (boundaryComplex 3 K).space =
      r '' stdSimplexBoundary 2 := by
    rw [himage, ← hfront, hgtrace, hSspace, hfront]
    exact hproper₁
  have hnew : IsPLHomeomorphOn (h ∘ r) (stdSimplex ℝ (Fin 3)) (h '' Q) :=
    hr.trans (hh.restrict (show IsPLBall 2 Q from ⟨r, hr⟩).isPolyhedron (subset_univ _))
  have hnewball : IsPLBall 2 (h '' Q) := ⟨h ∘ r, hnew⟩
  obtain ⟨T, hTfin, hTspace⟩ := hnewball.isPolyhedron.exists_simplicialComplex
  letI : Finite T.faces := hTfin.to_subtype
  have hTball : IsPLBall 2 T.space := hTspace.symm ▸ hnewball
  have hT : IsCombinatorialManifoldWithBoundary 2 T :=
    hTball.isCombinatorialManifoldWithBoundary
  have hnewT : IsPLHomeomorphOn (h ∘ r) (stdSimplex ℝ (Fin 3)) T.space :=
    hTspace.symm ▸ hnew
  have hrimImage : (h ∘ r) '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 :=
    EqOn.image_eq hmark
  have hTboundary : (boundaryComplex 2 T).space = r '' stdSimplexBoundary 2 :=
    (hnewT.image_stdSimplexBoundary_eq_boundaryComplex T rfl).symm.trans hrimImage
  have hrimF (z : E3) (hzrim : z ∈ r '' stdSimplexBoundary 2) (hzF : z ∈ F.space) :
      z ∈ ({x, y} : Set E3) := by
    rcases hrim.subset hzrim with hzA | hzB
    · exact hAF.subset ⟨hzA, hzF⟩
    · exact hBF.subset ⟨hzB, hzF⟩
  have hend (z : E3) (hzQ : z ∈ h '' Q) (hzF : z ∈ F.space)
      (hzBd : z ∈ (boundaryComplex 3 K).space) : z ∈ ({x, y} : Set E3) :=
    hrimF z (hproper.subset ⟨hzQ, hzBd⟩) hzF
  have hboundary : (T.space ∩ F.space) ∩
      ((boundaryComplex 2 T).space ∪ (boundaryComplex 2 F).space) ⊆ {x, y} := by
    rintro z ⟨⟨hzT, hzF⟩, hzBd⟩
    rcases hzBd with hzTbd | hzFbd
    · exact hrimF z (hTboundary.subset hzTbd) hzF
    · exact hend z (hTspace.subset hzT) hzF (hFbd hzFbd)
  have hcross : ∀ z ∈ (h '' Q) ∩ F.space, z ≠ x → z ≠ y →
      HasPLCrossingAt (h '' Q) F.space z := by
    intro z hz hzx hzy
    have hzB : z ∉ frontier K.space := by
      intro hzB
      exact (hend z hz.1 hz.2 (hfront.subset hzB)).elim hzx hzy
    rw [himage]
    exact hgcross z ⟨himage.subset hz.1, hz.2⟩ hzB
  have hTcross : ∀ z ∈ T.space ∩ F.space, z ≠ x → z ≠ y →
      HasPLCrossingAt T.space F.space z := by
    rw [hTspace]
    exact hcross
  have hxA : x ∈ A ∩ F.space := hAF.symm.subset (Or.inl rfl)
  have hyA : y ∈ A ∩ F.space := hAF.symm.subset (Or.inr rfl)
  have hxnew : x ∈ T.space ∩ F.space :=
    ⟨hTspace.symm.subset (hproper.symm.subset (hrim.symm.subset (Or.inl hxA.1))).1, hxA.2⟩
  have hynew : y ∈ T.space ∩ F.space :=
    ⟨hTspace.symm.subset (hproper.symm.subset (hrim.symm.subset (Or.inl hyA.1))).1, hyA.2⟩
  have hg0' : ∀ᶠ z in 𝓝 x, z ∈ T.space ∩ F.space ↔ z ∈ segment ℝ x R.endpoint := by
    rw [hTspace, himage]
    exact hg0
  have hg1' : ∀ᶠ z in 𝓝 y, z ∈ T.space ∩ F.space ↔ z ∈ segment ℝ y R.otherEndpoint := by
    rw [hTspace, himage]
    exact hg1
  obtain ⟨I, hIfin, hIspace, hI, hIbd⟩ :=
    TwoEndpointIntersectionRecognition.exists_actual_intersection T F hT hF hxy hxnew hynew
      R.endpoint_ne.symm R.otherEndpoint_ne.symm hg0' hg1' hboundary hTcross
  exact ⟨{
    motion := h
    motion_pl := hh
    carrier_pl := hhK
    boundary_fixed := hfix
    embedding := hnew
    subset := hnewsub
    rim_fixed := hmark
    proper := hproper
    intersection := I
    finite_intersection := hIfin
    intersection_space := hIspace.trans (by rw [hTspace])
    intersection_manifold := hI
    intersection_boundary := hIbd
    crossing := hcross }⟩

end RauzyN4.SplitDiskTransversePosition
