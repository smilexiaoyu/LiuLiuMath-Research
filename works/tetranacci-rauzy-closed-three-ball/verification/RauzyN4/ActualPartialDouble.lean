import RauzyN4.PartialBoundaryGluingBoundary

/-!
An actual finite geometric double along an actual boundary subsurface.
Both copies retain the original points, the two copies meet exactly on
that subsurface, and the affine first-coordinate projection is a fold
back to the original manifold.  The boundary is computed intrinsically.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq (E × E × ℝ) := Classical.decEq _

private theorem faces_subset_boundary_of_space_subset
    (K A : Geometry.SimplicialComplex ℝ E) (n : ℕ)
    (hAK : A.faces ⊆ K.faces)
    (hspace : A.space ⊆ (boundaryComplex n K).space) :
    A.faces ⊆ (boundaryComplex n K).faces := by
  intro s hs
  have hc := centroid_mem_openSimplex_of_mem_faces K s (hAK hs)
  exact mem_faces_of_mem_openSimplex_of_mem_space
    (boundaryComplex_faces_subset n K) (hAK hs) hc
    (hspace (A.convexHull_subset_space hs (openSimplex_subset_convexHull s hc)))

private theorem image_sdiff_of_injOn
    {F : Type*} {f : E → F} {P A B : Set E}
    (hf : InjOn f P) (hA : A ⊆ P) (hB : B ⊆ P) :
    f '' (A \ B) = f '' A \ f '' B := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, ?_⟩
    rintro ⟨z, hzB, hzx⟩
    exact hxB (hf (hB hzB) (hA hxA) hzx ▸ hzB)
  · rintro ⟨⟨x, hxA, rfl⟩, hxB⟩
    refine ⟨x, ⟨hxA, fun hx => hxB ⟨x, hx, rfl⟩⟩, rfl⟩

structure Data (K B : Geometry.SimplicialComplex ℝ E) where
  seam_source_subset : B.space ⊆ K.space
  complex : Geometry.SimplicialComplex ℝ (E × E × ℝ)
  positive : Geometry.SimplicialComplex ℝ (E × E × ℝ)
  negative : Geometry.SimplicialComplex ℝ (E × E × ℝ)
  seam : Geometry.SimplicialComplex ℝ (E × E × ℝ)
  complex_finite : complex.faces.Finite
  positive_finite : positive.faces.Finite
  negative_finite : negative.faces.Finite
  seam_finite : seam.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  positive_manifold : IsCombinatorialManifoldWithBoundary 3 positive
  negative_manifold : IsCombinatorialManifoldWithBoundary 3 negative
  seam_manifold : IsCombinatorialManifoldWithBoundary 2 seam
  first : E → E × E × ℝ
  second : E → E × E × ℝ
  first_pl : IsPLHomeomorphOn first K.space positive.space
  second_pl : IsPLHomeomorphOn second K.space negative.space
  union_eq : complex.space = positive.space ∪ negative.space
  inter_eq : positive.space ∩ negative.space = seam.space
  seam_first : seam.space = first '' B.space
  seam_second : seam.space = second '' B.space
  agree : EqOn first second B.space
  fold_first : ∀ x ∈ K.space, (first x).1 = x
  fold_second : ∀ x ∈ K.space, (second x).1 = x
  first_boundary : (boundaryComplex 3 positive).space =
    first '' (boundaryComplex 3 K).space
  second_boundary : (boundaryComplex 3 negative).space =
    second '' (boundaryComplex 3 K).space
  boundary_eq : (boundaryComplex 3 complex).space =
    first '' closure ((boundaryComplex 3 K).space \ B.space) ∪
      second '' closure ((boundaryComplex 3 K).space \ B.space)

theorem exists_actual_double
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hBK : B.faces ⊆ (boundaryComplex 3 K).faces) :
    Nonempty (Data K B) := by
  have hBK' := hBK.trans (boundaryComplex_faces_subset 3 K)
  have hc := centroid_mem_openSimplex_of_mem_faces K
  let R := relDerived hBK' (IsSubdivision.refl B) hc
  letI : Finite R.faces := (relDerived_faces_finite hBK' (IsSubdivision.refl B) hc).to_subtype
  have hRK : IsSubdivision R K := relDerived_isSubdivision hBK' (IsSubdivision.refl B) hc
  have hBR : B.faces ⊆ R.faces := faces_subset_relDerived hBK' (IsSubdivision.refl B) hc
  have hfull : ∀ s ∈ R.faces, (∀ v ∈ s, {v} ∈ B.faces) → s ∈ B.faces := by
    intro s hs hv
    exact mem_faces_of_mem_relDerived_of_forall_singleton_mem hBK'
      (IsSubdivision.refl B) hc hs hv
  let P := glued₁ R B (id : E → E)
  let Q := glued₂ R B (id : E → E)
  let first : E → E × E × ℝ := simplicialMap R (glueEmbed₁ B (id : E → E))
  let second : E → E × E × ℝ := simplicialMap R (glueEmbed₂ B (id : E → E))
  have hPfin : P.faces.Finite := glued₁_faces_finite R B id
  have hQfin : Q.faces.Finite := glued₂_faces_finite R B id
  letI : Finite P.faces := hPfin.to_subtype
  letI : Finite Q.faces := hQfin.to_subtype
  have hfirstR : IsPLHomeomorphOn first R.space P.space := by
    simpa only [P, first, glued₁_space, embedComplex_space] using
      isPLHomeomorphOn_embedComplex R (glueEmbed₁ B id) (glueFst E E)
        (fun _ _ _ _ => rfl)
  have hsecondR : IsPLHomeomorphOn second R.space Q.space := by
    simpa only [Q, second, glued₂_space, embedComplex_space] using
      isPLHomeomorphOn_embedComplex R (glueEmbed₂ B id) (glueSnd E E)
        (fun _ _ _ _ => rfl)
  have hfirst : IsPLHomeomorphOn first K.space P.space := by
    rw [← hRK.space_eq]
    exact hfirstR
  have hsecond : IsPLHomeomorphOn second K.space Q.space := by
    rw [← hRK.space_eq]
    exact hsecondR
  have hP : IsCombinatorialManifoldWithBoundary 3 P := hK.of_isPLHomeomorphOn hfirst
  have hQ : IsCombinatorialManifoldWithBoundary 3 Q := hK.of_isPLHomeomorphOn hsecond
  have hcompat : ∀ s ∈ P.faces, ∀ t ∈ Q.faces,
      convexHull ℝ (s : Set (E × E × ℝ)) ∩ convexHull ℝ (t : Set (E × E × ℝ)) ⊆
        convexHull ℝ ((s : Set (E × E × ℝ)) ∩ (t : Set (E × E × ℝ))) := by
    intro s hs t ht
    exact convexHull_inter_subset_glued R R (isGlueIso_id B) hBR hfull hs ht
  have hPQ : P.space ∩ Q.space = first '' B.space :=
    glued₁_space_inter_glued₂_space R R (isGlueIso_id B) hBR hBR hfull
  have hfirst_snd (x : E) (hx : x ∈ R.space) : (first x).2.1 = x :=
    apply_simplicialMap_of_leftInverse R (glueEmbed₁ B id) (glueSnd E E)
      (fun _ _ _ _ => rfl) hx
  have hfirst_fst (x : E) (hx : x ∈ K.space) : (first x).1 = x :=
    glueFst_simplicialMap R B id (hRK.space_eq.symm ▸ hx)
  have hsecond_fst (x : E) (hx : x ∈ K.space) : (second x).1 = x :=
    apply_simplicialMap_of_leftInverse R (glueEmbed₂ B id) (glueFst E E)
      (fun _ _ _ _ => rfl) (hRK.space_eq.symm ▸ hx)
  have hagree : EqOn first second B.space := by
    intro x hx
    have hfx : first x ∈ P.space ∩ Q.space := hPQ.symm.subset ⟨x, hx, rfl⟩
    have hback := simplicialMap_glueSnd R B id hfx.2
    change second ((first x).2.1) = first x at hback
    rw [hfirst_snd x (space_mono_of_faces_subset hBR hx)] at hback
    exact hback.symm
  let S := intersectionComplex P Q
  have hSfin : S.faces.Finite := (Set.toFinite P.faces).subset (fun _ hs => hs.1)
  letI : Finite S.faces := hSfin.to_subtype
  have hSspace : S.space = first '' B.space :=
    (intersectionComplex_space P Q hcompat).trans hPQ
  have hSspace' : S.space = second '' B.space := hSspace.trans hagree.image_eq
  have hseamPL : IsPLHomeomorphOn first B.space S.space := by
    rw [hSspace]
    exact hfirst.restrict (isPolyhedron_space B) (space_mono_of_faces_subset hBK')
  have hS : IsCombinatorialManifoldWithBoundary 2 S := hB.of_isPLHomeomorphOn hseamPL
  have hPb : (boundaryComplex 3 P).space = first '' (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isPLHomeomorphOn K P hK hfirst
  have hQb : (boundaryComplex 3 Q).space = second '' (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isPLHomeomorphOn K Q hK hsecond
  have hSP : S.faces ⊆ (boundaryComplex 3 P).faces :=
    faces_subset_boundary_of_space_subset P S 3 (fun _ hs => hs.1) (by
      rw [hSspace, hPb]
      exact image_mono (space_mono_of_faces_subset hBK))
  have hSQ : S.faces ⊆ (boundaryComplex 3 Q).faces :=
    faces_subset_boundary_of_space_subset Q S 3 (fun _ hs => hs.2) (by
      rw [hSspace', hQb]
      exact image_mono (space_mono_of_faces_subset hBK))
  let D := unionComplex P Q hcompat
  have hDfin : D.faces.Finite := unionComplex_faces_finite P Q hcompat hPfin hQfin
  letI : Finite D.faces := hDfin.to_subtype
  have hDS : P.space ∩ Q.space = S.space :=
    (intersectionComplex_space P Q hcompat).symm
  have hD : IsCombinatorialManifoldWithBoundary 3 D :=
    PartialBoundaryGluing.manifold_union_of_boundary_surface P Q S hcompat hP hQ hS
      hSP hSQ hDS
  have hDspace : D.space = P.space ∪ Q.space := unionComplex_space P Q hcompat
  have hDb := PartialBoundaryGluing.boundary_union_of_boundary_surface P Q S D
    hP hQ hS hD hSP hSQ hDS hDspace
  have himageRest (g : E → E × E × ℝ)
      (hg : IsPLHomeomorphOn g K.space (g '' K.space)) :
      closure (g '' (boundaryComplex 3 K).space \ g '' B.space) =
        g '' closure ((boundaryComplex 3 K).space \ B.space) := by
    rw [← image_sdiff_of_injOn hg.bijOn.injOn (boundaryComplex_space_subset 3 K)
      (space_mono_of_faces_subset hBK')]
    exact (hg.image_closure (isPolyhedron_space K).isCompact
      (sdiff_subset.trans (boundaryComplex_space_subset 3 K))).symm
  have hDb' : (boundaryComplex 3 D).space =
      first '' closure ((boundaryComplex 3 K).space \ B.space) ∪
        second '' closure ((boundaryComplex 3 K).space \ B.space) := by
    rw [hDb, hPb, hQb]
    rw [hSspace, himageRest first (by rw [hfirst.image_eq]; exact hfirst)]
    rw [← hSspace, hSspace', himageRest second (by rw [hsecond.image_eq]; exact hsecond)]
  exact ⟨{
    seam_source_subset := space_mono_of_faces_subset hBK'
    complex := D
    positive := P
    negative := Q
    seam := S
    complex_finite := hDfin
    positive_finite := hPfin
    negative_finite := hQfin
    seam_finite := hSfin
    manifold := hD
    positive_manifold := hP
    negative_manifold := hQ
    seam_manifold := hS
    first := first
    second := second
    first_pl := hfirst
    second_pl := hsecond
    union_eq := hDspace
    inter_eq := hDS
    seam_first := hSspace
    seam_second := hSspace'
    agree := hagree
    fold_first := hfirst_fst
    fold_second := hsecond_fst
    first_boundary := hPb
    second_boundary := hQb
    boundary_eq := hDb' }⟩

variable {K B : Geometry.SimplicialComplex ℝ E}

theorem Data.fold_mapsTo (D : Data K B) :
    MapsTo (fun z : E × E × ℝ => z.1) D.complex.space K.space := by
  intro z hz
  rw [D.union_eq] at hz
  rcases hz with hp | hn
  · obtain ⟨x, hx, rfl⟩ := D.first_pl.bijOn.surjOn hp
    change (D.first x).1 ∈ K.space
    rw [D.fold_first x hx]
    exact hx
  · obtain ⟨x, hx, rfl⟩ := D.second_pl.bijOn.surjOn hn
    change (D.second x).1 ∈ K.space
    rw [D.fold_second x hx]
    exact hx

def Data.fold (D : Data K B) : C(D.complex.space, K.space) :=
  ⟨fun z => ⟨z.val.1, D.fold_mapsTo z.property⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

theorem Data.cross_eq_iff (D : Data K B) {x y : E}
    (hx : x ∈ K.space) (hy : y ∈ K.space) :
    D.first x = D.second y ↔ x = y ∧ x ∈ B.space := by
  constructor
  · intro hxy
    have heq : x = y := by
      rw [← D.fold_first x hx, ← D.fold_second y hy, hxy]
    have hseam : D.first x ∈ D.seam.space := D.inter_eq.subset
      ⟨D.first_pl.bijOn.mapsTo hx, hxy.symm ▸ D.second_pl.bijOn.mapsTo hy⟩
    rw [D.seam_first] at hseam
    obtain ⟨z, hz, hzx⟩ := hseam
    have hzK : z ∈ K.space := D.seam_source_subset hz
    have hzx' : z = x := D.first_pl.bijOn.injOn hzK hx hzx
    exact ⟨heq, hzx' ▸ hz⟩
  · rintro ⟨rfl, hxB⟩
    exact D.agree hxB

theorem Data.orientable (D : Data K B) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hor : IsOrientable 3 K) (hconn : IsPreconnected B.space) :
    letI : Finite D.complex.faces := D.complex_finite.to_subtype
    IsOrientable 3 D.complex := by
  letI : Finite D.complex.faces := D.complex_finite.to_subtype
  letI : Finite D.positive.faces := D.positive_finite.to_subtype
  letI : Finite D.negative.faces := D.negative_finite.to_subtype
  have hmeet : IsPreconnected (D.positive.space ∩ D.negative.space) := by
    rw [D.inter_eq, D.seam_first]
    exact hconn.image D.first
      (D.first_pl.isPiecewiseAffineOn.continuousOn.mono D.seam_source_subset)
  exact IsOrientable.of_space_eq_union D.manifold D.positive_manifold D.negative_manifold
    D.union_eq hmeet ((isOrientable_iff_of_isPLHomeomorphOn hK D.first_pl).mp hor)
    ((isOrientable_iff_of_isPLHomeomorphOn hK D.second_pl).mp hor)

end RauzyN4.ActualPartialDouble
