import RauzyN4.ActualMarkedSimplicialAnnulus
import RauzyN4.RelativePLImageNeighborhood

/-!
An actual proper PL annular map, with a clean specified late collar,
produces an actual embedded annulus in the same finite three-manifold.
The finite source, refined target, image neighborhood, whole covering
tower and all descent surgeries are internal.  Early markings are
relative to a boundary buffer, so additional closed boundary walls
are allowed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMarkedPLAnnulus

open AnnularLiftRelativeGeometry AnnularEndNontriviality AnnularTowerTopEmbedding
open AnnularMarkedBoundaryRegion AnnularBoundaryBuffer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Early : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0} : Set ℝ)
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)

/-- These are properties of the existing actual map, before any
embedding or tower has been constructed. -/
structure Data (K : Geometry.SimplicialComplex ℝ E)
    (J : Geometry.SimplicialComplex ℝ F) (f : F × ℝ → E) where
  sourceCircle : loopCircle ≃ₜ J.space
  pl : IsPiecewiseAffineOn f (J.space ×ˢ Icc (0 : ℝ) 1)
  mapsTo : MapsTo f (J.space ×ˢ Icc (0 : ℝ) 1) K.space
  proper : (J.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' (boundaryComplex 3 K).space =
    J.space ×ˢ ({0, 1} : Set ℝ)
  late_injective : InjOn (fun x : F => f (x, 1)) J.space
  ends_disjoint : Disjoint ((fun x : F => f (x, 0)) '' J.space)
    ((fun x : F => f (x, 1)) '' J.space)
  cleanLevel : ℝ
  clean_low : (2 / 3 : ℝ) < cleanLevel
  clean_high : cleanLevel < 1
  clean_fiber : ∀ q ∈ J.space ×ˢ Icc cleanLevel 1,
    (J.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {f q} = {q}

def Data.endMap
    {K : Geometry.SimplicialComplex ℝ E} {J : Geometry.SimplicialComplex ℝ F}
    {f : F × ℝ → E} (D : Data K J f) (t : I) : C(J.space, K.space) := by
  let L : C(J.space, J.space ×ˢ Icc (0 : ℝ) 1) :=
    ⟨fun x => ⟨(x, t), x.property, t.property⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let P : C(J.space ×ˢ Icc (0 : ℝ) 1, K.space) :=
    ⟨fun x => ⟨f x, D.mapsTo x.property⟩, D.pl.continuousOn.domRestrict.subtype_mk _⟩
  exact P.comp L

private theorem Data.toSimplicial
    {K : Geometry.SimplicialComplex ℝ E} {J : Geometry.SimplicialComplex ℝ F}
    [Finite J.faces] {f : F × ℝ → E} (D : Data K J f)
    (S : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite S.faces]
    (N : Geometry.SimplicialComplex ℝ E)
    (hS : S.space = J.space ×ˢ Icc (0 : ℝ) 1)
    (hfaces : ∀ s ∈ S.faces, s.image f ∈ N.faces)
    (heq : EqOn (simplicialMap S f) f S.space)
    (hproper : (J.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' (boundaryComplex 3 N).space =
      J.space ×ˢ ({0, 1} : Set ℝ)) :
    Nonempty (SimplicialAnnulusData N J S f) := by
  have hpoint (x : F) (hx : x ∈ J.space) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (x, t) ∈ S.space := hS.symm.subset ⟨hx, ht⟩
  have hproperS : S.space ∩ simplicialMap S f ⁻¹' (boundaryComplex 3 N).space =
      J.space ×ˢ ({0, 1} : Set ℝ) := by
    ext q
    constructor
    · rintro ⟨hq, hqb⟩
      apply hproper.subset
      refine ⟨hS.subset hq, ?_⟩
      change f q ∈ (boundaryComplex 3 N).space
      rw [← heq hq]
      exact hqb
    · intro hq
      have hbase := hproper.superset hq
      have hqS := hS.symm.subset hbase.1
      refine ⟨hqS, ?_⟩
      change simplicialMap S f q ∈ (boundaryComplex 3 N).space
      rw [heq hqS]
      exact hbase.2
  have hlate : InjOn (fun x : F => simplicialMap S f (x, 1)) J.space := by
    intro x hx y hy hxy
    change simplicialMap S f (x, 1) = simplicialMap S f (y, 1) at hxy
    rw [heq (hpoint x hx 1 (by norm_num)), heq (hpoint y hy 1 (by norm_num))] at hxy
    exact D.late_injective hx hy hxy
  have hends : Disjoint ((fun x : F => simplicialMap S f (x, 0)) '' J.space)
      ((fun x : F => simplicialMap S f (x, 1)) '' J.space) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    change simplicialMap S f (x, 0) = y at hxy
    change simplicialMap S f (z, 1) = y at hzy
    rw [heq (hpoint x hx 0 (by norm_num))] at hxy
    rw [heq (hpoint z hz 1 (by norm_num))] at hzy
    exact disjoint_left.mp D.ends_disjoint ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
  let Q : Set (F × ℝ) := J.space ×ˢ Icc D.cleanLevel 1
  have hQ : IsPolyhedron Q := (isPolyhedron_space J).prod isHPolytope_Icc.isPolyhedron
  have hQS : Q ⊆ S.space := by
    intro q hq
    exact hpoint q.1 hq.1 q.2 ⟨by linarith [D.clean_low, hq.2.1], hq.2.2⟩
  have hclean : ∀ q ∈ Q,
      S.space ∩ simplicialMap S f ⁻¹' {simplicialMap S f q} = {q} := by
    intro q hq
    have hqS := hQS hq
    ext z
    constructor
    · rintro ⟨hz, hzf⟩
      have hraw : z ∈ (J.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {f q} := by
        refine ⟨hS.subset hz, ?_⟩
        change f z = f q
        rw [← heq hz, ← heq hqS]
        exact mem_singleton_iff.mp hzf
      exact (D.clean_fiber q hq).subset hraw
    · intro hz
      have hzq : z = q := mem_singleton_iff.mp hz
      subst z
      exact ⟨hqS, rfl⟩
  have hinj : InjOn (simplicialMap S f) Q := by
    intro x hx y hy hxy
    have hyfiber : y ∈ S.space ∩ simplicialMap S f ⁻¹' {simplicialMap S f x} :=
      ⟨hQS hy, hxy.symm⟩
    exact (mem_singleton_iff.mp ((hclean x hx).subset hyfiber)).symm
  have hcleanpl : IsPLHomeomorphOn (simplicialMap S f) Q (simplicialMap S f '' Q) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ
      ((isPiecewiseAffineOn_simplicialMap S f).mono_of_isPolyhedron hQ hQS) hinj.bijOn_image
  exact ⟨{
    sourceCircle := D.sourceCircle
    space_eq := hS
    faces := hfaces
    proper := hproperS
    late_injective := hlate
    ends_disjoint := hends
    cleanLevel := D.cleanLevel
    clean_low := D.clean_low
    clean_high := D.clean_high
    clean_fiber := hclean
    clean_pl := hcleanpl
  }⟩

/-- There is no assumed simplicial source, target refinement, image
neighborhood, finite tower or embedded terminal annulus in this input. -/
theorem exists_marked_embedding
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (f : F × ℝ → E) (D : Data K J f)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e Circle J.space)
    {b : Circle} (q : Path b b)
    (hnon : ¬ (q.map ((D.endMap 1).comp (circleMap J e he)).continuous).Homotopic
      (Path.refl (D.endMap 1 (circleMap J e he b))))
    (V R : Set E)
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (f '' (J.space ×ˢ ({0, 1} : Set ℝ))))
    (hR : IsClopen (((↑) : ↥((boundaryComplex 3 K).space ∩ V) → E) ⁻¹' R))
    (hearly : (fun x : F => f (x, 0)) '' J.space ⊆ R)
    (havoid : Disjoint R ((fun x : F => f (x, 1)) '' J.space)) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder K.space ∧
      (∀ z ∈ Circle, k (z, 1) = f (e z, 1)) ∧
      (∀ z ∈ Cylinder, k z ∈ (boundaryComplex 3 K).space ↔ z.2 = 0 ∨ z.2 = 1) ∧
      MapsTo k Ends ((boundaryComplex 3 K).space ∩ V) ∧
      MapsTo k Early ((boundaryComplex 3 K).space ∩ R) := by
  let P : Set (F × ℝ) := J.space ×ˢ Icc (0 : ℝ) 1
  let Q : Set (F × ℝ) := J.space ×ˢ ({0, 1} : Set ℝ)
  have hP : IsPolyhedron P := (isPolyhedron_space J).prod isHPolytope_Icc.isPolyhedron
  have hQ : IsPolyhedron Q := (isPolyhedron_space J).prod
    ((isHPolytope_singleton (0 : ℝ)).isPolyhedron.union
      (isHPolytope_singleton (1 : ℝ)).isPolyhedron)
  have hQP : Q ⊆ P := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases ht with rfl | rfl
    · exact ⟨hx, by norm_num⟩
    · exact ⟨hx, by norm_num⟩
  obtain ⟨S, L, B, C, T, hSfin, hLfin, hBfin, hCfin, hSspace, hQspace, hLsub,
      hBL, _, hfaces, heq, hBimage, _, hT, _, _, hproperT, _⟩ :=
    RelativePLImageNeighborhood.exists_finite_relative_image_neighborhood K hK
      hP hQ hQP D.pl D.mapsTo D.proper hV
  letI : Finite S.faces := hSfin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  letI : Finite C.faces := hCfin.to_subtype
  letI : Finite T.complex.faces := T.finite_faces.to_subtype
  have hL := hK.of_isSubdivision hLsub
  have hLor : IsOrientable 3 L := hor.subdivision hK hLsub
  have hTor : IsOrientable 3 T.complex :=
    RelativePLImageNeighborhood.orientable_relative_neighborhood L B hL hLor T
  have hTK : T.complex.space ⊆ K.space :=
    T.space_eq.subset.trans ((derivedNeighborhood_space_subset L B).trans hLsub.space_eq.subset)
  obtain ⟨D'⟩ := D.toSimplicial S T.complex hSspace
    (fun s hs => T.faces_subset (hfaces s hs)) (heq.mono hSspace.subset) hproperT
  let incl : C(T.complex.space, K.space) := ContinuousMap.inclusion hTK
  have hlateMap : (incl.comp (actualEnd D' 1)).comp (circleMap J e he) =
      (D.endMap 1).comp (circleMap J e he) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change simplicialMap S f (e z, 1) = f (e z, 1)
    exact heq ⟨he.bijOn.mapsTo z.property, zero_le_one, le_rfl⟩
  have hnon' : ¬ (q.map (((incl.comp (actualEnd D' 1)).comp
        (circleMap J e he)).continuous)).Homotopic
      (Path.refl (incl (actualEnd D' 1 (circleMap J e he b)))) := by
    change ¬ (q.map (((incl.comp (actualEnd D' 1)).comp (circleMap J e he)).continuous)).Homotopic
      (Path.refl (((incl.comp (actualEnd D' 1)).comp (circleMap J e he)) b))
    rw [hlateMap]
    exact hnon
  have hLbd : (boundaryComplex 3 L).space = (boundaryComplex 3 K).space := by
    have hid : IsPLHomeomorphOn id K.space L.space := by
      rw [hLsub.space_eq]
      exact (isPolyhedron_space K).isPLHomeomorphOn_id
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn K L hK hid
  have htrace : simplicialMap S f '' Q = f '' Q := (heq.mono hQP).image_eq
  have htraceB : simplicialMap S f '' Q ⊆ B.space := by
    rw [htrace, hBimage]
    exact image_mono hQP
  have hVL : V ∈ 𝓝ˢ[(boundaryComplex 3 L).space] (simplicialMap S f '' Q) := by
    rw [hLbd, htrace]
    exact hV
  have hbuffer : (boundaryComplex 3 K).space ∩ V ∈
      𝓝ˢ[(boundaryComplex 3 T.complex).space] (simplicialMap S f '' Q) := by
    simpa only [hLbd] using common_boundary_mem L B hL hBL T htraceB hVL
  have hregion : IsClopen (((↑) : ↥((boundaryComplex 3 T.complex).space ∩
      ((boundaryComplex 3 K).space ∩ V)) → E) ⁻¹' R) :=
    relatively_clopen_projection_preimage id continuous_id.continuousOn
      (fun _ hx => hx.2) hR
  have hearly' : (fun x : F => simplicialMap S f (x, 0)) '' J.space ⊆ R := by
    rintro y ⟨x, hx, rfl⟩
    change simplicialMap S f (x, 0) ∈ R
    rw [heq (show (x, 0) ∈ P from ⟨hx, le_rfl, zero_le_one⟩)]
    exact hearly ⟨x, hx, rfl⟩
  have havoid' : Disjoint R ((fun x : F => simplicialMap S f (x, 1)) '' J.space) := by
    apply havoid.mono_right
    rintro y ⟨x, hx, rfl⟩
    change simplicialMap S f (x, 1) ∈ ((fun x : F => f (x, 1)) '' J.space)
    rw [heq (show (x, 1) ∈ P from ⟨hx, zero_le_one, le_rfl⟩)]
    exact ⟨x, hx, rfl⟩
  obtain ⟨k, hk, hkT, hk1, hkpr, hkends, hk0⟩ :=
    ActualMarkedSimplicialAnnulus.exists_marked_embedding T.complex hT hTor
      J S hQspace f D' e he incl q hnon' ((boundaryComplex 3 K).space ∩ V) R
      hbuffer hregion hearly' havoid'
  refine ⟨k, hk, fun _ hx => hTK (hkT hx), ?_, ?_, fun _ hx => (hkends hx).2, ?_⟩
  · intro z hz
    exact (hk1 z hz).trans (heq ⟨he.bijOn.mapsTo hz, zero_le_one, le_rfl⟩)
  · intro z hz
    constructor
    · intro hb
      exact (hkpr z hz).mp
        (inter_boundaryComplex_space_subset_of_subset K T.complex hK hT hTK ⟨hkT hz, hb⟩)
    · intro ht
      exact (hkends ⟨hz.1, ht⟩).2.1
  · intro z hz
    exact ⟨(hkends ⟨hz.1, Or.inl hz.2⟩).2.1, (hk0 hz).2⟩

end RauzyN4.ActualMarkedPLAnnulus
