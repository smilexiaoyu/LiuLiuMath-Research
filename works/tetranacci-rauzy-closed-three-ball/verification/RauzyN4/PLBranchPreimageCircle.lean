import RauzyN4.PLDoubleCircleSplit

/-!
Recognition of the actual source preimage of a PL circle under a
compact locally injective PL map with at most two points per fiber.
The connected preimage is proved to be a PL circle.  This fills the
source-circle input needed by the orientable annular bicollar theorem.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PLBranchPreimageCircle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

open RauzyN4.ProjectedPLAnnulus

variable {S E : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem affine_injective_of_two_fibers
    {P : Set S} {f : S → E} (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {s : Finset S} {A : S →ᵃ[ℝ] E}
    (hsub : convexHull ℝ (s : Set S) ⊆ P)
    (hA : EqOn f A (convexHull ℝ (s : Set S))) :
    InjOn A (convexHull ℝ (s : Set S)) := by
  intro x hx y hy hAxy
  by_contra hxy
  let z := midpoint ℝ x y
  have hz : z ∈ convexHull ℝ (s : Set S) := (convex_convexHull ℝ _).midpoint_mem hx hy
  have hxz : x ≠ z := by
    intro h
    exact hxy ((left_eq_midpoint_iff (R := ℝ)).mp h)
  have hyz : y ≠ z := by
    intro h
    exact hxy ((right_eq_midpoint_iff (R := ℝ)).mp h)
  have hAzx : A z = A x := by
    rw [show z = midpoint ℝ x y by rfl, A.map_midpoint, hAxy, midpoint_self]
  have hfxy : f x = f y := (hA hx).trans (hAxy.trans (hA hy).symm)
  have hfzx : f z = f x := (hA hz).trans (hAzx.trans (hA hx).symm)
  have hfiber : ({x, y, z} : Set S) ⊆ P ∩ f ⁻¹' {f x} := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨hsub hx, rfl⟩
    · exact ⟨hsub hy, hfxy.symm⟩
    · exact ⟨hsub hz, hfzx⟩
  have hbound := (encard_mono hfiber).trans (hcard (f x))
  rw [encard_insert_of_notMem (by simp [hxy, hxz]), encard_pair hyz] at hbound
  norm_num at hbound

/-- The actual branch preimage admits a finite triangulation with
edges only.  The dimensional bound is derived from affine pieces and
the actual two-point fiber bound. -/
theorem exists_branch_complex_card_le_two
    {P : Set S} (hP : IsPolyhedron P) {f : S → E} (hf : IsPiecewiseAffineOn f P)
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 1 L) :
    ∃ K : Geometry.SimplicialComplex ℝ S, K.faces.Finite ∧ K.space = P ∩ f ⁻¹' L.space ∧
      ∀ s ∈ K.faces, s.card ≤ 2 := by
  have hJ : IsPolyhedron (P ∩ f ⁻¹' L.space) :=
    hf.isPolyhedron_inter_preimage_of_isPolyhedron hP (isPolyhedron_space L)
  obtain ⟨K₀, hK₀fin, hK₀space⟩ := hJ.exists_simplicialComplex
  letI : Finite K₀.faces := hK₀fin.to_subtype
  have hf₀ : IsPiecewiseAffineOn f K₀.space := by
    rw [hK₀space]
    exact hf.mono_of_isPolyhedron hJ inter_subset_left
  obtain ⟨K₁, hK₁, hK₁fin, hface⟩ := hf₀.exists_isSubdivision_affineOn_faces K₀
  letI : Finite K₁.faces := hK₁fin.to_subtype
  have hK₁space : K₁.space = P ∩ f ⁻¹' L.space := hK₁.space_eq.trans hK₀space
  have hf₁ : IsPiecewiseAffineOn f K₁.space := by
    rw [hK₁.space_eq]
    exact hf₀
  let Q : L.faces → Set S := fun t => K₁.space ∩ f ⁻¹' convexHull ℝ (t.val : Set E)
  have hQpoly : ∀ t, IsPolyhedron (Q t) := by
    intro t
    exact hf₁.isPolyhedron_inter_preimage_of_isPolyhedron (isPolyhedron_space K₁)
      (isHPolytope_convexHull_of_affineIndependent _ (L.indep t.property)).isPolyhedron
  obtain ⟨K, hKK₁, hKfin, hQunion⟩ :=
    exists_isSubdivision_subcomplexes K₁ Q hQpoly (fun _ => inter_subset_left)
  have hKspace : K.space = P ∩ f ⁻¹' L.space := hKK₁.space_eq.trans hK₁space
  have hKaff : ∀ s ∈ K.faces, ∃ A : S →ᵃ[ℝ] E,
      EqOn f A (convexHull ℝ (s : Set S)) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hKK₁.exists_face_subset hs
    obtain ⟨A, hA⟩ := hface t ht
    exact ⟨A, hA.mono hst⟩
  have hKmaps : ∀ s ∈ K.faces, ∃ t ∈ L.faces,
      MapsTo f (convexHull ℝ (s : Set S)) (convexHull ℝ (t : Set E)) := by
    intro s hs
    have hcent : s.centroid ℝ id ∈ openSimplex s :=
      centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)
    have hcentK : s.centroid ℝ id ∈ K.space :=
      K.convexHull_subset_space hs (openSimplex_subset_convexHull s hcent)
    have hcentK₁ : s.centroid ℝ id ∈ K₁.space := hKK₁.space_eq ▸ hcentK
    have hcentJ : s.centroid ℝ id ∈ P ∩ f ⁻¹' L.space := hKspace ▸ hcentK
    obtain ⟨t, ht, hqt⟩ := L.mem_space_iff.mp hcentJ.2
    let t' : L.faces := ⟨t, ht⟩
    have hcentQ : s.centroid ℝ id ∈ Q t' := ⟨hcentK₁, hqt⟩
    rw [hQunion t'] at hcentQ
    obtain ⟨r, ⟨hr, hrQ⟩, hcentr⟩ := mem_iUnion₂.mp hcentQ
    have hsr : s ⊆ r := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hr hcent hcentr
    have hsQ : convexHull ℝ (s : Set S) ⊆ Q t' :=
      (convexHull_mono (Finset.coe_subset.mpr hsr)).trans hrQ
    exact ⟨t, ht, fun x hx => (hsQ hx).2⟩
  refine ⟨K, hKfin, hKspace, ?_⟩
  intro s hs
  obtain ⟨A, hA⟩ := hKaff s hs
  obtain ⟨t, ht, hmaps⟩ := hKmaps s hs
  have hsource : convexHull ℝ (s : Set S) ⊆ P := by
    intro x hx
    exact (hKspace ▸ K.convexHull_subset_space hs hx).1
  have hAinj := affine_injective_of_two_fibers hcard hsource hA
  have himageIndependent : AffineIndependent ℝ ((↑) : {u // u ∈ s.image A} → E) :=
    affineIndependent_image_of_injOn_convexHull A (K.indep hs) hAinj
  have himageSpan : (s.image A : Set E) ⊆ (affineSpan ℝ (t : Set E) : Set E) := by
    intro y hy
    obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hxconv : x ∈ convexHull ℝ (s : Set S) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hxs)
    have hxmap := hmaps hxconv
    rw [hA hxconv] at hxmap
    exact convexHull_subset_affineSpan _ hxmap
  have hbound : (s.image A).card ≤ t.card :=
    himageIndependent.card_le_card_of_subset_affineSpan himageSpan
  have himageCard : (s.image A).card = s.card :=
    Finset.card_image_iff.mpr (hAinj.mono (subset_convexHull ℝ _))
  rw [himageCard] at hbound
  exact hbound.trans (hL.card_le L ht)

/-- Every point of the actual inverse image has a PL interval
neighborhood, and lies away from that interval's boundary.  The
interval is pulled back from a target closed star through the actual
locally injective map. -/
theorem exists_local_branch_interval
    {P : Set S} (hP : IsPolyhedron P) {f : S → E} (hf : IsPiecewiseAffineOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 1 L) (hLD : L.space ⊆ doublePointSet f P)
    {x : S} (hx : x ∈ P ∩ f ⁻¹' L.space) :
    ∃ H : Geometry.SimplicialComplex ℝ S, H.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 1 H ∧ x ∈ H.space ∧
      (∀ᶠ z in 𝓝 x, z ∈ P ∩ f ⁻¹' L.space ↔ z ∈ H.space) ∧
      x ∉ (boundaryComplex 1 H).space := by
  let J := P ∩ f ⁻¹' L.space
  let px : J := ⟨x, hx⟩
  let y := f x
  have hy : y ∈ L.space := hx.2
  have hJ : IsPolyhedron J :=
    hf.isPolyhedron_inter_preimage_of_isPolyhedron hP (isPolyhedron_space L)
  have hp := isCoveringMap_branchProjection hP.isCompact hf.continuousOn hloc hcard hLD
  obtain ⟨U, hU, hinjU⟩ := Covering.isLocallyInjective_domRestrict_iff.mp hloc x hx.1
  obtain ⟨O, hO, hOU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨Q, hQpoly, hQO, hQnhds⟩ := exists_isHPolytope_subset_mem_nhds hO
  let C := J ∩ Q
  have hCpoly : IsPolyhedron C := hJ.inter hQpoly.isPolyhedron
  have hCJ : C ⊆ J := inter_subset_left
  have hCP : C ⊆ P := hCJ.trans inter_subset_left
  have hCU : C ⊆ U := fun z hz => hOU ⟨hQO hz.2, hCP hz⟩
  have hCnhds : C ∈ 𝓝[J] x :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hQnhds)
  have hfC : IsPiecewiseAffineOn f C := hf.mono_of_isPolyhedron hCpoly hCP
  have hCpl : IsPLHomeomorphOn f C (f '' C) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hCpoly hfC
      (hinjU.mono hCU).bijOn_image
  have hsourceNhds : ((↑) : J → S) ⁻¹' C ∈ 𝓝 px :=
    preimage_coe_mem_nhds_subtype.mpr hCnhds
  have himageNhds := hp.isLocalHomeomorph.isOpenMap.image_mem_nhds hsourceNhds
  have himageEq : branchProjection f P L.space '' (((↑) : J → S) ⁻¹' C) =
      ((↑) : L.space → E) ⁻¹' (f '' C) := by
    ext z
    constructor
    · rintro ⟨w, hwC, rfl⟩
      exact ⟨w, hwC, rfl⟩
    · rintro ⟨w, hwC, hwz⟩
      exact ⟨⟨w, hCJ hwC⟩, hwC, Subtype.ext hwz⟩
  rw [himageEq] at himageNhds
  have himageWithin : f '' C ∈ 𝓝[L.space] y := preimage_coe_mem_nhds_subtype.mp himageNhds
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp himageWithin
  obtain ⟨R, hR, hRfin, hyR, hstarV⟩ :=
    exists_isSubdivision_closedStar_subset_of_mem_nhds L hy hV
  letI : Finite R.faces := hRfin.to_subtype
  have hstarSub : closedStar R y ⊆ f '' C := by
    intro z hz
    apply hVsub
    refine ⟨hstarV hz, ?_⟩
    rw [← hR.space_eq]
    exact closedStar_subset_space R y hz
  have hyOpen : y ∈ openSimplex ({y} : Finset E) := mem_openSimplex_singleton y
  have hstarBall : IsPLBall 1 (closedStar R y) := by
    have hRman := hL.isCombinatorialManifoldWithBoundary.of_isSubdivision hR
    have hball := hRman.isPLBall_faceStarComplex R hyR
    rwa [faceStarComplex_space R hyR hyOpen] at hball
  let Vsrc := C ∩ f ⁻¹' closedStar R y
  have hVpoly : IsPolyhedron Vsrc := hCpl.isPolyhedron_preimage hstarBall.isPolyhedron hstarSub
  have himageV : f '' Vsrc = closedStar R y := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact hw.2
    · intro z hz
      obtain ⟨w, hwC, hwz⟩ := hstarSub hz
      exact ⟨w, ⟨hwC, by change f w ∈ closedStar R y; rwa [hwz]⟩, hwz⟩
  have hVpl : IsPLHomeomorphOn f Vsrc (closedStar R y) := by
    have h := hCpl.restrict hVpoly inter_subset_left
    rwa [himageV] at h
  have hVball : IsPLBall 1 Vsrc := hstarBall.of_isPLHomeomorphOn hVpl.symm
  obtain ⟨H, hHfin, hHspace⟩ := hVpoly.exists_simplicialComplex
  letI : Finite H.faces := hHfin.to_subtype
  have hHman : IsCombinatorialManifoldWithBoundary 1 H := by
    apply IsPLBall.isCombinatorialManifoldWithBoundary (n := 0) (K := H)
    rw [hHspace]
    exact hVball
  have hxC : x ∈ C := mem_of_mem_nhdsWithin hx hCnhds
  have hxV : x ∈ Vsrc := ⟨hxC, mem_closedStar_self R hyR⟩
  have hstarWithin : closedStar R y ∈ 𝓝[L.space] y := by
    rw [← hR.space_eq]
    exact closedStar_mem_nhdsWithin R y
  have htargetNhds : ((↑) : L.space → E) ⁻¹' closedStar R y ∈
      𝓝 (branchProjection f P L.space px) := preimage_coe_mem_nhds_subtype.mpr hstarWithin
  have hpreimageNhds := hp.continuous.continuousAt htargetNhds
  change ((↑) : J → S) ⁻¹' (f ⁻¹' closedStar R y) ∈ 𝓝 px at hpreimageNhds
  have hpreimageWithin : f ⁻¹' closedStar R y ∈ 𝓝[J] x :=
    preimage_coe_mem_nhds_subtype.mp hpreimageNhds
  have hVnhds : Vsrc ∈ 𝓝[J] x := Filter.inter_mem hCnhds hpreimageWithin
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hVnhds
  have hxH : x ∈ H.space := hHspace ▸ hxV
  let T := faceStarComplex R ({y} : Finset E)
  letI : Finite T.faces := (faceStarComplex_faces_finite R ({y} : Finset E)).to_subtype
  have hTspace : T.space = closedStar R y := faceStarComplex_space R hyR hyOpen
  have hVplHT : IsPLHomeomorphOn f H.space T.space := by rw [hHspace, hTspace]; exact hVpl
  have hboundary : x ∈ (boundaryComplex 1 H).space ↔ f x ∈ (boundaryComplex 1 L).space := by
    have hmap := (mem_boundaryComplex_space_iff_of_isPLHomeomorphOn H T hHman hVplHT hxH).symm
    have htarget : f x ∈ (boundaryComplex 1 T).space ↔ f x ∈ (boundaryComplex 1 L).space := by
      have hstar := mem_boundaryComplex_faceStarComplex_space_iff
        (n := 0) R (hL.isCombinatorialManifoldWithBoundary.of_isSubdivision hR) hyR hyOpen
      rw [boundaryComplex_space_of_isSubdivision (n := 0) L R
        hL.isCombinatorialManifoldWithBoundary hR] at hstar
      simpa only [T, y] using hstar
    exact hmap.trans htarget
  refine ⟨H, hHfin, hHman, hxH, ?_, ?_⟩
  · filter_upwards [hW] with z hzW
    rw [hHspace]
    exact ⟨fun hzJ => hWsub ⟨hzW, hzJ⟩, fun hzV => hCJ hzV.1⟩
  · intro hxB
    obtain ⟨s, hs, -⟩ := (boundaryComplex 1 L).mem_space_iff.mp (hboundary.mp hxB)
    rw [hL.boundaryComplex_faces_eq_empty L] at hs
    exact hs

/-- The actual branch preimage is a finite closed PL one-manifold.
No simple connectivity or disk hypothesis is used. -/
theorem exists_actual_closed_branch_complex
    {P : Set S} (hP : IsPolyhedron P) {f : S → E} (hf : IsPiecewiseAffineOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 1 L) (hLD : L.space ⊆ doublePointSet f P) :
    ∃ K : Geometry.SimplicialComplex ℝ S, K.faces.Finite ∧
      K.space = P ∩ f ⁻¹' L.space ∧ IsCombinatorialManifold 1 K := by
  obtain ⟨K, hKfin, hKspace, hKcard⟩ :=
    exists_branch_complex_card_le_two hP hf hcard L hL.isCombinatorialManifoldWithBoundary
  letI : Finite K.faces := hKfin.to_subtype
  refine ⟨K, hKfin, hKspace, (isCombinatorialManifold_one_iff K).mpr ⟨hKcard, ?_⟩⟩
  intro x hx
  have hxK : x ∈ K.space := K.convexHull_subset_space hx (by simp)
  obtain ⟨H, hHfin, hHman, hxH, heq, hxNotH⟩ :=
    exists_local_branch_interval hP hf hloc hcard L hL hLD (hKspace ▸ hxK)
  letI : Finite H.faces := hHfin.to_subtype
  obtain ⟨R, hR, hRfin, hxR⟩ := exists_isSubdivision_singleton_mem H hxH
  letI : Finite R.faces := hRfin.to_subtype
  have hRman : IsCombinatorialManifoldWithBoundary 1 R := hHman.of_isSubdivision hR
  have hxNotR : x ∉ (boundaryComplex 1 R).space := by
    intro hxB
    exact hxNotH (boundaryComplex_space_of_isSubdivision H R hHman hR ▸ hxB)
  have heqR : ∀ᶠ z in 𝓝 x, z ∈ K.space ↔ z ∈ R.space := by
    filter_upwards [heq] with z hz
    rw [hKspace, hR.space_eq]
    exact hz
  rcases (isCombinatorialManifoldWithBoundary_one_iff R).mp hRman |>.2 x hxR with
    hsingle | hpair
  · exfalso
    apply hxNotR
    have hxBoundaryFace : {x} ∈ (boundaryComplex 1 R).faces := by
      apply (hRman.mem_boundaryComplex_iff_unique_coface (dE := Classical.decEq _) R (by simp)).mpr
      simpa only [Finset.mem_singleton, Finset.pair_comm] using hsingle
    exact (boundaryComplex 1 R).convexHull_subset_space hxBoundaryFace (by simp)
  · exact neighbors_eq_pair_of_eventually_eq K R hKcard (fun s hs => hRman.card_le R hs)
      hx hxR heqR hpair

/-- In the connected case, the actual preimage is itself a PL circle.
Together with `PLDoubleCircleSplit`, this gives the geometric circle
alternative needed before any collar or surgery is chosen. -/
theorem isPLSphere_actual_preimage_of_connected
    {P : Set S} (hP : IsPolyhedron P) {f : S → E} (hf : IsPiecewiseAffineOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set E} (hΓ : IsPLSphere 1 Γ) (hΓD : Γ ⊆ doublePointSet f P)
    (hconn : ConnectedSpace ↥(P ∩ f ⁻¹' Γ)) : IsPLSphere 1 (P ∩ f ⁻¹' Γ) := by
  obtain ⟨L, hLfin, hLspace⟩ := hΓ.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hL : IsCombinatorialManifold 1 L := by
    apply IsPLSphere.isCombinatorialManifold (n := 0)
    rw [hLspace]
    exact hΓ
  have hLD : L.space ⊆ doublePointSet f P := hLspace.symm ▸ hΓD
  obtain ⟨K, hKfin, hKspace, hK⟩ := exists_actual_closed_branch_complex hP hf hloc hcard L hL hLD
  letI : Finite K.faces := hKfin.to_subtype
  have hKspace' : K.space = P ∩ f ⁻¹' Γ := hKspace.trans (by rw [hLspace])
  have hKconn : IsConnected K.space := by
    rw [hKspace']
    exact isConnected_iff_connectedSpace.mpr hconn
  have hcircle : IsPLSphere 1 K.space :=
    isPLSphere_one_of_edgeGraph_connected K hK (edgeGraph_connected_of_isConnected_space K hKconn)
  rwa [hKspace'] at hcircle

end RauzyN4.PLBranchPreimageCircle
