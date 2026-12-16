import RauzyN4.PinnedLoopCompatible

/-!
The pinned orientable disk producer, applied to an actual null loop
in an actual boundary subcomplex.  The disk is constructed internally
and its rim lies in the specified boundary neighborhood, where it is
still essential.  This is the existence half of the marked Dehn disk
construction; the subsequent collar attachment restores the specified
rim pointwise.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.NullBoundaryLoopDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual disk producer is closed here over the paid cover,
normalization, and descent proofs.  No disk or loop-theorem oracle is
an input to the consumer. -/
theorem exists_proper_disk_in_boundary_buffer_of_null_loop
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (hBK : B.faces ⊆ K.faces)
    (hBbd : B.space ⊆ (boundaryComplex 3 K).space)
    (hBconn : IsConnected B.space)
    {V : Set E} (hBV : B.space ⊆ V)
    (hVbuffer : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] B.space)
    (γ : freeLoop B.space)
    (hnull : ((⟨Set.inclusion (space_mono_of_faces_subset hBK),
      continuous_inclusion _⟩ : C(B.space, K.space)).comp γ).Nullhomotopic)
    (hessential : ¬ ((⟨Set.inclusion hBV, continuous_inclusion hBV⟩ :
      C(B.space, V)).comp γ).Nullhomotopic) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      D ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ V,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(r '' stdSimplexBoundary 2, V)).Nullhomotopic := by
  have hBspace : B.space ⊆ K.space := space_mono_of_faces_subset hBK
  obtain ⟨P, f, a, δ, hP, hf, hfmap, hfbd, hδ, hhom⟩ :=
    exists_isPiecewiseAffineOn_fill_of_nullhomotopic K B hBK subset_rfl hBspace
      (fun y hy => hBconn.isPreconnected.connectedComponentIn hy) γ hnull
  let inclusionV : C(B.space, V) := ⟨Set.inclusion hBV, continuous_inclusion hBV⟩
  let δV : freeLoop V := inclusionV.comp δ
  have hδV : ¬ δV.Nullhomotopic := by
    intro h
    apply hessential
    exact FreeLoop.nullhomotopic_of_homotopic
      ((ContinuousMap.Homotopic.refl inclusionV).comp hhom) h
  have hnbhd : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (f '' frontier P) := by
    obtain ⟨O, hO, hBO, hOV⟩ := mem_nhdsSetWithin.mp hVbuffer
    refine mem_nhdsSetWithin.mpr ⟨O, hO, ?_, hOV⟩
    rintro y ⟨x, hx, rfl⟩
    exact hBO (hfbd hx)
  obtain ⟨S, hsource, hsubdiv, -, -, -, hproperS, hSB, β, hbase, hβ, -, hNcomap⟩ :=
    exists_normalSystem_of_isPiecewiseAffineOn K hK hP hf hfmap
      (hfbd.mono_right hBbd) hnbhd a δV hδ
      (⊥ : Subgroup (FundamentalGroup V (δV 0)))
      (fun hmeet => hδV ((conjugacyClassMeets_bot_iff_nullhomotopic δV _).mp hmeet))
  have hSK : S.manifoldComplex.space ⊆ K.space := by
    rw [S.manifold_space]
    exact (derivedNeighborhood_space_subset S.ambientComplex S.imageComplex).trans
      hsubdiv.space_eq.subset
  have hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space := hproperS.trans (congrArg frontier hsource.symm)
  have horS : S.IsOrientableManifold := S.isOrientableManifold_of_isSubdivision hK hsubdiv hor
  obtain ⟨A⟩ := exists_embeddedDisk_of_stallings_induction_general_orientable_buffered
    orientableCoverReductionStatement
    (lemmaTwoBufferedOrientableStatement_of_generalPosition_of_descentStepOrientable
      generalPositionInDoubleBuffered descentStepOrientableStatement)
    S horS hproper
  exact exists_polyhedralDisk_of_embeddedDisk K hK A hSK
    (fun z hz => (hSB hz).1) β hβ hbase hNcomap

/-- The boundary subcomplex is not an input here: the actual compact
polyhedron is triangulated and the same target carrier is subdivided
internally to contain it. -/
theorem exists_proper_disk_of_null_loop_in_polyhedral_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    {J V : Set E} (hJ : IsPolyhedron J) (hJconn : IsConnected J)
    (hJbd : J ⊆ (boundaryComplex 3 K).space) (hJV : J ⊆ V)
    (hVbuffer : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] J)
    (γ : freeLoop J)
    (hnull : ((⟨Set.inclusion (hJbd.trans (boundaryComplex_space_subset 3 K)),
      continuous_inclusion _⟩ : C(J, K.space)).comp γ).Nullhomotopic)
    (hessential : ¬ ((⟨Set.inclusion hJV, continuous_inclusion hJV⟩ :
      C(J, V)).comp γ).Nullhomotopic) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      D ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ V,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(r '' stdSimplexBoundary 2, V)).Nullhomotopic := by
  have hJK : J ⊆ K.space := hJbd.trans (boundaryComplex_space_subset 3 K)
  obtain ⟨L, hLfin, hLspace⟩ := hJ.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  obtain ⟨K', hK', hK'fin, hrest⟩ :=
    exists_isSubdivision_restrict_isSubdivision K L (hLspace.subset.trans hJK)
  letI : Finite K'.faces := hK'fin.to_subtype
  let B := restrict K' J
  letI : Finite B.faces := ((Set.toFinite K'.faces).subset (restrict_faces_subset K' J)).to_subtype
  have hBspace : B.space = J := by
    rw [hLspace] at hrest
    exact hrest.space_eq.trans hLspace
  have hK'man : IsCombinatorialManifoldWithBoundary 3 K' := hK.of_isSubdivision hK'
  have hK'orient : IsOrientable 3 K' := hor.subdivision hK hK'
  have hbd : (boundaryComplex 3 K').space = (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isSubdivision K K' hK hK'
  have hBbd : B.space ⊆ (boundaryComplex 3 K').space := by
    rw [hBspace, hbd]
    exact hJbd
  have hBV : B.space ⊆ V := hBspace.subset.trans hJV
  let γB : freeLoop B.space :=
    ⟨fun θ => ⟨γ θ, hBspace.symm.subset (γ θ).property⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  let iK : C(K.space, K'.space) :=
    ⟨Set.inclusion hK'.space_eq.symm.subset, continuous_inclusion _⟩
  have hnullB : ((⟨Set.inclusion (space_mono_of_faces_subset (restrict_faces_subset K' J)),
      continuous_inclusion _⟩ : C(B.space, K'.space)).comp γB).Nullhomotopic := by
    have h := hnull.comp_right iK
    exact h
  have hessentialB : ¬ ((⟨Set.inclusion hBV, continuous_inclusion hBV⟩ :
      C(B.space, V)).comp γB).Nullhomotopic := by
    intro h
    exact hessential h
  have hbufferB : V ∈ 𝓝ˢ[(boundaryComplex 3 K').space] B.space := by
    rw [hbd, hBspace]
    exact hVbuffer
  have hBconn : IsConnected B.space := hBspace.symm ▸ hJconn
  obtain ⟨D, r, hr, hDK', hproper, hboundary, hnon⟩ :=
    exists_proper_disk_in_boundary_buffer_of_null_loop K' B hK'man hK'orient
      (restrict_faces_subset K' J) hBbd hBconn hBV hbufferB γB hnullB hessentialB
  rw [hbd] at hproper
  exact ⟨D, r, hr, hDK'.trans hK'.space_eq.subset, hproper, hboundary, hnon⟩

end RauzyN4.NullBoundaryLoopDisk
