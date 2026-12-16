import RauzyN4.ActualDiskEndpointLinks
import RauzyN4.LocalizedConeDiskMotion

/-!
Actual endpoint repair.  The link crosscut and its supported ambient
motion are produced from the original disk and the two original split
carriers.  The entire boundary of the original three-manifold stays
pointwise fixed.  The new disk/seam intersection is literally a single
nondegenerate segment germ at the specified endpoint.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualDiskEndpointRepair

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

private theorem image_eq_of_fixed_compl (h : E ≃ₜ E) {S : Set E}
    (hfix : EqOn h id Sᶜ) : h '' S = S := by
  apply Subset.antisymm
  · rintro z ⟨w, hw, rfl⟩
    by_contra hz
    have heq : h w = w := h.injective (hfix hz)
    exact hz (heq.symm ▸ hw)
  · intro z hz
    refine ⟨h.symm z, ?_, h.apply_symm_apply z⟩
    by_contra hw
    have heq : h.symm z = z := (hfix hw).symm.trans (h.apply_symm_apply z)
    exact hw (heq.symm ▸ hz)

private theorem mem_image_iff_symm (h : E ≃ₜ E) (S : Set E) (z : E) :
    z ∈ h '' S ↔ h.symm z ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [h.symm_apply_apply]
  · intro hz
    exact ⟨h.symm z, hz, h.apply_symm_apply z⟩

private theorem cone_inter_cone {p : E} {S A B : Set E}
    (hrad : IsRadiallyInjective p S) (hAS : A ⊆ S) (hBS : B ⊆ S) :
    coneSet p A ∩ coneSet p B = coneSet p (A ∩ B) := by
  apply Subset.antisymm
  · rintro z ⟨hzA, hzB⟩
    rcases mem_coneSet_iff.mp hzA with hzp | ⟨a, ha, s, hs, hs1, hza⟩
    · rw [hzp]
      exact apex_mem_coneSet p (A ∩ B)
    rcases mem_coneSet_iff.mp hzB with hzp | ⟨b, hb, t, ht, ht1, hzb⟩
    · rw [hzp]
      exact apex_mem_coneSet p (A ∩ B)
    have hab : a = b := hrad.eq_of_add_smul_eq (hAS ha) (hBS hb) hs ht
      (hza.symm.trans hzb)
    exact mem_coneSet_iff.mpr (Or.inr ⟨a, ⟨ha, hab.symm ▸ hb⟩, s, hs, hs1, hza⟩)
  · intro z hz
    exact ⟨coneSet_mono p inter_subset_left hz, coneSet_mono p inter_subset_right hz⟩

structure Data (K F : Geometry.SimplicialComplex ℝ E) (Q : Set E) (x : E) (U : Set E) where
  motion : E ≃ₜ E
  motion_pl : IsPLHomeomorphOn motion univ univ
  outside : EqOn motion id Uᶜ
  carrier_pl : IsPLHomeomorphOn motion K.space K.space
  boundary_fixed : EqOn motion id (boundaryComplex 3 K).space
  fixed : motion x = x
  endpoint : E
  endpoint_ne : endpoint ≠ x
  intersection_germ : ∀ᶠ z in 𝓝 x,
    z ∈ (motion '' Q) ∩ F.space ↔ z ∈ segment ℝ x endpoint

/-- This consumer performs the actual localized ambient move.  Its link
input is the internally produced `ActualDiskEndpointLinks.Data`. -/
theorem of_actual_links_with_cone_germ
    (hdim : Module.finrank ℝ E = 3)
    {K F : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hFK : F.space ⊆ K.space) {Q : Set E} {x : E} {U : Set E}
    (D : ActualDiskEndpointLinks.Data K F Q x U) :
    ∃ R : Data K F Q x U, R.endpoint = D.crossing ∧
      ∀ᶠ z in 𝓝 x, z ∈ R.motion '' Q ↔ z ∈ coneSet x D.newArc := by
  letI : Finite D.refined.faces := D.finite_refined.to_subtype
  letI : Finite D.link.faces := D.finite_link.to_subtype
  let C := coneComplex D.cone
  letI : Finite C.faces :=
    (coneComplex_faces_finite D.cone D.finite_link).to_subtype
  have hCspace : C.space = coneSet x D.link.space := coneComplex_space_eq_coneSet D.cone
  have hCball : IsPLBall 3 C.space :=
    D.cone.isPLBall_of_isPLBall ⟨D.diskParameter, D.disk_parameter⟩
  have hCm : IsCombinatorialManifoldWithBoundary 3 C :=
    hCball.isCombinatorialManifoldWithBoundary
  have hCstar : C.space = closedStar D.refined x := by
    rw [hCspace, D.link_eq, closedStar_eq_coneComplex_space D.refined D.vertex,
      coneComplex_space_eq_coneSet]
  have hCK : C.space ⊆ K.space := by
    rw [hCstar, ← D.subdivision.space_eq]
    exact closedStar_subset_space D.refined x
  have hCU : C.space ⊆ U := hCstar.subset.trans D.star_subset
  have hxC : x ∈ C.space := apex_mem_coneComplex_space D.cone
  have hCnhds : C.space ∈ 𝓝[K.space] x := by
    rw [hCstar, ← D.subdivision.space_eq]
    exact closedStar_mem_nhdsWithin D.refined x
  obtain ⟨h, G, hh, hhout, hhfront, hG, hGx, hGarc, hlocal⟩ :=
    LocalizedConeDiskMotion.exists_localized_crosscut_move hdim D.cone
      D.disk_parameter D.old_parameter D.new_parameter D.old_subset D.new_subset
      D.old_boundary D.new_boundary D.new_zero D.new_one
  rw [← hCspace] at hhout hhfront hG hlocal
  have hCimage : h '' C.space = C.space := image_eq_of_fixed_compl h hhout
  have hCmap : MapsTo h C.space C.space := fun _ hz => hCimage.subset (mem_image_of_mem h hz)
  have hCsym : MapsTo h.symm C.space C.space := by
    intro z hz
    exact (mem_image_iff_symm h C.space z).mp (hCimage.symm.subset hz)
  have hKout : EqOn h id K.spaceᶜ := fun z hz => hhout (fun hzC => hz (hCK hzC))
  have hKimage : h '' K.space = K.space := image_eq_of_fixed_compl h hKout
  have hhK : IsPLHomeomorphOn h K.space K.space := by
    have hr := hh.restrict (isPolyhedron_space K) (subset_univ _)
    rwa [hKimage] at hr
  have hfix : EqOn h id (boundaryComplex 3 K).space := by
    intro z hz
    by_cases hzC : z ∈ C.space
    · apply hhfront
      rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim C hCm]
      exact inter_boundaryComplex_space_subset_of_subset K C hK hCm hCK ⟨hzC, hz⟩
    · exact hhout hzC
  have hxp : h x = x := (mem_of_mem_nhdsWithin hxC hlocal).trans hGx
  have hsymx : h.symm x = x := h.injective ((h.apply_symm_apply x).trans hxp.symm)
  have hsymt : Filter.Tendsto h.symm (𝓝 x) (𝓝 x) := by
    have ht : Filter.Tendsto h.symm (𝓝 x) (𝓝 (h.symm x)) :=
      h.symm.continuous.continuousAt
    rwa [hsymx] at ht
  have hsymCt : Filter.Tendsto h.symm (𝓝[C.space] x) (𝓝[C.space] x) := by
    have ht := (h.symm.continuous.continuousOn x hxC).tendsto_nhdsWithin hCsym
    rwa [hsymx] at ht
  have hqgerm := hsymt.eventually D.disk_germ
  have hcgerm := hsymCt.eventually hlocal
  have himagegerm : ∀ᶠ z in 𝓝[C.space] x,
      z ∈ h '' Q ↔ z ∈ coneSet x D.newArc := by
    filter_upwards [self_mem_nhdsWithin, hcgerm, mem_nhdsWithin_of_mem_nhds hqgerm]
      with z hzC hzg hzQ
    have hsymzC : h.symm z ∈ C.space := hCsym hzC
    have hGz : G (h.symm z) = z := hzg.symm.trans (h.apply_symm_apply z)
    rw [mem_image_iff_symm]
    constructor
    · intro hz
      exact hGarc.subset ⟨h.symm z, hzQ.mpr hz, hGz⟩
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hGarc.symm.subset hz
      have hwC : w ∈ C.space := by
        rw [hCspace]
        exact coneSet_mono x D.old_subset hw
      have hwsym : w = h.symm z := hG.bijOn.injOn hwC hsymzC (hwz.trans hGz.symm)
      exact hzQ.mp (hwsym ▸ hw)
  have hconeInter : coneSet x D.newArc ∩ coneSet x D.seamArc =
      segment ℝ x D.crossing := by
    rw [cone_inter_cone D.cone.radial D.new_subset D.seam_subset,
      D.crossing_eq, coneSet_eq_iUnion_segment (singleton_nonempty D.crossing),
      biUnion_singleton]
  obtain ⟨V, hV, hVgood⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp himagegerm
  have hnewgerm : ∀ᶠ z in 𝓝 x, z ∈ h '' Q ↔ z ∈ coneSet x D.newArc := by
    filter_upwards [hV, hqgerm] with z hzV hzQ
    constructor
    · intro hz
      have hsymzQ : h.symm z ∈ Q := (mem_image_iff_symm h Q z).mp hz
      have hsymzC : h.symm z ∈ C.space := by
        rw [hCspace]
        exact coneSet_mono x D.old_subset (hzQ.mpr hsymzQ)
      have hzC : z ∈ C.space := by
        have hm := hCmap hsymzC
        rwa [h.apply_symm_apply] at hm
      exact (hVgood ⟨hzV, hzC⟩).mp hz
    · intro hz
      have hzC : z ∈ C.space := by
        rw [hCspace]
        exact coneSet_mono x D.new_subset hz
      exact (hVgood ⟨hzV, hzC⟩).mpr hz
  obtain ⟨W, hW, hWK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCnhds
  have hinter : ∀ᶠ z in 𝓝 x,
      z ∈ (h '' Q) ∩ F.space ↔ z ∈ segment ℝ x D.crossing := by
    filter_upwards [hV, hW, D.seam_germ] with z hzV hzW hzF
    constructor
    · rintro ⟨hzQ, hzSeam⟩
      have hzC : z ∈ C.space := hWK ⟨hzW, hFK hzSeam⟩
      exact hconeInter.subset ⟨(hVgood ⟨hzV, hzC⟩).mp hzQ, hzF.mpr hzSeam⟩
    · intro hz
      have hzcones := hconeInter.symm.subset hz
      have hzC : z ∈ C.space := by
        rw [hCspace]
        exact coneSet_mono x D.new_subset hzcones.1
      exact ⟨(hVgood ⟨hzV, hzC⟩).mpr hzcones.1, hzF.mp hzcones.2⟩
  refine ⟨{
    motion := h
    motion_pl := hh
    outside := fun z hz => hhout (fun hzC => hz (hCU hzC))
    carrier_pl := hhK
    boundary_fixed := hfix
    fixed := hxp
    endpoint := D.crossing
    endpoint_ne := ?_
    intersection_germ := hinter }, rfl, hnewgerm⟩
  intro heq
  exact D.cone.notMem_space
    (Eq.mp (congrArg (fun w : E => w ∈ D.link.space) heq) D.crossing_mem)

/-- The original segment-germ interface is retained as a projection of
the stronger actual cone-germ construction. -/
theorem of_actual_links
    (hdim : Module.finrank ℝ E = 3)
    {K F : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hFK : F.space ⊆ K.space) {Q : Set E} {x : E} {U : Set E}
    (D : ActualDiskEndpointLinks.Data K F Q x U) :
    Nonempty (Data K F Q x U) := by
  obtain ⟨R, -, -⟩ := of_actual_links_with_cone_germ hdim hK hFK D
  exact ⟨R⟩

/-- The repaired disk is still the actual embedded disk and is proper
in the same manifold, with every point of the original rim fixed. -/
theorem Data.preserves_disk
    {K F : Geometry.SimplicialComplex ℝ E} {Q : Set E} {x : E} {U : Set E}
    (D : Data K F Q x U) {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQK : Q ⊆ K.space)
    (hproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2) :
    IsPLHomeomorphOn (D.motion ∘ r) (stdSimplex ℝ (Fin 3)) (D.motion '' Q) ∧
      D.motion '' Q ⊆ K.space ∧
      (∀ t ∈ stdSimplexBoundary 2, D.motion (r t) = r t) ∧
      (D.motion '' Q) ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 := by
  have hQpoly : IsPolyhedron Q := (show IsPLBall 2 Q from ⟨r, hr⟩).isPolyhedron
  have hDpl : IsPLHomeomorphOn D.motion Q (D.motion '' Q) :=
    D.motion_pl.restrict hQpoly (subset_univ _)
  refine ⟨hr.trans hDpl, ?_, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact D.carrier_pl.bijOn.mapsTo (hQK hw)
  · intro t ht
    exact D.boundary_fixed (hproper.symm.subset (mem_image_of_mem r ht)).2
  · apply Subset.antisymm
    · rintro z ⟨⟨w, hw, hwz⟩, hzB⟩
      have hwz' : w = z := D.motion.injective (hwz.trans (D.boundary_fixed hzB).symm)
      exact hproper.subset ⟨hwz' ▸ hw, hzB⟩
    · intro z hz
      have h := hproper.symm.subset hz
      exact ⟨⟨z, h.1, D.boundary_fixed h.2⟩, h.2⟩

/-- Original-data producer: no link choice, new crosscut, relative
ambient motion, or repaired intersection is supplied by the caller. -/
theorem exists_actual_endpoint_repair
    (hdim : Module.finrank ℝ E = 3)
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    {X Y : Set E} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    (hcover : K.space = X ∪ Y) (hmeet : X ∩ Y = F.space)
    {Q : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) A)
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) B)
    (hrim : r '' stdSimplexBoundary 2 = A ∪ B)
    (hAX : A ⊆ X) (hBY : B ⊆ Y)
    {x y : E} (hxy : x ≠ y)
    (hα0 : α 0 = x) (hα1 : α 1 = y) (hβ0 : β 0 = x) (hβ1 : β 1 = y)
    (hAF : A ∩ F.space = {x, y}) (hBF : B ∩ F.space = {x, y})
    (hxFbd : x ∈ (boundaryComplex 2 F).space)
    (hFproper : ∀ᶠ z in 𝓝 x,
      (z ∈ F.space ∧ z ∈ (boundaryComplex 3 K).space) ↔
        z ∈ (boundaryComplex 2 F).space)
    {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    Nonempty (Data K F Q x U) := by
  obtain ⟨D⟩ := ActualDiskEndpointLinks.exists_actual_endpoint_links K F hK hF hX hY
    hcover hmeet hr hQK hQproper hα hβ hrim hAX hBY hxy hα0 hα1 hβ0 hβ1
    hAF hBF hxFbd hFproper hU hxU
  have hFK : F.space ⊆ K.space := by
    intro z hz
    exact hcover.symm.subset (Or.inl (hmeet.symm.subset hz).1)
  exact of_actual_links hdim hK hFK D

end RauzyN4.ActualDiskEndpointRepair
