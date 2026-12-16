import RauzyN4.AnnularDisjointCleanCap

/-!
Actual replacement of a subdisk of one embedded disk by the clean
cap manufactured from a second, clean seam disk.  The two source
components are disjoint; the seam component is not required to be
proper.  The whole old rim is fixed.  The new disk is embedded and
proper, its intersection with the whole seam is a clopen subset of
the old intersection, and the selected circle is absent.

The cap, its source enlargement and the replacement map are outputs
of the paid geometric factory.  No clean replacement is assumed.
-/

noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CleanCapDiskReplacement

open AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  [HasGroupoid M (plGroupoid 3)]

/-- The ordinary disk has its original source and its entire rim
pointwise fixed.  The actual cap also excludes the full seam, not
only the selected circle or a local seam patch. -/
theorem exists_actual_replacement
    (D : FiniteSurfaceMap M) {P₀ P₁ Q E : Set Plane}
    (hP₀ : IsPLBall 2 P₀) (hP₁ : IsPLBall 2 P₁) (hPdis : Disjoint P₀ P₁)
    (hdom : D.domain = P₀ ∪ P₁)
    (hinj₀ : InjOn (⇑D) P₀) (hinj₁ : InjOn (⇑D) P₁)
    {Bd F Γ V : Set M} (hF : IsClosed F)
    (hfirst : (⇑D) '' P₀ ⊆ F)
    (hintersection : (⇑D) '' P₀ ∩ (⇑D) '' P₁ = Γ)
    (hproper : P₁ ∩ (⇑D) ⁻¹' Bd = frontier P₁)
    (hfiber : ∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2)
    (hnormal : ∀ y ∈ doublePointSet (⇑D) D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (⇑e '' (e.source ∩ Bd)) (e y))
    (hΓdouble : Γ ⊆ doublePointSet (⇑D) D.domain)
    (hQ : IsPLBall 2 Q) (hQint : Q ⊆ interior P₀)
    (hE : IsPLBall 2 E) (hEint : E ⊆ interior P₁)
    (hpre : D.domain ∩ (⇑D) ⁻¹' Γ = frontier Q ∪ frontier E)
    (hrest : IsClosed (doublePointPreimage (⇑D) D.domain \ (frontier Q ∪ frontier E)))
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = frontier Q)
    {k : Plane → Plane} (hk : IsPLHomeomorphOn k E Q)
    (hkbd : k '' frontier E = frontier Q)
    (hkvalues : EqOn (⇑D) (⇑D ∘ k) (frontier E))
    (hV : IsOpen V) (hQV : (⇑D) '' Q ⊆ V) (hVBd : Disjoint V Bd)
    (hVF : V ∩ F ⊆ (⇑D) '' P₀) :
    ∃ (E' : Set Plane) (G : SingularTwoCell M),
      IsPLBall 2 E' ∧ E ⊆ interior E' ∧ E' ⊆ interior P₁ ∧
      G.domain = P₁ ∧ InjOn (⇑G) P₁ ∧
      EqOn (⇑G) (⇑D) (frontier P₁) ∧ EqOn (⇑G) (⇑D) (P₁ \ E') ∧
      (⇑G) '' P₁ ⊆ (⇑D) '' P₁ ∪ V ∧
      P₁ ∩ (⇑G) ⁻¹' Bd = frontier P₁ ∧
      (⇑G) '' P₁ ∩ F = ((⇑D) '' P₁ ∩ F) \ ((⇑D) '' E') ∧
      IsClopen ((Subtype.val : {y : M // y ∈ (⇑D) '' P₁ ∩ F} → M) ⁻¹'
        ((⇑G) '' P₁ ∩ F)) ∧
      (∀ y ∈ (⇑G) '' P₁ ∩ F, ∀ᶠ z in 𝓝 y,
        z ∈ (⇑G) '' P₁ ↔ z ∈ (⇑D) '' P₁) ∧
      Disjoint ((⇑G) '' P₁ ∩ F) Γ := by
  classical
  have hP₀D : P₀ ⊆ D.domain := subset_union_left.trans hdom.symm.subset
  have hP₁D : P₁ ⊆ D.domain := subset_union_right.trans hdom.symm.subset
  have hQP₀ : Q ⊆ P₀ := hQint.trans interior_subset
  have hEP₁ : E ⊆ P₁ := hEint.trans interior_subset
  have hQDint : Q ⊆ interior D.domain :=
    hQint.trans (interior_mono hP₀D)
  have hEDint : E ⊆ interior D.domain :=
    hEint.trans (interior_mono hP₁D)
  have hQE : Disjoint Q E := hPdis.mono hQP₀ hEP₁
  have hcircles := hQE.mono hQ.isPolyhedron.isClosed.frontier_subset
    hE.isPolyhedron.isClosed.frontier_subset
  obtain ⟨E', Δ, hE', hEE', hE'D, -, -, hΔdom, hΔinj, hΔV, hΔbd, hΔmeet⟩ :=
    AnnularDisjointCleanCap.exists_adapted_clean_cap D hfiber hnormal hΓdouble
      hQ.isPLSphere_frontier hE.isPLSphere_frontier hcircles hpre hrest
      hQ hQDint rfl hclean (hinj₀.mono hQP₀) hE hEDint rfl hk hkbd hkvalues hQE hV hQV hVBd
  have hE'Dsub : E' ⊆ D.domain := hE'D.trans interior_subset
  have hE'P₁ : E' ⊆ P₁ := by
    obtain ⟨a, haE⟩ := hE.nonempty
    intro x hxE'
    by_contra hxP₁
    have hxP₀ : x ∈ P₀ := (hdom.subset (hE'Dsub hxE')).resolve_right hxP₁
    have hcover : E' ⊆ P₀ ∪ P₁ := hE'Dsub.trans hdom.subset
    obtain ⟨z, _, hz₀, hz₁⟩ := isPreconnected_closed_iff.mp hE'.isConnected.isPreconnected
      P₀ P₁ hP₀.isPolyhedron.isClosed hP₁.isPolyhedron.isClosed hcover
      ⟨x, hxE', hxP₀⟩ ⟨a, interior_subset (hEE' haE), hEP₁ haE⟩
    exact disjoint_left.mp hPdis hz₀ hz₁
  have hE'int : E' ⊆ interior P₁ := by
    intro x hx
    have hnot : x ∉ P₀ := fun hx₀ => disjoint_left.mp hPdis hx₀ (hE'P₁ hx)
    have hsub : interior D.domain ∩ P₀ᶜ ⊆ P₁ := by
      rintro y ⟨hyD, hy₀⟩
      exact (hdom.subset (interior_subset hyD)).resolve_left hy₀
    exact interior_maximal hsub
      (isOpen_interior.inter hP₀.isPolyhedron.isClosed.isOpen_compl) ⟨hE'D hx, hnot⟩
  have hE'closed : IsClosed E' := hE'.isPolyhedron.isClosed
  have hfrontE' : ∀ x ∈ E', x ∉ interior E' → x ∈ frontier E' := by
    intro x hx hxi
    exact ⟨subset_closure hx, hxi⟩
  have hfrontP₁ : frontier P₁ ⊆ P₁ := hP₁.isPolyhedron.isClosed.frontier_subset
  have hfrontE'P₁ : frontier E' ⊆ P₁ := hE'closed.frontier_subset.trans hE'P₁
  have hfront_no_seam : Disjoint ((⇑D) '' frontier E') F := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hxF
    have hxV : D x ∈ V := by
      rw [← hΔbd hx]
      exact hΔV (mem_image_of_mem (⇑Δ) (hE'closed.frontier_subset hx))
    have hxΓ : D x ∈ Γ := hintersection.subset
      ⟨hVF ⟨hxV, hxF⟩, mem_image_of_mem (⇑D) (hfrontE'P₁ hx)⟩
    rcases hpre.subset ⟨hP₁D (hfrontE'P₁ hx), hxΓ⟩ with hxQ | hxE
    · exact disjoint_left.mp hPdis
        (hQP₀ (hQ.isPolyhedron.isClosed.frontier_subset hxQ)) (hfrontE'P₁ hx)
    · exact hx.2 (hEE' (hE.isPolyhedron.isClosed.frontier_subset hxE))
  have hcap_no_seam : Disjoint ((⇑Δ) '' E') F := by
    apply disjoint_left.mpr
    intro y hy hyF
    have hyfirst : y ∈ (⇑D) '' P₀ := hVF ⟨hΔV hy, hyF⟩
    have hyold : y ∈ (⇑D) '' D.domain := image_mono hP₀D hyfirst
    exact disjoint_left.mp hfront_no_seam (hΔmeet.subset ⟨hy, hyold⟩) hyF
  let O := P₁ \ interior E'
  have hO : IsPolyhedron O := hP₁.isPolyhedron.sdiff_interior_of_isPLBall hE'
  have hOclosed : IsClosed O := hP₁.isPolyhedron.isClosed.sdiff isOpen_interior
  have hseam : E' ∩ O = frontier E' := by
    apply Subset.antisymm
    · rintro x ⟨hx, _, hxi⟩
      exact hfrontE' x hx hxi
    · intro x hx
      exact ⟨hE'closed.frontier_subset hx, hfrontE'P₁ hx, hx.2⟩
  have hcover : E' ∪ O = P₁ := by
    apply Subset.antisymm (union_subset hE'P₁ sdiff_subset)
    intro x hx
    by_cases hxi : x ∈ interior E'
    · exact Or.inl (interior_subset hxi)
    · exact Or.inr ⟨hx, hxi⟩
  have hΔPL : IsPLOn 2 3 (⇑Δ) E' := hΔdom ▸ Δ.isPLOn
  have hDPL : IsPLOn 2 3 (⇑D) O := D.isPLOn.mono_of_isPolyhedron hO
    (sdiff_subset.trans hP₁D)
  have hagree : EqOn (⇑Δ) (⇑D) (E' ∩ O) := hseam.symm ▸ hΔbd
  have hPL : IsPLOn 2 3 (E'.piecewise (⇑Δ) (⇑D)) P₁ := by
    have hh := IsPLOn.piecewise_of_isClosed hΔPL hDPL hE'closed hOclosed hagree
    rwa [hcover] at hh
  let G : SingularTwoCell M := ⟨P₁, hP₁, E'.piecewise (⇑Δ) (⇑D), hPL⟩
  have hGin (x : Plane) (hx : x ∈ E') : G x = Δ x := if_pos hx
  have hGout (x : Plane) (hx : x ∉ E') : G x = D x := if_neg hx
  have hGO (x : Plane) (hx : x ∈ O) : G x = D x := by
    by_cases hxE : x ∈ E'
    · exact (hGin x hxE).trans (hΔbd (hfrontE' x hxE hx.2))
    · exact hGout x hxE
  have hGinj : InjOn (⇑G) P₁ := by
    have hmix (x : Plane) (hx : x ∈ E') (y : Plane) (hy : y ∈ P₁)
        (he : Δ x = D y) : x = y := by
      obtain ⟨z, hz, hzx⟩ := hΔmeet.subset
        ⟨mem_image_of_mem (⇑Δ) hx, ⟨y, hP₁D hy, he.symm⟩⟩
      have hzx' : z = x := hΔinj (hE'closed.frontier_subset hz) hx
        ((hΔbd hz).trans hzx)
      have hxfront : x ∈ frontier E' := hzx' ▸ hz
      exact hinj₁ (hE'P₁ hx) hy ((hΔbd hxfront).symm.trans he)
    intro x hx y hy he
    by_cases hxE : x ∈ E' <;> by_cases hyE : y ∈ E'
    · exact hΔinj hxE hyE ((hGin x hxE).symm.trans (he.trans (hGin y hyE)))
    · exact hmix x hxE y hy ((hGin x hxE).symm.trans (he.trans (hGout y hyE)))
    · exact (hmix y hyE x hx ((hGin y hyE).symm.trans (he.symm.trans (hGout x hxE)))).symm
    · exact hinj₁ hx hy ((hGout x hxE).symm.trans (he.trans (hGout y hyE)))
  have hGfront : EqOn (⇑G) (⇑D) (frontier P₁) := by
    intro x hx
    exact hGout x (fun hxE => hx.2 (hE'int hxE))
  have hGrange : (⇑G) '' P₁ ⊆ (⇑D) '' P₁ ∪ V := by
    rintro y ⟨x, hx, rfl⟩
    by_cases hxE : x ∈ E'
    · rw [hGin x hxE]
      exact Or.inr (hΔV (mem_image_of_mem (⇑Δ) hxE))
    · rw [hGout x hxE]
      exact Or.inl (mem_image_of_mem (⇑D) hx)
  have hGproper : P₁ ∩ (⇑G) ⁻¹' Bd = frontier P₁ := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxB⟩
      by_cases hxE : x ∈ E'
      · have hv : G x ∈ V := (hGin x hxE).symm ▸ hΔV (mem_image_of_mem (⇑Δ) hxE)
        exact False.elim (disjoint_left.mp hVBd hv hxB)
      · have hxBD : D x ∈ Bd := by
          rw [← hGout x hxE]
          exact hxB
        exact hproper.subset ⟨hx, hxBD⟩
    · intro x hx
      have hh := hproper.symm.subset hx
      refine ⟨hh.1, ?_⟩
      change G x ∈ Bd
      rw [hGfront hx]
      exact hh.2
  have hGintersection : (⇑G) '' P₁ ∩ F = ((⇑D) '' P₁ ∩ F) \ ((⇑D) '' E') := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hxF⟩
      have hxout : x ∉ E' := by
        intro hxE
        exact disjoint_left.mp hcap_no_seam (mem_image_of_mem (⇑Δ) hxE)
          ((hGin x hxE) ▸ hxF)
      rw [hGout x hxout]
      refine ⟨⟨mem_image_of_mem (⇑D) hx, (hGout x hxout) ▸ hxF⟩, ?_⟩
      rintro ⟨z, hz, hzx⟩
      exact hxout ((hinj₁ (hE'P₁ hz) hx hzx) ▸ hz)
    · rintro y ⟨⟨⟨x, hx, rfl⟩, hxF⟩, hxRemoved⟩
      have hxout : x ∉ E' := fun hxE => hxRemoved (mem_image_of_mem (⇑D) hxE)
      exact ⟨⟨x, hx, hGout x hxout⟩, hxF⟩
  have hGcompact : IsCompact ((⇑G) '' P₁) :=
    hP₁.isPolyhedron.isCompact.image_of_continuousOn G.continuousOn
  have hremoved : IsClosed ((⇑D) '' E') :=
    (hE'.isPolyhedron.isCompact.image_of_continuousOn
      (D.continuousOn.mono hE'Dsub)).isClosed
  have hclopen : IsClopen ((Subtype.val : {y : M // y ∈ (⇑D) '' P₁ ∩ F} → M) ⁻¹'
      ((⇑G) '' P₁ ∩ F)) := by
    have hpreimage : ((Subtype.val : {y : M // y ∈ (⇑D) '' P₁ ∩ F} → M) ⁻¹'
        ((⇑G) '' P₁ ∩ F)) =
        ((Subtype.val : {y : M // y ∈ (⇑D) '' P₁ ∩ F} → M) ⁻¹' ((⇑D) '' E'))ᶜ := by
      ext z
      rw [hGintersection]
      change (z.val ∈ (⇑D) '' P₁ ∩ F ∧ z.val ∉ (⇑D) '' E') ↔
        z.val ∉ (⇑D) '' E'
      exact and_iff_right z.property
    refine ⟨(hGcompact.isClosed.inter hF).preimage continuous_subtype_val, ?_⟩
    rw [hpreimage]
    exact (hremoved.preimage continuous_subtype_val).isOpen_compl
  have hdeleted : Disjoint ((⇑G) '' P₁ ∩ F) Γ := by
    apply disjoint_left.mpr
    intro y hy hyΓ
    have hyOld := hGintersection.subset hy
    obtain ⟨x, hx, hxy⟩ := hyOld.1.1
    have hxΓ : D x ∈ Γ := hxy.symm ▸ hyΓ
    rcases hpre.subset ⟨hP₁D hx, hxΓ⟩ with hxQ | hxE
    · exact disjoint_left.mp hPdis
        (hQP₀ (hQ.isPolyhedron.isClosed.frontier_subset hxQ)) hx
    · exact hyOld.2 ⟨x, interior_subset (hEE' (hE.isPolyhedron.isClosed.frontier_subset hxE)), hxy⟩
  have hgerm : ∀ y ∈ (⇑G) '' P₁ ∩ F, ∀ᶠ z in 𝓝 y,
      z ∈ (⇑G) '' P₁ ↔ z ∈ (⇑D) '' P₁ := by
    have hnewcap : IsClosed ((⇑G) '' E') :=
      (hE'.isPolyhedron.isCompact.image_of_continuousOn
        (G.continuousOn.mono hE'P₁)).isClosed
    intro y hy
    have hyoldcap : y ∉ (⇑D) '' E' := (hGintersection.subset hy).2
    have hynewcap : y ∉ (⇑G) '' E' := by
      rintro ⟨x, hx, hxy⟩
      have hΔxy : Δ x = y := (hGin x hx).symm.trans hxy
      exact disjoint_left.mp hcap_no_seam ⟨x, hx, hΔxy⟩ hy.2
    filter_upwards [hremoved.isOpen_compl.mem_nhds hyoldcap,
      hnewcap.isOpen_compl.mem_nhds hynewcap] with z hzold hznew
    constructor
    · rintro ⟨x, hx, hxz⟩
      have hxout : x ∉ E' := fun hxE => hznew ⟨x, hxE, hxz⟩
      exact ⟨x, hx, (hGout x hxout).symm.trans hxz⟩
    · rintro ⟨x, hx, hxz⟩
      have hxout : x ∉ E' := fun hxE => hzold ⟨x, hxE, hxz⟩
      exact ⟨x, hx, (hGout x hxout).trans hxz⟩
  exact ⟨E', G, hE', hEE', hE'int, rfl, hGinj, hGfront,
    (fun x hx => hGout x hx.2), hGrange, hGproper, hGintersection, hclopen, hgerm, hdeleted⟩

end RauzyN4.CleanCapDiskReplacement
