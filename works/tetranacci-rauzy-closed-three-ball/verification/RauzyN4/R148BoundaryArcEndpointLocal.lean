import RauzyN4.R148BoundaryArcNonseparation
import RauzyN4.R148BoundarySingletonGluing
import RauzyN4.R148CompactMinimalSeparator
import RauzyN4.R148BoundaryAbsoluteHomology

/-!
Genuine local avoidance at an ENDPOINT of an original embedded arc.
A minimal closed blocking carrier is split at a full parameter slice.
The two resulting closed proper obstacles meet in at most one point, so
the accepted whole-boundary and punctured-boundary H1/MV gluing removes
the blocker.  No chart, cap, Cell-side M0, or local H1 vanishing is assumed.
-/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryArcEndpointLocal
open R148BoundaryArcNonseparation R148BoundarySingletonGluing
open R148CompactMinimalSeparator R148HomologicalPathIntersection
open R148BoundaryAbsoluteHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- A complete closed initial parameter interval is contained in the
supplied endpoint neighborhood.  The slicing parameter is strictly
between both endpoints. -/
theorem exists_initial_closed_segment {p q : BoundarySpace} (k : Path p q)
    (W : Set BoundarySpace) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ r : unitInterval, 0 < r ∧ r < 1 ∧ k '' Iic r ⊆ W := by
  have hpre : k.extend ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
    k.continuous_extend.continuousAt.preimage_mem_nhds
      (by simpa only [k.extend_zero] using hW.mem_nhds hpW)
  obtain ⟨ρ,hρ,hρW⟩ := Metric.mem_nhds_iff.mp hpre
  let d : ℝ := min (ρ/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hρ) (by norm_num)
  have hdρ : d < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hdhalf : d ≤ 1/2 := min_le_right _ _
  have hdOne : d < 1 := hdhalf.trans_lt (by norm_num)
  let r : unitInterval := ⟨d,⟨hd.le,hdOne.le⟩⟩
  have hr0 : (0 : unitInterval) < r := hd
  have hr1 : r < (1 : unitInterval) := hdOne
  refine ⟨r,hr0,hr1,?_⟩
  rintro z ⟨t,ht,rfl⟩
  have htρ : (t : ℝ) < ρ :=
    (show (t : ℝ) ≤ d from ht).trans_lt hdρ
  have htball : (t : ℝ) ∈ Metric.ball (0 : ℝ) ρ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact htρ
  have htW : k.extend (t : ℝ) ∈ W := hρW htball
  rwa [k.extend_apply t.property] at htW

/-- The empty-overlap case uses actual H1 of the WHOLE original boundary;
the singleton-overlap case uses actual H1 of its specified puncture.
The conclusion is an actual common avoidance path. -/
theorem joinedIn_compl_union_of_inter_subset_singleton
    (A B : Set BoundarySpace) (hA : IsClosed A) (hB : IsClosed B)
    (c : BoundarySpace) (hAB : A ∩ B ⊆ {c})
    {x y : BoundarySpace} (hxyA : JoinedIn Aᶜ x y) (hxyB : JoinedIn Bᶜ x y) :
    JoinedIn (A ∪ B)ᶜ x y := by
  classical
  letI := boundarySpace_locallyPathConnectedSpace
  by_cases hc : c ∈ A ∧ c ∈ B
  · exact R148BoundarySingletonGluing.joinedIn_compl_union A B hA hB c
      hc.1 hc.2 hAB hxyA hxyB
  · have hdis : Disjoint A B := by
      apply disjoint_left.mpr
      intro z hzA hzB
      have he : z = c := hAB ⟨hzA,hzB⟩
      exact hc ⟨he ▸ hzA,he ▸ hzB⟩
    have hcover (z : BoundarySpace) : z ∈ Aᶜ ∨ z ∈ Bᶜ := by
      by_cases hzA : z ∈ A
      · exact Or.inr (fun hzB => disjoint_left.mp hdis hzA hzB)
      · exact Or.inl hzA
    have hH : Subsingleton (integralSingularHomology 1 BoundarySpace) :=
      ModuleCat.subsingleton_of_isZero
        (boundaryIntegerH1IsZero.of_iso (integerCoefficientIso 1 BoundarySpace))
    have hxy := joinedIn_inter_of_H1_zero Aᶜ Bᶜ
      hA.isOpen_compl hB.isOpen_compl hcover hH
      hxyA.source_mem hxyA.target_mem hxyB.source_mem hxyB.target_mem hxyA hxyB
    exact hxy.mono (fun z hz h => h.elim hz.1 hz.2)

/-- Every pair sufficiently near an embedded arc ENDPOINT can be joined
inside the given original neighborhood while avoiding the ENTIRE arc.
Only the original endpoint, neighborhood, and embedded path are inputs. -/
theorem exists_endpoint_avoiding_arc_neighborhood {p q : BoundarySpace}
    (k : Path p q) (hk : IsClosedEmbedding k)
    (W : Set BoundarySpace) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ N : Set BoundarySpace, IsOpen N ∧ p ∈ N ∧ N ⊆ W ∧
      ∀ x y : BoundarySpace, x ∈ N \ range k → y ∈ N \ range k →
        JoinedIn (W \ range k) x y := by
  classical
  letI := boundarySpace_compactSpace
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨r,hr0,hr1,hInitW⟩ := exists_initial_closed_segment k W hW hpW
  have hr0' : 0 < (r : ℝ) := hr0
  let s : unitInterval := ⟨(r : ℝ)/2,⟨(half_pos hr0').le,by linarith [r.property.2]⟩⟩
  have hs0 : (0 : unitInterval) < s := half_pos hr0'
  have hsr : s < r := by change (r : ℝ)/2 < (r : ℝ); linarith
  let Tₛ : Set BoundarySpace := k '' Ici s
  have hTₛ : IsCompact Tₛ := (isClosed_Ici.isCompact).image k.continuous
  have hpTₛ : p ∉ Tₛ := by
    rintro ⟨t,ht,he⟩
    have ht0 : t = 0 := hk.injective (he.trans k.source.symm)
    exact hs0.not_ge (ht0 ▸ ht)
  obtain ⟨N,⟨hN,hpN,hNc⟩,hNW⟩ :=
    (isOpen_isPathConnected_basis p).mem_iff.mp
      ((hW.inter hTₛ.isClosed.isOpen_compl).mem_nhds ⟨hpW,hpTₛ⟩)
  have hNW' : N ⊆ W := hNW.trans inter_subset_left
  refine ⟨N,hN,hpN,hNW',?_⟩
  intro x y hx hy
  by_contra hnot
  let F₀ : Set BoundarySpace := range k ∪ Wᶜ
  have hF₀ : IsCompact F₀ :=
    (isCompact_range k.continuous).union hW.isClosed_compl.isCompact
  have hblock : Blocks F₀ x {y} := by
    intro z hz γ
    have he : z = y := mem_singleton_iff.mp hz
    subst z
    by_contra hmiss
    apply hnot
    refine ⟨γ,?_⟩
    intro t
    have ht : γ t ∉ F₀ := fun h => hmiss ⟨t,h⟩
    have htW : γ t ∈ W := by
      by_contra hn
      exact ht (Or.inr hn)
    exact ⟨htW,fun h => ht (Or.inl h)⟩
  obtain ⟨F,hFF₀,hF⟩ := exists_minimal_separator hF₀ hblock
  have hFx : x ∉ F := by
    intro h
    rcases hFF₀ h with hK | hWc
    · exact hx.2 hK
    · exact hWc (hNW' hx.1)
  have hFy : y ∉ F := by
    intro h
    rcases hFF₀ h with hK | hWc
    · exact hy.2 hK
    · exact hWc (hNW' hy.1)
  have hFWK : F ∩ W ⊆ range k := by
    rintro z ⟨hzF,hzW⟩
    exact (hFF₀ hzF).resolve_right (not_not.mpr hzW)
  let H : Set BoundarySpace := k '' Iic r
  let T : Set BoundarySpace := k '' Ici r
  have hH : IsCompact H := (isClosed_Iic.isCompact).image k.continuous
  have hT : IsCompact T := (isClosed_Ici.isCompact).image k.continuous
  let A : Set BoundarySpace := F ∩ H
  let B : Set BoundarySpace := F ∩ (T ∪ Wᶜ)
  have hA : IsClosed A := hF.compact.isClosed.inter hH.isClosed
  /- Both halves are globally closed.  Defining B by the closed tail and
     W's closed complement avoids any assertion that a half-open arc image
     is ambient open; the exact full parameter images are retained. -/
  have hB : IsClosed B :=
    hF.compact.isClosed.inter (hT.isClosed.union hW.isClosed_compl)
  have hAF : A ⊆ F := inter_subset_left
  have hBF : B ⊆ F := inter_subset_left
  have hFA : ¬ F ⊆ A := by
    intro hsub
    have hFK : F ⊆ range k :=
      hsub.trans (inter_subset_right.trans (image_subset_range k _))
    have havoid := embedded_arc_avoiding_paths k hk x y hx.2 hy.2
    obtain ⟨t,ht⟩ := hF.blocks y (mem_singleton y) havoid.somePath
    exact havoid.somePath_mem t (hFK ht)
  have hFB : ¬ F ⊆ B := by
    intro hsub
    have hxy := hNc.joinedIn x hx.1 y hy.1
    obtain ⟨t,htF⟩ := hF.blocks y (mem_singleton y) hxy.somePath
    have htN := hxy.somePath_mem t
    obtain ⟨u,hu⟩ := hFWK ⟨htF,hNW' htN⟩
    have hus : u < s := by
      by_contra hn
      exact (hNW htN).2 ⟨u,le_of_not_gt hn,hu⟩
    have htT : hxy.somePath t ∉ T := by
      rintro ⟨v,hrv,hv⟩
      have he : u = v := hk.injective (hu.trans hv.symm)
      exact (hus.trans hsr).not_ge (he.symm ▸ hrv)
    exact (hsub htF).2.elim htT (fun h => h (hNW' htN))
  have hun : A ∪ B = F := by
    apply Subset.antisymm (union_subset hAF hBF)
    intro z hzF
    rcases hFF₀ hzF with hzK | hzW
    · obtain ⟨t,htz⟩ := hzK
      by_cases htr : t ≤ r
      · exact Or.inl ⟨hzF,⟨t,htr,htz⟩⟩
      · exact Or.inr ⟨hzF,Or.inl ⟨t,(lt_of_not_ge htr).le,htz⟩⟩
    · exact Or.inr ⟨hzF,Or.inr hzW⟩
  have hAB : A ∩ B ⊆ {k r} := by
    rintro z ⟨hzA,hzB⟩
    rcases hzB.2 with hzT | hzW
    · obtain ⟨t,ht,htz⟩ := hzA.2
      obtain ⟨u,hu,huz⟩ := hzT
      have htu : t = u := hk.injective (htz.trans huz.symm)
      have htr : t = r := le_antisymm ht (htu.symm ▸ hu)
      exact htz.symm.trans (congrArg k htr)
    · exact False.elim (hzW (hInitW hzA.2))
  obtain ⟨y₁,hy₁,γ,hγ⟩ := hF.bypass hA hAF hFA
  have hy₁' : y₁ = y := mem_singleton_iff.mp hy₁
  subst y₁
  obtain ⟨y₂,hy₂,β,hβ⟩ := hF.bypass hB hBF hFB
  have hy₂' : y₂ = y := mem_singleton_iff.mp hy₂
  subst y₂
  have havoid := joinedIn_compl_union_of_inter_subset_singleton A B hA hB (k r) hAB
    (show JoinedIn Aᶜ x y from ⟨γ,hγ⟩) (show JoinedIn Bᶜ x y from ⟨β,hβ⟩)
  rw [hun] at havoid
  obtain ⟨t,htF⟩ := hF.blocks y (mem_singleton y) havoid.somePath
  exact havoid.somePath_mem t htF

end RauzyN4.R148BoundaryArcEndpointLocal
