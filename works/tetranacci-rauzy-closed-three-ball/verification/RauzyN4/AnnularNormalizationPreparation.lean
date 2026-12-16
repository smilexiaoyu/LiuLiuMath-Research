import RauzyN4.PinnedLoopCompatible

/-!
Normalization margins on the actual finite annular source.  The source
is an arbitrary finite complex, with its actual closed intrinsic boundary
specified as BdP.  Compactness, local injectivity, and the two-point fiber
bound produce every error tolerance and the star subdivision internally.
This is the preparation step for relative normalization; it does not
assert that a normal perturbation has already been constructed.
-/

noncomputable section
open Set Topology Classical Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalizationPreparation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Produce the finite source subdivision, the uniform injectivity scale,
and all coordinate error margins on a prescribed actual region. -/
theorem exists_preparation_on_actual_region
    {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MetricSpace M]
    (K : Geometry.SimplicialComplex ℝ X) [Finite K.faces]
    (f : X → M) (hf : ContinuousOn f K.space)
    (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hfiber : ∀ y, (K.space ∩ f ⁻¹' {y}).encard ≤ 2)
    (BdP : Set X) (hBdP : IsClosed BdP) {BdM B W V : Set M}
    (hbuffer : ∀ x ∈ BdP, B ∈ 𝓝[BdM] (f x))
    (hVopen : IsOpen V)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hVec : V ⊆ ec.source)
    (Rc Ac : Geometry.SimplicialComplex ℝ X)
    (hRfin : Rc.faces.Finite) (hAR : Ac.faces ⊆ Rc.faces)
    (hRdom : Rc.space ⊆ K.space) (hRV : Rc.space ⊆ f ⁻¹' V)
    (hAfree : Disjoint Ac.space (f ⁻¹' closure W)) :
    ∃ (T : Geometry.SimplicialComplex ℝ X) (κ δ ε : ℝ),
      0 < κ ∧ 0 < δ ∧ 0 < ε ∧ T.faces.Finite ∧ T.space = K.space ∧ StarInj T f ∧
        (∀ g : X → M, (∀ x ∈ K.space, dist (g x) (f x) < δ) →
          StarInj T g → UniformInjectivityScale K.space g κ ∧
            ∀ y, (K.space ∩ g ⁻¹' {y}).encard ≤ 2) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (f x)) < ε → z ∈ ⇑ec '' V ∧ dist (ec.symm z) (f x) < δ) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (f x)) < ε → ec.symm z ∈ closure W → x ∈ Rc.space \ Ac.space) ∧
        ∀ x ∈ Rc.space ∩ BdP, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (f x)) < ε → ec.symm z ∈ BdM → B ∈ 𝓝[BdM] (ec.symm z) := by
  obtain ⟨T, hT, hTfin, hTstar⟩ :=
    exists_isSubdivision_injOn_starComplex K f hloc
  have : Finite T.faces := hTfin.to_subtype
  have hTsp : T.space = K.space := hT.space_eq
  obtain ⟨κ, δ, hκ, hδ, hcert⟩ := exists_uniformInjectivityScale_and_fiber_encard_le_two_of_close
    T (f) (by rw [hTsp]; exact hf) (by rw [hTsp]; exact hfiber)
  have : Finite Rc.faces := hRfin.to_subtype
  have : Finite Ac.faces := (hRfin.subset hAR).to_subtype
  have hRc : IsCompact Rc.space := (isPolyhedron_space Rc).isCompact
  have hAc : IsCompact Ac.space := (isPolyhedron_space Ac).isCompact
  have hAR' : Ac.space ⊆ Rc.space := space_mono_of_faces_subset hAR
  have hDR : ContinuousOn (f) Rc.space := hf.mono hRdom
  have hKA : IsCompact (f '' Ac.space) := hAc.image_of_continuousOn (hDR.mono hAR')
  obtain ⟨d₀, hd₀, hd₀sub⟩ := hKA.exists_thickening_subset_open isClosed_closure.isOpen_compl
    (by
      rintro _ ⟨x, hx, rfl⟩ hxW
      exact Set.disjoint_left.mp hAfree hx hxW)
  let G : Set M := ⋃ O ∈ {O : Set M | IsOpen O ∧ O ∩ BdM ⊆ B}, O
  have hG : IsOpen G := isOpen_biUnion fun O hO => hO.1
  have hGB : ∀ m ∈ G, B ∈ 𝓝[BdM] m := by
    intro m hm
    obtain ⟨O, hO, hmO⟩ := mem_iUnion₂.mp hm
    exact mem_nhdsWithin.mpr ⟨O, hO.1, hmO, hO.2⟩
  have hKF : IsCompact (f '' (Rc.space ∩ BdP)) :=
    (hRc.inter_right hBdP).image_of_continuousOn (hDR.mono inter_subset_left)
  obtain ⟨d₁, hd₁, hd₁sub⟩ := hKF.exists_thickening_subset_open hG
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨O, hO, hxO, hOB⟩ := mem_nhdsWithin.mp
        (hbuffer x hx.2)
      exact mem_iUnion₂.mpr ⟨O, ⟨hO, hOB⟩, hxO⟩)
  have hKR : IsCompact (f '' Rc.space) := hRc.image_of_continuousOn hDR
  have hKRV : f '' Rc.space ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hRV hx
  have hKe : IsCompact (⇑ec '' (f '' Rc.space)) :=
    hKR.image_of_continuousOn (ec.continuousOn.mono (hKRV.trans hVec))
  have hVe : IsOpen (⇑ec '' V) := ec.isOpen_image_of_subset_source hVopen hVec
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := hKe.exists_cthickening_subset_open hVe (image_mono hKRV)
  have hLc : IsCompact (cthickening ε₁ (⇑ec '' (f '' Rc.space))) := hKe.cthickening
  have hLt : cthickening ε₁ (⇑ec '' (f '' Rc.space)) ⊆ ec.target := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := hε₁sub hz
    exact ec.map_source (hVec hm)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hLc.uniformContinuousOn_of_continuous (ec.continuousOn_symm.mono hLt))
  obtain ⟨ε₂, hε₂, hε₂uc⟩ := huc (min δ (min d₀ d₁)) (lt_min hδ (lt_min hd₀ hd₁))
  have hclose : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (f x)) < min ε₁ ε₂ →
        z ∈ ⇑ec '' V ∧ dist (ec.symm z) (f x) < min δ (min d₀ d₁) := by
    intro x hx z hz
    have hmem : ec (f x) ∈ ⇑ec '' (f '' Rc.space) := ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    have hzL : z ∈ cthickening ε₁ (⇑ec '' (f '' Rc.space)) :=
      mem_cthickening_of_dist_le z (ec (f x)) ε₁ _ hmem (hz.trans_le (min_le_left _ _)).le
    have hdist := hε₂uc z hzL (ec (f x)) (self_subset_cthickening _ hmem)
      (hz.trans_le (min_le_right _ _))
    rw [ec.left_inv (hVec (hRV hx))] at hdist
    exact ⟨hε₁sub hzL, hdist⟩
  refine ⟨T, κ, δ, min ε₁ ε₂, hκ, hδ, lt_min hε₁ hε₂, hTfin, hTsp, hTstar, ?_, ?_, ?_, ?_⟩
  · intro g hg hstar
    rw [← hTsp] at hg ⊢
    exact hcert g hg hstar
  · intro x hx z hz
    obtain ⟨hzV, hdist⟩ := hclose x hx z hz
    exact ⟨hzV, hdist.trans_le (min_le_left _ _)⟩
  · intro x hx z hz hzW
    refine ⟨hx, fun hxA => ?_⟩
    have hdist := (hclose x hx z hz).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact hd₀sub (mem_thickening_iff.mpr ⟨f x, ⟨x, hxA, rfl⟩, hdist⟩) hzW
  · intro x hx z hz _
    have hdist := (hclose x hx.1 z hz).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact hGB _ (hd₁sub (mem_thickening_iff.mpr ⟨f x, ⟨x, hx, rfl⟩, hdist⟩))

end RauzyN4.AnnularNormalizationPreparation

