import RauzyN4.ReturningArcResolvedResult
import RauzyN4.AnnularBoundaryArcTube
import RauzyN4.AnnularPlaneTransport
import RauzyN4.AnnularBranchArcParameter

/-!
Complete actual returning-arc descent.  The original finite annular
map and an original finite target branch supply every source cut,
paired arc, tube, four-page reading and repaired map internally.
The original late parametrization is retained pointwise, and the
new early boundary stays in the actual common-wall buffer.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcDescent

open RauzyN4.AnnularNormalization RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningAnnulusOuterModel RauzyN4.AnnularBoundaryEndChart

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The selected old branch is the only geometric surgery input.
All repaired-map conditions and the strict finite decrease are outputs. -/
theorem exists_step_of_actual_branch
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : Source → Plane),
      IsPLHomeomorphOn κ annulus D.domain →
      ∀ (Bd B W : Set L.space),
        D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain →
        (∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)}) →
        (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, InjOn (⇑D) V) →
        (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
        (∀ y ∈ doublePointSet D D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (e '' (e.source ∩ Bd)) (e y)) →
        BoundarySideOn D W Bd →
        (∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[Bd] z) →
        ∀ {ι : Type} [Fintype ι] (Δ : ι → Set L.space),
          doublePointSet D D.domain = ⋃ i, Δ i →
          (∀ i, IsClosed (Δ i)) →
          (Pairwise fun i k => Disjoint (Δ i) (Δ k)) →
          ∀ (c : ι) (γ : ℝ → L.space),
            IsPLHomeomorphOn (Subtype.val ∘ γ) (Icc 0 1) (Subtype.val '' Δ c) →
            Δ c ∩ Bd = {γ 0, γ 1} → Nonempty (Step D κ Bd B W Δ c) := by
  letI := combinatorialChartedSpace L hL
  intro D κ hκ Bd B W hproper hclean hloc hcard hnormal hside hbuffer
    ι inst Δ hcover hclosed hdisjoint c γ hγ hends
  obtain ⟨R⟩ := exists_outer_model hκ
  let D₀ := relocate D R
  let f : Plane → E := Subtype.val ∘ D₀
  have hf : IsPiecewiseAffineOn f R.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D₀.domain D₀.toFun D₀.isPLOn
  have hloc₀ := relocate_locallyInjective D R hloc
  have hlocf : IsLocallyInjective (R.domain.domRestrict f) := by
    apply Covering.isLocallyInjective_domRestrict_iff.mpr
    intro x hx
    obtain ⟨V, hV, hinj⟩ := hloc₀ x hx
    exact ⟨V, hV, fun a ha b hb hab => hinj ha hb (Subtype.ext hab)⟩
  have hcard₀ : ∀ y, (R.domain ∩ (⇑D₀) ⁻¹' {y}).encard ≤ 2 :=
    fun y => (relocate_fibers D R y).le.trans (hcard y)
  have hcardf : ∀ y, (R.domain ∩ f ⁻¹' {y}).encard ≤ 2 :=
    RauzyN4.AnnularPlaneTransport.fiber_card_postcomp_injective R.domain (⇑D₀)
      Subtype.val Subtype.val_injective hcard₀
  have hΓ : Δ c ⊆ doublePointSet D D.domain :=
    fun y hy => hcover.symm.subset (mem_iUnion.mpr ⟨c, hy⟩)
  have hvalDpp : doublePointSet f R.domain =
      Subtype.val '' doublePointSet D₀ D₀.domain :=
    doublePointSet_comp_of_injOn (⇑D₀) Subtype.val D₀.domain Subtype.val_injective.injOn
  have hΓf : Subtype.val '' Δ c ⊆ doublePointSet f R.domain := by
    rw [hvalDpp, relocate_doublePointSet]
    exact image_mono hΓ
  have hproper₀ := relocate_proper D R hproper
  have hproperf : R.domain ∩ f ⁻¹' (Subtype.val '' Bd) = frontier R.domain := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, hyx⟩
      have hxBd : D₀ x ∈ Bd := Subtype.val_injective hyx ▸ hy
      exact hproper₀.subset ⟨hx, hxBd⟩
    · intro hx
      have h := hproper₀.symm.subset hx
      exact ⟨h.1, D₀ x, h.2, rfl⟩
  have hclean₀ := relocate_clean_late D R hclean
  have hcleanf : ∀ x ∈ circle,
      R.domain ∩ f ⁻¹' {f (R.σ (x, 1))} = {R.σ (x, 1)} := by
    intro x hx
    ext z
    constructor
    · rintro ⟨hz, hzf⟩
      exact (hclean₀ x hx).subset ⟨hz, Subtype.ext hzf⟩
    · intro hz
      have h := (hclean₀ x hx).symm.subset hz
      exact ⟨h.1, congrArg Subtype.val h.2⟩
  have hendsf : (Subtype.val '' Δ c) ∩ (Subtype.val '' Bd) =
      {(Subtype.val ∘ γ) 0, (Subtype.val ∘ γ) 1} := by
    rw [← image_inter Subtype.val_injective, hends, image_pair]
    simp only [Function.comp_apply]
  obtain ⟨S⟩ := RauzyN4.ReturningArcBranchResult.exists_data_of_actual_boundary_branch
    R hf hlocf hcardf hγ hΓf hendsf hproperf hcleanf
  have hγc : ContinuousOn γ (Icc 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hγ.isPiecewiseAffineOn.continuousOn
  have hγi : InjOn γ (Icc 0 1) := fun s hs t ht hst =>
    hγ.bijOn.injOn hs ht (congrArg Subtype.val hst)
  have hγimage : γ '' Icc (0 : ℝ) 1 = Δ c := by
    apply Subtype.val_injective.image_injective
    rw [← image_comp]
    exact hγ.image_eq
  have hγ0 : γ 0 ∈ Bd := (hends.symm.subset (Or.inl rfl)).2
  have hγ1 : γ 1 ∈ Bd := (hends.symm.subset (Or.inr rfl)).2
  have hγint : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ Bd := by
    intro t ht htB
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hpair := hends.subset ⟨hγimage.subset ⟨t, htI, rfl⟩, htB⟩
    rcases hpair with h0 | h1
    · exact (ne_of_gt ht.1) (hγi htI ⟨le_rfl, zero_le_one⟩ h0)
    · exact (ne_of_lt ht.2) (hγi htI ⟨zero_le_one, le_rfl⟩ h1)
  let K := κ '' late
  have hK : IsCompact K := late_isPolyhedron.isCompact.image_of_continuousOn
    (hκ.isPiecewiseAffineOn.continuousOn.mono late_subset_annulus)
  have hKP : K ⊆ D.domain :=
    image_subset_iff.mpr (hκ.bijOn.mapsTo.mono_left late_subset_annulus)
  have hKclean : ∀ x ∈ K, ∀ y ∈ D.domain, D y = D x → y = x := by
    rintro x ⟨p, hp, rfl⟩ y hy hyf
    have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp.2
    have hc : D.domain ∩ (⇑D) ⁻¹' {D (κ p)} = {κ p} := by
      rw [hp1]
      exact hclean p.1 hp.1
    exact mem_singleton_iff.mp (hc.subset ⟨hy, hyf⟩)
  obtain ⟨U, chart, T, ⟨C⟩, hchartPA, hTubeW, hTubeBd, hTubeNhds, hTubeB, hUavoid⟩ :=
    RauzyN4.AnnularBoundaryArcTube.exists_boundary_arc_tube L hL D Bd B W (Δ c)
      hproper hnormal hside hΓ hbuffer K hK hKP hKclean γ hγc hγi hγimage hγ0 hγ1 hγint
  have havoid : Disjoint (D '' (κ '' late)) (chart '' spliceCylinder) :=
    hUavoid.symm.mono_right T.image_subset_tube
  have hearly : MapsTo (D ∘ κ) early B := by
    intro p hp
    have hpFront : κ p ∈ frontier D.domain := by
      rw [frontier_of_standard_annulus hκ]
      exact ⟨p, Or.inl hp, rfl⟩
    have hpBd : D (κ p) ∈ Bd := (hproper.symm.subset hpFront).2
    exact mem_of_mem_nhdsWithin hpBd (hbuffer (D (κ p)) ⟨κ p, hpFront, rfl⟩)
  exact exists_step_of_actual_result D κ R Subtype.val Subtype.val_injective
    hproper hclean hcard hnormal (image_subset_iff.mp hside.1) hearly hbuffer
    Δ hcover hclosed hdisjoint c S T C hTubeW hTubeBd hTubeB hTubeNhds havoid

/-- The marked parameter of an actual finite branch is produced in
the actual manifold subtype, including both of its literal endpoints. -/
theorem exists_actual_subtype_arc_parameter
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (Bd : Set L.space)
      (T : RauzyN4.AnnularFiniteBranches.Data
        (Subtype.val '' doublePointSet D D.domain) (Subtype.val '' Bd))
      (c : T.Branch), (T.carrier c ∩ Subtype.val '' Bd).Nonempty →
      ∃ γ : ℝ → L.space,
        IsPLHomeomorphOn (Subtype.val ∘ γ) (Icc 0 1)
          (Subtype.val '' T.inCarrier L.space c) ∧
        T.inCarrier L.space c ∩ Bd = {γ 0, γ 1} := by
  letI := combinatorialChartedSpace L hL
  intro D Bd T c hc
  obtain ⟨g, hg, hends, h0, h1, hint⟩ := T.exists_actual_arc_parameter hc
  have hSK : Subtype.val '' doublePointSet D D.domain ⊆ L.space := by
    rintro y ⟨x, hx, rfl⟩
    exact x.property
  have hgK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ∈ L.space :=
    hSK (T.carrier_subset c (hg.bijOn.mapsTo ht))
  let γ : ℝ → L.space := fun t =>
    if h : g t ∈ L.space then ⟨g t, h⟩ else D 0
  have hγval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (γ t : E) = g t := by
    change (↑(if h : g t ∈ L.space then ⟨g t, h⟩ else D 0) : E) = g t
    rw [dif_pos (hgK t ht)]
  have heq : EqOn (Subtype.val ∘ γ) g (Icc 0 1) := hγval
  have hγ : IsPLHomeomorphOn (Subtype.val ∘ γ) (Icc 0 1) (T.carrier c) :=
    hg.congr heq
  refine ⟨γ, ?_, ?_⟩
  · rw [T.image_inCarrier hSK]
    exact hγ
  · apply Subtype.val_injective.image_injective
    rw [image_inter Subtype.val_injective, T.image_inCarrier hSK, image_pair,
      hγval 0 ⟨le_rfl, zero_le_one⟩, hγval 1 ⟨zero_le_one, le_rfl⟩]
    exact hends

/-- Complete descent for a selected actual finite double branch.
No arc, source pair, pairing, source disk, tube, pages, or repaired
condition is an input. -/
theorem exists_step_of_actual_finite_branch
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : Source → Plane),
      IsPLHomeomorphOn κ annulus D.domain →
      ∀ (Bd B W : Set L.space),
        D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain →
        (∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)}) →
        (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, InjOn (⇑D) V) →
        (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
        (∀ y ∈ doublePointSet D D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (e '' (e.source ∩ Bd)) (e y)) →
        BoundarySideOn D W Bd →
        (∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[Bd] z) →
        ∀ (T : RauzyN4.AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet D D.domain) (Subtype.val '' Bd))
          (c : T.Branch), (T.carrier c ∩ Subtype.val '' Bd).Nonempty →
          Nonempty (Step D κ Bd B W (T.inCarrier L.space) c) := by
  letI := combinatorialChartedSpace L hL
  intro D κ hκ Bd B W hproper hclean hloc hcard hnormal hside hbuffer T c hc
  obtain ⟨hcover, hconnected, hclosed, hdisjoint, hrest⟩ :=
    RauzyN4.AnnularFiniteBranches.actual_branch_family_properties T
  obtain ⟨γ, hγ, hends⟩ := exists_actual_subtype_arc_parameter L hL D Bd T c hc
  exact exists_step_of_actual_branch L hL D κ hκ Bd B W hproper hclean hloc hcard
    hnormal hside hbuffer (T.inCarrier L.space) hcover.symm hclosed hdisjoint c γ hγ hends

/-- In the actual double of a finite three-manifold, its half-space
side is produced from the original carrier and properness.  The
endpoint side charts are therefore not additional surgery inputs. -/
theorem exists_step_in_actual_double
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    let L := double 3 K
    let hL := isCombinatorialManifold_double_succ_succ K hK
    letI := combinatorialChartedSpace L hL
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let W := ((↑) : L.space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : L.space → E × E × ℝ) ⁻¹' (ι '' (boundaryComplex 3 K).space)
    ∀ (D : FiniteSurfaceMap L.space) (κ : Source → Plane),
      IsPLHomeomorphOn κ annulus D.domain →
      ∀ (B : Set L.space),
        MapsTo (⇑D) D.domain W →
        D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain →
        (∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)}) →
        (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, InjOn (⇑D) V) →
        (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
        (∀ y ∈ doublePointSet D D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (e '' (e.source ∩ Bd)) (e y)) →
        (∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[Bd] z) →
        ∀ (T : RauzyN4.AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet D D.domain) (Subtype.val '' Bd))
          (c : T.Branch), (T.carrier c ∩ Subtype.val '' Bd).Nonempty →
          Nonempty (Step D κ Bd B W (T.inCarrier L.space) c) := by
  intro L hL
  letI := combinatorialChartedSpace L hL
  intro ι W Bd D κ hκ B hmap hproper hclean hloc hcard hnormal hbuffer T c hc
  exact exists_step_of_actual_finite_branch L hL D κ hκ Bd B W hproper hclean hloc hcard
    hnormal (boundarySideOn_double K hK hmap hproper) hbuffer T c hc

end RauzyN4.ReturningArcDescent
