import RauzyN4.AnnularSourceSheets
import RauzyN4.AnnularFiniteBranches
import RauzyN4.AnnularEuclideanCircleSplit
import RauzyN4.PLDoubleArcSplit

/-!
Actual finite source branches of an actual normal annular map.
The target triangulation and its finite components are produced from
raw normality; each full preimage is then split internally into two
actual PL circles or two actual PL arcs.  All returning arcs receive
actual frontier anchors, and all circle sheets lie in the original
source interior.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualAnnularSourceSheets

open AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- No target triangulation, finite branch enumeration, source
splitting, source orientation, or source-boundary anchor is supplied.
Every one is constructed from the original normal annular map. -/
theorem exists_source_sheets_for_actual_branches
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) (horL : IsOrientable 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn κ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D.domain →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      ∀ (BdM : Set L.space),
        D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain →
        (∀ y ∈ doublePointSet (⇑D) D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (⇑e '' (e.source ∩ BdM)) (e y)) →
        ∀ T : AnnularFiniteBranches.Data
            (Subtype.val '' doublePointSet (⇑D) D.domain) (Subtype.val '' BdM),
          Nonempty (AnnularSourceSheets.Data D.domain (Subtype.val ∘ ⇑D) T.carrier
            (fun c => Disjoint (T.carrier c) (Subtype.val '' BdM))) := by
  letI := combinatorialChartedSpace L hL
  intro D κ hκ hloc hcard BdM hproper hnormal T
  let f : Plane → E := Subtype.val ∘ ⇑D
  have hf : IsPiecewiseAffineOn f D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D.domain D.toFun D.isPLOn
  have hlocf : IsLocallyInjective (D.domain.domRestrict f) := by
    apply Covering.isLocallyInjective_domRestrict_iff.mpr
    intro x hx
    obtain ⟨U, hU, hUinj⟩ := hloc x hx
    exact ⟨U, hU, fun a ha b hb hab => hUinj ha hb (Subtype.ext hab)⟩
  have hcardf : ∀ y, (D.domain ∩ f ⁻¹' {y}).encard ≤ 2 :=
    AnnularPlaneTransport.fiber_card_postcomp_injective D.domain (⇑D) Subtype.val
      Subtype.val_injective hcard
  have hval : doublePointSet f D.domain = Subtype.val '' doublePointSet (⇑D) D.domain :=
    doublePointSet_comp_of_injOn (⇑D) Subtype.val D.domain Subtype.val_injective.injOn
  have hproperf : D.domain ∩ f ⁻¹' (Subtype.val '' BdM) = frontier D.domain := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxb⟩
      exact hproper.subset ⟨hx, Subtype.val_injective.mem_set_image.mp hxb⟩
    · intro x hx
      obtain ⟨hxD, hxB⟩ := hproper.superset hx
      exact ⟨hxD, D x, hxB, rfl⟩
  let closed : T.Branch → Prop := fun c => Disjoint (T.carrier c) (Subtype.val '' BdM)
  have hfamily : ∀ c : T.Branch, ∃ C : Bool → Set Plane,
      (∀ b, IsPLHomeomorphOn f (C b) (T.carrier c)) ∧
      D.domain ∩ f ⁻¹' T.carrier c = C false ∪ C true ∧
      Disjoint (C false) (C true) ∧
      (∀ b, C b ⊆ D.domain) ∧
      (closed c → ∀ b, IsPLSphere 1 (C b) ∧ C b ⊆ interior D.domain) ∧
      (¬closed c → ∀ b, IsPLBall 1 (C b) ∧ ∃ a ∈ C b, a ∈ frontier D.domain) := by
    intro c
    have hΓD : T.carrier c ⊆ doublePointSet f D.domain := by
      rw [hval]
      exact T.carrier_subset c
    have hrest : IsClosed (doublePointSet f D.domain \ T.carrier c) := by
      rw [hval]
      exact T.rest_closed c
    by_cases hc : closed c
    · have hΓ := T.branch_isPLSphere_of_disjoint_boundary hc
      obtain ⟨C₀, C₁, hC₀, hC₁, hCC, hC₀P, hC₁P, hpre, h₀, h₁⟩ :=
        AnnularEuclideanCircleSplit.exists_two_actual_source_circles L hL horL
          D κ hκ hloc hcard hproper hnormal hΓ hΓD hc hrest
      refine ⟨fun b => if b then C₁ else C₀, ?_, hpre, hCC, ?_, ?_, ?_⟩
      · intro b
        cases b
        · exact h₀
        · exact h₁
      · intro b
        cases b
        · exact hC₀P.trans interior_subset
        · exact hC₁P.trans interior_subset
      · intro _ b
        cases b
        · exact ⟨hC₀, hC₀P⟩
        · exact ⟨hC₁, hC₁P⟩
      · intro hnot
        exact (hnot hc).elim
    · have hΓdata : IsPLBall 1 (T.carrier c) ∧
          (T.carrier c ∩ Subtype.val '' BdM).Nonempty := by
        rcases T.branch_circle_or_arc c with hcircle | harc
        · exact (hc hcircle.2).elim
        · exact harc
      obtain ⟨C₀, C₁, hC₀, hC₁, hCC, hC₀P, hC₁P, hpre, h₀, h₁⟩ :=
        PLDoubleArcSplit.two_actual_pl_arcs D.domainData.isPolyhedron hf hlocf hcardf
          hΓdata.1 hΓD
      have ha₀ := PLDoubleArcSplit.exists_boundary_anchor hC₀P h₀ hproperf hΓdata.2
      have ha₁ := PLDoubleArcSplit.exists_boundary_anchor hC₁P h₁ hproperf hΓdata.2
      refine ⟨fun b => if b then C₁ else C₀, ?_, hpre, hCC, ?_, ?_, ?_⟩
      · intro b
        cases b
        · exact h₀
        · exact h₁
      · intro b
        cases b
        · exact hC₀P
        · exact hC₁P
      · intro hclosed
        exact (hc hclosed).elim
      · intro _ b
        cases b
        · exact ⟨hC₀, ha₀⟩
        · exact ⟨hC₁, ha₁⟩
  choose C hCpl hCpre hCdis hCsub hCcircle hCarc using hfamily
  refine ⟨{
    sheet := C
    map_pl := hCpl
    preimage_eq := hCpre
    same_disjoint := hCdis
    subset_source := hCsub
    circle := hCcircle
    arc := hCarc
    target_cover := hval.trans T.iUnion_carrier.symm
    target_disjoint := T.pairwise_disjoint
  }⟩

/-- The original normal annulus supplies both the actual finite target
branches and their actual source sheets. -/
theorem exists_actual_source_sheets
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) (horL : IsOrientable 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn κ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D.domain →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      ∀ (BdM : Set L.space),
        D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain →
        (∀ y ∈ doublePointSet (⇑D) D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (⇑e '' (e.source ∩ BdM)) (e y)) →
        ∃ T : AnnularFiniteBranches.Data
            (Subtype.val '' doublePointSet (⇑D) D.domain) (Subtype.val '' BdM),
          Nonempty (AnnularSourceSheets.Data D.domain (Subtype.val ∘ ⇑D) T.carrier
            (fun c => Disjoint (T.carrier c) (Subtype.val '' BdM))) := by
  letI := combinatorialChartedSpace L hL
  intro D κ hκ hloc hcard BdM hproper hnormal
  have himage : (⇑D) '' D.domain ∩ BdM = range D.boundary := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxB⟩
      exact ⟨⟨x, hproper.subset ⟨hx, hxB⟩⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, D.frontier_subset_domain x.property, rfl⟩,
        (hproper.superset x.property).2⟩
  obtain ⟨T⟩ := AnnularFiniteBranches.exists_actual_finite_branches L hL D BdM
    hloc himage hnormal
  exact ⟨T, exists_source_sheets_for_actual_branches L hL horL D κ hκ hloc hcard
    BdM hproper hnormal T⟩

end RauzyN4.ActualAnnularSourceSheets
