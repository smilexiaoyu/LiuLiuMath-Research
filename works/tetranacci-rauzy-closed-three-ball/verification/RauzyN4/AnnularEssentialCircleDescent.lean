import RauzyN4.FiniteSurfaceMap
import RauzyN4.AnnularChartedSplice
import RauzyN4.AnnulusPairedCircleBranchDescent
import RauzyN4.AnnulusPairedCircleRelative
import RauzyN4.PlanarAnnulusSource

/-!
The actual essential-circle descent for a finite-surface map into a
closed charted three-manifold.  The map is constructed on its original
planar annulus.  Normality is transported only in actual three-dimensional
charts, while the ambient realization is used for PL coordinates and
the exact finite old-branch subfamily.  The middle band is discarded;
the new whole image is contained in the old whole image.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

open AnnulusBandSplicePL AnnulusSpliceNormal AnnulusPairedCircleSurgery
open AnnularChartedSplice

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) :=
  stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem stdCircle_polyhedron : IsPolyhedron Circle := by
  letI : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  change IsPolyhedron (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

private theorem frontier_of_actual_annulus
    {P : Set Plane} (hP : IsPolyhedron P) {h : (Fin 3 → ℝ) × ℝ → Plane}
    (hh : IsPLHomeomorphOn h Cylinder P) :
    frontier P = h '' (Circle ×ˢ ({0} : Set ℝ)) ∪ h '' (Circle ×ˢ ({1} : Set ℝ)) := by
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hhK : IsPLHomeomorphOn h Cylinder K.space := hKspace.symm ▸ hh
  obtain ⟨hK, hKbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hhK
  have hfront := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  simp only [boundaryComplex_eq_canonical] at hfront hKbd
  have hfr := hfront.trans hKbd
  rw [hKspace] at hfr
  have he : Circle ×ˢ ({0, 1} : Set ℝ) =
      (Circle ×ˢ ({0} : Set ℝ)) ∪ (Circle ×ˢ ({1} : Set ℝ)) := by
    ext p
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
    tauto
  rwa [he, image_union] at hfr

private theorem parameter_mem_frontier_iff
    {P : Set Plane} {h : (Fin 3 → ℝ) × ℝ → Plane}
    (hh : IsPLHomeomorphOn h Cylinder P)
    (hfr : frontier P = h '' (Circle ×ˢ ({0} : Set ℝ)) ∪ h '' (Circle ×ˢ ({1} : Set ℝ)))
    {p : (Fin 3 → ℝ) × ℝ} (hp : p ∈ Cylinder) :
    h p ∈ frontier P ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [hfr]
  constructor
  · rintro (⟨⟨z, t⟩, ⟨hz, rfl⟩, heq⟩ | ⟨⟨z, t⟩, ⟨hz, rfl⟩, heq⟩)
    · have hsame := hh.bijOn.injOn
        (show (z, (0 : ℝ)) ∈ Cylinder from ⟨hz, by norm_num⟩) hp heq
      exact Or.inl (congrArg Prod.snd hsame).symm
    · have hsame := hh.bijOn.injOn
        (show (z, (1 : ℝ)) ∈ Cylinder from ⟨hz, by norm_num⟩) hp heq
      exact Or.inr (congrArg Prod.snd hsame).symm
  · rintro (h0 | h1)
    · exact Or.inl ⟨p, ⟨hp.1, h0⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp.1, h1⟩, rfl⟩

private theorem range_boundary_eq_image
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) : range D.boundary = (⇑D) '' frontier D.domain := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Actual paired essential source circles produce the next normal
annular stage on the very same planar source and in the same target.
Coordinates, the pairing, the map, and the strict finite subfamily are
all produced inside the proof. -/
theorem exists_actual_essential_circle_descent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (h : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn h Cylinder D.domain →
      ∀ (Bd : Set L.space), D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (e '' (e.source ∩ Bd)) (e y)) →
      ∀ {C₀ C₁ : Set Plane}, IsPLSphere 1 C₀ → IsPLSphere 1 C₁ →
      C₀ ⊆ interior D.domain → C₁ ⊆ interior D.domain →
      (¬ ∃ (Q : Set Plane) (r : (Fin 3 → ℝ) → Plane),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ D.domain ∧
          r '' Circle = C₀) →
      (¬ ∃ (Q : Set Plane) (r : (Fin 3 → ℝ) → Plane),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ D.domain ∧
          r '' Circle = C₁) →
      Disjoint C₀ C₁ →
      ∀ (Br : ι → Set E), doublePointSet (Subtype.val ∘ ⇑D) D.domain = ⋃ i, Br i →
      (∀ i, IsConnected (Br i)) → (∀ i, IsClosed (Br i)) →
      Pairwise (fun i j => Disjoint (Br i) (Br j)) →
      ∀ c : ι, IsPLHomeomorphOn (Subtype.val ∘ ⇑D) C₀ (Br c) →
        IsPLHomeomorphOn (Subtype.val ∘ ⇑D) C₁ (Br c) →
      ∃ (G : FiniteSurfaceMap L.space) (J : Finset ι),
        G.domain = D.domain ∧
        (∀ z ∈ Circle, G (h (z, 1)) = D (h (z, 1))) ∧
        (⇑G) '' (h '' (Circle ×ˢ ({0} : Set ℝ))) =
          (⇑D) '' (h '' (Circle ×ˢ ({0} : Set ℝ))) ∧
        (⇑G) '' G.domain ⊆ (⇑D) '' D.domain ∧
        G.domain ∩ (⇑G) ⁻¹' Bd = frontier G.domain ∧
        range G.boundary = range D.boundary ∧
        c ∉ J ∧ J.card < Fintype.card ι ∧
        doublePointSet (Subtype.val ∘ ⇑G) G.domain = ⋃ i ∈ J, Br i ∧
        (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, InjOn (⇑G) U) ∧
        (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) ∧
        (∀ y ∈ doublePointSet (⇑G) G.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ ⇑G) (G.domain ∩ (⇑G) ⁻¹' e.source)
              (e '' (e.source ∩ Bd)) (e y)) ∧
        ((∀ z ∈ Circle, ∀ x ∈ D.domain, D x = D (h (z, 1)) → x = h (z, 1)) →
          ∀ z ∈ Circle, ∀ x ∈ G.domain, G x = G (h (z, 1)) → x = h (z, 1)) := by
  let _ := combinatorialChartedSpace L hL
  intro D h hh Bd hproper hloc hcard hnormal C₀ C₁ hC₀ hC₁ hC₀int hC₁int
    hC₀ess hC₁ess hdis Br hcover hconnected hclosed hdisjoint c hf₀ hf₁
  let F : Plane → E := Subtype.val ∘ ⇑D
  have hF : IsPiecewiseAffineOn F D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D.domain D.toFun D.isPLOn
  have hFloc : IsLocallyInjective (D.domain.domRestrict F) :=
    (Covering.isLocallyInjective_domRestrict_iff.mpr hloc).comp_left Subtype.val_injective
  have hFcard : ∀ y : E, (D.domain ∩ F ⁻¹' {y}).encard ≤ 2 := by
    intro y
    by_cases hy : y ∈ L.space
    · have heq : D.domain ∩ F ⁻¹' {y} = D.domain ∩ (⇑D) ⁻¹' {⟨y, hy⟩} := by
        ext x
        exact and_congr_right fun hx => by
          change (D x : E) = y ↔ D x = (⟨y, hy⟩ : L.space)
          constructor
          · exact fun he => Subtype.ext he
          · exact fun he => congrArg (fun z : L.space => (z : E)) he
      rw [heq]
      exact hcard ⟨y, hy⟩
    · have hemp : D.domain ∩ F ⁻¹' {y} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxy⟩
        exact hy (hxy ▸ (D x).property)
      rw [hemp, encard_empty]
      exact bot_le
  have hfront := frontier_of_actual_annulus D.domainData.isPolyhedron hh
  have hC₀A : C₀ ⊆ D.domain \ (h '' (Circle ×ˢ {0}) ∪ h '' (Circle ×ˢ {1})) := by
    intro x hx
    refine ⟨interior_subset (hC₀int hx), ?_⟩
    rw [← hfront]
    exact (mem_interior_iff_notMem_frontier (interior_subset (hC₀int hx))).mp (hC₀int hx)
  have hC₁A : C₁ ⊆ D.domain \ (h '' (Circle ×ˢ {0}) ∪ h '' (Circle ×ˢ {1})) := by
    intro x hx
    refine ⟨interior_subset (hC₁int hx), ?_⟩
    rw [← hfront]
    exact (mem_interior_iff_notMem_frontier (interior_subset (hC₁int hx))).mp (hC₁int hx)
  obtain ⟨g, a, b, ψ, hg, hg0, hg1, ha, hab, hb, hψ, hpair, hupper, hfiber⟩ :=
    AnnulusPairedCircleCoordinates.exists_ordered_pair_coordinates hh
      hC₀ hC₁ hC₀A hC₁A hC₀ess hC₁ess hdis hf₀ hf₁ hFcard
  let aI : I := ⟨a, ha.le, (hab.trans hb).le⟩
  let bI : I := ⟨b, (ha.trans hab).le, hb.le⟩
  have hBne : Circle.Nonempty := by
    obtain ⟨x, hx⟩ := hC₀.isConnected.nonempty
    obtain ⟨z, hz, hzx⟩ := hupper.bijOn.surjOn (hf₀.bijOn.mapsTo hx)
    exact ⟨z, hz⟩
  have hrest : IsClosed (doublePointSet F D.domain \ Br c) :=
    AnnulusBandSplice.isClosed_sdiff_branch_of_finite_partition Br hcover hclosed hdisjoint c
  let kF := splice Circle (F ∘ g) a b ψ
  let k := splice Circle (⇑D ∘ g) a b ψ
  let ρ := retainedInput Circle a b ψ
  obtain ⟨hkPL, hk1, hk0, hkimage, hkDsub, hkstrict, hkcard, hkloc⟩ :=
    paired_splice_properties stdCircle_polyhedron hBne hF hg hFloc hFcard hψ aI bI
      ha hab hb hpair hupper hfiber hrest
  obtain ⟨J, hc, hlt, hDeq⟩ :=
    paired_splice_branch_descent stdCircle_polyhedron hF hg hFloc hFcard hψ aI bI
      ha hab hb hpair Br hcover hconnected hclosed hdisjoint c hupper hfiber
  have hkval (p : (Fin 3 → ℝ) × ℝ) : (k p : E) = kF p := by
    change ((splice Circle (⇑D ∘ g) a b ψ p : L.space) : E) =
      splice Circle (F ∘ g) a b ψ p
    rw [splice_eq_comp_retained_topological, splice_eq_comp_retained_topological]
    rfl
  have hρmap : MapsTo ρ Cylinder Cylinder :=
    retainedInput_mapsTo hψ.bijOn.mapsTo aI.property bI.property
  have hρinj : InjOn ρ Cylinder := retainedInput_injOn hψ.bijOn.injOn ha hab hb
  let v : Plane → E := kF ∘ Function.invFunOn h Cylinder
  have hvPL : IsPiecewiseAffineOn v D.domain :=
    (hkPL.comp hh.symm.isPiecewiseAffineOn).mono_of_isPolyhedron D.domainData.isPolyhedron
      (fun x hx => ⟨hx, hh.symm.bijOn.mapsTo hx⟩)
  have hvL : MapsTo v D.domain L.space := by
    intro x hx
    obtain ⟨z, hz, hzv⟩ := hkimage ⟨Function.invFunOn h Cylinder x, hh.symm.bijOn.mapsTo hx, rfl⟩
    change (D z : E) = v x at hzv
    rw [← hzv]
    exact (D z).property
  let T := combinatorialPLPieceIn L hL (D 0)
  let G : FiniteSurfaceMap L.space :=
    ⟨D.domain, D.domainData, T.map ∘ v, T.isPLOn_comp hvPL hvL⟩
  have hGval (x : Plane) (hx : x ∈ D.domain) : (G x : E) = v x := by
    change (if hz : v x ∈ L.space then (⟨v x, hz⟩ : L.space)
      else D 0).val = v x
    rw [dif_pos (hvL hx)]
  have hGk : EqOn (⇑G) (k ∘ Function.invFunOn h Cylinder) D.domain := by
    intro x hx
    exact Subtype.ext ((hGval x hx).trans (hkval _).symm)
  have hGparam (p : (Fin 3 → ℝ) × ℝ) (hp : p ∈ Cylinder) : G (h p) = k p := by
    rw [hGk (hh.bijOn.mapsTo hp), Function.comp_apply, hh.bijOn.invOn_invFunOn.1 hp]
  have hkcont : ContinuousOn k Cylinder := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hvcont : Continuous (fun p : Cylinder => (k p : E)) :=
      hkPL.continuousOn.domRestrict.congr (fun p => (hkval p).symm)
    exact hvcont.subtype_mk _
  have hlate : ∀ z ∈ Circle, G (h (z, 1)) = D (h (z, 1)) := by
    intro z hz
    rw [hGparam (z, 1) ⟨hz, by norm_num⟩]
    exact (splice_one_topological (⇑D ∘ g) a b ψ z).trans (congrArg D (hg1 z hz))
  have hearly : (⇑G) '' (h '' (Circle ×ˢ ({0} : Set ℝ))) =
      (⇑D) '' (h '' (Circle ×ˢ ({0} : Set ℝ))) := by
    calc
      (⇑G) '' (h '' (Circle ×ˢ ({0} : Set ℝ))) = (⇑G ∘ h) '' (Circle ×ˢ ({0} : Set ℝ)) :=
        image_image _ _ _
      _ = k '' (Circle ×ˢ ({0} : Set ℝ)) := Set.image_congr (fun p hp =>
        hGparam p ⟨hp.1, by rw [show p.2 = 0 from hp.2]; norm_num⟩)
      _ = (⇑D ∘ g) '' (Circle ×ˢ ({0} : Set ℝ)) :=
        splice_image_zero_topological (⇑D ∘ g) a b hψ.bijOn
      _ = (⇑D) '' (g '' (Circle ×ˢ ({0} : Set ℝ))) :=
        image_comp (⇑D) g (Circle ×ˢ ({0} : Set ℝ))
      _ = (⇑D) '' (h '' (Circle ×ˢ ({0} : Set ℝ))) := by rw [hg0]
  have hg1image : g '' (Circle ×ˢ ({1} : Set ℝ)) =
      h '' (Circle ×ˢ ({1} : Set ℝ)) := by
    apply Set.image_congr
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact hg1 z hz
  have hfrontg : frontier D.domain =
      g '' (Circle ×ˢ ({0} : Set ℝ)) ∪ g '' (Circle ×ˢ ({1} : Set ℝ)) := by
    rw [hfront, hg0, hg1image]
  have hrelative : ∀ p ∈ Cylinder, D (g p) ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1 := by
    intro p hp
    have hmem : D (g p) ∈ Bd ↔ g p ∈ frontier D.domain :=
      ⟨fun hb => hproper.subset ⟨hg.bijOn.mapsTo hp, hb⟩,
        fun hfr => (hproper.symm.subset hfr).2⟩
    exact hmem.trans (parameter_mem_frontier_iff hg hfrontg hp)
  have hkrelative : ∀ p ∈ Cylinder, k p ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1 := by
    intro p hp
    rw [show k p = D (g (ρ p)) from
      splice_eq_comp_retained_topological Circle (⇑D ∘ g) a b ψ p]
    exact (hrelative (ρ p) (hρmap hp)).trans (retainedInput_boundary_iff ψ ha hab hb hp)
  have hGproper : G.domain ∩ (⇑G) ⁻¹' Bd = frontier G.domain := by
    change D.domain ∩ (⇑G) ⁻¹' Bd = frontier D.domain
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      obtain ⟨p, hp, rfl⟩ := hh.bijOn.surjOn hx
      change G (h p) ∈ Bd at hxB
      rw [hGparam p hp] at hxB
      exact (parameter_mem_frontier_iff hh hfront hp).mpr ((hkrelative p hp).mp hxB)
    · intro hxfr
      have hx := D.frontier_subset_domain hxfr
      obtain ⟨p, hp, rfl⟩ := hh.bijOn.surjOn hx
      refine ⟨hh.bijOn.mapsTo hp, ?_⟩
      change G (h p) ∈ Bd
      rw [hGparam p hp]
      exact (hkrelative p hp).mpr ((parameter_mem_frontier_iff hh hfront hp).mp hxfr)
  have hboundary : range G.boundary = range D.boundary := by
    simp only [range_boundary_eq_image]
    change (⇑G) '' frontier D.domain = (⇑D) '' frontier D.domain
    simp only [hfront, image_union, hearly]
    congr 1
    apply Set.image_congr
    rintro x ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    exact hlate z hz
  have hGvalEq : EqOn (Subtype.val ∘ ⇑G) v D.domain := fun x hx => hGval x hx
  have hGDeq : doublePointSet (Subtype.val ∘ ⇑G) G.domain = ⋃ i ∈ J, Br i := by
    calc
      doublePointSet (Subtype.val ∘ ⇑G) G.domain = doublePointSet v D.domain :=
        doublePointSet_congr hGvalEq
      _ = doublePointSet kF Cylinder := doublePointSet_comp_of_bijOn hh.symm.bijOn
      _ = ⋃ i ∈ J, Br i := hDeq
  have hGcardRaw : ∀ y : E, (G.domain ∩ (Subtype.val ∘ ⇑G) ⁻¹' {y}).encard ≤ 2 := by
    intro y
    apply (encard_le_encard_of_injOn (f := Function.invFunOn h Cylinder)
      (fun x hx => show Function.invFunOn h Cylinder x ∈ Cylinder ∩ kF ⁻¹' {y} from
        ⟨hh.symm.bijOn.mapsTo hx.1, (hGval x hx.1).symm.trans hx.2⟩)
      (hh.symm.bijOn.injOn.mono inter_subset_left)).trans (hkcard y)
  have hGlocalRaw : IsLocallyInjective (G.domain.domRestrict (Subtype.val ∘ ⇑G)) := by
    have heq : G.domain.domRestrict (Subtype.val ∘ ⇑G) =
        Cylinder.domRestrict kF ∘ hh.symm.homeomorph := funext fun x => hGval x x.property
    rw [heq]
    exact hkloc.comp_right hh.symm.homeomorph.continuous hh.symm.homeomorph.injective
  have hGnormal : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ ⇑G) (G.domain ∩ (⇑G) ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y) := by
    intro y hy
    have hDk : doublePointSet (⇑G) G.domain = doublePointSet k Cylinder :=
      (doublePointSet_congr hGk).trans (doublePointSet_comp_of_bijOn hh.symm.bijOn)
    have hyk := hDk.subset hy
    have hyold : y ∈ doublePointSet (⇑D) D.domain := by
      obtain ⟨p, hp, q, hq, hpq, hpy, hqy⟩ := hyk
      refine ⟨g (ρ p), hg.bijOn.mapsTo (hρmap hp), g (ρ q), hg.bijOn.mapsTo (hρmap hq), ?_, ?_, ?_⟩
      · exact fun heq => hpq (hρinj hp hq (hg.bijOn.injOn (hρmap hp) (hρmap hq) heq))
      · exact (splice_eq_comp_retained_topological Circle (⇑D ∘ g) a b ψ p).symm.trans hpy
      · exact (splice_eq_comp_retained_topological Circle (⇑D ∘ g) a b ψ q).symm.trans hqy
    obtain ⟨e, he, hye, hcross⟩ := hnormal y hyold
    have hfgcont : ContinuousOn (⇑D ∘ g) Cylinder :=
      D.continuousOn.comp hg.isPiecewiseAffineOn.continuousOn hg.bijOn.mapsTo
    have hpairM : ∀ z ∈ Circle, D (g (ψ z, a)) = D (g (z, b)) :=
      fun z hz => Subtype.ext (hpair z hz)
    have hfiberM : ∀ z ∈ Circle, ∀ p ∈ Cylinder, D (g p) = D (g (z, b)) →
        p = (ψ z, a) ∨ p = (z, b) := by
      intro z hz p hp heq
      rcases hfiber z hz (g p) (hg.bijOn.mapsTo hp) (congrArg Subtype.val heq) with hpa | hpb
      · exact Or.inl (hg.bijOn.injOn hp ⟨hψ.bijOn.mapsTo hz, aI.property⟩ hpa)
      · exact Or.inr (hg.bijOn.injOn hp ⟨hz, bI.property⟩ hpb)
    have hfgcard : (Cylinder ∩ (⇑D ∘ g) ⁻¹' {y}).encard ≤ 2 :=
      (encard_le_encard_of_injOn (f := g)
        (fun p hp => show g p ∈ D.domain ∩ (⇑D) ⁻¹' {y} from ⟨hg.bijOn.mapsTo hp.1, hp.2⟩)
        (hg.bijOn.injOn.mono inter_subset_left)).trans (hcard y)
    have hcrossParam := normalCrossing_precomp_in_chart hg hcross
    have hcrossSplice := normalCrossing_in_chart_of_exact_pair stdCircle_polyhedron hfgcont hψ
      ha hab hb hpairM hfiberM hkcont hye hyk hfgcard hcrossParam
    have hcrossBack := normalCrossing_precomp_in_chart hh.symm hcrossSplice
    exact ⟨e, he, hye, normalCrossing_congr_in_chart hGk.symm hcrossBack⟩
  refine ⟨G, J, rfl, hlate, hearly, ?_, hGproper, hboundary, hc, hlt, hGDeq, ?_, ?_, hGnormal, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    let p := Function.invFunOn h Cylinder x
    have hp : p ∈ Cylinder := hh.symm.bijOn.mapsTo hx
    refine ⟨g (ρ p), hg.bijOn.mapsTo (hρmap hp), ?_⟩
    exact (splice_eq_comp_retained_topological Circle (⇑D ∘ g) a b ψ p).symm.trans (hGk hx).symm
  · intro x hx
    obtain ⟨U, hU, hinj⟩ := Covering.isLocallyInjective_domRestrict_iff.mp hGlocalRaw x hx
    exact ⟨U, hU, fun a ha b hb heq => hinj ha hb (congrArg Subtype.val heq)⟩
  · intro y
    apply (encard_mono (show G.domain ∩ (⇑G) ⁻¹' {y} ⊆
        G.domain ∩ (Subtype.val ∘ ⇑G) ⁻¹' {(y : E)} from ?_)).trans (hGcardRaw y)
    rintro x ⟨hx, hxy⟩
    exact ⟨hx, congrArg Subtype.val hxy⟩
  · intro hclean z hz x hx heq
    let p := Function.invFunOn h Cylinder x
    have hp : p ∈ Cylinder := hh.symm.bijOn.mapsTo hx
    have hlast : (z, (1 : ℝ)) ∈ Cylinder := ⟨hz, by norm_num⟩
    have hretLast : ρ (z, 1) = (z, 1) := by
      rw [show ρ (z, 1) = upperInput b (z, 1) from retainedInput_upper a b ψ (by norm_num)]
      change (z, (2 * (1 - b)) * 1 + (2 * b - 1)) = (z, (1 : ℝ))
      refine Prod.ext rfl ?_
      ring
    have hDx : D (g (ρ p)) = D (h (z, 1)) :=
      (splice_eq_comp_retained_topological Circle (⇑D ∘ g) a b ψ p).symm.trans
        ((hGk hx).symm.trans (heq.trans (hlate z hz)))
    have hsource : g (ρ p) = h (z, 1) :=
      hclean z hz _ (hg.bijOn.mapsTo (hρmap hp)) hDx
    have hr : ρ p = (z, 1) := hg.bijOn.injOn (hρmap hp) hlast
      (hsource.trans (hg1 z hz).symm)
    have hpLast : p = (z, 1) := hρinj hp hlast (hr.trans hretLast.symm)
    calc
      x = h p := (hh.bijOn.invOn_invFunOn.2 hx).symm
      _ = h (z, 1) := congrArg h hpLast

end RauzyN4.AnnularNormalization
