import RauzyN4.AnnularDiskPairChoice
import RauzyN4.AnnularFiniteBranches
import RauzyN4.AnnularNestedDiskReplacement
import RauzyN4.AnnularDisjointDiskReplacement
import RauzyN4.AnnularNormalStage

/-!
The entire inessential-circle case of the actual annulus descent.
The clean disk, its paired disk, their replacement coordinates and the
nested/disjoint choice are all produced from the actual finite source
sheets.  Both geometric cases produce an actual new normal map and a
strictly smaller subfamily of the original target branches.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

/-- The original finite family and its actual source sheets determine
the entire disk-case operation.  The only open set is an actual
interior target region; both resulting maps stay in old_image ∪ U. -/
theorem exists_actual_disk_case_descent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : (Fin 3 → ℝ) × ℝ → Plane),
      ∀ hκ : IsPLHomeomorphOn κ Cylinder D.domain,
      ∀ (BdM : Set L.space),
      (∀ x ∈ D.domain, ∃ W ∈ 𝓝[D.domain] x, InjOn (⇑D) W) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (⇑e '' (e.source ∩ BdM)) (e y)) →
      ¬ (AnnularEssentialLoop.levelMap hκ D.carrierMap 1).Nullhomotopic →
      ∀ (T : AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet (⇑D) D.domain) (Subtype.val '' BdM)),
      ∀ (A : AnnularSourceSheets.Data D.domain (Subtype.val ∘ ⇑D) T.carrier
          (fun c => Disjoint (T.carrier c) (Subtype.val '' BdM))),
      (∃ c, Disjoint (T.carrier c) (Subtype.val '' BdM) ∧ ∃ b Q,
        IsPLBall 2 Q ∧ Q ⊆ D.domain ∧ frontier Q = A.sheet c b) →
      ∀ {U : Set L.space}, IsOpen U → Disjoint U BdM →
        (⇑D) '' interior D.domain ⊆ U →
      ∃ (G : FiniteSurfaceMap L.space) (I : Finset T.Branch),
        G.domain = D.domain ∧ EqOn (⇑G) (⇑D) (frontier D.domain) ∧
        (⇑G) '' G.domain ⊆ (⇑D) '' D.domain ∪ U ∧
        G.domain ∩ (⇑G) ⁻¹' BdM = frontier G.domain ∧
        (∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W) ∧
        (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) ∧
        (∀ y ∈ doublePointSet (⇑G) G.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ (⇑G) ⁻¹' e.source)
              (⇑e '' (e.source ∩ BdM)) (e y)) ∧
        doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain ∧
        I.card < Fintype.card T.Branch ∧
        doublePointSet (⇑G) G.domain = ⋃ c ∈ I, T.inCarrier L.space c := by
  letI := combinatorialChartedSpace L hL
  letI : HasGroupoid L.space (plGroupoid 3) := combinatorialChartedSpace_hasGroupoid L hL
  intro D κ hκ BdM hloc hfiber hproper hnormal hlate T A hne U hU hUBd hinterU
  let f : Plane → E := Subtype.val ∘ ⇑D
  have hf : IsPiecewiseAffineOn f D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D.domain D.toFun D.isPLOn
  have hfactor : ∀ x y : D.domain, f (x : Plane) = f (y : Plane) →
      D.carrierMap x = D.carrierMap y := by
    intro x y hxy
    exact Subtype.ext hxy
  obtain ⟨c, hc, b, Q, R, g, hQ, hQP, hQfront, hclean, hinj,
      hR, hRP, hRfront, hg, hgb, hcompat, hJT, hpre, hposition⟩ :=
    AnnularDiskPairChoice.exists_actual_disk_pair D.domainData.isPolyhedron hf A hκ
      D.carrierMap hfactor hlate hne
  obtain ⟨hcover, hconnected, hclosed, hpairwise, _⟩ :=
    AnnularFiniteBranches.actual_branch_family_properties T
  have hΓdouble : T.inCarrier L.space c ⊆ doublePointSet (⇑D) D.domain := by
    intro x hx
    exact hcover.subset (mem_iUnion.mpr ⟨c, hx⟩)
  have hval : doublePointSet f D.domain =
      Subtype.val '' doublePointSet (⇑D) D.domain :=
    doublePointSet_comp_of_injOn (⇑D) Subtype.val D.domain Subtype.val_injective.injOn
  have hpreDouble : doublePointPreimage (⇑D) D.domain = doublePointPreimage f D.domain := by
    ext x
    change (x ∈ D.domain ∧ D x ∈ doublePointSet (⇑D) D.domain) ↔
      (x ∈ D.domain ∧ f x ∈ doublePointSet f D.domain)
    rw [hval]
    exact and_congr_right fun _ => Subtype.val_injective.mem_set_image.symm
  have hcleanM : doublePointPreimage (⇑D) D.domain ∩ Q = A.sheet c b := by
    rw [hpreDouble]
    exact hclean
  have hinjM : InjOn (⇑D) Q := fun x hx y hy hxy => hinj hx hy (congrArg Subtype.val hxy)
  have hpreM : D.domain ∩ (⇑D) ⁻¹' T.inCarrier L.space c =
      A.sheet c b ∪ A.sheet c (!b) := hpre
  have hcompatM : EqOn (⇑D) (⇑D ∘ g) (A.sheet c (!b)) :=
    fun x hx => Subtype.ext (hcompat hx)
  rcases hposition with hdisjoint | hnested
  · have hQU : (⇑D) '' Q ⊆ U := by
      rintro y ⟨x, hx, rfl⟩
      exact hinterU ⟨x, hQP hx, rfl⟩
    obtain ⟨R', G, hG, I, _, hlt, hnew⟩ :=
      AnnularDisjointDiskReplacement.exists_disjoint_disk_replacement_finite_branches
        D hloc hfiber hproper hnormal (T.inCarrier L.space) hcover.symm hconnected
        hclosed hpairwise c (A.circle c hc b).1 (A.circle c hc (!b)).1 hJT hpreM
        hQ hQP hQfront hcleanM hinjM hR hRP hRfront hg hgb hcompatM hdisjoint hU hQU hUBd
    exact ⟨G, I, hG.same_domain, hG.fixed_frontier, hG.image_control,
      hG.proper, hG.locallyInjective, hG.fiber_le_two, hG.normal,
      hG.doublePointSet_subset, hlt, hnew⟩
  · obtain ⟨G, hGdom, _, hfixed, himage, hproperG, hlocG, hfiberG,
        _, hsubG, hmissG, hnormalG, hclopenG⟩ :=
      AnnularNestedDiskReplacement.exists_nested_disk_replacement D hloc hfiber hproper
        hnormal (hclosed c) hΓdouble hJT hpreM hQ hQfront hcleanM hinjM
        hR hRP hRfront hg hgb hcompatM hnested
    obtain ⟨I, _, hlt, hnew⟩ :=
      AnnularNestedDiskReplacement.strict_branch_subfamily_of_nested_replacement
        (T.inCarrier L.space) hcover.symm hconnected hsubG hclopenG c hmissG
    exact ⟨G, I, hGdom, hfixed, himage.trans Set.subset_union_left,
      hproperG, hlocG, hfiberG, hnormalG, hsubG, hlt, hnew⟩

end RauzyN4.AnnularNormalization
