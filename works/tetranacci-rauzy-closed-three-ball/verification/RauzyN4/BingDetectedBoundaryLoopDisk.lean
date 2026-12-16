import RauzyN4.BingNormalSubgroupPLDisk
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialApproximation
import Mathlib.Topology.MetricSpace.Thickening

/-!
Localized boundary Loop theorem with the singular PL filling produced
internally from an actual continuous nullhomotopy.  Fine target simplices
keep the complete boundary homotopy in the specified boundary neighborhood.
The detection map is preserved through its actual fundamental-group kernel.
No cut pair for an interior proper surface is assumed or constructed here.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap Classical

namespace RauzyN4.BingDetectedBoundaryLoopDisk

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem exists_pl_fill_in_boundary_neighborhood
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {V : Set E} (hVB : V ⊆ (boundaryComplex 3 K).space)
    (gamma : freeLoop ↥V)
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space]
      (range fun theta : loopCircle => (gamma theta : E)))
    (hnull : ((⟨Set.inclusion (hVB.trans (boundaryComplex_space_subset 3 K)),
      continuous_inclusion _⟩ : C(↥V, ↥K.space)).comp gamma).Nullhomotopic) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → E)
      (a : loopCircle ≃ₜ ↥(frontier P)) (delta : freeLoop ↥V),
      IsPLBall 2 P ∧ IsPiecewiseAffineOn f P ∧ MapsTo f P K.space ∧
      MapsTo f (frontier P) V ∧
      V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (f '' frontier P) ∧
      (∀ theta, (delta theta : E) = f (a theta)) ∧ delta.Homotopic gamma := by
  classical
  obtain ⟨O, hO, hgammaO, hOV⟩ := mem_nhdsSetWithin.mp hV
  have hcompact : IsCompact (range fun theta : loopCircle => (gamma theta : E)) :=
    isCompact_range (continuous_subtype_val.comp gamma.continuous)
  obtain ⟨epsilon, hepsilon, hthick⟩ :=
    hcompact.exists_thickening_subset_open hO hgammaO
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  let P : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (T : Set _)
  have hP : IsPLBall 2 P := isPLBall_convexHull_of_affineIndependent T hT hcard
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  have hfrontP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  obtain ⟨a⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hP.isPLSphere_frontier
  let hVK : V ⊆ K.space := hVB.trans (boundaryComplex_space_subset 3 K)
  let bK : C(↥(frontier P), ↥K.space) :=
    ((⟨Set.inclusion hVK, continuous_inclusion hVK⟩ : C(↥V, ↥K.space)).comp gamma).comp
      (a.symm : C(↥(frontier P), loopCircle))
  obtain ⟨v, hvcont, hvmap, hvbd⟩ := exists_continuousOn_mapsTo_of_nullhomotopic hP hconv bK
    (hnull.comp_left (a.symm : C(↥(frontier P), loopCircle)))
  have hvval : ∀ theta : loopCircle, v (a theta) = (gamma theta : E) := by
    intro theta
    rw [hvbd (a theta)]
    change ((gamma (a.symm (a theta)) : V) : E) = (gamma theta : E)
    rw [a.symm_apply_apply]
  obtain ⟨K', hK', hK'fin, -, hK'diam⟩ :=
    exists_isSubdivision_diam_lt K (N := Module.finrank ℝ E)
      (fun s hs => card_le_finrank_succ_of_mem_faces K hs) hepsilon
  letI : Finite K'.faces := hK'fin.to_subtype
  have hK'space : K'.space = K.space := hK'.space_eq
  have hboundary : (boundaryComplex 3 K').space = (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isSubdivision K K' hK hK'
  obtain ⟨D, hDfin, hDspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  letI : Finite D.faces := hDfin.to_subtype
  have hvmap' : MapsTo v P K'.space := by
    rw [hK'space]
    exact hvmap
  obtain ⟨g, hg, hgmap, hclose⟩ := exists_isPiecewiseAffineOn_mapsTo_carrierFace D K'
    (hDspace.symm ▸ hvcont) (hDspace.symm ▸ hvmap')
  rw [hDspace] at hg hgmap hclose
  have hcarrier : ∀ theta : loopCircle,
      convexHull ℝ ((carrierFace K' (v (a theta)) : Finset E) : Set E) ⊆ V ∩ O := by
    intro theta y hy
    have hxK : v (a theta) ∈ K'.space := hvmap' (hfrontP (a theta).property)
    have hxB : v (a theta) ∈ (boundaryComplex 3 K').space := by
      rw [hboundary, hvval]
      exact hVB (gamma theta).property
    have hyB : y ∈ (boundaryComplex 3 K).space := hboundary.subset
      (convexHull_carrierFace_subset_of_mem_subcomplex
        (boundaryComplex_faces_subset 3 K') hxB hy)
    have hbdd : Bornology.IsBounded
        (convexHull ℝ ((carrierFace K' (v (a theta)) : Finset E) : Set E)) :=
      isBounded_convexHull.mpr (carrierFace K' (v (a theta))).finite_toSet.isBounded
    have hdist : dist y (v (a theta)) < epsilon := lt_of_le_of_lt
      (dist_le_diam_of_mem hbdd hy (mem_convexHull_carrierFace hxK))
      (hK'diam _ (carrierFace_mem hxK))
    have hyO : y ∈ O := hthick (mem_thickening_iff.mpr
      ⟨v (a theta), ⟨theta, (hvval theta).symm⟩, hdist⟩)
    exact ⟨hOV ⟨hyO, hyB⟩, hyO⟩
  have hgVO : ∀ theta : loopCircle, g (a theta) ∈ V ∩ O :=
    fun theta => hcarrier theta (hclose _ (hfrontP (a theta).property))
  have hgfront : MapsTo g (frontier P) (V ∩ O) := by
    intro z hz
    obtain ⟨theta, htheta⟩ := a.surjective ⟨z, hz⟩
    have h := hgVO theta
    rwa [show ((a theta : EuclideanSpace ℝ (Fin 2))) = z from
      congrArg Subtype.val htheta] at h
  have hgcont : Continuous fun theta : loopCircle => g (a theta) :=
    (hg.continuousOn.mono hfrontP).comp_continuous
      (continuous_subtype_val.comp a.continuous) fun theta => (a theta).property
  have hnewV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (g '' frontier P) := by
    refine mem_nhdsSetWithin.mpr ⟨O, hO, ?_, hOV⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hgfront hz).2
  refine ⟨P, g, a, ⟨fun theta => ⟨g (a theta), (hgVO theta).1⟩,
    hgcont.subtype_mk _⟩, hP, hg, ?_, hgfront.mono_right inter_subset_left,
    hnewV, fun _ => rfl, ?_⟩
  · rwa [hK'space] at hgmap
  · have hmem : ∀ p : unitInterval × loopCircle,
        (1 - (p.1 : ℝ)) • g (a p.2) + (p.1 : ℝ) • ((gamma p.2 : E)) ∈ V := by
      intro p
      have hcomb : (1 - (p.1 : ℝ)) • g (a p.2) + (p.1 : ℝ) • ((gamma p.2 : E)) ∈
          convexHull ℝ ((carrierFace K' (v (a p.2)) : Finset E) : Set E) := by
        refine (convex_convexHull ℝ _) (hclose _ (hfrontP (a p.2).property)) ?_
          (by linarith [p.1.2.2]) p.1.2.1 (by ring)
        rw [← hvval p.2]
        exact mem_convexHull_carrierFace (hvmap' (hfrontP (a p.2).property))
      exact (hcarrier p.2 hcomb).1
    exact ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • g (a p.2) +
              (p.1 : ℝ) • ((gamma p.2 : E)), hmem p⟩
             continuous_toFun := by
               refine Continuous.subtype_mk ?_ _
               exact ((continuous_const.sub
                 (continuous_subtype_val.comp continuous_fst)).smul
                   (hgcont.comp continuous_snd)).add
                 ((continuous_subtype_val.comp continuous_fst).smul
                   ((continuous_subtype_val.comp gamma.continuous).comp continuous_snd))
             map_zero_left := by
               intro theta
               apply Subtype.ext
               simp
             map_one_left := by
               intro theta
               apply Subtype.ext
               simp }⟩


private theorem map_representative
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (gamma : freeLoop X) (q : Path x (gamma 0)) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x)
      (loopRepresentativeAlong q ⟨gamma, rfl⟩) =
      loopRepresentativeAlong ((q.map f.continuous).cast rfl rfl)
        ⟨f.comp gamma, rfl⟩ := by
  rw [FundamentalGroup.mapOfEq_apply]
  unfold loopRepresentativeAlong basedCircleFundamentalGroupClass
  rw [fundamentalGroupChangeBasepoint_apply, fundamentalGroupChangeBasepoint_apply]
  change Path.Homotopic.Quotient.mk
      (((q.trans (circleToPath ⟨gamma, rfl⟩)).trans q.symm).map f.continuous) =
    Path.Homotopic.Quotient.mk
      (((q.map f.continuous).trans (circleToPath ⟨f.comp gamma, rfl⟩)).trans
        (q.map f.continuous).symm)
  congr 1
  rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rfl

private theorem meets_map_kernel_iff_nullhomotopic
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (gamma : freeLoop X) (q : Path x (gamma 0)) :
    conjugacyClassMeets (normalSystemLoopConjugacyClass x gamma q)
      (FundamentalGroup.mapOfEq f (rfl : f x = f x)).ker ↔
      (f.comp gamma).Nullhomotopic := by
  classical
  let F := FundamentalGroup.mapOfEq f (rfl : f x = f x)
  let r := (q.map f.continuous).cast rfl rfl
  constructor
  · intro h
    have hm := (conjugacyClassMeets_iff_carrier_subset _ F.ker).mp h
      (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    apply (conjugacyClassMeets_bot_iff_nullhomotopic (f.comp gamma) r).mp
    refine ⟨loopRepresentativeAlong r ⟨f.comp gamma, rfl⟩,
      ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, ?_⟩
    change loopRepresentativeAlong r ⟨f.comp gamma, rfl⟩ = 1
    change F (loopRepresentativeAlong q ⟨gamma, rfl⟩) = 1 at hm
    exact (map_representative f gamma q).symm.trans hm
  · intro h
    have hb := (conjugacyClassMeets_bot_iff_nullhomotopic (f.comp gamma) r).mpr h
    have hm := (conjugacyClassMeets_iff_carrier_subset _
      (⊥ : Subgroup (FundamentalGroup Y (f x)))).mp hb
        (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    refine ⟨loopRepresentativeAlong q ⟨gamma, rfl⟩,
      ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, ?_⟩
    change F (loopRepresentativeAlong q ⟨gamma, rfl⟩) = 1
    change loopRepresentativeAlong r ⟨f.comp gamma, rfl⟩ = 1 at hm
    exact (map_representative f gamma q).trans hm

/-- The original continuous detection map remains non-null on the actual
output circle.  The whole PL singular filling and its boundary homotopy
are produced from the original nullhomotopy, and the normal subgroup is
the internally constructed kernel of that same detection map. -/
theorem exists_proper_pl_disk_detected_in_target
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type*} [TopologicalSpace Y]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    {V : Set E} (hVB : V ⊆ (boundaryComplex 3 K).space)
    (gamma : freeLoop ↥V)
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space]
      (range fun theta : loopCircle => (gamma theta : E)))
    (hnull : ((⟨Set.inclusion (hVB.trans (boundaryComplex_space_subset 3 K)),
      continuous_inclusion _⟩ : C(↥V, ↥K.space)).comp gamma).Nullhomotopic)
    (q : C(↥V, Y)) (hdetected : ¬ (q.comp gamma).Nullhomotopic) :
    ∃ (Delta : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Delta ∧ Delta ⊆ K.space ∧
      Delta ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
      IsPLSphere 1 (r '' stdSimplexBoundary 2) ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ V,
        ¬ (q.comp (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(↥(r '' stdSimplexBoundary 2), ↥V))).Nullhomotopic := by
  classical
  obtain ⟨P, f, a, delta, hP, hf, hmap, hfront, hnewV, hdelta, hhom⟩ :=
    exists_pl_fill_in_boundary_neighborhood K hK hVB gamma hV hnull
  have hdeltaDetected : ¬ (q.comp delta).Nullhomotopic := by
    intro h
    exact hdetected (FreeLoop.nullhomotopic_of_homotopic
      (ContinuousMap.Homotopic.comp (.refl q) hhom) h)
  let N : Subgroup (FundamentalGroup ↥V (delta 0)) :=
    (FundamentalGroup.mapOfEq q (rfl : q (delta 0) = q (delta 0))).ker
  have havoid : ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass (delta 0) delta (Path.refl (delta 0))) N := by
    intro h
    exact hdeltaDetected ((meets_map_kernel_iff_nullhomotopic q delta
      (Path.refl (delta 0))).mp h)
  obtain ⟨Q, g, beta, connector, hQ, _, hpl, hgmap, _, hinter, hrange, hbetaAvoid⟩ :=
    BingNormalSubgroupPLDisk.exists_proper_pl_disk_avoiding_normal_subgroup_of_pl_fill
      K hK hor hP hf hmap (hfront.mono_right hVB) hnewV a delta hdelta N havoid
  obtain ⟨p, hp⟩ := hQ
  have htrace : (g ∘ p) '' stdSimplexBoundary 2 = g '' frontier Q := by
    rw [image_comp, hp.image_stdSimplexBoundary_eq_frontier]
  have hboundary : (g ∘ p) '' stdSimplexBoundary 2 ⊆ V := by
    rw [htrace, ← hrange]
    rintro _ ⟨theta, rfl⟩
    exact (beta theta).property
  have hr : IsPLHomeomorphOn (g ∘ p) (stdSimplex ℝ (Fin 3)) (g '' Q) := hp.trans hpl
  refine ⟨g '' Q, g ∘ p, hr, hgmap.image_subset,
    hinter.trans htrace.symm, hr.isPLSphere_image_stdSimplexBoundary, hboundary, ?_⟩
  intro hnullBoundary
  apply hbetaAvoid
  apply (meets_map_kernel_iff_nullhomotopic q beta connector).mpr
  have hbetaBoundary (theta : loopCircle) :
      (beta theta : E) ∈ (g ∘ p) '' stdSimplexBoundary 2 := by
    rw [htrace, ← hrange]
    exact ⟨theta, rfl⟩
  let b : C(loopCircle, ↥((g ∘ p) '' stdSimplexBoundary 2)) :=
    ⟨fun theta => ⟨(beta theta : E), hbetaBoundary theta⟩,
      (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
  have heq : (q.comp (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
      C(↥((g ∘ p) '' stdSimplexBoundary 2), ↥V))).comp b = q.comp beta := by
    apply ContinuousMap.ext
    intro theta
    rfl
  have hn := hnullBoundary.comp_left b
  rwa [heq] at hn

end RauzyN4.BingDetectedBoundaryLoopDisk
