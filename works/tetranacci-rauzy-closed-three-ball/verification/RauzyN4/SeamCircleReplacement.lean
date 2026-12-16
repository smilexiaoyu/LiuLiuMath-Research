import RauzyN4.SeamCleanDiskSource
import RauzyN4.TwoDiskClosedDoubleMap
import RauzyN4.TwoDiskActualCrossing
import RauzyN4.CleanCapDiskReplacement
import RauzyN4.CopySetTopology
import RauzyN4.AnnularDoubleReturn

/-!
One actual seam-circle surgery, in the original finite three-manifold.
The clean patch produces the two source disks, their pairing, the open
support and the whole normal crossing.  The actual cap is manufactured
and pasted, and the result is returned from the actual closed double.
The whole prescribed old rim remains pointwise fixed.  At every
remaining intersection the whole disk-image germ is unchanged.
-/

noncomputable section
open Set Topology Classical Filter
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SeamCircleReplacement
open AnnularNormalization AnnularDoubleModel SeamPatchOpenRegion CopySetTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Three" => EuclideanSpace ℝ (Fin 3)

theorem exists_actual_replacement
    (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite F.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hFN : F.space ⊆ N.space)
    (hFproper : F.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 F).space)
    {Q : Set E} {b : (Fin 3 → ℝ) → E}
    (hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) Q) (hQN : Q ⊆ N.space)
    (hQproper : Q ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2)
    {C : Set (Set E)} (T : SeamCleanDiskPatch.Data F Q C) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    (∀ y ∈ copySet N T.circle, ∃ e ∈ atlas Three (double 3 N).space,
      y ∈ e.source ∧ HasPLCrossingAt (e '' (copySet N Q ∩ e.source))
        (e '' (copySet N F.space ∩ e.source)) (e y)) →
    ∃ (Q' : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q' ∧ Q' ⊆ N.space ∧
      EqOn r b (stdSimplexBoundary 2) ∧
      Q' ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2 ∧
      Q' ∩ F.space ⊆ Q ∩ F.space ∧
      IsClopen ((Subtype.val : {x : E // x ∈ Q ∩ F.space} → E) ⁻¹'
        (Q' ∩ F.space)) ∧
      Disjoint (Q' ∩ F.space) T.circle ∧
      ∀ y ∈ copySet N (Q' ∩ F.space), ∀ᶠ z in 𝓝 y,
        z ∈ copySet N Q' ↔ z ∈ copySet N Q := by
  classical
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  letI : HasGroupoid (double 3 N).space (plGroupoid 3) :=
    combinatorialChartedSpace_hasGroupoid (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
  intro hraw
  have hΓR : T.circle ⊆ T.disk := T.disk_clean.symm.subset.trans inter_subset_left
  have hΓQ : T.circle ⊆ Q := T.disk_clean.symm.subset.trans inter_subset_right
  have hΓN : T.circle ⊆ N.space := hΓQ.trans hQN
  have hMN : T.neighborhood.space ⊆ N.space :=
    (fun x hx => hFN (T.neighborhood_interior hx).1)
  have hMF : T.neighborhood.space ⊆ F.space := fun x hx => (T.neighborhood_interior hx).1
  have hΓrim : Disjoint T.circle (b '' stdSimplexBoundary 2) := by
    apply disjoint_left.mpr
    intro x hxΓ hxrim
    have hxBd := (hQproper.symm.subset hxrim).2
    exact (T.disk_interior (hΓR hxΓ)).2
      (hFproper.subset ⟨(T.disk_interior (hΓR hxΓ)).1, hxBd⟩)
  obtain ⟨Z⟩ := SeamCleanDiskSource.exists_actual_source T hb hΓrim
  let S := Z.source
  let P := Z.pair
  have hSmapN : MapsTo S.map S.domain N.space := by
    rintro x (hx | hx)
    · exact hMN (S.first_product.bijOn.mapsTo hx)
    · exact hQN (S.second_product.bijOn.mapsTo hx)
  obtain ⟨D, hdom, hval, hfirst, hsecond, hcopy, hsame, hwall, hfiber⟩ :=
    TwoDiskClosedDoubleMap.exists_actual_map N hN S hMN hQN
  have hfirstD : S.first ⊆ D.domain := subset_union_left.trans hdom.symm.subset
  have hsecondD : S.second ⊆ D.domain := subset_union_right.trans hdom.symm.subset
  have hinj₀ : InjOn (⇑D) S.first := fun x hx z hz heq =>
    S.first_product.bijOn.injOn hx hz ((hsame x (Or.inl hx) z (Or.inl hz)).mp heq)
  have hinj₁ : InjOn (⇑D) S.second := fun x hx z hz heq =>
    S.second_product.bijOn.injOn hx hz ((hsame x (Or.inr hx) z (Or.inr hz)).mp heq)
  have hdouble : doublePointSet (⇑D) D.domain = copySet N T.circle := by
    have he : doublePointSet (⇑D) D.domain = (⇑D) '' S.first ∩ (⇑D) '' S.second := by
      ext y
      exact mem_doublePointSet_iff_mem_image_inter_of_injOn (⇑D) hfirstD hsecondD
        S.disjoint hinj₀ hinj₁ (fun x hx => hdom.subset hx.1)
    rw [he, hfirst, hsecond, ← copySet_inter N hMN hQN, T.neighborhood_clean]
  have hpre : D.domain ∩ (⇑D) ⁻¹' copySet N T.circle =
      frontier P.firstDisk ∪ frontier P.secondDisk := by
    have he : D.domain ∩ (⇑D) ⁻¹' copySet N T.circle = S.domain ∩ S.map ⁻¹' T.circle := by
      rw [hdom]
      ext x
      exact and_congr_right fun hx => mem_copySet_iff N hΓN (hSmapN hx) (hval hx)
    rw [he]
    exact P.preimage
  have hdpp : doublePointPreimage (⇑D) D.domain =
      frontier P.firstDisk ∪ frontier P.secondDisk := by
    change D.domain ∩ (⇑D) ⁻¹' doublePointSet (⇑D) D.domain = _
    rw [hdouble]
    exact hpre
  have hphysicalDpp : doublePointPreimage S.map S.domain =
      frontier P.firstDisk ∪ frontier P.secondDisk := by
    change S.domain ∩ S.map ⁻¹' doublePointSet S.map S.domain = _
    rw [S.double_locus, T.neighborhood_clean]
    exact P.preimage
  have hclean : doublePointPreimage (⇑D) D.domain ∩ P.firstDisk = frontier P.firstDisk := by
    rw [hdpp, ← hphysicalDpp]
    exact P.clean
  have hrest : IsClosed (doublePointPreimage (⇑D) D.domain \
      (frontier P.firstDisk ∪ frontier P.secondDisk)) := by
    rw [hdpp, Set.sdiff_self]
    exact isClosed_empty
  have hfirstFrontSub : frontier P.firstDisk ⊆ S.domain :=
    P.first_ball.isPolyhedron.isClosed.frontier_subset.trans
      (P.first_interior.trans (interior_subset.trans subset_union_left))
  have hsecondFrontSub : frontier P.secondDisk ⊆ S.domain :=
    P.second_ball.isPolyhedron.isClosed.frontier_subset.trans
      (P.second_interior.trans (interior_subset.trans subset_union_right))
  have hfirstCircle : (⇑D) '' frontier P.firstDisk = copySet N T.circle := by
    rw [TwoDiskClosedDoubleMap.image_eq_copySet N hval hfirstFrontSub,
      P.first_circle_product.image_eq]
  have hsecondCircle : (⇑D) '' frontier P.secondDisk = copySet N T.circle := by
    rw [TwoDiskClosedDoubleMap.image_eq_copySet N hval hsecondFrontSub,
      P.second_circle_product.image_eq]
  have hfirstDiskSub : P.firstDisk ⊆ S.domain :=
    P.first_interior.trans (interior_subset.trans subset_union_left)
  have hfirstDiskImage : (⇑D) '' P.firstDisk = copySet N T.disk := by
    rw [TwoDiskClosedDoubleMap.image_eq_copySet N hval hfirstDiskSub, Z.first_image]
  obtain ⟨V, hV, hRV, hVC, hVBd, hVF⟩ :=
    exists_actual_patch_region N F hN hFN hFproper T
  have hnormal : ∀ y ∈ doublePointSet (⇑D) D.domain,
      ∃ e ∈ atlas Three (double 3 N).space, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (e '' (e.source ∩ boundaryWall N)) (e y) := by
    intro y hy
    have hyΓ : y ∈ copySet N T.circle := hdouble.subset hy
    obtain ⟨e, he, hye, hcross⟩ := hraw y hyΓ
    have hyV : y ∈ V := hRV (copySet_mono N hΓR hyΓ)
    have hpatch : ∀ᶠ z in 𝓝 y,
        z ∈ copySet N F.space ↔ z ∈ copySet N T.neighborhood.space := by
      filter_upwards [hV.mem_nhds hyV] with z hz
      exact ⟨fun hzF => hVF ⟨hz, hzF⟩, fun hzM => copySet_mono N hMF hzM⟩
    have hcross' := hcross.symm.congr (chart_image_germ e hye hpatch)
      (Filter.Eventually.of_forall (fun _ => Iff.rfl))
    rw [← hfirst, ← hsecond] at hcross'
    have hy₀ : y ∈ (⇑D) '' interior S.first :=
      image_mono (P.first_ball.isPolyhedron.isClosed.frontier_subset.trans P.first_interior)
        (hfirstCircle.symm.subset hyΓ)
    have hy₁ : y ∈ (⇑D) '' interior S.second :=
      image_mono (P.second_ball.isPolyhedron.isClosed.frontier_subset.trans P.second_interior)
        (hsecondCircle.symm.subset hyΓ)
    refine ⟨e, he, hye, Or.inr ⟨?_, ?_⟩⟩
    · rintro ⟨z, ⟨hzs, hzb⟩, hzy⟩
      exact disjoint_left.mp hVBd hyV (e.injOn hzs hye hzy ▸ hzb)
    · exact TwoDiskActualCrossing.double_crossing_of_two_embedded_components D
        hdom S.disjoint hinj₀ hinj₁ he hye hy₀ hy₁ hcross'
  have hfrontMap : S.map '' frontier S.second = b '' stdSimplexBoundary 2 :=
    TwoDiskSourcePair.image_frontier_eq_disk_rim S.second_ball S.second_product hb
  have hsecondProper : S.second ∩ (⇑D) ⁻¹' boundaryWall N = frontier S.second := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxB⟩
      have hxphys : S.map x ∈ (boundaryComplex 3 N).space :=
        (hwall x (Or.inr hx)).mp hxB
      have hxrim : S.map x ∈ b '' stdSimplexBoundary 2 :=
        hQproper.subset ⟨S.second_product.bijOn.mapsTo hx, hxphys⟩
      obtain ⟨z, hz, hzx⟩ := hfrontMap.symm.subset hxrim
      exact S.second_product.bijOn.injOn
        (S.second_ball.isPolyhedron.isClosed.frontier_subset hz) hx hzx ▸ hz
    · intro x hx
      have hxS := S.second_ball.isPolyhedron.isClosed.frontier_subset hx
      refine ⟨hxS, (hwall x (Or.inr hxS)).mpr ?_⟩
      exact (hQproper.symm.subset (hfrontMap.subset (mem_image_of_mem S.map hx))).2
  have hmatch : EqOn (⇑D) (⇑D ∘ P.«match») (frontier P.secondDisk) := by
    intro x hx
    have hkfront := P.match_boundary.subset (mem_image_of_mem P.«match» hx)
    exact (hsame x (hsecondFrontSub hx) (P.«match» x) (hfirstFrontSub hkfront)).mpr
      (P.match_values hx)
  have hwholeF : IsClosed (copySet N F.space) :=
    isClosed_copySet N (isPolyhedron_space F).isCompact hFN
  have hfirstF : (⇑D) '' S.first ⊆ copySet N F.space := by
    rw [hfirst]
    exact copySet_mono N hMF
  have hintersection : (⇑D) '' S.first ∩ (⇑D) '' S.second = copySet N T.circle := by
    rw [hfirst, hsecond, ← copySet_inter N hMN hQN, T.neighborhood_clean]
  obtain ⟨E', G, hE', hEE', hE'int, hGdom, hGinj, hGfront, hGout,
      hGimageControl, hGproper, hGintersection, hGclopen, hGgerm, hGdeleted⟩ :=
    CleanCapDiskReplacement.exists_actual_replacement D S.first_ball S.second_ball S.disjoint
      hdom hinj₀ hinj₁ hwholeF hfirstF hintersection hsecondProper hfiber hnormal
      hdouble.symm.subset P.first_ball P.first_interior P.second_ball P.second_interior
      hpre hrest hclean P.match_product P.match_boundary hmatch hV
      (hfirstDiskImage.subset.trans hRV) hVBd (hVF.trans hfirst.symm.subset)
  have hGcopy : MapsTo (⇑G) S.second (copyCarrier N) := by
    intro x hx
    rcases hGimageControl (mem_image_of_mem (⇑G) hx) with hold | hnew
    · obtain ⟨z, hz, hzx⟩ := hold
      exact hzx ▸ hcopy (hsecondD hz)
    · exact hVC hnew
  let G' : FiniteSurfaceMap (double 3 N).space :=
    ⟨S.second, ⟨S.second_ball.isPolyhedron,
        IsPLBall.closure_interior_of_finrank (by simp) S.second_ball⟩,
      G, hGdom ▸ G.isPLOn⟩
  obtain ⟨f, hfPA, hfN, hfval, hfwall, hfsame, -⟩ :=
    AnnularDoubleModel.exists_piecewiseAffine_return N hN G' hGcopy
  have hfG : EqOn (Subtype.val ∘ ⇑G) (inclusion N ∘ f) S.second := by
    intro x hx
    exact (hfval x hx).symm
  have hGimage : (⇑G) '' S.second = copySet N (f '' S.second) :=
    TwoDiskClosedDoubleMap.image_eq_copySet N hfG Subset.rfl
  have hfinj : InjOn f S.second := fun x hx z hz heq =>
    hGinj hx hz ((hfsame x hx z hz).mp heq)
  have hfp : IsPLHomeomorphOn f S.second (f '' S.second) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn S.second_ball.isPolyhedron hfPA
      hfinj.bijOn_image
  let ψ : (Fin 3 → ℝ) → Plane := Function.invFunOn S.map S.second ∘ b
  have hψ : IsPLHomeomorphOn ψ (stdSimplex ℝ (Fin 3)) S.second :=
    hb.trans S.second_product.symm
  let r : (Fin 3 → ℝ) → E := f ∘ ψ
  let Q' := f '' S.second
  have hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q' := hψ.trans hfp
  have hQ'N : Q' ⊆ N.space := by
    rintro x ⟨z, hz, rfl⟩
    exact hfN hz
  have hψfront : ψ '' stdSimplexBoundary 2 = frontier S.second := hψ.image_stdSimplexBoundary
  have hfix : EqOn r b (stdSimplexBoundary 2) := by
    intro x hx
    have hxfr := hψfront.subset (mem_image_of_mem ψ hx)
    have hxS := S.second_ball.isPolyhedron.isClosed.frontier_subset hxfr
    have hbxQ : b x ∈ Q := (hQproper.symm.subset (mem_image_of_mem b hx)).1
    have hψval : S.map (ψ x) = b x := S.second_product.bijOn.invOn_invFunOn.2 hbxQ
    apply (inclusion_isPLHomeomorphOn N).bijOn.injOn (hfN hxS) (hQN hbxQ)
    exact (hfval (ψ x) hxS).trans
      ((congrArg Subtype.val (hGfront hxfr)).trans
        ((hval (Or.inr hxS)).trans (congrArg (inclusion N) hψval)))
  have hfproper : S.second ∩ f ⁻¹' (boundaryComplex 3 N).space = frontier S.second := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxB⟩
      exact hGproper.subset ⟨hx, (hfwall x hx).mp hxB⟩
    · intro x hx
      have hh := hGproper.symm.subset hx
      exact ⟨hh.1, (hfwall x hh.1).mpr hh.2⟩
  have hQ'proper : Q' ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2 := by
    calc
      Q' ∩ (boundaryComplex 3 N).space = f '' frontier S.second := by
        apply Subset.antisymm
        · rintro x ⟨⟨z, hz, rfl⟩, hzB⟩
          exact ⟨z, hfproper.subset ⟨hz, hzB⟩, rfl⟩
        · rintro x ⟨z, hz, rfl⟩
          have hh := hfproper.symm.subset hz
          exact ⟨mem_image_of_mem f hh.1, hh.2⟩
      _ = r '' stdSimplexBoundary 2 := by rw [← hψfront, image_image]; rfl
      _ = b '' stdSimplexBoundary 2 := hfix.image_eq
  have holdCopy : copySet N (Q ∩ F.space) = (⇑D) '' S.second ∩ copySet N F.space := by
    rw [copySet_inter N hQN hFN, hsecond]
  have hnewCopy : copySet N (Q' ∩ F.space) = (⇑G) '' S.second ∩ copySet N F.space := by
    rw [copySet_inter N hQ'N hFN, hGimage]
  have hsubCopy : copySet N (Q' ∩ F.space) ⊆ copySet N (Q ∩ F.space) := by
    rw [hnewCopy, holdCopy, hGintersection]
    exact sdiff_subset
  have hsub : Q' ∩ F.space ⊆ Q ∩ F.space :=
    (copySet_subset_iff N (inter_subset_left.trans hQ'N) (inter_subset_left.trans hQN)).mp hsubCopy
  have hclopen : IsClopen ((Subtype.val : {x : E // x ∈ Q ∩ F.space} → E) ⁻¹'
      (Q' ∩ F.space)) := by
    apply isClopen_pullback_copySet N (inter_subset_left.trans hQN) (inter_subset_left.trans hQ'N)
    rw [holdCopy, hnewCopy]
    exact hGclopen
  have hdeleted : Disjoint (Q' ∩ F.space) T.circle := by
    apply (copySet_disjoint_iff N (inter_subset_left.trans hQ'N) hΓN).mp
    rw [hnewCopy]
    exact hGdeleted
  refine ⟨Q', r, hr, hQ'N, hfix, hQ'proper, hsub, hclopen, hdeleted, ?_⟩
  intro y hy
  have hg := hGgerm y (hnewCopy.subset hy)
  rw [hGimage, hsecond] at hg
  exact hg

end RauzyN4.SeamCircleReplacement
