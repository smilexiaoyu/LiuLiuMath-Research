import RauzyN4.BingFiniteJordanDiskPasting
import RauzyN4.BingDiskSurfaceGeneralPosition
import RauzyN4.BingOpenBicollarRestriction
import RauzyN4.BingOpenBoundaryLoopDisk
import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
import DifferentialGeometry.Topology.SimplicialComplex.GeometricConnectivity
import Mathlib.Topology.Connected.LocallyPathConnected
import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
import DifferentialGeometry.Topology.PiecewiseLinear.BallHomotopy
import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
import Mathlib.Topology.Connected.Clopen

/-!
Independent continuation research outside the adopted 65-module scope.
The public input has no connectedness condition on the whole open sphere
intersection and no one-side kernel, circle family or filling certificate.
The full finite Jordan pasting proof is supplied by the separate actual
source port, and both side-filling hypotheses are paid internally below.
This file has not been natively elaborated or admitted to the fixed scope.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingDisconnectedOpenSphereCompression

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem nullity_on_plball
    {D J : Set E2} (hD : IsPLBall 2 D) (hJD : J ⊆ D)
    {X : Set E3} {G : E2 → E3} (hG : ContinuousOn G D)
    (hGX : MapsTo G D X) (b : C(↥J, ↥X))
    (hb : ∀ z : J, (b z : E3) = G z) : b.Nullhomotopic := by
  letI := hD.contractibleSpace
  let i : C(↥J, ↥D) := ⟨Set.inclusion hJD, continuous_inclusion hJD⟩
  let g : C(↥D, ↥X) :=
    ⟨fun z => ⟨G z, hGX z.property⟩, hG.domRestrict.subtype_mk _⟩
  have heq : b = g.comp ((ContinuousMap.id ↥D).comp i) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact hb z
  rw [heq]
  exact ((id_nullhomotopic ↥D).comp_left i).comp_right g

private theorem fill_from_side_loop_injectivity
    {L R : Set E3} (hLR : L ⊆ R)
    (hinj : ∀ b : C(AddCircle (1 : ℝ), ↥L),
      ((⟨Set.inclusion hLR, continuous_inclusion hLR⟩ :
        C(↥L, ↥R)).comp b).Nullhomotopic → b.Nullhomotopic)
    {J : Set E2} (hJ : IsPLSphere 1 J) {G : E2 → E3}
    (hG : ContinuousOn G (closure (Schoenflies.inside J)))
    (hGR : MapsTo G (closure (Schoenflies.inside J)) R)
    (hGL : MapsTo G J L) :
    ∃ G' : E2 → E3, ContinuousOn G' (closure (Schoenflies.inside J)) ∧
      MapsTo G' (closure (Schoenflies.inside J)) L ∧ EqOn G' G J := by
  have hJJ := isJordanCurve_of_isPLSphere_one hJ
  have hJD : J ⊆ closure (Schoenflies.inside J) := by
    intro z hz
    rw [← (Schoenflies.jordan_curve_theorem hJJ).frontier_inside] at hz
    exact frontier_subset_closure hz
  obtain ⟨a⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  let bL : C(↥J, ↥L) :=
    ⟨fun z => ⟨G z, hGL z.property⟩, (hG.mono hJD).domRestrict.subtype_mk _⟩
  let bR : C(↥J, ↥R) :=
    ⟨fun z => ⟨G z, hGR (hJD z.property)⟩, (hG.mono hJD).domRestrict.subtype_mk _⟩
  have hbR : bR.Nullhomotopic :=
    nullity_on_plball (isPLBall_closure_inside_of_isPLSphere_one hJ)
      hJD hG hGR bR (fun _ => rfl)
  have heqR : (⟨Set.inclusion hLR, continuous_inclusion hLR⟩ : C(↥L, ↥R)).comp
      (bL.comp (a : C(AddCircle (1 : ℝ), ↥J))) =
      bR.comp (a : C(AddCircle (1 : ℝ), ↥J)) := by
    apply ContinuousMap.ext
    intro z
    rfl
  have hbLoop : (bL.comp (a : C(AddCircle (1 : ℝ), ↥J))).Nullhomotopic := by
    apply hinj
    rw [heqR]
    exact hbR.comp_left (a : C(AddCircle (1 : ℝ), ↥J))
  have heqL : (bL.comp (a : C(AddCircle (1 : ℝ), ↥J))).comp
      (a.symm : C(↥J, AddCircle (1 : ℝ))) = bL := by
    apply ContinuousMap.ext
    intro z
    change bL (a (a.symm z)) = bL z
    rw [a.apply_symm_apply]
  have hbL : bL.Nullhomotopic := by
    rw [← heqL]
    exact hbLoop.comp_left (a.symm : C(↥J, AddCircle (1 : ℝ)))
  obtain ⟨G', hc, hm, heq⟩ :=
    BingFiniteJordanDiskPasting.exists_exact_filling_of_nullhomotopic_jordan_boundary
      hJJ bL hbL
  exact ⟨G', hc, hm, fun z hz => heq ⟨z, hz⟩⟩

private theorem connected_map_in_first_side
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {A B : Set E3} (hA : IsClosed A) (hB : IsClosed B)
    (f : C(X, E3)) (hcover : ∀ x, f x ∈ A ∪ B)
    (havoid : ∀ x, f x ∉ A ∩ B)
    (x₀ : X) (hxA : f x₀ ∈ A) (hxB : f x₀ ∉ B) :
    ∀ x, f x ∈ A := by
  have hd : range f ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact havoid x hx
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_range f.continuous) A B hA hB
      (by rintro _ ⟨x, rfl⟩; exact hcover x) hd with h | h
  · exact fun x => h ⟨x, rfl⟩
  · exact (hxB (h ⟨x₀, rfl⟩)).elim

private theorem fill_null_loop_in_first_side
    {S W A B : Set E3} (hS : IsPLSphere 2 S) (hW : IsOpen W)
    (hA : IsClosed A) (hB : IsClosed B)
    (hcoverW : W ⊆ A ∪ B) (hmeet : A ∩ B = S)
    (hLA : S ∩ W ⊆ A ∩ W) (hLB : S ∩ W ⊆ B ∩ W)
    (hinjA : ∀ b : C(AddCircle (1 : ℝ), ↥(S ∩ W)),
      ((⟨Set.inclusion hLA, continuous_inclusion hLA⟩ :
        C(↥(S ∩ W), ↥(A ∩ W))).comp b).Nullhomotopic → b.Nullhomotopic)
    (hinjB : ∀ b : C(AddCircle (1 : ℝ), ↥(S ∩ W)),
      ((⟨Set.inclusion hLB, continuous_inclusion hLB⟩ :
        C(↥(S ∩ W), ↥(B ∩ W))).comp b).Nullhomotopic → b.Nullhomotopic)
    (beta : C(AddCircle (1 : ℝ), ↥W))
    (hbetaA : ∀ z, (beta z : E3) ∈ A)
    (hbetaS : ∀ z, (beta z : E3) ∉ S)
    (hbetaNull : beta.Nullhomotopic) :
    (⟨fun z => ⟨(beta z : E3), hbetaA z, (beta z).property⟩,
      (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩ :
        C(AddCircle (1 : ℝ), ↥(A ∩ W))).Nullhomotopic := by
  classical
  obtain ⟨T, hT, hTcard, _⟩ :=
    exists_affineIndependent_openSimplex_superset 2 (by simp)
      (Bornology.isBounded_empty : Bornology.IsBounded (∅ : Set E2))
  let K := simplexComplex T hT
  letI : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; decide)
  have hKspace : K.space = convexHull ℝ (T : Set E2) :=
    simplexComplex_space T hT hTne
  have hK : IsPLBall 2 K.space := by
    rw [hKspace]
    exact isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hfrontK : frontier K.space ⊆ K.space := hK.isPolyhedron.isClosed.frontier_subset
  have hcircle : IsPLSphere 1 (frontier K.space) := hK.isPLSphere_frontier
  have hJordan := isJordanCurve_of_isPLSphere_one hcircle
  obtain ⟨a⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hcircle
  let b : C(↥(frontier K.space), ↥W) :=
    beta.comp (a.symm : C(↥(frontier K.space), AddCircle (1 : ℝ)))
  obtain ⟨f, hf, hfW, hfb⟩ :=
    BingFiniteJordanDiskPasting.exists_exact_filling_of_nullhomotopic_jordan_boundary
      hJordan b (hbetaNull.comp_left (a.symm : C(↥(frontier K.space), AddCircle (1 : ℝ))))
  have hclosedDisk : closure (Schoenflies.inside (frontier K.space)) = K.space :=
    PlanarJordan.closure_inside_frontier_eq_of_isCompact hK.isPolyhedron.isCompact
      hJordan hK.interior_nonempty
  rw [hclosedDisk] at hf hfW
  have hfBoundary : Disjoint (f '' frontier K.space) S := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    have heq : f x = (beta (a.symm ⟨x, hx⟩) : E3) := hfb ⟨x, hx⟩
    exact hbetaS _ (heq ▸ hy)
  obtain ⟨g, n, J, H, hgPL, hgW, _, hgBoundary, hJ, hJdisj, hJK, hpre,
      hH0, hH1, hHW, hHavoid, _⟩ :=
    BingDiskSurfaceGeneralPosition.exists_small_pl_disk_with_finite_circle_preimage
      K hK hS hW f hf hfW hfBoundary (epsilon := 1) zero_lt_one
  have hg : ContinuousOn g K.space := hgPL.continuousOn
  let HB : C(unitInterval × AddCircle (1 : ℝ), E3) :=
    ⟨fun z => H (z.1, ⟨(a z.2 : E2), hfrontK (a z.2).property⟩),
      H.continuous.comp (continuous_fst.prodMk
        ((a.continuous.comp continuous_snd).subtype_val.subtype_mk _))⟩
  have hHB0 (z : AddCircle (1 : ℝ)) : HB (0, z) = (beta z : E3) := by
    change H (0, ⟨(a z : E2), hfrontK (a z).property⟩) = _
    rw [hH0]
    exact (hfb (a z)).trans (congrArg (fun q => (beta q : E3)) (a.symm_apply_apply z))
  have hHB1 (z : AddCircle (1 : ℝ)) : HB (1, z) = g (a z) :=
    hH1 ⟨(a z : E2), hfrontK (a z).property⟩
  have hHBW (z) : HB z ∈ W := hHW _
  have hHBS (z) : HB z ∉ S := hHavoid z.1 _ (a z.2).property
  have hHBA : ∀ z, HB z ∈ A := by
    apply connected_map_in_first_side hA hB HB (fun z => hcoverW (hHBW z))
      (fun z hz => hHBS z (hmeet.subset hz)) (0, 0)
    · rw [hHB0]
      exact hbetaA 0
    · rw [hHB0]
      intro hb
      exact hbetaS 0 (hmeet.subset ⟨hbetaA 0, hb⟩)
  have hgFrontA : ∀ x ∈ frontier K.space, g x ∈ A := by
    intro x hx
    have hh := hHBA (1, a.symm ⟨x, hx⟩)
    rw [hHB1] at hh
    simpa only [a.apply_symm_apply] using hh
  have hgFrontB : ∀ x ∈ frontier K.space, g x ∉ B := by
    intro x hx hb
    exact disjoint_left.mp hgBoundary ⟨x, hx, rfl⟩
      (hmeet.subset ⟨hgFrontA x hx, hb⟩)
  let circles : Set (Set E2) := range J
  have hcircles : circles.Finite := finite_range J
  have hcPL : ∀ c ∈ circles, IsPLSphere 1 c := by
    rintro _ ⟨i, rfl⟩
    exact hJ i
  have hcDisj : circles.PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hJdisj (fun heq => hij (congrArg J heq))
  have hcInside : ∀ c ∈ circles, c ⊆ interior K.space := by
    rintro _ ⟨i, rfl⟩
    exact hJK i
  have hUnion : ⋃₀ circles = ⋃ i, J i := by
    ext x
    constructor
    · rintro ⟨c, ⟨i, rfl⟩, hx⟩
      exact mem_iUnion.mpr ⟨i, hx⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨J i, ⟨i, rfl⟩, hi⟩
  have hgL : ∀ c ∈ circles, MapsTo g c (S ∩ W) := by
    rintro _ ⟨i, rfl⟩ x hx
    have hxK := interior_subset (hJK i hx)
    exact ⟨(hpre.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).2, hgW hxK⟩
  let gK : C(↥K.space, E3) := ⟨fun x => g x, hg.domRestrict⟩
  obtain ⟨OA, hOA, hOAeq⟩ :=
    (isOpen_induced_iff (f := (Subtype.val : ↥K.space → E2))).mp
      (hB.isOpen_compl.preimage gK.continuous)
  obtain ⟨OB, hOB, hOBeq⟩ :=
    (isOpen_induced_iff (f := (Subtype.val : ↥K.space → E2))).mp
      (hA.isOpen_compl.preimage gK.continuous)
  have hOAiff (x : E2) (hx : x ∈ K.space) : x ∈ OA ↔ g x ∉ B := by
    have heq := Set.ext_iff.mp hOAeq (⟨x, hx⟩ : K.space)
    exact heq
  have hOBiff (x : E2) (hx : x ∈ K.space) : x ∈ OB ↔ g x ∉ A := by
    have heq := Set.ext_iff.mp hOBeq (⟨x, hx⟩ : K.space)
    exact heq
  have hdisj : Disjoint (OA ∩ K.space) (OB ∩ K.space) := by
    apply disjoint_left.mpr
    rintro x ⟨hxA, hx⟩ ⟨hxB, _⟩
    rcases hcoverW (hgW hx) with hgA | hgB
    · exact (hOBiff x hx).mp hxB hgA
    · exact (hOAiff x hx).mp hxA hgB
  have hregions : K.space \ ⋃₀ circles ⊆ OA ∪ OB := by
    rintro x ⟨hx, hxC⟩
    by_cases hxB : g x ∈ B
    · refine Or.inr ((hOBiff x hx).mpr ?_)
      intro hxA
      apply hxC
      rw [hUnion, ← hpre]
      exact ⟨hx, hmeet.subset ⟨hxA, hxB⟩⟩
    · exact Or.inl ((hOAiff x hx).mpr hxB)
  have hmapsA : MapsTo g (OA ∩ K.space) (A ∩ W) := by
    rintro x ⟨hxA, hx⟩
    refine ⟨?_, hgW hx⟩
    exact (hcoverW (hgW hx)).resolve_right ((hOAiff x hx).mp hxA)
  have hmapsB : MapsTo g (OB ∩ K.space) (B ∩ W) := by
    rintro x ⟨hxB, hx⟩
    refine ⟨?_, hgW hx⟩
    exact (hcoverW (hgW hx)).resolve_left ((hOBiff x hx).mp hxB)
  have hfrontOA : frontier K.space ⊆ OA := fun x hx =>
    (hOAiff x (hfrontK hx)).mpr (hgFrontB x hx)
  obtain ⟨G, hG, hGA, hGboundary⟩ :=
    BingFiniteJordanDiskPasting.exists_first_side_filling_of_finite_circle_decomposition
      hK (fun _ => S ∩ W)
      (fun _ _ x hx => ⟨hLA hx, hLB hx⟩)
      (fun c hc F hF hFA hFL =>
        fill_from_side_loop_injectivity hLA hinjA (hcPL c hc) hF hFA hFL)
      (fun c hc F hF hFB hFL =>
        fill_from_side_loop_injectivity hLB hinjB (hcPL c hc) hF hFB hFL)
      hcircles hcPL hcDisj hcInside hg hgL hOA hOB hdisj hregions
      hmapsA hmapsB hfrontOA
  let bG : C(↥(frontier K.space), ↥(A ∩ W)) :=
    ⟨fun x => ⟨G x, hGA (hfrontK x.property)⟩,
      (hG.mono hfrontK).domRestrict.subtype_mk _⟩
  have hbG : bG.Nullhomotopic :=
    nullity_on_plball hK hfrontK hG hGA bG (fun _ => rfl)
  let betaA : C(AddCircle (1 : ℝ), ↥(A ∩ W)) :=
    ⟨fun z => ⟨(beta z : E3), hbetaA z, (beta z).property⟩,
      (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
  let HA : betaA.Homotopy (bG.comp (a : C(AddCircle (1 : ℝ), ↥(frontier K.space)))) :=
    { toFun := fun z => ⟨HB z, hHBA z, hHBW z⟩
      continuous_toFun := HB.continuous.subtype_mk _
      map_zero_left := fun z => Subtype.ext (hHB0 z)
      map_one_left := fun z => Subtype.ext ((hHB1 z).trans (hGboundary (a z).property).symm) }
  obtain ⟨p, ⟨HG⟩⟩ := hbG.comp_left (a : C(AddCircle (1 : ℝ), ↥(frontier K.space)))
  exact ⟨p, ⟨HA.trans HG⟩⟩

private theorem nullity_of_collar_and_both_side_injections
    {S W A B : Set E3} (hS : IsPLSphere 2 S) (hW : IsOpen W)
    (hA : IsClosed A) (hB : IsClosed B)
    (hcoverW : W ⊆ A ∪ B) (hmeet : A ∩ B = S)
    (hLA : S ∩ W ⊆ A ∩ W) (hLB : S ∩ W ⊆ B ∩ W)
    (hinjA : ∀ b : C(AddCircle (1 : ℝ), ↥(S ∩ W)),
      ((⟨Set.inclusion hLA, continuous_inclusion hLA⟩ :
        C(↥(S ∩ W), ↥(A ∩ W))).comp b).Nullhomotopic → b.Nullhomotopic)
    (hinjB : ∀ b : C(AddCircle (1 : ℝ), ↥(S ∩ W)),
      ((⟨Set.inclusion hLB, continuous_inclusion hLB⟩ :
        C(↥(S ∩ W), ↥(B ∩ W))).comp b).Nullhomotopic → b.Nullhomotopic)
    (c : ↥(S ∩ W) × ℝ → ↥W) (hc : IsOpenEmbedding c)
    (hzero : ∀ s : ↥(S ∩ W), (c (s, 0) : E3) = (s : E3))
    (gamma : C(AddCircle (1 : ℝ), ↥(S ∩ W)))
    (hnull : ((⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
      C(↥(S ∩ W), ↥W)).comp gamma).Nullhomotopic) :
    gamma.Nullhomotopic := by
  classical
  have hcAvoid (s : ↥(S ∩ W)) (t : ℝ) (ht : t ≠ 0) :
      (c (s, t) : E3) ∉ S := by
    intro hs
    let q : ↥(S ∩ W) := ⟨(c (s, t) : E3), hs, (c (s, t)).property⟩
    have heq : c (s, t) = c (q, 0) := Subtype.ext (hzero q).symm
    exact ht (congrArg Prod.snd (hc.injective heq))
  let wide : C(ℝ × AddCircle (1 : ℝ), E3) :=
    ⟨fun z => (c (gamma z.2, z.1) : E3),
      continuous_subtype_val.comp (hc.continuous.comp
        ((gamma.continuous.comp continuous_snd).prodMk continuous_fst))⟩
  let positive : Set E3 := wide '' (Ioc (0 : ℝ) 1 ×ˢ (univ : Set (AddCircle (1 : ℝ))))
  have hpositive : IsPreconnected positive :=
    (isPreconnected_Ioc.prod isPreconnected_univ).image wide wide.continuous.continuousOn
  have hposCover : positive ⊆ A ∪ B := by
    rintro y ⟨z, _, rfl⟩
    exact hcoverW (c (gamma z.2, z.1)).property
  have hposDisj : positive ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨z, hz, rfl⟩, hy⟩
    exact hcAvoid (gamma z.2) z.1 (ne_of_gt hz.1.1) (hmeet.subset hy)
  have hposMem (theta : AddCircle (1 : ℝ)) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      (c (gamma theta, t) : E3) ∈ positive :=
    ⟨(t, theta), ⟨⟨ht, ht1⟩, mem_univ _⟩, rfl⟩
  have finish (P Q : Set E3) (hP : IsClosed P) (hQ : IsClosed Q)
      (hcover : W ⊆ P ∪ Q) (hmeetPQ : P ∩ Q = S)
      (hLP : S ∩ W ⊆ P ∩ W) (hLQ : S ∩ W ⊆ Q ∩ W)
      (hinjP : ∀ b : C(AddCircle (1 : ℝ), ↥(S ∩ W)),
        ((⟨Set.inclusion hLP, continuous_inclusion hLP⟩ :
          C(↥(S ∩ W), ↥(P ∩ W))).comp b).Nullhomotopic → b.Nullhomotopic)
      (hinjQ : ∀ b : C(AddCircle (1 : ℝ), ↥(S ∩ W)),
        ((⟨Set.inclusion hLQ, continuous_inclusion hLQ⟩ :
          C(↥(S ∩ W), ↥(Q ∩ W))).comp b).Nullhomotopic → b.Nullhomotopic)
      (hposP : positive ⊆ P) : gamma.Nullhomotopic := by
    let gammaW : C(AddCircle (1 : ℝ), ↥W) :=
      (⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
        C(↥(S ∩ W), ↥W)).comp gamma
    let beta : C(AddCircle (1 : ℝ), ↥W) :=
      ⟨fun z => c (gamma z, 1),
        hc.continuous.comp (gamma.continuous.prodMk continuous_const)⟩
    let Hc : gammaW.Homotopy beta :=
      { toFun := fun z => c (gamma z.2, (z.1 : ℝ))
        continuous_toFun := hc.continuous.comp
          ((gamma.continuous.comp continuous_snd).prodMk
            (continuous_subtype_val.comp continuous_fst))
        map_zero_left := fun z => Subtype.ext (hzero (gamma z))
        map_one_left := fun _ => rfl }
    have hbetaP (z : AddCircle (1 : ℝ)) : (beta z : E3) ∈ P :=
      hposP (hposMem z 1 zero_lt_one le_rfl)
    have hbetaS (z : AddCircle (1 : ℝ)) : (beta z : E3) ∉ S :=
      hcAvoid (gamma z) 1 one_ne_zero
    have hbetaNull : beta.Nullhomotopic := by
      obtain ⟨p, ⟨H⟩⟩ := hnull
      exact ⟨p, ⟨Hc.symm.trans H⟩⟩
    have hbetaPNull := fill_null_loop_in_first_side hS hW hP hQ hcover hmeetPQ
      hLP hLQ hinjP hinjQ beta hbetaP hbetaS hbetaNull
    let betaP : C(AddCircle (1 : ℝ), ↥(P ∩ W)) :=
      ⟨fun z => ⟨(beta z : E3), hbetaP z, (beta z).property⟩,
        (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
    have hHcP (z : unitInterval × AddCircle (1 : ℝ)) : (Hc z : E3) ∈ P := by
      by_cases ht : (z.1 : ℝ) = 0
      · change (c (gamma z.2, (z.1 : ℝ)) : E3) ∈ P
        rw [ht, hzero]
        exact (hLP (gamma z.2).property).1
      · have htpos : 0 < (z.1 : ℝ) := by
          by_contra hnot
          exact ht (le_antisymm (le_of_not_gt hnot) (unitInterval.nonneg z.1))
        exact hposP (hposMem z.2 z.1 htpos (unitInterval.le_one z.1))
    let gammaP : C(AddCircle (1 : ℝ), ↥(P ∩ W)) :=
      (⟨Set.inclusion hLP, continuous_inclusion hLP⟩ :
        C(↥(S ∩ W), ↥(P ∩ W))).comp gamma
    let HP : gammaP.Homotopy betaP :=
      { toFun := fun z => ⟨(Hc z : E3), hHcP z, (Hc z).property⟩
        continuous_toFun := (continuous_subtype_val.comp Hc.continuous).subtype_mk _
        map_zero_left := fun z => Subtype.ext
          (congrArg (fun q : ↥W => (q : E3)) (Hc.apply_zero z))
        map_one_left := fun z => Subtype.ext
          (congrArg (fun q : ↥W => (q : E3)) (Hc.apply_one z)) }
    apply hinjP gamma
    obtain ⟨p, ⟨H⟩⟩ := hbetaPNull
    exact ⟨p, ⟨HP.trans H⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpositive A B hA hB
      hposCover hposDisj with hposA | hposB
  · exact finish A B hA hB hcoverW hmeet hLA hLB hinjA hinjB hposA
  · exact finish B A hB hA
      (fun y hy => (hcoverW hy).symm)
      ((inter_comm B A).trans hmeet) hLB hLA hinjB hinjA hposB

private abbrev defaultE3DecidableEq : DecidableEq E3 := inferInstance

private theorem boundaryComplex_space_decEq
    (d d' : DecidableEq E3)
    (A : Geometry.SimplicialComplex ℝ E3) :
    (@boundaryComplex E3 _ _ d 3 A).space =
      (@boundaryComplex E3 _ _ d' 3 A).space := by
  cases Subsingleton.elim d d'
  rfl

private theorem disk_from_side_null_loop
    (d : DecidableEq E3)
    {S L U : Set E3} (hU : IsOpen U) (hL : L = S ∩ U)
    (A : Geometry.SimplicialComplex ℝ E3) [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hor : IsOrientable 3 A)
    (hboundaryD : (@boundaryComplex E3 _ _ d 3 A).space ∩ U = L)
    (hLA : L ⊆ A.space ∩ U)
    (beta : C(AddCircle (1 : ℝ), ↥L)) (hbeta : ¬ beta.Nullhomotopic)
    (hbetaNull : ((⟨Set.inclusion hLA, continuous_inclusion hLA⟩ :
      C(↥L, ↥(A.space ∩ U))).comp beta).Nullhomotopic) :
    ∃ (Delta : Set E3) (r : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Delta ∧ Delta ⊆ U ∧
      Delta ∩ S = r '' stdSimplexBoundary 2 ∧
      IsPLSphere 1 (r '' stdSimplexBoundary 2) ∧
      ∃ hJ : r '' stdSimplexBoundary 2 ⊆ L,
        ¬ (⟨Set.inclusion hJ, continuous_inclusion hJ⟩ :
          C(↥(r '' stdSimplexBoundary 2), ↥L)).Nullhomotopic := by
  classical
  letI : DecidableEq E3 := defaultE3DecidableEq
  have hB : (@boundaryComplex E3 _ _ d 3 A).space =
      (boundaryComplex 3 A).space := boundaryComplex_space_decEq _ _ A
  have hboundary : (boundaryComplex 3 A).space ∩ U = L := by
    rw [← hB]
    exact hboundaryD
  let toBoundary : C(↥L, ↥((boundaryComplex 3 A).space ∩ U)) :=
    ⟨Set.inclusion hboundary.symm.subset, continuous_inclusion _⟩
  let fromBoundary : C(↥((boundaryComplex 3 A).space ∩ U), ↥L) :=
    ⟨Set.inclusion hboundary.subset, continuous_inclusion _⟩
  let betaA := toBoundary.comp beta
  have hbetaA : ¬ betaA.Nullhomotopic := by
    intro hn
    have heq : fromBoundary.comp betaA = beta := by
      apply ContinuousMap.ext
      intro theta
      rfl
    exact hbeta (heq ▸ hn.comp_right fromBoundary)
  have hbetaANull : ((⟨fun z => ⟨(z : E3),
        boundaryComplex_space_subset 3 A z.property.1, z.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩ :
        C(↥((boundaryComplex 3 A).space ∩ U), ↥(A.space ∩ U))).comp betaA).Nullhomotopic := by
    have heq : (⟨fun z => ⟨(z : E3),
          boundaryComplex_space_subset 3 A z.property.1, z.property.2⟩,
        continuous_subtype_val.subtype_mk _⟩ :
          C(↥((boundaryComplex 3 A).space ∩ U), ↥(A.space ∩ U))).comp betaA =
        (⟨Set.inclusion hLA, continuous_inclusion hLA⟩ : C(↥L, ↥(A.space ∩ U))).comp beta := by
      apply ContinuousMap.ext
      intro theta
      rfl
    exact heq.symm ▸ hbetaNull
  obtain ⟨Delta, r, hr, hDelta, htrace, hcircle, hJBoundary, hJnon⟩ :=
    BingOpenBoundaryLoopDisk.exists_proper_pl_disk_in_open_boundary
      A hA hor U hU betaA hbetaANull hbetaA
  have hJ : r '' stdSimplexBoundary 2 ⊆ L := hJBoundary.trans hboundary.subset
  have htraceS : Delta ∩ S = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨hyD, hyS⟩
      have hyL : y ∈ L := hL.symm.subset ⟨hyS, (hDelta hyD).2⟩
      exact htrace.subset ⟨hyD, (hboundary.symm.subset hyL).1⟩
    · intro y hy
      exact ⟨(htrace.symm.subset hy).1, (hL.subset (hJ hy)).1⟩
  refine ⟨Delta, r, hr, hDelta.trans inter_subset_right, htraceS, hcircle, hJ, ?_⟩
  intro hn
  have heq : toBoundary.comp (⟨Set.inclusion hJ, continuous_inclusion hJ⟩ :
      C(↥(r '' stdSimplexBoundary 2), ↥L)) =
      (⟨Set.inclusion hJBoundary, continuous_inclusion hJBoundary⟩ :
        C(↥(r '' stdSimplexBoundary 2), ↥((boundaryComplex 3 A).space ∩ U))) := by
    apply ContinuousMap.ext
    intro z
    rfl
  exact hJnon (heq ▸ hn.comp_right toBoundary)

/-- An essential loop on the whole intersection of a PL sphere and an
arbitrary open set, null in that open set, produces an actual proper PL
compression disk detected in that same whole intersection. The intersection
may have any number of components. The compact containing ball, open collar,
finite general-position circle family, nested elimination, and both side
fillings are constructed internally from the stated geometric input. -/
theorem exists_proper_pl_disk_of_open_sphere_loop
    {S U : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) (hU : IsOpen U)
    (gamma : C(AddCircle (1 : ℝ), ↥(S ∩ U)))
    (hnull : ((⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
      C(↥(S ∩ U), ↥U)).comp gamma).Nullhomotopic)
    (hessential : ¬ gamma.Nullhomotopic) :
    ∃ (Delta : Set (EuclideanSpace ℝ (Fin 3)))
      (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Delta ∧ Delta ⊆ U ∧
      Delta ∩ S = r '' stdSimplexBoundary 2 ∧
      IsPLSphere 1 (r '' stdSimplexBoundary 2) ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ S ∩ U,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(↥(r '' stdSimplexBoundary 2), ↥(S ∩ U))).Nullhomotopic := by
  classical
  letI : DecidableEq E3 := Classical.decEq E3
  let L : Set E3 := S ∩ U
  obtain ⟨point, ⟨H⟩⟩ := hnull
  let C : Set E3 := range fun z : unitInterval × AddCircle (1 : ℝ) => (H z : E3)
  have hC : IsCompact C := isCompact_range (continuous_subtype_val.comp H.continuous)
  have hCU : C ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact (H z).property
  have hgammaC (theta : AddCircle (1 : ℝ)) : (gamma theta : E3) ∈ C :=
    ⟨(0, theta), congrArg (fun z : ↥U => (z : E3)) (H.apply_zero theta)⟩
  have hpointC : (point : E3) ∈ C :=
    ⟨(1, 0), congrArg (fun z : ↥U => (z : E3)) (H.apply_one 0)⟩
  obtain ⟨T, hT, hTcard, hTC⟩ := exists_affineIndependent_openSimplex_superset 3 (by simp)
    (hS.isPolyhedron.isCompact.union hC).isBounded
  let K := simplexComplex T hT
  letI : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; decide)
  have hKspace : K.space = convexHull ℝ (T : Set E3) := simplexComplex_space T hT hTne
  have hKball : IsPLBall 3 K.space := by
    rw [hKspace]
    exact isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hK : IsCombinatorialManifoldWithBoundary 3 K := hKball.isCombinatorialManifoldWithBoundary
  have hKint : interior K.space = openSimplex T := by
    rw [hKspace]
    exact interior_convexHull_eq_openSimplex hT (by simpa using hTcard)
  have hSint : S ⊆ interior K.space := fun y hy => hKint.symm.subset (hTC (Or.inl hy))
  have hCint : C ⊆ interior K.space := fun y hy => hKint.symm.subset (hTC (Or.inr hy))

  let W : Set E3 := U ∩ interior K.space
  have hWopen : IsOpen W := hU.inter isOpen_interior
  have hWsub : W ⊆ U ∩ interior K.space := subset_rfl
  have hLW : L ⊆ W := fun y hy => ⟨hy.2, hSint hy.1⟩
  have hCW : C ⊆ W := fun y hy => ⟨hCU hy, hCint hy⟩
  have hL : L = S ∩ W := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨hy.1, hLW hy⟩
    · rintro y ⟨hyS, hyW⟩
      exact ⟨hyS, (hWsub hyW).1⟩
  have hnullW : ((⟨Set.inclusion hLW, continuous_inclusion hLW⟩ :
      C(↥L, ↥W)).comp gamma).Nullhomotopic := by
    refine ⟨⟨(point : E3), hCW hpointC⟩, ⟨{
      toFun := fun z => ⟨(H z : E3), hCW ⟨z, rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩⟩
    · intro theta
      apply Subtype.ext
      exact congrArg (fun z : ↥U => (z : E3)) (H.apply_zero theta)
    · intro theta
      apply Subtype.ext
      exact congrArg (fun z : ↥U => (z : E3)) (H.apply_one theta)
  obtain ⟨F, hFfin, hFS⟩ := hS.isPolyhedron.exists_simplicialComplex
  letI : Finite F.faces := hFfin.to_subtype
  have hFsphere : IsPLSphere 2 F.space := hFS.symm ▸ hS
  have hF : IsCombinatorialManifold 2 F := hFsphere.isCombinatorialManifold
  have hFint : F.space ⊆ K.space \ (boundaryComplex 3 K).space := by
    intro y hy
    have hyint := hSint (hFS.subset hy)
    refine ⟨interior_subset hyint, ?_⟩
    intro hybd
    have hyfront := (frontier_space_eq_boundaryComplex_space hK).symm.subset hybd
    exact hyfront.2 hyint
  obtain ⟨A, B, hAfin, hBfin, hA, hB, _, _, hAo, hBo, hcover, hmeet, hAbd, hBbd, _, _⟩ :=
    hK.exists_manifold_pair_of_surface_interior hF (by simp) hFint
      hKball.isConnected.isPreconnected hFsphere.isConnected
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  have hmeetS : A.space ∩ B.space = S := hmeet.trans hFS
  have hAbdS : S ⊆ (boundaryComplex 3 A).space := by
    rw [hAbd, hFS]
    exact subset_union_left
  have hBbdS : S ⊆ (boundaryComplex 3 B).space := by
    rw [hBbd, hFS]
    exact subset_union_left
  have hAwindow : (boundaryComplex 3 A).space ∩ W = L := by
    rw [hAbd, hFS, hL]
    ext y
    constructor
    · rintro ⟨hyS | ⟨_, hyBd⟩, hyW⟩
      · exact ⟨hyS, hyW⟩
      · exact False.elim (((frontier_space_eq_boundaryComplex_space hK).symm.subset hyBd).2
          (hWsub hyW).2)
    · rintro ⟨hyS, hyW⟩
      exact ⟨Or.inl hyS, hyW⟩
  have hBwindow : (boundaryComplex 3 B).space ∩ W = L := by
    rw [hBbd, hFS, hL]
    ext y
    constructor
    · rintro ⟨hyS | ⟨_, hyBd⟩, hyW⟩
      · exact ⟨hyS, hyW⟩
      · exact False.elim (((frontier_space_eq_boundaryComplex_space hK).symm.subset hyBd).2
          (hWsub hyW).2)
    · rintro ⟨hyS, hyW⟩
      exact ⟨Or.inl hyS, hyW⟩

  have hWcover : W ⊆ A.space ∪ B.space :=
    fun y hy => hcover.symm.subset (interior_subset (hWsub hy).2)
  have hLA : S ∩ W ⊆ A.space ∩ W := fun y hy =>
    ⟨(hmeetS.symm.subset hy.1).1, hy.2⟩
  have hLB : S ∩ W ⊆ B.space ∩ W := fun y hy =>
    ⟨(hmeetS.symm.subset hy.1).2, hy.2⟩
  by_contra hnoDisk
  have injection (R : Geometry.SimplicialComplex ℝ E3) [Finite R.faces]
      (hR : IsCombinatorialManifoldWithBoundary 3 R) (hor : IsOrientable 3 R)
      (hRwindow : (boundaryComplex 3 R).space ∩ W = S ∩ W)
      (hLR : S ∩ W ⊆ R.space ∩ W) :
      ∀ b : C(AddCircle (1 : ℝ), ↥(S ∩ W)),
        ((⟨Set.inclusion hLR, continuous_inclusion hLR⟩ :
          C(↥(S ∩ W), ↥(R.space ∩ W))).comp b).Nullhomotopic → b.Nullhomotopic := by
    intro b hbNull
    by_contra hb
    obtain ⟨Delta, r, hr, hDW, hDS, hJcircle, hJ, hJnon⟩ :=
      disk_from_side_null_loop (Classical.decEq E3)
        hWopen rfl R hR hor hRwindow hLR b hb hbNull
    have hJOriginal : r '' stdSimplexBoundary 2 ⊆ L := hJ.trans hL.symm.subset
    have hJOriginalNon :
        ¬ (⟨Set.inclusion hJOriginal, continuous_inclusion hJOriginal⟩ :
          C(↥(r '' stdSimplexBoundary 2), ↥L)).Nullhomotopic := by
      intro hn
      let up : C(↥L, ↥(S ∩ W)) :=
        ⟨Set.inclusion hL.subset, continuous_inclusion hL.subset⟩
      have heq : up.comp
          (⟨Set.inclusion hJOriginal, continuous_inclusion hJOriginal⟩ :
            C(↥(r '' stdSimplexBoundary 2), ↥L)) =
          (⟨Set.inclusion hJ, continuous_inclusion hJ⟩ :
            C(↥(r '' stdSimplexBoundary 2), ↥(S ∩ W))) := by
        apply ContinuousMap.ext
        intro z
        rfl
      exact hJnon (heq ▸ hn.comp_right up)
    apply hnoDisk
    exact ⟨Delta, r, hr, hDW.trans (hWsub.trans inter_subset_left),
      hDS, hJcircle, hJOriginal, hJOriginalNon⟩
  have hIA := injection A hA hAo (hAwindow.trans hL) hLA
  have hIB := injection B hB hBo (hBwindow.trans hL) hLB
  obtain ⟨c0⟩ := hS.isBicollared
  obtain ⟨rho, hrho, hzero, _⟩ :=
    BingOpenBicollarRestriction.exists_open_bicollar_on_intersection
      S W hWopen c0.toFun c0.isOpenEmbedding_toFun c0.zero_eq
  let up : C(↥L, ↥(S ∩ W)) :=
    ⟨Set.inclusion hL.subset, continuous_inclusion hL.subset⟩
  let down : C(↥(S ∩ W), ↥L) :=
    ⟨Set.inclusion hL.symm.subset, continuous_inclusion hL.symm.subset⟩
  let gammaW : C(AddCircle (1 : ℝ), ↥(S ∩ W)) := up.comp gamma
  have hgammaWNull : ((⟨Set.inclusion inter_subset_right,
      continuous_inclusion inter_subset_right⟩ :
        C(↥(S ∩ W), ↥W)).comp gammaW).Nullhomotopic := by
    have heq : (⟨Set.inclusion inter_subset_right,
        continuous_inclusion inter_subset_right⟩ :
          C(↥(S ∩ W), ↥W)).comp gammaW =
        (⟨Set.inclusion hLW, continuous_inclusion hLW⟩ : C(↥L, ↥W)).comp gamma := by
      apply ContinuousMap.ext
      intro z
      rfl
    rw [heq]
    exact hnullW
  have hgamma := nullity_of_collar_and_both_side_injections hS hWopen
    (isPolyhedron_space A).isClosed (isPolyhedron_space B).isClosed
    hWcover hmeetS hLA hLB hIA hIB rho hrho hzero gammaW hgammaWNull
  have heq : down.comp gammaW = gamma := by
    apply ContinuousMap.ext
    intro z
    rfl
  exact hessential (heq ▸ hgamma.comp_right down)

end RauzyN4.BingDisconnectedOpenSphereCompression
