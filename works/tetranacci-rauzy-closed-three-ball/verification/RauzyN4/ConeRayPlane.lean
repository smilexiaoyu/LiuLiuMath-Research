import RauzyN4.ArcCrossingSides

/-!
Actual conical neighbourhood and affine seam germs.  A nonvertex point
of the finite link arc lies inside an actual edge; every positive
interior point of its cone ray lies inside an actual triangular face.
The affine plane and its nonzero height functional are constructed from
that same face.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ConeRayPlane

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

theorem cone_inter_cone {p : E} {S A B : Set E}
    (hrad : IsRadiallyInjective p S) (hAS : A ⊆ S) (hBS : B ⊆ S) :
    coneSet p A ∩ coneSet p B = coneSet p (A ∩ B) := by
  apply Subset.antisymm
  · rintro z ⟨hzA, hzB⟩
    rcases mem_coneSet_iff.mp hzA with hzp | ⟨a, ha, s, hs, hs1, hza⟩
    · rw [hzp]
      exact apex_mem_coneSet p (A ∩ B)
    rcases mem_coneSet_iff.mp hzB with hzp | ⟨b, hb, t, ht, ht1, hzb⟩
    · rw [hzp]
      exact apex_mem_coneSet p (A ∩ B)
    have hab : a = b := hrad.eq_of_add_smul_eq (hAS ha) (hBS hb) hs ht
      (hza.symm.trans hzb)
    exact mem_coneSet_iff.mpr (Or.inr ⟨a, ⟨ha, hab.symm ▸ hb⟩, s, hs, hs1, hza⟩)
  · intro z hz
    exact ⟨coneSet_mono p inter_subset_left hz, coneSet_mono p inter_subset_right hz⟩

theorem cone_union {p : E} {A B : Set E} :
    coneSet p (A ∪ B) = coneSet p A ∪ coneSet p B := by
  apply Subset.antisymm
  · intro z hz
    rcases mem_coneSet_iff.mp hz with hzp | ⟨a, ha, s, hs, hs1, hza⟩
    · rw [hzp]
      exact Or.inl (apex_mem_coneSet p A)
    rcases ha with ha | ha
    · exact Or.inl (mem_coneSet_iff.mpr (Or.inr ⟨a, ha, s, hs, hs1, hza⟩))
    · exact Or.inr (mem_coneSet_iff.mpr (Or.inr ⟨a, ha, s, hs, hs1, hza⟩))
  · exact union_subset (coneSet_mono p subset_union_left) (coneSet_mono p subset_union_right)

/-- The inner ray over an actual interior link point is in the ambient
interior of the same cone ball. -/
theorem inner_ray_mem_nhds
    (hdim : Module.finrank ℝ E = 3)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] {p c : E}
    (hp : IsConeBase p L) (hL : IsPLBall 2 L.space)
    (hc : c ∈ L.space) (hcBd : c ∉ (boundaryComplex 2 L).space)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    coneSet p L.space ∈ 𝓝 (p + t • (c - p)) := by
  let C := coneComplex hp
  letI : Finite C.faces := (coneComplex_faces_finite hp (Set.toFinite L.faces)).to_subtype
  have hC : IsPLBall 3 C.space := hp.isPLBall_of_isPLBall hL
  have hsp : C.space = coneSet p L.space := coneComplex_space_eq_coneSet hp
  have hzC : p + t • (c - p) ∈ C.space := by
    rw [hsp]
    exact mem_coneSet_iff.mpr (Or.inr ⟨c, hc, t, ht.1, ht.2.le, rfl⟩)
  have hcp : c ≠ p := fun heq => hp.notMem_space (heq ▸ hc)
  have hzL : p + t • (c - p) ∉ L.space := by
    intro hz
    have heq : p + t • (c - p) = c := hp.radial c hc _ hz t ht.1 rfl
    have hscalar : t • (c - p) = c - p := by
      simpa only [add_sub_cancel_left] using congrArg (fun w : E => w - p) heq
    have hzero : (t - 1) • (c - p) = 0 := by
      rw [sub_smul, one_smul, hscalar, sub_self]
    have ht1 : t = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right
      (sub_ne_zero.mpr hcp))
    exact ht.2.ne ht1
  have hzSide : p + t • (c - p) ∉ coneSet p (boundaryComplex 2 L).space := by
    intro hz
    exact hcBd ((ArcCrossingSides.radial_mem_cone_iff hp.radial hp.notMem_space
      (boundaryComplex_space_subset 2 L) hc ht.1 ht.2.le).mp hz)
  rw [← hsp, ← mem_interior_iff_mem_nhds]
  apply (mem_interior_iff_notMem_frontier hzC).mpr
  rw [frontier_coneComplex (n := 1) hdim hp hL, coneComplex_space_eq_coneSet]
  exact fun h => h.elim hzL hzSide

/-- The original link triangulation supplies the seam plane; no tangent
plane or local flatness witness is an external input. -/
theorem exists_affine_seam_germ
    (hdim : Module.finrank ℝ E = 3)
    {F : Geometry.SimplicialComplex ℝ E} [Finite F.faces] {p c : E}
    (hp : IsConeBase p F) (hF : IsPLBall 1 F.space)
    (hc : c ∈ F.space) (hcvert : c ∉ F.vertices)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ℓ (c - p) = 0 ∧
      ∀ᶠ w in 𝓝 (p + t • (c - p)),
        w ∈ coneSet p F.space ↔ ℓ w = ℓ (p + t • (c - p)) := by
  let C := coneComplex hp
  letI : Finite C.faces := (coneComplex_faces_finite hp (Set.toFinite F.faces)).to_subtype
  have hCm : IsCombinatorialManifoldWithBoundary 2 C :=
    (hp.isPLBall_of_isPLBall hF).isCombinatorialManifoldWithBoundary
  have hFm : IsCombinatorialManifoldWithBoundary 1 F := hF.isCombinatorialManifoldWithBoundary
  obtain ⟨s, hs, hcs⟩ := exists_face_mem_openSimplex F hc
  have hscard : s.card = 2 := by
    have hle := hFm.card_le F hs
    have hpos : 0 < s.card := Finset.card_pos.mpr (F.nonempty_of_mem_faces hs)
    have hne : s.card ≠ 1 := by
      intro h1
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hca : c = a := by
        have hcH := openSimplex_subset_convexHull ({a} : Finset E) hcs
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hcH
      exact hcvert (hca.symm ▸ hs)
    omega
  have hpnot : p ∉ s := hp.notMem_face hs
  have hface : insert p s ∈ C.faces := Or.inr (Or.inr ⟨s, hs, rfl⟩)
  have hcard : (insert p s).card = 3 := by rw [Finset.card_insert_of_notMem hpnot, hscard]
  let z := p + t • (c - p)
  have hzseg : z ∈ openSegment ℝ c p := by
    refine ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, by ring, ?_⟩
    dsimp only [z]
    module
  have hzerase : c ∈ openSimplex ((insert p s).erase p) := by
    rwa [Finset.erase_insert hpnot]
  have hzopen : z ∈ openSimplex (insert p s) :=
    openSegment_subset_openSimplex_of_mem_openSimplex_erase (C.indep hface)
      (Finset.mem_insert_self p s) hzerase hzseg
  let S := vectorSpan ℝ ((insert p s : Finset E) : Set E)
  have hSdim : Module.finrank ℝ S = 2 := by
    have h := (C.indep hface).finrank_vectorSpan
      (show Fintype.card (insert p s : Finset E) = 2 + 1 by simpa only [Fintype.card_coe] using hcard)
    have hrange : range ((↑) : ↥(insert p s : Finset E) → E) =
        ((insert p s : Finset E) : Set E) := Subtype.range_coe
    change Module.finrank ℝ (vectorSpan ℝ (range ((↑) : ↥(insert p s : Finset E) → E))) = 2 at h
    rwa [hrange] at h
  have hSnot : S ≠ ⊤ := by
    intro heq
    rw [heq, finrank_top, hdim] at hSdim
    norm_num at hSdim
  obtain ⟨l, hl, hSker⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hSnot)
  have hkerdim : Module.finrank ℝ (LinearMap.ker l) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    rw [hdim] at h
    omega
  have hS : S = LinearMap.ker l := Submodule.eq_of_le_of_finrank_eq hSker
    (hSdim.trans hkerdim.symm)
  let ℓ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
  have hℓ : ℓ ≠ 0 := by
    intro h0
    apply hl
    exact congrArg ContinuousLinearMap.toLinearMap h0
  have haxis : c - p ∈ S := by
    have hcH : c ∈ convexHull ℝ ((insert p s : Finset E) : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p s))
        (openSimplex_subset_convexHull s hcs)
    have hpH : p ∈ affineSpan ℝ ((insert p s : Finset E) : Set E) :=
      subset_affineSpan ℝ _ (Finset.mem_insert_self p s)
    have h := AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hcH) hpH
    simpa only [direction_affineSpan, vsub_eq_sub] using h
  refine ⟨ℓ, hℓ, hSker haxis, ?_⟩
  have hmax : ∀ u ∈ C.faces, insert p s ⊆ u → u.card ≤ (insert p s).card := by
    intro u hu _
    rw [hcard]
    exact hCm.card_le C hu
  have hgerm := eventually_mem_space_iff_sub_mem_vectorSpan C hface hmax hzopen
  rw [coneComplex_space_eq_coneSet] at hgerm
  filter_upwards [hgerm] with w hw
  change w ∈ coneSet p F.space ↔ l w = l z
  rw [← sub_eq_zero, ← map_sub]
  exact hw.trans (show w - z ∈ S ↔ l (w - z) = 0 from by
    rw [hS, LinearMap.mem_ker])

end RauzyN4.ConeRayPlane
