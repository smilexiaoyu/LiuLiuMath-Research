import RauzyN4.FoldCrossingStability
import RauzyN4.BallRelativeAmbientTransversality

/-!
The protected-frontier gap in relative ambient general position is paid
by the actual opposite-fold germs of the two repaired endpoint rays.
Small convex polyhedral protecting neighbourhoods and a common positive
Lipschitz bound are chosen internally.  Their transition sets are finite
because a ray starting in a convex set's interior meets its frontier at
most once.  Thus all non-boundary intersection points are genuine PL
crossings after the actual ambient move.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoEndpointProtectedTransversality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Actual local affine data of the finite conical repair, rather than
a crossing or perturbation conclusion supplied as an assumption. -/
def HasFoldGerm (S T : Set E3) (x : E3) : Prop :=
  ∃ (ℓ : E3 →L[ℝ] ℝ) (w u v : E3),
    w ≠ 0 ∧ ℓ w = 0 ∧ 0 < ℓ u ∧ ℓ v < 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ S ↔ y - x ∈ FoldCrossingStability.foldCarrier w u v) ∧
    ∀ᶠ y in 𝓝 x, y ∈ T ↔ ℓ y = ℓ x

theorem HasFoldGerm.exists_stability {S T : Set E3} {x : E3}
    (h : HasFoldGerm S T x) :
    ∃ η : ℝ, 0 < η ∧ ∀ (f : E3 → E3) (k : NNReal),
      IsPLHomeomorphOn f univ univ → LipschitzWith k (fun y => f y - y) →
      (k : ℝ) < η → f x = x → HasPLCrossingAt (f '' S) T x := by
  obtain ⟨ℓ, w, u, v, hw, hwℓ, hu, hv, hS, hT⟩ := h
  exact FoldCrossingStability.exists_stability_of_fold_germ
    (by simp) ℓ hw hwℓ hu hv hS hT

theorem HasFoldGerm.crossing {S T : Set E3} {x : E3}
    (h : HasFoldGerm S T x) : HasPLCrossingAt S T x := by
  obtain ⟨η, hη, hs⟩ := h.exists_stability
  have hzero : LipschitzWith 0 (fun y : E3 => id y - y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simp only [id_eq, sub_self, dist_self, NNReal.coe_zero, zero_mul, le_refl]
  simpa only [image_id] using hs id 0 isPLHomeomorphOn_id_univ hzero hη rfl

/-- Injectivity and pointwise fixation give an exact inverse-image
statement even on the frontier of the protecting set. -/
theorem mem_image_iff_of_fixed {f : E3 → E3}
    (hf : IsPLHomeomorphOn f univ univ) {Q S : Set E3}
    (hfix : EqOn f id Q) {x : E3} (hx : x ∈ Q) :
    x ∈ f '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have he : y = x := hf.bijOn.injOn (mem_univ _) (mem_univ _)
      (hyx.trans (hfix hx).symm)
    exact he ▸ hy
  · intro hxS
    exact ⟨x, hxS, hfix hx⟩

theorem intersection_germ_of_fixed {f : E3 → E3}
    (hf : IsPLHomeomorphOn f univ univ) {Q S T : Set E3}
    (hfix : EqOn f id Q) {x : E3} (hx : x ∈ interior Q) :
    ∀ᶠ y in 𝓝 x, y ∈ (f '' S) ∩ T ↔ y ∈ S ∩ T := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  exact and_congr (mem_image_iff_of_fixed hf hfix (interior_subset hy)) Iff.rfl

/-- A compact convex protecting neighbourhood has at most one exit on
each segment starting at an interior point. -/
theorem finite_segment_inter_frontier {Q : Set E3}
    (hQ : IsClosed Q) (hconv : Convex ℝ Q) {x c : E3}
    (hx : x ∈ interior Q) : (segment ℝ x c ∩ frontier Q).Finite := by
  have hinside {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
      (ht : AffineMap.lineMap (k := ℝ) x c t ∈ frontier Q) :
      AffineMap.lineMap (k := ℝ) x c s ∈ interior Q := by
    have htpos : 0 < t := lt_of_le_of_lt hs hst
    have hr0 : 0 ≤ s / t := div_nonneg hs htpos.le
    have hr1 : s / t < 1 := (div_lt_one htpos).mpr hst
    have hmem := hconv.combo_interior_self_mem_interior hx
      (hQ.frontier_subset ht) (sub_pos.mpr hr1) hr0 (by ring : 1 - s / t + s / t = 1)
    have he : AffineMap.lineMap (k := ℝ) x
        (AffineMap.lineMap (k := ℝ) x c t) (s / t) =
        AffineMap.lineMap (k := ℝ) x c s := by
      rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ htpos.ne']
    rw [← he, AffineMap.lineMap_apply_module]
    exact hmem
  have hsub : (segment ℝ x c ∩ frontier Q).Subsingleton := by
    rintro y ⟨hyS, hyF⟩ z ⟨hzS, hzF⟩
    obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ x c).subset hyS
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ x c).subset hzS
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact (hyF.2 (hinside hs.1 hst hzF)).elim
    · rfl
    · exact (hzF.2 (hinside ht.1 hts hyF)).elim
  exact hsub.finite

/-- The arbitrary Lipschitz budget retained by the paid general-position
theorem is chosen from the finite actual transition set.  Inside the
protecting set an actual germ is fixed; on its frontier stability applies. -/
theorem exists_actual_relative_crossing_of_finite_frontier
    {P Q : Set E3} (hP : IsPLBall 3 P) (hQ : IsPolyhedron Q)
    (K L : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L) (hKP : K.space ⊆ P)
    (hfinite : (((K.space ∩ L.space) ∩ frontier Q) \ frontier P).Finite)
    (hmodel : ∀ x ∈ K.space ∩ L.space, x ∈ Q → x ∉ frontier P →
      HasFoldGerm K.space L.space x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E3 → E3,
      IsPLHomeomorphOn h univ univ ∧ IsPLHomeomorphOn h P P ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id (frontier P ∪ Q) ∧
      h '' K.space ⊆ P ∧ IsPLHomeomorphOn h K.space (h '' K.space) ∧
      IsPolyhedron ((h '' K.space) ∩ L.space) ∧
      (h '' K.space) ∩ frontier P = K.space ∩ frontier P ∧
      ∀ x ∈ (h '' K.space) ∩ L.space, x ∉ frontier P →
        HasPLCrossingAt (h '' K.space) L.space x := by
  classical
  let F : Set E3 := ((K.space ∩ L.space) ∩ frontier Q) \ frontier P
  letI : Fintype F := hfinite.fintype
  have hex : ∀ x : F, ∃ η : ℝ, 0 < η ∧ ∀ (f : E3 → E3) (k : NNReal),
      IsPLHomeomorphOn f univ univ → LipschitzWith k (fun y => f y - y) →
      (k : ℝ) < η → f x = x → HasPLCrossingAt (f '' K.space) L.space x := by
    intro x
    exact (hmodel x x.2.1.1 (hQ.isClosed.frontier_subset x.2.1.2) x.2.2).exists_stability
  choose η hη hstable using hex
  obtain ⟨δ, hδ, hδη⟩ := Finset.exists_pos_forall_le_of_pos Finset.univ η
    (fun x _ => hη x)
  have hprotected : IsPolyhedron (frontier P ∪ Q) :=
    hP.isPLSphere_frontier.isPolyhedron.union hQ
  obtain ⟨h, k, hLip, hk, -, hh, hclose, -, hfix, hcross⟩ :=
    exists_small_homeomorph_generalPosition_off_polyhedron_with_lipschitz_displacement
      K L hK hL (by simp) hprotected isOpen_univ
      (subset_univ _) (subset_univ _) hε hδ
  have hfixB : EqOn h id (frontier P) := fun x hx => hfix (Or.inl hx)
  have hfixQ : EqOn h id Q := fun x hx => hfix (Or.inr hx)
  have hsame : h '' P = P :=
    BallRelativeAmbientTransversality.image_eq_of_fixed_frontier hP hh hfixB
  have hhP : IsPLHomeomorphOn h P P := by
    have h := hh.restrict hP.isPolyhedron (subset_univ P)
    rwa [hsame] at h
  have hhK : IsPLHomeomorphOn h K.space (h '' K.space) :=
    hh.restrict (isPolyhedron_space K) (subset_univ _)
  have htrace : (h '' K.space) ∩ frontier P = K.space ∩ frontier P := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      exact ⟨(mem_image_iff_of_fixed hh hfixB hxb).mp hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨(mem_image_iff_of_fixed hh hfixB hxb).mpr hx, hxb⟩
  refine ⟨h, hh, hhP, hclose, hfix, ?_, hhK, ?_, htrace, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hhP.bijOn.mapsTo (hKP hx)
  · exact ((isPolyhedron_space K).image_of_isPiecewiseAffineOn
      hhK.isPiecewiseAffineOn hhK.bijOn.injOn).inter (isPolyhedron_space L)
  · intro x hx hxb
    by_cases hxQ : x ∈ Q
    · have hxOld : x ∈ K.space ∩ L.space :=
        ⟨(mem_image_iff_of_fixed hh hfixQ hxQ).mp hx.1, hx.2⟩
      by_cases hxInt : x ∈ interior Q
      · have hg : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y ∈ h '' K.space := by
          filter_upwards [isOpen_interior.mem_nhds hxInt] with y hy
          exact (mem_image_iff_of_fixed hh hfixQ (interior_subset hy)).symm
        exact (hmodel x hxOld hxQ hxb).crossing.congr hg
          (Filter.Eventually.of_forall fun _ => Iff.rfl)
      · let xf : F := ⟨x, ⟨⟨hxOld, ⟨subset_closure hxQ, hxInt⟩⟩, hxb⟩⟩
        exact hstable xf h k hh hLip (hk.trans_le (hδη xf (Finset.mem_univ _))) (hfixQ hxQ)
    · exact hcross x hx (fun he => he.elim hxb hxQ)

/-- From the actual endpoint rays of a repaired disk, this constructs
the protected sets, finite transition set, perturbation bound, and final
ambient move.  Both endpoint segment germs and the whole ball frontier
remain fixed, and every other intersection is an actual PL crossing. -/
theorem exists_actual_two_endpoint_crossing
    {P : Set E3} (hP : IsPLBall 3 P)
    (K L : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L) (hKP : K.space ⊆ P)
    {x y c d : E3} (hxc : x ≠ c) (hyd : y ≠ d)
    (hxB : x ∈ frontier P) (hyB : y ∈ frontier P)
    (hxg : ∀ᶠ z in 𝓝 x, z ∈ K.space ∩ L.space ↔ z ∈ segment ℝ x c)
    (hyg : ∀ᶠ z in 𝓝 y, z ∈ K.space ∩ L.space ↔ z ∈ segment ℝ y d)
    (hxmodel : ∀ z ∈ segment ℝ x c, z ≠ x → z ≠ c → HasFoldGerm K.space L.space z)
    (hymodel : ∀ z ∈ segment ℝ y d, z ≠ y → z ≠ d → HasFoldGerm K.space L.space z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E3 → E3,
      IsPLHomeomorphOn h univ univ ∧ IsPLHomeomorphOn h P P ∧
      (∀ z, dist (h z) z < ε) ∧ EqOn h id (frontier P) ∧
      h '' K.space ⊆ P ∧ IsPLHomeomorphOn h K.space (h '' K.space) ∧
      IsPolyhedron ((h '' K.space) ∩ L.space) ∧
      (h '' K.space) ∩ frontier P = K.space ∩ frontier P ∧
      (∀ᶠ z in 𝓝 x, z ∈ (h '' K.space) ∩ L.space ↔ z ∈ segment ℝ x c) ∧
      (∀ᶠ z in 𝓝 y, z ∈ (h '' K.space) ∩ L.space ↔ z ∈ segment ℝ y d) ∧
      ∀ z ∈ (h '' K.space) ∩ L.space, z ∉ frontier P →
        HasPLCrossingAt (h '' K.space) L.space z := by
  have hNx : {z | (z ∈ K.space ∩ L.space ↔ z ∈ segment ℝ x c) ∧ z ≠ c} ∈ 𝓝 x :=
    hxg.and (isClosed_singleton.isOpen_compl.mem_nhds hxc)
  have hNy : {z | (z ∈ K.space ∩ L.space ↔ z ∈ segment ℝ y d) ∧ z ≠ d} ∈ 𝓝 y :=
    hyg.and (isClosed_singleton.isOpen_compl.mem_nhds hyd)
  obtain ⟨Q₀, hQ₀, hQ₀sub, hQ₀x⟩ := exists_isHPolytope_subset_mem_nhds hNx
  obtain ⟨Q₁, hQ₁, hQ₁sub, hQ₁y⟩ := exists_isHPolytope_subset_mem_nhds hNy
  let Q : Set E3 := Q₀ ∪ Q₁
  have hQ : IsPolyhedron Q := hQ₀.isPolyhedron.union hQ₁.isPolyhedron
  have hxInt₀ : x ∈ interior Q₀ := mem_interior_iff_mem_nhds.mpr hQ₀x
  have hyInt₁ : y ∈ interior Q₁ := mem_interior_iff_mem_nhds.mpr hQ₁y
  have hxInt : x ∈ interior Q := interior_mono subset_union_left hxInt₀
  have hyInt : y ∈ interior Q := interior_mono subset_union_right hyInt₁
  have hfin₀ := finite_segment_inter_frontier (c := c) hQ₀.isPolyhedron.isClosed hQ₀.convex hxInt₀
  have hfin₁ := finite_segment_inter_frontier (c := d) hQ₁.isPolyhedron.isClosed hQ₁.convex hyInt₁
  have hfinite : (((K.space ∩ L.space) ∩ frontier Q) \ frontier P).Finite := by
    apply (hfin₀.union hfin₁).subset
    intro z hz
    rcases frontier_union_subset Q₀ Q₁ hz.1.2 with hz₀ | hz₁
    · exact Or.inl
        ⟨(hQ₀sub (hQ₀.isPolyhedron.isClosed.frontier_subset hz₀.1)).1.mp hz.1.1, hz₀.1⟩
    · exact Or.inr
        ⟨(hQ₁sub (hQ₁.isPolyhedron.isClosed.frontier_subset hz₁.2)).1.mp hz.1.1, hz₁.2⟩
  have hmodel : ∀ z ∈ K.space ∩ L.space, z ∈ Q → z ∉ frontier P →
      HasFoldGerm K.space L.space z := by
    intro z hz hzQ hzB
    rcases hzQ with hz₀ | hz₁
    · exact hxmodel z ((hQ₀sub hz₀).1.mp hz) (fun he => hzB (he.symm ▸ hxB)) (hQ₀sub hz₀).2
    · exact hymodel z ((hQ₁sub hz₁).1.mp hz) (fun he => hzB (he.symm ▸ hyB)) (hQ₁sub hz₁).2
  obtain ⟨h, hh, hhP, hclose, hfix, hKP', hhK, hpoly, htrace, hcross⟩ :=
    exists_actual_relative_crossing_of_finite_frontier hP hQ K L hK hL hKP hfinite hmodel hε
  have hfixQ : EqOn h id Q := fun z hz => hfix (Or.inr hz)
  have hxg' : ∀ᶠ z in 𝓝 x, z ∈ (h '' K.space) ∩ L.space ↔ z ∈ segment ℝ x c := by
    filter_upwards [intersection_germ_of_fixed hh hfixQ hxInt, hxg] with z hz hzg
    exact hz.trans hzg
  have hyg' : ∀ᶠ z in 𝓝 y, z ∈ (h '' K.space) ∩ L.space ↔ z ∈ segment ℝ y d := by
    filter_upwards [intersection_germ_of_fixed hh hfixQ hyInt, hyg] with z hz hzg
    exact hz.trans hzg
  exact ⟨h, hh, hhP, hclose, fun z hz => hfix (Or.inl hz),
    hKP', hhK, hpoly, htrace, hxg', hyg', hcross⟩

end RauzyN4.TwoEndpointProtectedTransversality
