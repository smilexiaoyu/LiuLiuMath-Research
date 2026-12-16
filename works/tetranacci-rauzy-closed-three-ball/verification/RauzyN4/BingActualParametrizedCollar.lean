import RauzyN4.BingActualBridgeAndInside
import DifferentialGeometry.Topology.PiecewiseLinear.AmbientExtension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualParametrizedCollar
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem straighten {D : Set E} (hD : IsPLBall 3 D) :
    ∃ φ : E ≃ₜ E, IsPLHomeomorphOn φ univ univ ∧ Convex ℝ (φ '' D) := by
  obtain ⟨T, φ, hT, hn, hφ, hfr, _⟩ :=
    hD.isPLSphere_frontier.isSimplyEmbedded.2 univ convex_univ isOpen_univ (subset_univ _)
  have heq := DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hD.isPolyhedron.isCompact.image φ.continuous)
    (φ.image_interior D ▸ hD.interior_nonempty.image φ) (convex_convexHull ℝ (T : Set E))
    ((hasPushProperty_convexHull_simplex T hT hn).1.isPolyhedron.isClosed) ((φ.image_frontier D).symm.trans hfr)
  exact ⟨φ, hφ, heq.symm ▸ convex_convexHull ℝ _⟩

private theorem scalePL {a : E → E} {k : NNReal} (hpl : IsPiecewiseAffineOn a univ)
    (hL : LipschitzWith k a) (u : ℝ) (hu : 0 ≤ u) (hu1 : u * (k : ℝ) < 1) :
    IsPLHomeomorphOn (fun x => x + u • a x) univ univ := by
  have hpa : IsPiecewiseAffineOn (fun x => u • a x) univ :=
    hpl.affine_comp (u • (LinearMap.id : E →ₗ[ℝ] E)).toAffineMap
  have hl : LipschitzWith (⟨u, hu⟩ * k) (fun x => u • a x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (u • a x) (u • a y) ≤ (u * (k : ℝ)) * dist x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hu]
    exact (mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) hu).trans_eq (mul_assoc _ _ _).symm
  exact isPLHomeomorphOn_id_add_of_lipschitz hpa hl hu1

/-- A positive displacement in straightened coordinates expands the entire solid,
even when its interior vector field is cut off away from the frontier. -/
private theorem outward {C : Set E} (hconv : Convex ℝ C) (hcpt : IsCompact C)
    {c : E} (hc : c ∈ interior C) {u : ℝ} (hu : 0 < u) (J : E ≃ₜ E)
    (hJ : EqOn J (fun x => x + u • (x - c)) (frontier C)) :
    C ⊆ interior (J '' C) := by
  let A := AffineMap.homothety c (1 + u)
  let H := (AffineEquiv.homothetyUnitsMulHom c
    (Units.mk0 (1 + u) (by linarith : (1 + u : ℝ) ≠ 0))).toContinuousAffineEquiv.toHomeomorph
  have he : EqOn J H (frontier C) := by
    intro x hx
    rw [hJ hx]
    change x + u • (x - c) = (1 + u) • (x - c) + c
    rw [add_smul, one_smul]
    abel
  have hfront : frontier (J '' C) = frontier (A '' C) := by
    change frontier (J '' C) = frontier (H '' C)
    rw [← J.image_frontier, ← H.image_frontier]
    exact he.image_eq
  have heq := DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hcpt.image J.continuous) (J.image_interior C ▸ Nonempty.image J ⟨c,hc⟩)
    (hconv.affine_image A) (show IsClosed (H '' C) from (hcpt.image H.continuous).isClosed) hfront
  rw [heq]
  exact subset_closure.trans (hconv.closure_subset_interior_image_homothety_of_one_lt hc _ (by linarith))

private theorem continuous_inverse_family (H : unitInterval → E ≃ₜ E)
    (hc : Continuous (fun z : unitInterval × E => H z.1 z.2))
    (hoff : ∀ s : unitInterval, EqOn (H s) id euclideanTileᶜ) :
    Continuous (fun z : unitInterval × E => (H z.1).symm z.2) := by
  let F : (unitInterval × E) ≃ (unitInterval × E) :=
    { toFun := fun z => (z.1,H z.1 z.2)
      invFun := fun z => (z.1,(H z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl ((H z.1).symm_apply_apply _)
      right_inv := fun z => Prod.ext rfl ((H z.1).apply_symm_apply _) }
  have hF : Continuous F := continuous_fst.prodMk hc
  have he : (F : (unitInterval × E) → _) =ᶠ[Filter.cocompact _] id := by
    filter_upwards [(isCompact_univ (X := unitInterval)).prod euclideanTile_isCompact
      |>.compl_mem_cocompact] with z hz
    exact Prod.ext rfl (hoff z.1 (fun h => hz ⟨mem_univ _,h⟩))
  have hp : IsProperMap F := isProperMap_iff_tendsto_cocompact.mpr
    ⟨hF, Filter.tendsto_id.congr' he.symm⟩
  have hhome := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hF, hp.isClosedMap, F.bijective⟩
  exact continuous_snd.comp (F.continuous_symm_iff.mpr hhome.isOpenMap)

/-- A PL ambient isotopy supported in any prescribed open neighborhood of the
actual frontier, with a freely prescribed uniform displacement budget. Every
positive time produces a PL ball strictly containing the whole old ball. -/
theorem exists_outward {D G : Set E} (hD : IsPLBall 3 D) (hDU : D ⊆ euclideanInside)
    (hG : IsOpen G) (hDG : frontier D ⊆ G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : unitInterval → E ≃ₜ E,
      Continuous (fun z : unitInterval × E => H z.1 z.2) ∧
      Continuous (fun z : unitInterval × E => (H z.1).symm z.2) ∧ H 0 = Homeomorph.refl E ∧
      ∀ s : unitInterval, IsPLHomeomorphOn (H s) univ univ ∧
        EqOn (H s) id (G ∩ euclideanInside)ᶜ ∧ (∀ x : E, dist (H s x) x < δ) ∧
        IsPLBall 3 (H s '' D) ∧ H s '' D ⊆ euclideanInside ∧
        (0 < (s : ℝ) → D ⊆ interior (H s '' D)) := by
  classical
  obtain ⟨φ, hφ, hconv⟩ := straighten hD
  let C := φ '' D
  have hC : IsPLBall 3 C := hD.of_isPLHomeomorphOn (hφ.restrict hD.isPolyhedron (subset_univ _))
  obtain ⟨c, hc⟩ := hC.interior_nonempty
  let V := G ∩ euclideanInside
  have hV : IsOpen V := hG.inter euclideanInside_isOpen
  have hDV : frontier D ⊆ V := subset_inter hDG (hD.isPolyhedron.isClosed.frontier_subset.trans hDU)
  have hfront : φ '' frontier D = frontier C := φ.image_frontier _
  have hS := hC.isPLSphere_frontier.isPolyhedron
  obtain ⟨N, hN, hSN, hNV⟩ := exists_isPolyhedron_neighborhood hS.isCompact
    (φ.isOpenMap _ hV) (hfront.symm.subset.trans (image_mono hDV))
  have hvec : IsPiecewiseAffineOn (fun x : E => x - c) (frontier C) :=
    (isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E - AffineMap.const ℝ E c) isOpen_univ).mono_of_isPolyhedron hS (subset_univ _)
  obtain ⟨a, k, ha, hk, hmatch, hzero, _⟩ := hvec.exists_lipschitz_extension_of_eq_zero hS hN
    (fun x hx => (hx.2 (hSN hx.1)).elim)
  obtain ⟨d, hd, hback⟩ := Metric.uniformContinuousOn_iff.mp
    (hN.isCompact.uniformContinuousOn_of_continuous φ.symm.continuous.continuousOn) δ hδ
  obtain ⟨M, hM⟩ := hN.isCompact.exists_bound_of_continuousOn hk.continuous.continuousOn
  obtain ⟨b₁, hb₁, hb₁k⟩ := exists_pos_mul_lt (a := (1:ℝ)) zero_lt_one (k : ℝ)
  obtain ⟨b₂, hb₂, hb₂M⟩ := exists_pos_mul_lt hd (max M 0)
  let b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  let u (s : unitInterval) := (s : ℝ) * b
  have hu (s : unitInterval) : 0 ≤ u s ∧ u s ≤ b := ⟨mul_nonneg s.2.1 hb.le,
    mul_le_of_le_one_left hb.le s.2.2⟩
  have hpa (s : unitInterval) := scalePL ha hk (u s) (hu s).1
    (calc u s * (k : ℝ) = (k : ℝ) * u s := mul_comm _ _
          _ ≤ (k : ℝ) * b₁ := mul_le_mul_of_nonneg_left ((hu s).2.trans (min_le_left _ _)) k.2
          _ < 1 := hb₁k)
  let J (s : unitInterval) : E ≃ₜ E :=
    (Homeomorph.Set.univ E).symm.trans ((hpa s).homeomorph.trans (Homeomorph.Set.univ E))
  have hJ (s : unitInterval) (x : E) : J s x = x + u s • a x := rfl
  have hoff (s : unitInterval) : EqOn (J s) id Nᶜ := by
    intro x hx
    rw [hJ, hzero hx, smul_zero, add_zero, id_eq]
  have hJN (s : unitInterval) {x : E} (hx : x ∈ N) : J s x ∈ N := by
    by_contra hn
    exact hn (((J s).injective (hoff s hn)).symm ▸ hx)
  let H (s : unitInterval) := φ.trans ((J s).trans φ.symm)
  have hH (s : unitInterval) (x : E) : H s x = φ.symm (φ x + u s • a (φ x)) := rfl
  have hfix (s : unitInterval) : EqOn (H s) id Vᶜ := by
    intro x hx
    have hn : φ x ∉ N := fun hn => hx (φ.injective.mem_set_image.mp (hNV hn))
    change φ.symm (J s (φ x)) = x
    rw [hoff s hn, id_eq, φ.symm_apply_apply]
  have hcont : Continuous (fun z : unitInterval × E => H z.1 z.2) := by
    simp only [hH, u]
    exact φ.symm.continuous.comp ((φ.continuous.comp continuous_snd).add
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
        (hk.continuous.comp (φ.continuous.comp continuous_snd))))
  refine ⟨H, hcont, continuous_inverse_family H hcont (fun s _ hx =>
    hfix s (fun hv => hx (interior_subset (euclideanInside_eq_interior ▸ hv.2)))), ?_, ?_⟩
  · ext x
    simp [hH, u]
  · intro s
    have hp : IsPLHomeomorphOn (H s) univ univ := hφ.trans ((hpa s).trans hφ.homeomorph_symm)
    refine ⟨hp, hfix s, ?_, hD.of_isPLHomeomorphOn (hp.restrict hD.isPolyhedron (subset_univ _)), ?_, ?_⟩
    · intro x
      by_cases hx : φ x ∈ N
      · change dist (φ.symm (J s (φ x))) x < δ
        rw [← φ.symm_apply_apply x] at *
        simp only [φ.apply_symm_apply] at *
        apply hback _ (hJN s hx) _ hx
        rw [hJ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu s).1]
        calc u s * ‖a (φ x)‖ ≤ b₂ * max M 0 := mul_le_mul
                ((hu s).2.trans (min_le_right _ _)) ((hM _ hx).trans (le_max_left _ _))
                (norm_nonneg _) ((hu s).1.trans ((hu s).2.trans (min_le_right _ _)))
             _ < d := (mul_comm _ _).trans_lt hb₂M
      · change dist (φ.symm (J s (φ x))) x < δ
        rw [hoff s hx, id_eq, φ.symm_apply_apply, dist_self]
        exact hδ
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hn
      have hself := hfix s (show H s x ∉ V from fun h => hn h.2)
      exact hn (((H s).injective hself).symm ▸ hDU hx)
    · intro hs
      have hgr := outward hconv hC.isPolyhedron.isCompact hc (mul_pos hs hb) (J s)
        (fun x hx => by rw [hJ, hmatch hx])
      have himage : H s '' D = φ.symm '' (J s '' C) := by
        change (φ.symm ∘ J s ∘ φ) '' D = _
        rw [image_comp, image_comp]
      rw [himage, ← φ.symm.image_interior]
      intro x hx
      exact ⟨φ x, hgr ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩

/-- The parametrization follows every old label by the same ambient map. -/
def carry {D : Set E} (g : StandardSphere ≃ₜ frontier D) (H : E ≃ₜ E) :
    StandardSphere ≃ₜ frontier (H '' D) :=
  g.trans ((H.image (frontier D)).trans (Homeomorph.setCongr (H.image_frontier D)))

theorem carry_apply {D : Set E} (g : StandardSphere ≃ₜ frontier D) (H : E ≃ₜ E)
    (p : StandardSphere) : (carry g H p : E) = H (g p) := rfl

private theorem bounded_side {T : Set E} (hT : IsPLBall 3 T) {x : E} (hx : x ∈ interior T) :
    connectedComponentIn (frontier T)ᶜ x = interior T := by
  have hsub : interior T ⊆ (frontier T)ᶜ := fun _ h h' => h'.2 h
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hT.isPolyhedron.isClosed.isOpen_compl (disjoint_left.mpr fun _ h ho => ho (interior_subset h))
      (connectedComponentIn_subset _ _ |>.trans ?_) ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
    intro y hy
    by_cases hi : y ∈ interior T
    · exact Or.inl hi
    · exact Or.inr (fun h => hy ⟨subset_closure h, hi⟩)
  · exact (hT.isConnected_interior_of_finrank finrank_euclideanSpace_fin).isPreconnected.subset_connectedComponentIn hx hsub

/-- Every exterior test point gains a uniform positive amount in distance to
the frontier, as witnessed along a segment to its closest old frontier point. -/
theorem frontier_distance_gain {D T : Set E} (hD : IsPLBall 3 D) (hT : IsClosed T)
    (hn : D ⊆ interior T) :
    ∃ κ > 0, ∀ y ∉ T, infDist y (frontier T) + κ < infDist y (frontier D) := by
  obtain ⟨κ, hκ, hgap⟩ := hD.isPolyhedron.isCompact.exists_cthickening_subset_open isOpen_interior hn
  refine ⟨κ, hκ, ?_⟩
  intro y hy
  obtain ⟨x, hx, hnear⟩ := isClosed_frontier.exists_infDist_eq_dist hD.isPLSphere_frontier.nonempty y
  have hxD := hD.isPolyhedron.isClosed.frontier_subset hx
  have hxs : x ∈ segment ℝ y x := right_mem_segment ..
  have hys : y ∈ segment ℝ y x := left_mem_segment ..
  have hit : (segment ℝ y x ∩ frontier T).Nonempty := by
    by_contra hnone
    have cv : segment ℝ y x ⊆ interior T ∪ Tᶜ := by
      intro z hz
      by_cases hi : z ∈ interior T
      · exact Or.inl hi
      · exact Or.inr (fun h => hnone ⟨z, hz, subset_closure h, hi⟩)
    have sub := (convex_segment y x).isPreconnected.subset_left_of_subset_union
      isOpen_interior hT.isOpen_compl (disjoint_left.mpr fun _ h ho => ho (interior_subset h))
      cv ⟨x, hxs, hn hxD⟩
    exact hy (interior_subset (sub hys))
  obtain ⟨z, hz, hzt⟩ := hit
  have hfar : κ < dist z x := lt_of_not_ge (fun he =>
    hzt.2 (hgap (mem_cthickening_of_dist_le z x κ D hxD he)))
  rw [hnear]
  linarith [dist_add_dist_of_mem_segment hz, (infDist_le_dist_of_mem (x := y) hzt)]

/-- The very same outward successor has the given forward budget, an arbitrary
inverse budget in the previously fixed ambient coordinates, the complete old
solid in its bounded side, and the transported original boundary labels. -/
theorem exists_actual_successor {D G : Set E} (hD : IsPLBall 3 D) (hDU : D ⊆ euclideanInside)
    (g : StandardSphere ≃ₜ frontier D) (F : E ≃ₜ E) (hG : IsOpen G) (hDG : frontier D ⊆ G)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (H : E ≃ₜ E) (T : Set E) (g' : StandardSphere ≃ₜ frontier T),
      IsPLHomeomorphOn H univ univ ∧ EqOn H id (G ∩ euclideanInside)ᶜ ∧
      T = H '' D ∧ frontier T = H '' frontier D ∧ IsPLBall 3 T ∧ T ⊆ euclideanInside ∧
      D ⊆ interior T ∧ (∀ x ∈ D, connectedComponentIn (frontier T)ᶜ x = interior T) ∧
      (∀ p : StandardSphere, (g' p : E) = H (g p)) ∧ (∀ x : E, dist (H x) x < δ) ∧
      (∀ x : E, dist ((F.trans H).symm x) (F.symm x) < η) ∧
      (∃ κ > 0, ∀ p : StandardSphere,
        infDist (BingOriginalSphereRetraction.e p) (frontier T) + κ <
          infDist (BingOriginalSphereRetraction.e p) (frontier D)) ∧
      ∀ p : StandardSphere,
        dist (g' p : E) (BingOriginalSphereRetraction.e p) <
          dist (g p : E) (BingOriginalSphereRetraction.e p) + δ := by
  obtain ⟨d, hd, hinv⟩ := Metric.uniformContinuousOn_iff.mp
    (euclideanTile_isCompact.uniformContinuousOn_of_continuous F.symm.continuous.continuousOn) η hη
  obtain ⟨Hs, _, _, _, hS⟩ := exists_outward hD hDU hG hDG (lt_min hδ hd)
  let H := Hs 1
  obtain ⟨hpl, hoff, hsmall, hT, hTU, hnest⟩ := hS 1
  have hn := hnest (by norm_num)
  have hUT : euclideanInside ⊆ euclideanTile := euclideanInside_eq_interior ▸ interior_subset
  have hid {x : E} (hx : x ∉ euclideanTile) : H x = x :=
    hoff (fun h => hx (hUT h.2))
  refine ⟨H, H '' D, carry g H, hpl, hoff, rfl, (H.image_frontier _).symm,
    hT, hTU, hn, fun _ hx => bounded_side hT (hn hx), carry_apply g H,
    fun x => (hsmall x).trans_le (min_le_left _ _), ?_, ?_, ?_⟩
  · intro x
    change dist (F.symm (H.symm x)) (F.symm x) < η
    by_cases hx : x ∈ euclideanTile
    · have hp : H.symm x ∈ euclideanTile := by
        by_contra hy
        have he := (hid hy).symm.trans (H.apply_symm_apply x)
        exact hy (he.symm ▸ hx)
      apply hinv _ hp _ hx
      simpa only [H.apply_symm_apply, dist_comm] using
        ((show dist (H (H.symm x)) (H.symm x) < min δ d from hsmall _).trans_le (min_le_right _ _))
    · rw [H.symm_apply_eq.mpr (hid hx).symm, dist_self]
      exact hη
  · obtain ⟨κ,hκ,hgain⟩ := frontier_distance_gain hD hT.isPolyhedron.isClosed hn
    exact ⟨κ,hκ,fun p => hgain _ (fun h => actualComplementPair.left_subset_compl (hTU h)
      (boundaryEmbedding_range.subset ⟨p,rfl⟩))⟩
  · intro p
    rw [carry_apply]
    linarith [dist_triangle (H (g p)) (g p : E) (BingOriginalSphereRetraction.e p),
      (show dist (H (g p)) (g p : E) < δ from (hsmall _).trans_le (min_le_left _ _))]

end RauzyN4.BingActualParametrizedCollar
