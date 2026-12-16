import RauzyN4.BingOriginalMeshGeometry

/-!
Finish the localized-limit construction after a single global continuous map
has been obtained. Its eventual agreement with ambient charts on open source
neighborhoods gives both open images and injectivity at arbitrary pairs.
The full image follows from a compact closed domain and connectedness of
the target interior. The original instance invokes the existing consumer.
-/

noncomputable section

open Set Metric Topology Filter

namespace RauzyN4.BingLocalizedInteriorFinish

set_option autoImplicit false

theorem exists_inside_homeomorph_of_local_agreement
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {B U : Set X} {I : Set Y} {f : X → Y} (charts : ℕ → X ≃ₜ Y)
    (hf : Continuous f) (hb : IsCompact B) (hu : IsOpen U) (hub : U ⊆ B)
    (hne : U.Nonempty) (hi : IsConnected I) (maps : MapsTo f U I)
    (boundary_out : ∀ x ∈ B, x ∉ U → f x ∉ I)
    (held : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ N : ℕ, ∀ n ≥ N, EqOn f (charts n) V) :
    ∃ g : U ≃ₜ I, ∀ x : U, (g x).val = f x.val := by
  classical
  have inj : InjOn f U := by
    intro x hx y hy hxy
    obtain ⟨V, _, hxV, m, hm⟩ := held x hx
    obtain ⟨W, _, hyW, n, hn⟩ := held y hy
    have hfx := hm (max m n) (Nat.le_max_left _ _) hxV
    have hfy := hn (max m n) (Nat.le_max_right _ _) hyW
    exact (charts (max m n)).injective (hfx.symm.trans (hxy.trans hfy))
  have open_image (A : Set X) (hA : IsOpen A) (hAU : A ⊆ U) :
      IsOpen (f '' A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, hV, hxV, n, h⟩ := held x (hAU hx)
    let W := A ∩ V
    have eq : f '' W = charts n '' W := ((h n le_rfl).mono inter_subset_right).image_eq
    have op : IsOpen (f '' W) := eq.symm ▸ (charts n).isOpenMap W (hA.inter hV)
    exact mem_of_superset (op.mem_nhds (mem_image_of_mem _ ⟨hx, hxV⟩))
      (image_mono inter_subset_left)
  have eq_preimage :
      (Subtype.val : I → Y) ⁻¹' (f '' U) = (Subtype.val : I → Y) ⁻¹' (f '' B) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxY⟩
      exact ⟨x, hub hx, hxY⟩
    · rintro ⟨x, hx, hxY⟩
      by_cases hxU : x ∈ U
      · exact ⟨x, hxU, hxY⟩
      · exact False.elim (boundary_out x hx hxU (hxY.symm ▸ y.property))
  have closed_image : IsClosed ((Subtype.val : I → Y) ⁻¹' (f '' U)) := by
    rw [eq_preimage]
    exact (hb.image hf).isClosed.preimage continuous_subtype_val
  have open_image_subtype : IsOpen ((Subtype.val : I → Y) ⁻¹' (f '' U)) :=
    (open_image U hu (fun _ h => h)).preimage continuous_subtype_val
  have clo : IsClopen ((Subtype.val : I → Y) ⁻¹' (f '' U)) :=
    ⟨closed_image, open_image_subtype⟩
  letI : ConnectedSpace I := Subtype.connectedSpace hi
  obtain ⟨x₀, hx₀⟩ := hne
  have full := clo.eq_univ ⟨⟨f x₀, maps hx₀⟩, x₀, hx₀, rfl⟩
  let g : U → I := fun x => ⟨f x.val, maps x.property⟩
  have cont : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      exact Subtype.ext (inj x.property y.property (congrArg Subtype.val hxy))
    · intro y
      have hy : y ∈ (Subtype.val : I → Y) ⁻¹' (f '' U) := by
        rw [full]
        exact mem_univ _
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have op : IsOpenMap g := by
    intro W hW
    let A := (Subtype.val : U → X) '' W
    have hA : IsOpen A := hu.isOpenEmbedding_subtypeVal.isOpenMap _ hW
    have hAU : A ⊆ U := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have eq : g '' W = (Subtype.val : I → Y) ⁻¹' (f '' A) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
    rw [eq]
    exact (open_image A hA hAU).preimage continuous_subtype_val
  exact ⟨(Equiv.ofBijective g bij).toHomeomorphOfContinuousOpen cont op, fun _ => rfl⟩

open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification

theorem original_closed_ball_of_local_agreement
    (charts : ℕ → Space3 ≃ₜ Space3) (f : C(Space3, Space3))
    (maps : MapsTo f (ball (0 : Space3) 1) euclideanInside)
    (held : ∀ x ∈ ball (0 : Space3) 1, ∃ V : Set Space3, IsOpen V ∧ x ∈ V ∧
      ∃ N : ℕ, ∀ n ≥ N, EqOn f (charts n) V)
    (boundary : ∀ p : StandardSphere, f p.val = boundaryEmbedding p) :
    Goals.ClosedThreeBall := by
  have outside (x : Space3) (hx : x ∈ closedBall (0 : Space3) 1)
      (hn : x ∉ ball (0 : Space3) 1) : f x ∉ euclideanInside := by
    have hp : x ∈ sphere (0 : Space3) 1 := closedBall_sdiff_ball.subset ⟨hx, hn⟩
    have hb : f x ∈ euclideanBoundary :=
      boundaryEmbedding_range.subset ⟨⟨x, hp⟩, (boundary ⟨x, hp⟩).symm⟩
    rw [euclideanBoundary_eq_frontier] at hb
    intro hi
    exact hb.2 (euclideanInside_eq_interior ▸ hi)
  have hne : (ball (0 : Space3) 1).Nonempty :=
    ⟨0, mem_ball_self (by norm_num)⟩
  obtain ⟨g, hg⟩ := exists_inside_homeomorph_of_local_agreement charts f.continuous
    (isCompact_closedBall (0 : Space3) 1) isOpen_ball ball_subset_closedBall hne
    euclideanInside_isConnected maps outside held
  apply BingIntrinsicTerminal.closed_ball_of_compatible_boundary_extension g
    ⟨(fun x => f x.val), f.continuous.comp continuous_subtype_val⟩
  · intro x
    exact (hg x).symm
  · exact boundary

end RauzyN4.BingLocalizedInteriorFinish
