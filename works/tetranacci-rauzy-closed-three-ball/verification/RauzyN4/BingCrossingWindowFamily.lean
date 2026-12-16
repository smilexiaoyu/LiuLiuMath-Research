import RauzyN4.BingLastCrossingWindows
import RauzyN4.BingPrepaidWindowSqueezing

/-! Simultaneous crossing windows for a finite family on one ambient sphere. -/
noncomputable section
open Set Metric Topology Filter
open scoped ContinuousMap
namespace RauzyN4.BingCrossingWindowFamily
open BingCompatibleBoundaryRefinement (E A)
open BingPrepaidWindowSqueezing (compose_disjoint preserves_window)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- The radius, the chart, and all the work domains are fixed before target points are selected. -/
structure CrossingWindows {ι : Type*} (G : E ≃ₜ E) (U : ι → Set E)
    (p q : ι → E) (b : ℝ) where
  W : ι → Set E
  radius : ℝ
  pos : 0 < radius
  opens : ∀ i, IsOpen (W i)
  connected : ∀ i, IsConnected (W i)
  subset : ∀ i, W i ⊆ U i
  mark : ∀ i, G (q i) ∈ W i
  center : ∀ i, p i ∈ W i
  paid : ∀ i, closedBall (p i) radius ⊆ W i
  inverse : ∀ i, MapsTo G.symm (W i) (ball (q i) b)

theorem exists_finite_crossing_windows {ι : Type*} [Fintype ι] (J : E ≃ₜ E)
    (A₀ T : Set E) (hJ : J '' A₀ = T) (hT : IsClosed T) (U : ι → Set E)
    (p q : ι → E) (b : ℝ) (hb : 0 < b)
    (hU : ∀ i, IsOpen (U i)) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (_hq : ∀ i, q i ∈ A₀) (hp : ∀ i, p i ∈ U i \ T) (hx : ∀ i, J (q i) ∈ U i)
    (hc : ∀ i, J (q i) ∈ closure (connectedComponentIn (U i \ T) (p i))) :
    ∃ G : E ≃ₜ E, EqOn G J A₀ ∧ G '' A₀ = T ∧
      EqOn G J (J ⁻¹' (⋃ i, U i)ᶜ) ∧ EqOn G.symm J.symm (⋃ i, U i)ᶜ ∧
      Nonempty (CrossingWindows G U p q b) := by
  classical
  let O (i : ι) := connectedComponentIn (U i ∩ J.symm ⁻¹' ball (q i) b) (J (q i))
  have base (i : ι) : J (q i) ∈ U i ∩ J.symm ⁻¹' ball (q i) b := by
    refine ⟨hx i,?_⟩
    change J.symm (J (q i)) ∈ ball (q i) b
    rw [J.symm_apply_apply]
    exact mem_ball_self hb
  have oOpen (i : ι) : IsOpen (O i) :=
    ((hU i).inter (isOpen_ball.preimage J.symm.continuous)).connectedComponentIn
  have oConn (i : ι) : IsConnected (O i) := isConnected_connectedComponentIn_iff.mpr (base i)
  have ox (i : ι) : J (q i) ∈ O i := mem_connectedComponentIn (base i)
  have osub (i : ι) : O i ⊆ U i ∩ J.symm ⁻¹' ball (q i) b := connectedComponentIn_subset _ _
  choose a afix acenter using fun i =>
    BingLastCrossingWindows.exists_supported_entry_from_closure (hU i) hT (oOpen i)
      (ox i) (hp i) (hc i)
  have offU (i : ι) : EqOn (a i) id (U i)ᶜ := by
    intro x hx
    exact afix i (fun h => hx ((connectedComponentIn_subset _ _ h).1))
  have fixT (i : ι) : EqOn (a i) id T := by
    intro x hx
    exact afix i (fun h => (connectedComponentIn_subset _ _ h).2 hx)
  obtain ⟨u,on,out⟩ := compose_disjoint U a hdis offU
  have stay (i : ι) : MapsTo u (U i) (U i) := by
    intro x h
    rw [on i h]
    exact preserves_window _ (offU i) h
  have fixedT : EqOn u id T := by
    intro x ht
    by_cases hu : x ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hu
      exact (on i hi).trans (fixT i ht)
    · exact out hu
  let G := J.trans u
  have agrees : EqOn G J A₀ := fun _ ht => fixedT (hJ.subset (mem_image_of_mem J ht))
  let W (i : ι) := u '' O i
  have wOpen (i : ι) : IsOpen (W i) := u.isOpenMap _ (oOpen i)
  have wConn (i : ι) : IsConnected (W i) := (oConn i).image u u.continuous.continuousOn
  have wsub (i : ι) : W i ⊆ U i := by
    rintro _ ⟨x,hx',rfl⟩
    exact stay i ((osub i hx').1)
  have wctr (i : ι) : p i ∈ W i := by
    obtain ⟨z,hz,he⟩ := acenter i
    exact ⟨z,hz,(on i ((osub i hz).1)).trans he⟩
  have inv (i : ι) : MapsTo G.symm (W i) (ball (q i) b) := by
    rintro _ ⟨x,hx',rfl⟩
    change J.symm (u.symm (u x)) ∈ _
    rw [u.symm_apply_apply]
    exact (osub i hx').2
  have disks (i : ι) : ∀ᶠ r : ℝ in 𝓝[>] 0, closedBall (p i) r ⊆ W i := by
    obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp ((wOpen i).mem_nhds (wctr i))
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    exact (closedBall_subset_ball hr.2).trans hsub
  have uniform : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, closedBall (p i) r ⊆ W i :=
    Filter.eventually_all.mpr disks
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,paid⟩ := (pos.and uniform).exists
  refine ⟨G,agrees,agrees.image_eq.trans hJ,?_,?_,?_⟩
  · intro x h
    exact out h
  · intro x h
    have invfix : u.symm x = x := u.injective ((u.apply_symm_apply x).trans (out h).symm)
    exact congrArg J.symm invfix
  · exact ⟨⟨W,r,hr,wOpen,wConn,wsub,fun i => mem_image_of_mem u (ox i),wctr,paid,inv⟩⟩

/-- Every later selection in the paid balls is realized simultaneously. -/
theorem CrossingWindows.realize {ι : Type*} [Fintype ι] {G : E ≃ₜ E} {U : ι → Set E}
    {p q : ι → E} {b : ℝ} (C : CrossingWindows G U p q b) (hb : 0 < b)
    (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (y : ι → E) (hy : ∀ i, y i ∈ closedBall (p i) C.radius) :
    ∃ h : E ≃ₜ E, EqOn h id (⋃ i, C.W i)ᶜ ∧ EqOn h.symm id (⋃ i, C.W i)ᶜ ∧
      (∀ i, (G.trans h) (q i) = y i) ∧
      (∀ α > 0, (∀ i, ∀ x ∈ U i, ∀ z ∈ U i, dist x z < α) →
        ∀ x, dist ((G.trans h) x) (G x) < α) ∧
      (∀ β > 0, (∀ i, ∀ x ∈ C.W i, ∀ z ∈ C.W i, dist (G.symm x) (G.symm z) < β) →
        ∀ x, dist ((G.trans h).symm x) (G.symm x) < β) ∧
      ∀ x, dist ((G.trans h).symm x) (G.symm x) < 2*b := by
  classical
  have dis : Pairwise (fun i j => Disjoint (C.W i) (C.W j)) :=
    fun i j hij => (hdis hij).mono (C.subset i) (C.subset j)
  choose a _ afix ahit using fun i =>
    BingRelativePointMotion.exists_supported_motion_of_open_connected (C.opens i) (C.connected i)
      (C.mark i) (C.paid i (hy i))
  obtain ⟨h,on,out⟩ := compose_disjoint C.W a dis afix
  have invOut : EqOn h.symm id (⋃ i, C.W i)ᶜ := by
    intro x hx
    exact h.injective ((h.apply_symm_apply x).trans (out hx).symm)
  have fw (i : ι) : MapsTo h (C.W i) (C.W i) := by
    intro x hx
    rw [on i hx]
    exact preserves_window _ (afix i) hx
  have back (i : ι) : MapsTo h.symm (C.W i) (C.W i) := by
    have localFix : EqOn (a i).symm id (C.W i)ᶜ := by
      intro x hx
      exact (a i).injective (((a i).apply_symm_apply x).trans (afix i hx).symm)
    intro x hx
    have hs := preserves_window _ localFix hx
    have he : h ((a i).symm x) = x := (on i hs).trans ((a i).apply_symm_apply x)
    have eh : h.symm x = (a i).symm x := h.injective ((h.apply_symm_apply x).trans he.symm)
    rwa [eh]
  have invStep (β : ℝ) (hβ : 0 < β)
      (d : ∀ i, ∀ x ∈ C.W i, ∀ z ∈ C.W i, dist (G.symm x) (G.symm z) < β) (x : E) :
      dist ((G.trans h).symm x) (G.symm x) < β := by
    change dist (G.symm (h.symm x)) (G.symm x) < β
    by_cases hx : x ∈ ⋃ i, C.W i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact d i _ (back i hi) _ hi
    · rw [invOut hx,id_eq,dist_self]
      exact hβ
  refine ⟨h,out,invOut,fun i => (on i (C.mark i)).trans (ahit i),?_,invStep,?_⟩
  · intro α hα diam x
    change dist (h (G x)) (G x) < α
    by_cases hx : G x ∈ ⋃ i, C.W i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact diam i _ (C.subset i (fw i hi)) _ (C.subset i hi)
    · rw [out hx,id_eq,dist_self]
      exact hα
  · apply invStep (2*b) (by linarith)
    intro i x hx z hz
    have h₁ := mem_ball.mp (C.inverse i hx)
    have h₂ := mem_ball.mp (C.inverse i hz)
    have ht := dist_triangle (G.symm x) (q i) (G.symm z)
    rw [dist_comm (q i) (G.symm z)] at ht
    linarith

section Actual
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
open BingTerminalHistory
open BingTerminalCollarSelection (S2)

/-- Fit all prescribed finite labels to their actual last contacts on the same
terminal sphere, then build the crossing windows preserving this whole marking. -/
theorem exists_actual_family {a : E} {C : C(unitInterval × S2,E)} {budget : ℕ → ℝ}
    {n m : ℕ} {old new : Frame a} (s : Transition a C budget n old new)
    (hEnd : ∀ q, C (1,q) = boundaryEmbedding q) (q : Fin m → S2) (hq : Function.Injective q)
    (hsep : Pairwise fun i j => Disjoint (ball (boundaryEmbedding (q i)) s.physical)
      (ball (boundaryEmbedding (q j)) s.physical)) {b : ℝ} (hb : 0 < b) :
    let U := fun i => ball (boundaryEmbedding (q i)) s.physical
    let T := s.chosen.stage.terminal
    ∃ (t : Fin m → unitInterval) (J G : E ≃ₜ E), J '' A = T ∧ EqOn G J A ∧ G '' A = T ∧
      (∀ i, s.chosen.lower ≤ t i ∧ t i < 1 ∧ G (q i : E) = C (t i,q i) ∧ C (t i,q i) ∈ T) ∧
      Nonempty (CrossingWindows G U (fun i => boundaryEmbedding (q i)) (fun i => (q i : E)) b) := by
  classical
  let U (i : Fin m) := ball (boundaryEmbedding (q i)) s.physical
  let T := s.chosen.stage.terminal
  choose t ht using fun i => BingLastCrossingWindows.exists_actual_last_contact s hEnd (q i)
  let x (i : Fin m) := C (t i,q i)
  have hx (i : Fin m) : x i ∈ U i := (ht i).2.2.2.1
  have hxin (i : Fin m) : x i ∈ T := (ht i).2.2.1
  have hinj : Function.Injective x := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (hsep hn) (hx i) (he ▸ hx j)
  obtain ⟨J,himg,hit,_⟩ := BingParametrizedDenseApproximants.exists_reparametrized_ambient_sphere
    new.chart q x hq hinj (fun i => s.sphere_image.symm ▸ hxin i)
  have hJT : J '' A = T := himg.trans s.sphere_image
  obtain ⟨G,agree,hG,_,_,w⟩ := exists_finite_crossing_windows J A T hJT
    s.chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed U (fun i => boundaryEmbedding (q i))
    (fun i => (q i : E)) b hb (fun _ => isOpen_ball) hsep (fun i => (q i).property)
    (fun i => (ht i).2.2.2.2.1) (fun i => (hit i).symm ▸ hx i)
    (fun i => (hit i).symm ▸ (ht i).2.2.2.2.2)
  exact ⟨t,J,G,hJT,agree,hG,fun i => ⟨(ht i).1,(ht i).2.1,
    (agree (q i).property).trans (hit i),hxin i⟩,w⟩

/-- The actual transition pays for separation of its full prefix of dense labels. -/
theorem exists_actual_prefix_family {a : E} {C : C(unitInterval × S2,E)} {budget : ℕ → ℝ}
    {n : ℕ} {old new : Frame a} (s : Transition a C budget n old new)
    (hEnd : ∀ q, C (1,q) = boundaryEmbedding q) {b : ℝ} (hb : 0 < b) :
    let q := labels n
    let U := fun i => ball (boundaryEmbedding (q i)) s.physical
    let T := s.chosen.stage.terminal
    ∃ (t : Fin (n+1) → unitInterval) (J G : E ≃ₜ E), J '' A = T ∧ EqOn G J A ∧ G '' A = T ∧
      (∀ i, s.chosen.lower ≤ t i ∧ t i < 1 ∧ G (q i : E) = C (t i,q i) ∧ C (t i,q i) ∈ T) ∧
      Nonempty (CrossingWindows G U (fun i => boundaryEmbedding (q i)) (fun i => (q i : E)) b) :=
  exists_actual_family s hEnd (labels n)
    (BingOriginalDenseMarks.sphereParameter_injective.comp Fin.val_injective) s.labels_separated hb

end Actual

end RauzyN4.BingCrossingWindowFamily
