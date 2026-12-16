import RauzyN4.SameKernelHomotopyCertified

noncomputable section
open Set Topology Classical Metric
open scoped ContinuousMap
namespace RauzyN4.DenseSideLocalPaths
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
universe u v

def LocalPathsAt {E : Type u} [MetricSpace E] (U : Set E) (p : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a ∈ U, ∀ b ∈ U, dist a p < δ → dist b p < δ →
      ∃ q : Path a b, ∀ t, q t ∈ U ∧ dist (q t) p < ε

/-- A single radius controls all centers on the whole compact reference image.
The ambient triple-diagonal avoids choosing a nonuniform finite minimum. -/
theorem compact_uniform {E : Type u} [MetricSpace E] (U C : Set E)
    (hC : IsCompact C) (hlocal : ∀ p ∈ C, LocalPathsAt U p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ C, ∀ a ∈ U, ∀ b ∈ U,
      dist a p < δ → dist b p < δ →
      ∃ q : Path a b, ∀ t, q t ∈ U ∧ dist (q t) p < ε := by
  choose r hr hpath using fun p : C => hlocal p p.property (ε / 2) (half_pos hε)
  let s : C → ℝ := fun p => min (r p) ε
  have hs (p : C) : 0 < s p := lt_min (hr p) hε
  let W : Set (E × (E × E)) := ⋃ p : C,
    Metric.ball p.val (s p / 2) ×ˢ (Metric.ball p.val (s p) ×ˢ Metric.ball p.val (s p))
  have hW : IsOpen W := isOpen_iUnion fun _ =>
    isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  let diag : E → E × (E × E) := fun x => (x, (x, x))
  have hcdiag : Continuous diag := continuous_id.prodMk (continuous_id.prodMk continuous_id)
  have hdiag : Set.image diag C ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hs _)),
      Metric.mem_ball_self (hs _), Metric.mem_ball_self (hs _)⟩
  obtain ⟨δ, hδ, hδW⟩ := (hC.image hcdiag).exists_thickening_subset_open hW hdiag
  refine ⟨δ, hδ, ?_⟩
  intro p hp a ha b hb hap hbp
  have htriple : (p, (a, b)) ∈ W := by
    apply hδW
    apply Metric.ball_subset_thickening (mem_image_of_mem diag hp) δ
    change dist (p, (a, b)) (p, (p, p)) < δ
    simpa only [Prod.dist_eq, dist_self, max_lt_iff] using And.intro hδ (And.intro hap hbp)
  obtain ⟨z, hpz, haz, hbz⟩ := mem_iUnion.mp htriple
  obtain ⟨q, hq⟩ := hpath z a ha b hb
    ((Metric.mem_ball.mp haz).trans_le (min_le_left _ _))
    ((Metric.mem_ball.mp hbz).trans_le (min_le_left _ _))
  refine ⟨q, fun t => ⟨(hq t).1, ?_⟩⟩
  have hpz' := Metric.mem_ball.mp hpz
  have hsε : s z ≤ ε := min_le_right _ _
  calc
    dist (q t) p ≤ dist (q t) z.val + dist z.val p := dist_triangle _ _ _
    _ < ε / 2 + s z / 2 := add_lt_add (hq t).2 (by simpa [dist_comm] using hpz')
    _ ≤ ε := by linarith

theorem of_open {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (p : E) (hp : p ∈ U) : LocalPathsAt U p := by
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  let δ := min r ε
  have hδ : 0 < δ := lt_min hr hε
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hap hbp
  have hpc : IsPathConnected (Metric.ball p δ) :=
    (convex_ball p δ).isPathConnected ⟨p, Metric.mem_ball_self hδ⟩
  obtain ⟨q, hq⟩ := hpc.joinedIn a hap b hbp
  refine ⟨q, fun t => ⟨hball (Metric.ball_subset_ball (min_le_left r ε) (hq t)),
    (Metric.mem_ball.mp (hq t)).trans_le (min_le_right r ε)⟩⟩

theorem homeomorph {E : Type u} {F : Type v} [MetricSpace E] [MetricSpace F]
    (e : E ≃ₜ F) (U : Set E) (p : E) (h : LocalPathsAt U p) :
    LocalPathsAt (Set.image e U) (e p) := by
  intro ε hε
  obtain ⟨η, hη, hf⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt ε hε
  obtain ⟨δ, hδ, hpath⟩ := h η hη
  obtain ⟨σ, hσ, hi⟩ := Metric.continuousAt_iff.mp e.symm.continuous.continuousAt δ hδ
  refine ⟨σ, hσ, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hap hbp
  obtain ⟨q, hq⟩ := hpath a ha b hb
    (by simpa only [e.symm_apply_apply] using hi hap)
    (by simpa only [e.symm_apply_apply] using hi hbp)
  refine ⟨q.map e.continuous, fun t => ⟨mem_image_of_mem e (hq t).1, ?_⟩⟩
  exact hf (hq t).2

open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open SameKernelHomotopyGoal

theorem stable_inside (p : stablePlane) (hp : p ∈ closure (interior (planeTranslate 0))) :
    LocalPathsAt (interior (planeTranslate 0)) p := by
  rw [original_regular_closed] at hp
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := R148TwoSidedM0.original_two_sided_M0.1 p hp ε hε
  exact ⟨δ, hδ, fun a ha b hb hap hbp => hm a b ha hb hap hbp⟩

theorem stable_outside (p : stablePlane) : LocalPathsAt ((planeTranslate 0)ᶜ) p := by
  by_cases hp : p ∈ planeTranslate 0
  · intro ε hε
    obtain ⟨δ, hδ, hm⟩ := R148TwoSidedM0.original_two_sided_M0.2 p hp ε hε
    exact ⟨δ, hδ, fun a ha b hb hap hbp => hm a b ha hb hap hbp⟩
  · have h := of_open euclideanOutside euclideanOutside_isOpen
      (planeEuclideanHomeomorph p) ⟨p, hp, rfl⟩
    have hback := homeomorph planeEuclideanHomeomorph.symm euclideanOutside
      (planeEuclideanHomeomorph p) h
    have he : Set.image planeEuclideanHomeomorph.symm euclideanOutside =
        (planeTranslate 0)ᶜ := by
      change Set.image planeEuclideanHomeomorph.symm
        (Set.image planeEuclideanHomeomorph ((planeTranslate 0)ᶜ)) = _
      rw [Set.image_image]
      simp only [Function.comp_def, Homeomorph.symm_apply_apply]
      exact Set.image_id _
    simpa only [he, Homeomorph.symm_apply_apply] using hback

theorem closure_openSide (inside : Bool) : closure (openSide inside) = closedSide inside := by
  cases inside
  · rfl
  · exact closureInside

/-- Both original Euclidean sides, at ALL points of their entire closures. -/
theorem original_localPaths (inside : Bool) (p : Space3) (hp : p ∈ closedSide inside) :
    LocalPathsAt (openSide inside) p := by
  rw [← closure_openSide inside] at hp
  cases inside
  · change p ∈ closure (Set.image planeEuclideanHomeomorph ((planeTranslate 0)ᶜ)) at hp
    rw [← planeEuclideanHomeomorph.image_closure] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact homeomorph planeEuclideanHomeomorph _ x (stable_outside x)
  · change p ∈ closure (Set.image planeEuclideanHomeomorph (interior (planeTranslate 0))) at hp
    rw [← planeEuclideanHomeomorph.image_closure] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact homeomorph planeEuclideanHomeomorph _ x (stable_inside x hx)


/-- Restrict to the SAME prescribed ambient open set; paths never leave it. -/
theorem inter_open {E : Type u} [MetricSpace E] {U O : Set E} {p : E}
    (h : LocalPathsAt U p) (hO : IsOpen O) (hp : p ∈ O) : LocalPathsAt (U ∩ O) p := by
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO p hp
  obtain ⟨δ, hδ, hm⟩ := h (min ε r) (lt_min hε hr)
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hap hbp
  obtain ⟨q, hq⟩ := hm a ha.1 b hb.1 hap hbp
  refine ⟨q, fun t => ⟨⟨(hq t).1, ?_⟩, ?_⟩⟩
  · exact hball ((hq t).2.trans_le (min_le_right ε r))
  · exact (hq t).2.trans_le (min_le_left ε r)

theorem original_localPaths_inter (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (p : Space3) (hp : p ∈ closedSide inside ∩ O) :
    LocalPathsAt (openSide inside ∩ O) p :=
  inter_open (original_localPaths inside p hp.1) hO hp.2

theorem original_local_dense (inside : Bool) (O : Set Space3) (hO : IsOpen O) :
    closedSide inside ∩ O ⊆ closure (openSide inside ∩ O) := by
  rw [← closure_openSide inside]
  exact hO.closure_inter

end RauzyN4.DenseSideLocalPaths
