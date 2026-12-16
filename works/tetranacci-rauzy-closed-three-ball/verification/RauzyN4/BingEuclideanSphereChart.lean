import RauzyN4.BingSphereSidePath
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
Proof development. Verification status is recorded in the checkpoint receipts.

The concrete Euclidean chart in the standard three-sphere.  The pole is
an actual coordinate unit vector.  The map from Euclidean three-space is
an open embedding, and its inverse is proved continuous on precisely
that image.  No global continuity of the inverse across the pole is
asserted.  The path and radius lemmas preserve the original Euclidean
sets rather than confusing their images with spherical metric balls.
-/

noncomputable section
open Set Topology Metric Classical
open scoped ContinuousMap

namespace RauzyN4.BingEuclideanSphereChart

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev Space4 := EuclideanSpace ℝ (Fin 4)
abbrev Sphere3 := ↥(Metric.sphere (0 : Space4) 1)
abbrev SourceSphere := BingSourceSquareCut.SourceSphere

def northPole : Sphere3 :=
  ⟨PiLp.single 2 (0 : Fin 4) (1 : ℝ), by simp⟩

def chart : OpenPartialHomeomorph Sphere3 Space3 := by
  letI : Fact (Module.finrank ℝ Space4 = 3 + 1) := ⟨by simp [Space4]⟩
  exact stereographic' 3 northPole

theorem chart_source : chart.source = {northPole}ᶜ := by
  simp [chart]

theorem chart_target : chart.target = univ := by
  simp [chart]

/-- The actual open embedding E³ → S³. -/
def embed : C(Space3, Sphere3) :=
  ⟨chart.symm, (chart.symm.isOpenEmbedding chart_target).continuous⟩

theorem embed_isOpenEmbedding : IsOpenEmbedding embed :=
  chart.symm.isOpenEmbedding chart_target

theorem embed_injective : Function.Injective embed :=
  embed_isOpenEmbedding.isEmbedding.injective

theorem embed_range : range embed = {northPole}ᶜ := by
  apply Subset.antisymm
  · rintro z ⟨x, rfl⟩
    have hm := chart.map_target (show x ∈ chart.target by rw [chart_target]; trivial)
    change chart.symm x ∈ ({northPole} : Set Sphere3)ᶜ
    simpa only [chart_source] using hm
  · intro z hz
    have hsource : z ∈ chart.source := by simpa only [chart_source] using hz
    exact ⟨chart z, chart.left_inv hsource⟩

theorem embed_ne_northPole (x : Space3) : embed x ≠ northPole := by
  have hx : embed x ∈ range embed := ⟨x, rfl⟩
  simpa only [embed_range, mem_compl_iff, mem_singleton_iff] using hx

/-- The coordinate inverse, used only on range embed. -/
def unembed : Sphere3 → Space3 := chart

theorem unembed_continuousOn : ContinuousOn unembed (range embed) := by
  change ContinuousOn chart (range embed)
  rw [embed_range, ← chart_source]
  exact chart.continuousOn

theorem unembed_embed (x : Space3) : unembed (embed x) = x :=
  chart.right_inv (by rw [chart_target]; trivial)

theorem embed_unembed {z : Sphere3} (hz : z ∈ range embed) :
    embed (unembed z) = z := by
  have hsource : z ∈ chart.source := by
    rw [chart_source, ← embed_range]
    exact hz
  exact chart.left_inv hsource

theorem isOpen_image {A : Set Space3} (hA : IsOpen A) :
    IsOpen (embed '' A) :=
  embed_isOpenEmbedding.isOpenMap A hA

theorem unembed_image_embed (A : Set Space3) :
    unembed '' (embed '' A) = A := by
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, hzy⟩
    rw [unembed_embed] at hzy
    exact hzy ▸ hy
  · intro hx
    exact ⟨embed x, ⟨x, hx, rfl⟩, unembed_embed x⟩

/-- Injectivity gives the exact set difference identity needed for the
complement of the original sphere, after embedding E³ into S³. -/
theorem image_sdiff (A B : Set Space3) :
    embed '' (A \ B) = embed '' A \ embed '' B := by
  ext z
  constructor
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, ?_⟩
    rintro ⟨y, hyB, hyx⟩
    exact hxB (embed_injective hyx ▸ hyB)
  · rintro ⟨⟨x, hxA, rfl⟩, hxB⟩
    refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
    intro hx
    exact hxB ⟨x, hx, rfl⟩

/-- A genuine path in the image of a Euclidean set pulls back through
the continuous coordinate inverse to a path in the original set. -/
theorem joinedIn_image_iff {A : Set Space3} {x y : Space3} :
    JoinedIn (embed '' A) (embed x) (embed y) ↔ JoinedIn A x y := by
  constructor
  · intro h
    have hcont : ContinuousOn unembed (embed '' A) :=
      unembed_continuousOn.mono (by
        rintro z ⟨a, ha, rfl⟩
        exact ⟨a, rfl⟩)
    have hback := h.map_continuousOn hcont
    simpa only [unembed_image_embed, unembed_embed] using hback
  · intro h
    exact h.map embed.continuous

theorem joinedIn_image_sdiff_iff {A B : Set Space3} {x y : Space3} :
    JoinedIn (embed '' A \ embed '' B) (embed x) (embed y) ↔
      JoinedIn (A \ B) x y := by
  rw [← image_sdiff]
  exact joinedIn_image_iff

/-- Continuity provides a genuine positive Euclidean input radius whose
image lies in a prescribed spherical input ball. -/
theorem exists_input_ball (p : Space3) {eta : ℝ} (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      embed '' ball p delta ⊆ ball (embed p) eta := by
  have hopen : IsOpen (embed ⁻¹' ball (embed p) eta) :=
    isOpen_ball.preimage embed.continuous
  have hp : p ∈ embed ⁻¹' ball (embed p) eta := mem_ball_self heta
  obtain ⟨delta, hdelta, hsub⟩ := Metric.isOpen_iff.mp hopen p hp
  refine ⟨delta, hdelta, ?_⟩
  rintro z ⟨x, hx, rfl⟩
  exact hsub hx

/-- Openness provides a spherical output ball contained in the image of
the requested Euclidean ball, and hence automatically avoiding the pole. -/
theorem exists_output_ball (p : Space3) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧
      ball (embed p) eta ⊆ embed '' ball p epsilon := by
  have hopen : IsOpen (embed '' ball p epsilon) := isOpen_image isOpen_ball
  have hp : embed p ∈ embed '' ball p epsilon :=
    ⟨p, mem_ball_self hepsilon, rfl⟩
  exact Metric.isOpen_iff.mp hopen (embed p) hp

/-- For the original Euclidean complement of an arbitrary embedded
standard two-sphere, sufficiently nearby points that are joined in the
whole complement are joined inside the prescribed Euclidean ball.

The source square cut, arbitrary-square-complement H_1 vanishing, and
homological Phragmen--Brouwer are consumed through the actual S^3
producer.  There is no extra local connectivity, small-path, homology,
PL, collar, or sphere-straightening hypothesis on the input embedding. -/
theorem exists_small_complement_path
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (q : SourceSphere) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ x y : Space3,
        x ∈ ball (e q) delta → y ∈ ball (e q) delta →
        JoinedIn (range e)ᶜ x y →
        JoinedIn (ball (e q) epsilon ∩ (range e)ᶜ) x y := by
  let e' : C(SourceSphere, Sphere3) := embed.comp e
  have he' : IsEmbedding e' := embed_isOpenEmbedding.isEmbedding.comp he
  have hrange : range e' = embed '' range e := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  let W : Set Sphere3 := embed '' ball (e q) epsilon
  have hW : IsOpen W := isOpen_image isOpen_ball
  have hqW : e' q ∈ W := ⟨e q, mem_ball_self hepsilon, rfl⟩
  obtain ⟨eta, heta, hjoin⟩ :=
    BingSphereSidePath.exists_small_path_on_sphere3_of_isOpen e' he' q hW hqW
  obtain ⟨delta, hdelta, hdeltaImage⟩ := exists_input_ball (e q) heta
  refine ⟨min delta epsilon, lt_min hdelta hepsilon, min_le_right _ _, ?_⟩
  intro x y hx hy hxy
  have hx' : embed x ∈ ball (e' q) eta :=
    hdeltaImage ⟨x, (ball_subset_ball (min_le_left _ _)) hx, rfl⟩
  have hy' : embed y ∈ ball (e' q) eta :=
    hdeltaImage ⟨y, (ball_subset_ball (min_le_left _ _)) hy, rfl⟩
  have hAvoid : embed '' (range e)ᶜ ⊆ (range e')ᶜ := by
    rintro z ⟨w, hw, rfl⟩ hbad
    obtain ⟨a, ha⟩ := hbad
    change embed (e a) = embed w at ha
    exact hw ⟨a, embed_injective ha⟩
  have hglobal : JoinedIn (range e')ᶜ (embed x) (embed y) :=
    (hxy.map embed.continuous).mono hAvoid
  have hlocal := hjoin (embed x) (embed y) hx' hy' hglobal
  have himage : JoinedIn
      (embed '' ball (e q) epsilon \ embed '' range e) (embed x) (embed y) := by
    change JoinedIn (W ∩ (embed '' range e)ᶜ) (embed x) (embed y)
    rw [← hrange]
    exact hlocal
  exact joinedIn_image_sdiff_iff.mp himage

/-- The same Euclidean radius works for every actual component of the
sphere complement.  No path is supplied by the caller: openness and
connectedness produce the initial path, and connectedness of the output
path image keeps the entire small path in that same component. -/
theorem exists_small_component_path
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (q : SourceSphere) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ a x y : Space3,
        x ∈ ball (e q) delta ∩ connectedComponentIn (range e)ᶜ a →
        y ∈ ball (e q) delta ∩ connectedComponentIn (range e)ᶜ a →
        JoinedIn (ball (e q) epsilon ∩ connectedComponentIn (range e)ᶜ a) x y := by
  obtain ⟨delta, hdelta, hdelta_le, hjoin⟩ :=
    exists_small_complement_path e he q hepsilon
  refine ⟨delta, hdelta, hdelta_le, ?_⟩
  intro a x y hx hy
  have hComplOpen : IsOpen (range e)ᶜ :=
    (isCompact_range e.continuous).isClosed.isOpen_compl
  have hUOpen : IsOpen (connectedComponentIn (range e)ᶜ a) :=
    hComplOpen.connectedComponentIn
  have hUConnected : IsConnected (connectedComponentIn (range e)ᶜ a) :=
    ⟨⟨x, hx.2⟩, isPreconnected_connectedComponentIn⟩
  have hUPath : IsPathConnected (connectedComponentIn (range e)ᶜ a) :=
    hUOpen.isConnected_iff_isPathConnected.mp hUConnected
  have hxy : JoinedIn (range e)ᶜ x y :=
    (hUPath.joinedIn x hx.2 y hy.2).mono (connectedComponentIn_subset _ _)
  obtain ⟨p, hp⟩ := hjoin x y hx.1 hy.1 hxy
  have hKeep : range p ⊆ connectedComponentIn (range e)ᶜ x :=
    (isPreconnected_range p.continuous).subset_connectedComponentIn
      ⟨0, p.source⟩ (by rintro z ⟨t, rfl⟩; exact (hp t).2)
  have hComponent :
      connectedComponentIn (range e)ᶜ a = connectedComponentIn (range e)ᶜ x :=
    connectedComponentIn_eq hx.2
  refine ⟨p, ?_⟩
  intro t
  refine ⟨(hp t).1, ?_⟩
  rw [hComponent]
  exact hKeep ⟨t, rfl⟩

/-- The actual small-component-path conclusion at any Euclidean center.
On the embedded sphere this is the preceding geometric theorem.  Off
the sphere an open ball in the complement supplies a path; connectedness
of its image keeps it in the endpoint's original component. -/
theorem exists_small_component_path_at
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (p : Space3) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ a x y : Space3,
        x ∈ ball p delta ∩ connectedComponentIn (range e)ᶜ a →
        y ∈ ball p delta ∩ connectedComponentIn (range e)ᶜ a →
        JoinedIn (ball p epsilon ∩ connectedComponentIn (range e)ᶜ a) x y := by
  classical
  by_cases hp : p ∈ range e
  · obtain ⟨q, rfl⟩ := hp
    exact exists_small_component_path e he q hepsilon
  · have hComplOpen : IsOpen (range e)ᶜ :=
      (isCompact_range e.continuous).isClosed.isOpen_compl
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hComplOpen p hp
    refine ⟨min r epsilon, lt_min hr hepsilon, min_le_right _ _, ?_⟩
    intro a x y hx hy
    have hxy : JoinedIn (ball p (min r epsilon)) x y :=
      (isPathConnected_ball (lt_min hr hepsilon)).joinedIn x hx.1 y hy.1
    obtain ⟨path, hpath⟩ := hxy
    have hKeep : range path ⊆ connectedComponentIn (range e)ᶜ x :=
      (isPreconnected_range path.continuous).subset_connectedComponentIn
        ⟨0, path.source⟩ (by
          rintro z ⟨t, rfl⟩
          exact hrsub ((ball_subset_ball (min_le_left _ _)) (hpath t)))
    have hComponent :
        connectedComponentIn (range e)ᶜ a = connectedComponentIn (range e)ᶜ x :=
      connectedComponentIn_eq hx.2
    refine ⟨path, ?_⟩
    intro t
    refine ⟨(ball_subset_ball (min_le_right _ _)) (hpath t), ?_⟩
    rw [hComponent]
    exact hKeep ⟨t, rfl⟩

/-- A common small-path radius near an arbitrary compact set.  It is
chosen before every center, every component, and both endpoints.

There is no small-path or uniformization certificate input and no
restriction placing K in the closure of one chosen component.  The
previous theorem supplies all local radii from the original embedding.
The auxiliary Option index includes epsilon itself, so the empty compact
set also produces a positive radius with the claimed upper bound. -/
theorem exists_uniform_small_component_paths_near_compact
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (K : Set Space3) (hK : IsCompact K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ p ∈ K, ∀ a x y : Space3,
        x ∈ ball p delta ∩ connectedComponentIn (range e)ᶜ a →
        y ∈ ball p delta ∩ connectedComponentIn (range e)ᶜ a →
        JoinedIn (ball p epsilon ∩ connectedComponentIn (range e)ᶜ a) x y := by
  classical
  have hchoice := fun p : K =>
    exists_small_component_path_at e he (p : Space3)
      (by positivity : 0 < epsilon / 4)
  choose d hd hde hjoin using hchoice
  obtain ⟨s, hcover⟩ := hK.elim_finite_subcover
    (fun p : K => ball (p : Space3) (d p / 4)) (fun _ => isOpen_ball)
    (by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩,
        mem_ball_self (div_pos (hd ⟨p, hp⟩) (by norm_num))⟩)
  let radius : Option ↥s → ℝ
    | none => epsilon
    | some p => d p.val / 4
  have hradius : ∀ o : Option ↥s, 0 < radius o := by
    intro o
    cases o with
    | none => exact hepsilon
    | some p =>
        change 0 < d p.val / 4
        exact div_pos (hd p.val) (by norm_num)
  let delta : ℝ := (Finset.univ : Finset (Option ↥s)).inf' Finset.univ_nonempty radius
  have hdelta : 0 < delta :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun o _ => hradius o)
  have hdelta_le : ∀ o : Option ↥s, delta ≤ radius o :=
    fun o => Finset.inf'_le radius (Finset.mem_univ o)
  refine ⟨delta, hdelta, hdelta_le none, ?_⟩
  intro p hp a x y hx hy
  obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hcover hp)
  have hsmall : delta ≤ d q / 4 := hdelta_le (some ⟨q, hqs⟩)
  have hpq' : dist p (q : Space3) < d q / 4 := mem_ball.mp hpq
  have hxq : x ∈ ball (q : Space3) (d q) ∩ connectedComponentIn (range e)ᶜ a := by
    refine ⟨mem_ball.mpr ?_, hx.2⟩
    have hxp := mem_ball.mp hx.1
    have htri := dist_triangle x p (q : Space3)
    have hdq := hd q
    linarith
  have hyq : y ∈ ball (q : Space3) (d q) ∩ connectedComponentIn (range e)ᶜ a := by
    refine ⟨mem_ball.mpr ?_, hy.2⟩
    have hyp := mem_ball.mp hy.1
    have htri := dist_triangle y p (q : Space3)
    have hdq := hd q
    linarith
  apply (hjoin q a x y hxq hyq).mono
  intro z hz
  refine ⟨mem_ball.mpr ?_, hz.2⟩
  have hzq := mem_ball.mp hz.1
  have hqp : dist (q : Space3) p < d q / 4 := by simpa only [dist_comm] using hpq'
  have hdqle := hde q
  have htri := dist_triangle z (q : Space3) p
  linarith

end RauzyN4.BingEuclideanSphereChart
