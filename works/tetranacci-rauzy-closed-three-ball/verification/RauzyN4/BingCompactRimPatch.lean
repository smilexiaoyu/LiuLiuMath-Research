import RauzyN4.BingMovingFaceEdges
import RauzyN4.BingFaceRowEnvelope
import DifferentialGeometry.Topology.PiecewiseLinear.HeightTriangleStability
import DifferentialGeometry.Topology.PiecewiseLinear.StandardTriangleCoordinates
import DifferentialGeometry.Topology.PiecewiseLinear.Section34PlanarDiskBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCompactRimPatch

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face PhysicalWitness)
open BingMovingFaceMesh (simplex MovingFaces)
open BingMovingFaceEdges (rimEdges)
open BingFaceRowEnvelope (envelope row_envelope_bounds)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

abbrev Plane := ℝ × ℝ
abbrev D : Set Plane := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
def slack (z : Plane) : ℝ := min z.1 (min z.2 (1 - z.1 - z.2))
private theorem continuous_slack : Continuous slack :=
  continuous_fst.min (continuous_snd.min ((continuous_const.sub continuous_fst).sub continuous_snd))

private theorem strict_inside {z : Plane} (hz : 0 < slack z) : z ∈ interior D := by
  have sub : {w : Plane | 0 < slack w} ⊆ D := by
    intro w hw
    change 0 < min w.1 (min w.2 (1-w.1-w.2)) at hw
    obtain ⟨h₁,h₂,h₃⟩ := lt_min_iff.mp hw |>.imp_right lt_min_iff.mp
    exact ⟨h₁.le,h₂.le,by linarith⟩
  exact interior_maximal sub (isOpen_lt continuous_const continuous_slack) hz

/-- The compact pair in strict triangle coordinates lies in the interior of a full
two-dimensional polytope cut out inside the prescribed coordinate ball. -/
private theorem planar_patch {K : Set Plane} (hc : IsCompact K) (hne : K.Nonempty)
    (strict : ∀ z ∈ K, 0 < slack z) {c : Plane} {r : ℝ} (bound : K ⊆ ball c r) :
    ∃ B : Set Plane, IsHPolytope B ∧ IsPLBall 2 B ∧ K ⊆ interior B ∧
      B ⊆ interior D ∧ B ⊆ closedBall c r := by
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hne continuous_slack.continuousOn
  let a := slack v / 2
  have ha : 0 < a := half_pos (strict v hv)
  let A : Set Plane := {z | a ≤ z.1 ∧ a ≤ z.2 ∧ z.1 + z.2 ≤ 1-a}
  have hA : IsHPolytope A := by
    have box := (isHPolytope_Icc (a := a) (b := 1)).prod (isHPolytope_Icc (a := a) (b := 1))
    have cut := box.inter_affine_le (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap (1-a)
    convert cut using 1
    ext z
    change (a ≤ z.1 ∧ a ≤ z.2 ∧ z.1 + z.2 ≤ 1-a) ↔
      ((a ≤ z.1 ∧ z.1 ≤ 1) ∧ a ≤ z.2 ∧ z.2 ≤ 1) ∧ z.1 + z.2 ≤ 1-a
    constructor
    · rintro ⟨h,k,l⟩
      exact ⟨⟨⟨h,by linarith⟩,k,by linarith⟩,l⟩
    · rintro ⟨⟨⟨h,_⟩,k,_⟩,l⟩
      exact ⟨h,k,l⟩
  have hCB : IsHPolytope (closedBall c r) := by
    rw [← closedBall_prod_same c.1 c.2 r,Real.closedBall_eq_Icc,Real.closedBall_eq_Icc]
    exact isHPolytope_Icc.prod isHPolytope_Icc
  let B := A ∩ closedBall c r
  have hB : IsHPolytope B := hA.inter hCB
  have inner : K ⊆ interior B := by
    have sub : {z : Plane | a < slack z} ∩ ball c r ⊆ B := by
      intro z hz
      have lt : a < min z.1 (min z.2 (1-z.1-z.2)) := hz.1
      obtain ⟨u,v,w⟩ := lt_min_iff.mp lt |>.imp_right lt_min_iff.mp
      exact ⟨⟨u.le,v.le,by linarith⟩,ball_subset_closedBall hz.2⟩
    intro z hz
    apply interior_maximal sub ((isOpen_lt continuous_const continuous_slack).inter isOpen_ball)
    exact ⟨(half_lt_self (strict v hv)).trans_le ((isMinOn_iff.mp hmin) z hz),bound hz⟩
  have ballB : IsPLBall 2 B := by
    simpa [Module.finrank_prod] using hB.isPLBall (hne.mono inner)
  refine ⟨B,hB,ballB,inner,?_,inter_subset_right⟩
  intro z hz
  obtain ⟨u,v,w⟩ := hz.1
  exact strict_inside (lt_min (ha.trans_le u) (lt_min (ha.trans_le v) (by linarith)))

structure CompactPatch (W P X B : Set E) : Prop where
  disk : IsPLBall 2 B
  compact : IsCompact B
  within : B ⊆ W
  avoids : Disjoint B P
  interior_chart : ∃ q : (Fin 3 → ℝ) → E, IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) B ∧
    X ⊆ B \ (q '' stdSimplexBoundary 2)

structure Model (W P : Set E) where
  g : E → Plane
  F : Plane → E
  hg : IsPLHomeomorphOn g W D
  hF : IsPLHomeomorphOn F D W
  left_inv : LeftInvOn F g W
  right_inv : LeftInvOn g F D
  strict : ∀ x ∈ W \ P, 0 < slack (g x)
  perimeter : F '' frontier D = P

theorem actual_model {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T} (p : PhysicalWitness C m₀ m₁ Outer) :
    Nonempty (Model (face C) (Outer ∩ face C)) := by
  obtain ⟨q,hq,hcircle,hperim,_⟩ := p.outer_fixed_circle
  have rim := eq_of_subset_of_isPLSphere hcircle p.outer_circle hperim
  let π : (Fin 3 → ℝ) → Plane := fun t => (t 1,t 2)
  have hπ : IsPLHomeomorphOn π (stdSimplex ℝ (Fin 3)) D :=
    isPLHomeomorphOn_triangle_coordinate_projection
  let g := π ∘ Function.invFunOn q (stdSimplex ℝ (Fin 3))
  have hg : IsPLHomeomorphOn g (face C) D := hq.symm.trans hπ
  let F := Function.invFunOn g (face C)
  have hp (t : Fin 3 → ℝ) (ht : t ∈ stdSimplex ℝ (Fin 3)) : g (q t) = π t := by
    change π (Function.invFunOn q _ (q t)) = _
    rw [hq.bijOn.invOn_invFunOn.1 ht]
  have back (t : Fin 3 → ℝ) (ht : t ∈ stdSimplex ℝ (Fin 3)) : F (π t) = q t := by
    rw [← hp t ht]
    exact hg.bijOn.invOn_invFunOn.1 (hq.bijOn.mapsTo ht)
  refine ⟨⟨g,F,hg,hg.symm,hg.bijOn.invOn_invFunOn.1,hg.bijOn.invOn_invFunOn.2,?_,?_⟩⟩
  · intro y hy
    obtain ⟨t,ht,eqt⟩ := hq.image_eq.symm.subset hy.1
    have nz (i : Fin 3) : 0 < t i := lt_of_le_of_ne (ht.1 i) (fun h =>
      hy.2 (rim.subset ⟨t,⟨ht,i,h.symm⟩,eqt⟩))
    have sum : t 0 + t 1 + t 2 = 1 := by simpa only [Fin.sum_univ_three] using ht.2
    rw [← eqt,hp t ht]
    exact lt_min (nz 1) (lt_min (nz 2) (by change 0 < 1-t 1-t 2; linarith [nz 0]))
  · rw [← hπ.image_stdSimplexBoundary_eq_frontier_real_prod,← image_comp,← rim]
    exact image_congr fun t ht => back t ht.1

/-- Take the actual common patch into the planar face chart. The whole edge
pair lies in its ordinary two-dimensional interior there. -/
theorem CompactPatch.in_model {W P X B : Set E} (p : CompactPatch W P X B) (m : Model W P) :
    IsPLBall 2 (m.g '' B) ∧ m.g '' X ⊆ interior (m.g '' B) ∧ m.g '' B ⊆ interior D := by
  obtain ⟨q,hq,inner⟩ := p.interior_chart
  have gb := m.hg.restrict p.disk.isPolyhedron p.within
  have hchart := hq.trans gb
  refine ⟨⟨m.g ∘ q,hchart⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hxB,hout⟩ := inner hx
    by_contra hn
    have front : m.g x ∈ frontier (m.g '' B) := ⟨subset_closure (mem_image_of_mem m.g hxB),hn⟩
    obtain ⟨v,hv,he⟩ := hchart.image_stdSimplexBoundary_eq_frontier_real_prod.symm.subset front
    exact hout ⟨v,hv,m.hg.bijOn.injOn (p.within (hq.bijOn.mapsTo hv.1)) (p.within hxB) he⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact strict_inside (m.strict x ⟨p.within hx,fun h => Set.disjoint_left.mp p.avoids hx h⟩)

private theorem patch_in_ball {W P X : Set E} (m : Model W P)
    (hc : IsCompact X) (hne : X.Nonempty) (within : X ⊆ W \ P)
    {c : Plane} {r : ℝ} (bound : m.g '' X ⊆ ball c r) :
    ∃ B : Set E, CompactPatch W P X B ∧ B ⊆ m.F '' (closedBall c r ∩ D) := by
  have xs : X ⊆ W := within.trans sdiff_subset
  have kc := hc.image_of_continuousOn (m.hg.isPiecewiseAffineOn.continuousOn.mono xs)
  have ks : ∀ z ∈ m.g '' X, 0 < slack z := by
    rintro z ⟨x,hx,rfl⟩
    exact m.strict x (within hx)
  obtain ⟨B,hpoly,hball,inner,bD,bc⟩ := planar_patch kc (hne.image m.g) ks bound
  have bD' := bD.trans interior_subset
  have hmap := m.hF.restrict hpoly.isPolyhedron bD'
  obtain ⟨q,hq⟩ := hball
  have chart := hq.trans hmap
  have bnd : (m.F ∘ q) '' stdSimplexBoundary 2 = m.F '' frontier B := by
    rw [image_comp,hq.image_stdSimplexBoundary_eq_frontier_real_prod]
  have df : frontier D ⊆ D := isHPolytope_coordinate_triangle.isCompact.isClosed.frontier_subset
  have bf : frontier B ⊆ B := hpoly.isCompact.isClosed.frontier_subset
  have actual : IsPLBall 2 (m.F '' B) := ⟨m.F ∘ q,chart⟩
  refine ⟨m.F '' B,⟨actual,actual.isPolyhedron.isCompact,(image_mono bD').trans m.hF.image_eq.subset,?_,
    ⟨m.F ∘ q,chart,?_⟩⟩,image_mono (subset_inter bc bD')⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ho
    obtain ⟨v,hv,he⟩ := m.perimeter.symm.subset ho
    have eq := m.hF.bijOn.injOn (df hv) (bD' hu) he
    exact hv.2 (eq.symm ▸ bD hu)
  · rw [bnd]
    intro x hx
    have hxi := inner (mem_image_of_mem m.g hx)
    have inv := m.left_inv (xs hx)
    refine ⟨⟨m.g x,interior_subset hxi,inv⟩,?_⟩
    rintro ⟨v,hv,he⟩
    have eq := m.hF.bijOn.injOn (bD' (bf hv)) (m.hg.bijOn.mapsTo (xs hx)) (he.trans inv.symm)
    exact hv.2 (eq.symm ▸ hxi)

private theorem small_patch_radius {W P : Set E} (m : Model W P) (hcW : IsCompact W)
    (H : E ≃ₜ E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ X : Set E, IsCompact X → X.Nonempty → X ⊆ W \ P → diam X < δ →
      ∃ B : Set E, CompactPatch W P X B ∧ diam B < ε ∧ diam (H.symm '' B) < ε := by
  have hcD : IsCompact D := isHPolytope_coordinate_triangle.isCompact
  have cF := m.hF.isPiecewiseAffineOn.continuousOn
  obtain ⟨u,hu,mu⟩ := Metric.uniformContinuousOn_iff.mp
    (hcD.uniformContinuousOn_of_continuous cF) (ε/2) (half_pos he)
  obtain ⟨v,hv,mv⟩ := Metric.uniformContinuousOn_iff.mp
    (hcD.uniformContinuousOn_of_continuous (H.symm.continuous.comp_continuousOn cF)) (ε/2) (half_pos he)
  let r := min u v / 3
  have hr : 0 < r := div_pos (lt_min hu hv) (by norm_num)
  obtain ⟨δ,hd,mg⟩ := Metric.uniformContinuousOn_iff.mp
    (hcW.uniformContinuousOn_of_continuous m.hg.isPiecewiseAffineOn.continuousOn) r hr
  refine ⟨δ,hd,?_⟩
  intro X hc hne inside size
  obtain ⟨x,hx⟩ := hne
  have bound : m.g '' X ⊆ ball (m.g x) r := by
    rintro _ ⟨y,hy,rfl⟩
    exact mg y (inside hy).1 x (inside hx).1 ((dist_le_diam_of_mem hc.isBounded hy hx).trans_lt size)
  obtain ⟨B,patch,sub⟩ := patch_in_ball m hc ⟨x,hx⟩ inside bound
  have pair {a b : Plane} (ha : a ∈ closedBall (m.g x) r) (hb : b ∈ closedBall (m.g x) r) :
      dist a b < min u v := by
    have d := dist_triangle_right a b (m.g x)
    have ea := mem_closedBall.mp ha
    have eb := mem_closedBall.mp hb
    dsimp [r] at ea eb hr
    linarith
  have estimates (y : E) (hy : y ∈ B) (z : E) (hz : z ∈ B) :
      dist y z < ε/2 ∧ dist (H.symm y) (H.symm z) < ε/2 := by
    obtain ⟨a,⟨ha,haD⟩,rfl⟩ := sub hy
    obtain ⟨b,⟨hb,hbD⟩,rfl⟩ := sub hz
    exact ⟨mu a haD b hbD ((pair ha hb).trans_le (min_le_left _ _)),
      mv a haD b hbD ((pair ha hb).trans_le (min_le_right _ _))⟩
  refine ⟨B,patch,(diam_le_of_forall_dist_le (half_pos he).le
    (fun y hy z hz => (estimates y hy z hz).1.le)).trans_lt (half_lt_self he),?_⟩
  apply lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos he).le _) (half_lt_self he)
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact (estimates a ha b hb).2.le

/-- The same stage-dependent threshold works for all genuine matched edges and
for every refinement of the current face. Both entire closed edges are in the
interior of the patch chart. The patch is contained in the physical face. -/
theorem actual_compact_rim_patches {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) (H : E ≃ₜ E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {τ : ℝ} {R Q : BingMovingFaceMesh.Complex},
      MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q →
      ∀ s ∈ rimEdges R (S ∩ face C),
        (∃ B : Set E, CompactPatch (face C) (Outer ∩ face C) (envelope (m₁.boundary false) s) B) ∧
        ∀ x ∈ simplex s, dist (m₁.boundary false x) x + τ/2 < δ →
          ∃ B : Set E, CompactPatch (face C) (Outer ∩ face C) (envelope (m₁.boundary false) s) B ∧
            diam B < ε ∧ diam (H.symm '' B) < ε := by
  obtain ⟨m⟩ := actual_model p
  obtain ⟨δ,hd,pay⟩ := small_patch_radius m p.face_disk.isPolyhedron.isCompact H he
  refine ⟨δ,hd,?_⟩
  intro τ R Q rows s hs
  let X := envelope (m₁.boundary false) s
  have hc : IsCompact X := ((row_envelope_bounds rows).compact s hs.1.1).1
  obtain ⟨z,hz⟩ := R.nonempty_of_mem_faces hs.1.1
  have hne : X.Nonempty := ⟨z,Or.inl (subset_convexHull ℝ (s : Set E) hz)⟩
  have inside : X ⊆ face C \ (Outer ∩ face C) := by
    intro y hy
    have mid : y ∈ (S ∩ face C) ∪ (T ∩ face C) := by
      rcases hy with h | h
      · exact Or.inl (hs.1.2 h)
      · exact Or.inr ((image_mono hs.1.2).trans (p.rim_image false).subset h)
    have hW := mid.elim And.right And.right
    refine ⟨hW,fun ho => ?_⟩
    have front := p.outer_frontier.symm.subset ho.1
    rw [BingSharedFacePhysical.two_cell_union] at front
    exact front.2 (mid.elim (fun h => p.interior_source h.1) (fun h => p.interior_target h.1))
  constructor
  · have mgc := hc.image_of_continuousOn (m.hg.isPiecewiseAffineOn.continuousOn.mono (inside.trans sdiff_subset))
    obtain ⟨r,br⟩ := mgc.isBounded.subset_ball (0 : Plane)
    obtain ⟨B,patch,_⟩ := patch_in_ball m hc hne inside br
    exact ⟨B,patch⟩
  · intro x hx cost
    exact pay X hc hne inside (((row_envelope_bounds rows).pointwise s hs.1.1 x hx).1.2.trans cost)

end RauzyN4.BingCompactRimPatch
