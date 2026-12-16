import RauzyN4.BingInheritedChart
import RauzyN4.BingSharedFacePhysical
import RauzyN4.BingBisectedTerminalCellsRims

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingInheritedChart

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching shared_subset_frontier FaceAtlas FacewiseTrace)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- The two boundary maps induce one PL map on the whole common disk. Its
two trace circles and their pullbacks are read in the chart of this motion. -/
structure SharedFaceTransport {C : Bool → Set E} {S T : Set E}
    (H : Chart S) {m : BoundaryMatching C S T} (g : CellMotion m) : Prop where
  face_ball : IsPLBall 2 (C false ∩ C true)
  face_pl : ∀ i, IsPLHomeomorphOn (m.boundary i) (C false ∩ C true) (C false ∩ C true)
  agree : EqOn (m.boundary false) (m.boundary true) (C false ∩ C true)
  face_image : ∀ i, m.boundary i '' (C false ∩ C true) = C false ∩ C true
  fixed_outer : ∀ i, EqOn (m.boundary i) id ((C false ∩ C true) ∩ frontier (⋃ j, C j))
  old_rim : ∀ i, (S ∩ C i) ∩ frontier (C i) = S ∩ (C false ∩ C true)
  new_rim : ∀ i, (T ∩ C i) ∩ frontier (C i) = T ∩ (C false ∩ C true)
  old_cap_inter : (S ∩ C false) ∩ (S ∩ C true) = S ∩ (C false ∩ C true)
  new_cap_inter : (T ∩ C false) ∩ (T ∩ C true) = T ∩ (C false ∩ C true)
  old_circle : IsPLSphere 1 (S ∩ (C false ∩ C true))
  new_circle : IsPLSphere 1 (T ∩ (C false ∩ C true))
  trace_pl : ∀ i, IsPLHomeomorphOn (m.boundary i)
    (S ∩ (C false ∩ C true)) (T ∩ (C false ∩ C true))
  inverse_face_pl : IsPLHomeomorphOn g.ambient.symm (C false ∩ C true) (C false ∩ C true)
  inverse_trace_pl : IsPLHomeomorphOn g.ambient.symm
    (T ∩ (C false ∩ C true)) (S ∩ (C false ∩ C true))
  forward : ∀ i, EqOn (fun x => (H.advance g).map (H.map.symm x))
    (m.boundary i) (C false ∩ C true)
  backward : ∀ i {x}, x ∈ C false ∩ C true →
    (H.advance g).map.symm (m.boundary i x) = H.map.symm x
  face_pullback : (H.advance g).map.symm '' (C false ∩ C true) =
    H.map.symm '' (C false ∩ C true)
  trace_pullback : (H.advance g).map.symm '' (T ∩ (C false ∩ C true)) =
    H.map.symm '' (S ∩ (C false ∩ C true))

private theorem cap_inter {C : Bool → Set E} (V : Set E) :
    (V ∩ C false) ∩ (V ∩ C true) = V ∩ (C false ∩ C true) := by
  ext x
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

private theorem shared_face_subset_frontier {C : Bool → Set E} {S T : Set E}
    (m : BoundaryMatching C S T) (i : Bool) : C false ∩ C true ⊆ frontier (C i) := by
  cases i with
  | false => exact shared_subset_frontier m (by decide : false ≠ true)
  | true => exact fun _ h => shared_subset_frontier m (by decide : true ≠ false) ⟨h.2,h.1⟩

/-- The common face is evaluated using the very ambient motion that advances
the current chart. The PL map is the restriction of either cell boundary map. -/
theorem shared_face_transport_of_motion {C : Bool → Set E} {S T : Set E}
    (H : Chart S) {m : BoundaryMatching C S T} (g : CellMotion m)
    (hW : IsPLBall 2 (C false ∩ C true)) (hS : IsPLSphere 2 S)
    (hs : S ⊆ interior (C false ∪ C true)) (ht : T ⊆ interior (C false ∪ C true)) :
    SharedFaceTransport H g := by
  let W := C false ∩ C true
  have subFront (i : Bool) : W ⊆ frontier (C i) := shared_face_subset_frontier m i
  have subCell (i : Bool) : W ⊆ C i := by
    cases i with
    | false => exact inter_subset_left
    | true => exact inter_subset_right
  have imgW (i : Bool) : m.boundary i '' W = W := by
    cases i with
    | false => exact m.face_image false true (by decide)
    | true => simpa only [W,inter_comm (C true) (C false)] using m.face_image true false (by decide)
  have facePL (i : Bool) : IsPLHomeomorphOn (m.boundary i) W W := by
    have h := (m.boundary_pl i).restrict hW.isPolyhedron (subFront i)
    rwa [imgW i] at h
  have hG (i : Bool) : EqOn g.ambient (m.boundary i) W := (g.skeleton i).mono (subFront i)
  obtain ⟨_,_,_,_,_,_,oldCircle,newCircle,_⟩ :=
    BingBisectedTerminalRims.complete_traces m hS hs ht false
  have imgTrace (i : Bool) : m.boundary i '' (S ∩ W) = T ∩ W := by
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := BingBisectedTerminalRims.complete_traces m hS hs ht i
    exact h
  have tracePL (i : Bool) : IsPLHomeomorphOn (m.boundary i) (S ∩ W) (T ∩ W) := by
    have h := (facePL i).restrict oldCircle.isPolyhedron inter_subset_right
    rwa [imgTrace i] at h
  have invFace : IsPLHomeomorphOn g.ambient.symm W W :=
    ((facePL false).congr (hG false)).homeomorph_symm
  have invTrace : IsPLHomeomorphOn g.ambient.symm (T ∩ W) (S ∩ W) :=
    ((tracePL false).congr ((hG false).mono inter_subset_right)).homeomorph_symm
  have pull {X Y : Set E} (hXY : g.ambient.symm '' Y = X) :
      (H.advance g).map.symm '' Y = H.map.symm '' X := by
    change (H.map.symm ∘ g.ambient.symm) '' Y = H.map.symm '' X
    rw [Set.image_comp,hXY]
  refine {
    face_ball := hW
    face_pl := facePL
    agree := m.agree false true (by decide)
    face_image := imgW
    fixed_outer := fun i _ hx => m.exterior_fixed i ⟨subCell i hx.1,hx.2⟩
    old_rim := BingSharedFacePhysical.complete_rim_eq m hs
    new_rim := BingSharedFacePhysical.complete_rim_eq m ht
    old_cap_inter := cap_inter S
    new_cap_inter := cap_inter T
    old_circle := oldCircle
    new_circle := newCircle
    trace_pl := tracePL
    inverse_face_pl := invFace
    inverse_trace_pl := invTrace
    forward := ?_
    backward := fun i _ hx => H.advance_skeleton_pullback g (subFront i hx)
    face_pullback := pull invFace.image_eq
    trace_pullback := pull invTrace.image_eq }
  intro i x hx
  change g.ambient (H.map (H.map.symm x)) = m.boundary i x
  rw [H.map.apply_symm_apply]
  exact hG i hx

theorem shared_face_transport {C : Bool → Set E} {S T : Set E}
    (H : Chart S) (m : BoundaryMatching C S T)
    (hW : IsPLBall 2 (C false ∩ C true)) (hS : IsPLSphere 2 S)
    (hs : S ⊆ interior (C false ∪ C true)) (ht : T ⊆ interior (C false ∪ C true)) :
    SharedFaceTransport H (cellMotion m) :=
  shared_face_transport_of_motion H (cellMotion m) hW hS hs ht

/-- The inverse chart at any point of the face, including any point of the
new trace, uses the inverse of either restricted boundary map. -/
theorem SharedFaceTransport.inverse_eval {C : Bool → Set E} {S T : Set E}
    {H : Chart S} {m : BoundaryMatching C S T} {g : CellMotion m}
    (d : SharedFaceTransport H g) (i : Bool) {y : E}
    (hy : y ∈ C false ∩ C true) :
    (H.advance g).map.symm y =
      H.map.symm (Function.invFunOn (m.boundary i) (C false ∩ C true) y) := by
  have hbij := (d.face_pl i).bijOn
  exact (congrArg (H.advance g).map.symm (hbij.invOn_invFunOn.2 hy).symm).trans
    (d.backward i (hbij.surjOn.mapsTo_invFunOn hy))

/-- In an actual planar cut the entire intrinsic boundary lies in the outer
frontier, so both cell maps fix every point of the face boundary. -/
theorem SharedFaceTransport.fixed_intrinsic {C : Bool → Set E} {S T : Set E}
    {H : Chart S} {m : BoundaryMatching C S T} {g : CellMotion m}
    (d : SharedFaceTransport H g) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (C false ∩ C true))
    (houter : q '' stdSimplexBoundary 2 ⊆ frontier (⋃ j, C j)) (i : Bool) :
    EqOn (m.boundary i) id (q '' stdSimplexBoundary 2) := by
  apply (d.fixed_outer i).mono
  intro x hx
  refine ⟨?_,houter hx⟩
  obtain ⟨z,hz,rfl⟩ := hx
  exact hq.bijOn.mapsTo hz.1

/-- A forced pair on the common disk pays the diameter of that disk in
physical space and in the exact updated inverse chart. -/
theorem SharedFaceTransport.pair_costs {C : Bool → Set E} {S T : Set E}
    {H : Chart S} {m : BoundaryMatching C S T} {g : CellMotion m}
    (d : SharedFaceTransport H g) {x y : E}
    (hx : x ∈ C false ∩ C true) (hy : y ∈ C false ∩ C true) :
    dist x y ≤ diam (C false ∩ C true) ∧
      dist ((H.advance g).map.symm x) ((H.advance g).map.symm y) ≤
        diam (H.map.symm '' (C false ∩ C true)) := by
  have hcompact := d.face_ball.isPolyhedron.isCompact
  refine ⟨dist_le_diam_of_mem hcompact.isBounded hx hy,?_⟩
  rw [← d.face_pullback]
  exact dist_le_diam_of_mem
    (hcompact.image (H.advance g).map.symm.continuous).isBounded
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- For two prescribed boundary images the inverse pair cost is exactly
the cost of their predecessors in the old chart. -/
theorem SharedFaceTransport.transported_pair_cost_eq {C : Bool → Set E} {S T : Set E}
    {H : Chart S} {m : BoundaryMatching C S T} {g : CellMotion m}
    (d : SharedFaceTransport H g) (i j : Bool) {x y : E}
    (hx : x ∈ C false ∩ C true) (hy : y ∈ C false ∩ C true) :
    dist ((H.advance g).map.symm (m.boundary i x)) ((H.advance g).map.symm (m.boundary j y)) =
      dist (H.map.symm x) (H.map.symm y) := by
  rw [d.backward i hx,d.backward j hy]

/-- A prescribed pair on the entire face forces these physical forward and
inherited inverse displacements in the output chart. -/
theorem SharedFaceTransport.forced_pair_displacements {C : Bool → Set E} {S T : Set E}
    {H : Chart S} {m : BoundaryMatching C S T} {g : CellMotion m}
    (d : SharedFaceTransport H g) (i : Bool) {x y : E}
    (hx : x ∈ C false ∩ C true) (hy : m.boundary i x = y) :
    dist ((H.advance g).map (H.map.symm x)) (H.map (H.map.symm x)) = dist y x ∧
    dist ((H.advance g).map.symm y) (H.map.symm y) = dist (H.map.symm x) (H.map.symm y) := by
  have hf : (H.advance g).map (H.map.symm x) = m.boundary i x := d.forward i hx
  have hb : (H.advance g).map.symm y = H.map.symm x := hy ▸ d.backward i hx
  exact ⟨by rw [hf,H.map.apply_symm_apply,hy],by rw [hb]⟩

/-- The common disk and the complete frontiers of its two adjacent cells. -/
def sharedFaceAtlasSets (C : Bool → Set E) : Option Bool → Set E
  | none => C false ∩ C true
  | some i => frontier (C i)

/-- A finite atlas for the same matching, with the common disk as an
explicit member of the cover of each frontier. -/
def SharedFaceTransport.faceAtlas {C : Bool → Set E} {S T : Set E}
    {H : Chart S} {m : BoundaryMatching C S T} {g : CellMotion m}
    (d : SharedFaceTransport H g) : FaceAtlas C (sharedFaceAtlasSets C) := by
  let W := C false ∩ C true
  let b : Option Bool → E → E := fun k => m.boundary (k.getD false)
  have subFront (i : Bool) : W ⊆ frontier (C i) := shared_face_subset_frontier m i
  have hclosed (i : Bool) : frontier (C i) ⊆ C i :=
    (m.ball i).isPolyhedron.isClosed.frontier_subset
  have sameW (i : Bool) : EqOn (m.boundary false) (m.boundary i) W := by
    cases i with
    | false => exact eqOn_refl _ _
    | true => exact d.agree
  have hmeet (i j : Bool) (hij : i ≠ j) : frontier (C i) ∩ frontier (C j) = W := by
    refine Subset.antisymm ?_ ?_
    · cases i <;> cases j
      · exact (hij rfl).elim
      · exact fun _ hx => ⟨hclosed false hx.1,hclosed true hx.2⟩
      · exact fun _ hx => ⟨hclosed false hx.2,hclosed true hx.1⟩
      · exact (hij rfl).elim
    · intro x hx
      exact ⟨subFront i hx,subFront j hx⟩
  refine {
    poly := ?_
    map := b
    face_pl := ?_
    edge_agree := ?_
    edge_image := ?_
    cover := ?_
    outer_fixed := ?_ }
  · intro k
    cases k with
    | none => exact d.face_ball.isPolyhedron
    | some i => exact ((m.ball i).isPLSphere_frontier (n := 2)).isPolyhedron
  · intro k
    cases k with
    | none => exact d.face_pl false
    | some i => exact m.boundary_pl i
  · intro k l
    cases k with
    | none =>
      cases l with
      | none => exact eqOn_refl _ _
      | some j => exact (sameW j).mono inter_subset_left
    | some i =>
      cases l with
      | none => exact (sameW i).symm.mono inter_subset_right
      | some j =>
        change EqOn (m.boundary i) (m.boundary j) (frontier (C i) ∩ frontier (C j))
        by_cases hij : i = j
        · subst j
          exact eqOn_refl _ _
        · rw [hmeet i j hij]
          exact (sameW i).symm.trans (sameW j)
  · intro k l
    cases k with
    | none =>
      cases l with
      | none =>
        change m.boundary false '' (W ∩ W) = W ∩ W
        rw [inter_self]
        exact d.face_image false
      | some j =>
        change m.boundary false '' (W ∩ frontier (C j)) = W ∩ frontier (C j)
        rw [inter_eq_left.mpr (subFront j)]
        exact d.face_image false
    | some i =>
      cases l with
      | none =>
        change m.boundary i '' (frontier (C i) ∩ W) = frontier (C i) ∩ W
        rw [inter_eq_right.mpr (subFront i)]
        exact d.face_image i
      | some j =>
        change m.boundary i '' (frontier (C i) ∩ frontier (C j)) =
          frontier (C i) ∩ frontier (C j)
        by_cases hij : i = j
        · subst j
          rw [inter_self]
          exact (m.boundary_pl i).image_eq
        · rw [hmeet i j hij]
          exact d.face_image i
  · intro i
    refine ⟨{k | k = none ∨ k = some i},?_⟩
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨some i,mem_iUnion.mpr ⟨Or.inr rfl,hx⟩⟩
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      obtain ⟨h,hxk⟩ := mem_iUnion.mp hk
      have hk' : k = none ∨ k = some i := h
      rcases hk' with rfl | rfl
      · exact subFront i hxk
      · exact hxk
  · intro k
    cases k with
    | none => exact d.fixed_outer false
    | some i => exact fun _ hx => m.exterior_fixed i ⟨hclosed i hx.1,hx.2⟩

/-- Each atlas member uses the same complete rim transport wherever a cap
rim meets it. The shared disk and both frontiers contain the entire rim. -/
theorem SharedFaceTransport.facewiseTrace {C : Bool → Set E} {S T : Set E}
    {H : Chart S} {m : BoundaryMatching C S T} {g : CellMotion m}
    (d : SharedFaceTransport H g) (i : Bool) : FacewiseTrace d.faceAtlas S T i := by
  rcases m.trace i with h | ⟨r,s,hr,hs,hrim,hsim,_⟩
  · exact Or.inl h
  refine Or.inr ⟨r,s,hr,hs,hrim,hsim,?_⟩
  have oldEq := hrim.symm.trans (d.old_rim i)
  have newEq := hsim.symm.trans (d.new_rim i)
  have covers (k : Option Bool) : C false ∩ C true ⊆ sharedFaceAtlasSets C k := by
    cases k with
    | none => exact Subset.rfl
    | some j => exact shared_face_subset_frontier m j
  intro k
  have oldCover : S ∩ (C false ∩ C true) ⊆ sharedFaceAtlasSets C k :=
    inter_subset_right.trans (covers k)
  have newCover : T ∩ (C false ∩ C true) ⊆ sharedFaceAtlasSets C k :=
    inter_subset_right.trans (covers k)
  rw [oldEq,newEq,inter_eq_left.mpr oldCover,inter_eq_left.mpr newCover]
  cases k with
  | none => exact (d.trace_pl false).image_eq
  | some j => exact (d.trace_pl j).image_eq

end RauzyN4.BingInheritedChart
