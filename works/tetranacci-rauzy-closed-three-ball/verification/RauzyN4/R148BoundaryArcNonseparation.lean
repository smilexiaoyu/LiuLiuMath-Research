import RauzyN4.R148BoundaryLineObstacles
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! Proper compact subsets of a genuine original embedded circle admit
literal real coordinates and do not separate. No ambient planar chart. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryArcNonseparation
open R148BoundaryLineObstacles
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Compact subsets of an embedded original arc, not merely the whole arc. -/
theorem compact_subset_arc_avoiding_paths {a b : BoundarySpace} (η : Path a b)
    (hη : IsClosedEmbedding η) (K : Set BoundarySpace) (hK : IsCompact K)
    (hKη : K ⊆ range η) (x y : BoundarySpace) (hx : x ∉ K) (hy : y ∉ K) :
    JoinedIn Kᶜ x y := by
  let E := hη.isEmbedding.toHomeomorph
  let r : C(K,range η) := ⟨fun z => ⟨z.val,hKη z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let f : C(K,ℝ) := ⟨fun z => (E.symm (r z)).val,
    continuous_subtype_val.comp (E.symm.continuous.comp r.continuous)⟩
  have hf : Function.Injective f := by
    intro z w h
    have he : E.symm (r z) = E.symm (r w) := Subtype.ext h
    have hr := E.symm.injective he
    exact Subtype.ext (congrArg (fun a : range η => a.val) hr)
  exact compact_real_coordinate_avoiding_paths K hK f hf x y hx hy

theorem embedded_arc_avoiding_paths {a b : BoundarySpace} (η : Path a b)
    (hη : IsClosedEmbedding η) (x y : BoundarySpace)
    (hx : x ∉ range η) (hy : y ∉ range η) : JoinedIn (range η)ᶜ x y :=
  compact_subset_arc_avoiding_paths η hη _ (isCompact_range η.continuous)
    Subset.rfl x y hx hy

/-- An excluded parameter opens the circle into a real interval. The
resulting coordinate is continuous and injective on the actual compact subset. -/
theorem proper_circle_subset_real_coordinate (j : C(loopCircle,BoundarySpace))
    (hj : IsClosedEmbedding j) (K : Set BoundarySpace) (hKJ : K ⊆ range j)
    (hproper : K ≠ range j) : ∃ f : C(K,ℝ), Function.Injective f := by
  classical
  have hnot : ¬ range j ⊆ K := fun h => hproper (subset_antisymm hKJ h)
  obtain ⟨z,hz,hzK⟩ := not_subset.mp hnot
  obtain ⟨q,rfl⟩ := hz
  obtain ⟨a,_,ha⟩ := AddCircle.eq_coe_Ico q
  let E := hj.isEmbedding.toHomeomorph
  let r : C(K,range j) := ⟨fun x => ⟨x.val,hKJ x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let c : C(K,loopCircle) := (E.symm : C(_, _)).comp r
  have hc (x : K) : c x ≠ (a : loopCircle) := by
    intro he
    have hback : j (c x) = x.val := congrArg Subtype.val (E.apply_symm_apply (r x))
    rw [he,ha] at hback
    exact hzK (hback ▸ x.property)
  let P := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  let u : C(K,P.target) := ⟨fun x => ⟨c x,hc x⟩,c.continuous.subtype_mk _⟩
  let H := P.toHomeomorphSourceTarget.symm
  let f : C(K,ℝ) := ⟨fun x => (H (u x)).val,
    continuous_subtype_val.comp (H.continuous.comp u.continuous)⟩
  refine ⟨f,?_⟩
  intro x y h
  have he : u x = u y := H.injective (Subtype.ext h)
  have hec : c x = c y := congrArg (fun z : P.target => z.val) he
  have her : r x = r y := E.symm.injective hec
  exact Subtype.ext (congrArg (fun z : range j => z.val) her)

/-- Every actual point pair outside a proper compact subset of the circle
can be joined without meeting that entire subset. -/
theorem proper_compact_circle_subset_avoiding_paths (j : C(loopCircle,BoundarySpace))
    (hj : IsClosedEmbedding j) (K : Set BoundarySpace) (hK : IsCompact K)
    (hKJ : K ⊆ range j) (hproper : K ≠ range j)
    (x y : BoundarySpace) (hx : x ∉ K) (hy : y ∉ K) : JoinedIn Kᶜ x y := by
  obtain ⟨f,hf⟩ := proper_circle_subset_real_coordinate j hj K hKJ hproper
  exact compact_real_coordinate_avoiding_paths K hK f hf x y hx hy

end RauzyN4.R148BoundaryArcNonseparation
