import RauzyN4.R148ActualStoppedRimAmbient
import RauzyN4.R148ActualDeepTable
import RauzyN4.R148ActualGenuineFaceReader

/-! Assemble the stopped-ball extension and the locally finite coarse
exterior. The only varying inputs left are a two-dimensional named
reference patch and its reading of genuine closed macro faces. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.R148ActualCanonicalGeometry

open R148AdaptiveBlockCoordinates R148AdaptiveCanonicalTransport R148AdaptiveFiniteGeometry
open R148AdaptiveFrozenSequence R148AdaptiveRootPartition R148AdaptivePlanarRead R148AmbientMacroStages
open R148LiteralFrameRealization BingLiteralPLFrameRealization R148ColourThreeSourceChart
open R148ActualMarkedStopping R148ActualStoppedHierarchy R148ActualFirstStops R148ActualStoppedBallLayer
open R148ActualStoppedRimAmbient R148ActualDeepTable R148ActualGenuineFaceReader R148PhysicalAmbientModelCells
open R148LiteralPhysicalStageTerminal BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

private theorem root_image {S : State} (root : Root S) (Q : E3 ≃ₜ E3) (hold : Holds S Q) :
    Q '' sourceSolid = sourceSolid := by
  apply image_set_of_mem_iff
  intro x
  constructor
  · intro hx
    obtain ⟨s,hs,hit⟩ := marked_cover S root hx
    exact marked_inside S root hs ((in_set Q (hold s) x).mp hit)
  · intro hx
    obtain ⟨s,hs,hit⟩ := marked_cover S root hx
    exact marked_inside S root hs ((in_set Q (hold s) x).mpr hit)

private theorem old_sets {S : State} (root : Root S) (c : Stops S) (G : Source ≃ₜ Source)
    (cells : ∀ i, G '' c.cell i = c.cell i) (A Q : E3 ≃ₜ E3) (old : Holds S Q)
    (inside : ∀ z : Source, A z.val = (G z).val) (outside : EqOn A Q (interior sourceSolid)ᶜ) :
    Holds S A := by
  intro s
  by_cases hs : s.val ∈ mark S
  · obtain ⟨I,cover⟩ := c.old_union s hs
    have keep : G '' ((Subtype.val : Source → E3) ⁻¹' S.cell s) = Subtype.val ⁻¹' S.cell s := by
      rw [cover]
      simp only [Set.image_iUnion,cells]
    have sub := marked_inside S root hs
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let z : Source := ⟨x,sub hx⟩
      change A z.val ∈ S.cell s
      rw [inside]
      exact keep.subset ⟨z,hx,rfl⟩
    · intro hy
      let z : Source := ⟨y,sub hy⟩
      obtain ⟨w,hw,eq⟩ := keep.symm.subset (show z ∈ Subtype.val ⁻¹' S.cell s from hy)
      exact ⟨w.val,hw,(inside w).trans (congrArg Subtype.val eq)⟩
  · have same : EqOn A Q (S.cell s) := by
      intro x hx
      apply outside
      intro hi
      exact (outside_contact S root s hs hx (interior_subset hi)).2 hi
    exact same.image_eq.trans (old s)

theorem actual_extension {g : Ambient} (hg : Advances g) (g3 : FrameGeometry 3) (g4 : FrameGeometry 4)
    (cells : IndividualCells 3) (d : ℕ) (c : Stops (canonical g d))
    (v : Fin c.count ≃ ↥(cut colourThree.val d))
    (occ : ∀ i, c.cell i = (Subtype.val : Source → E3) ⁻¹' stopCell g 0 d (v i).val ∧
      c.wall i = {z : c.cell i | z.val.val ∈ frontier (stopCell g 0 d (v i).val)})
    (p : Reference) (patch : MarkedPatch (canonical g d) c p) (h : E3 → E3)
    (hh : IsPLHomeomorphOn h p.A.carrier p.A.carrier) (keep : ∀ L ∈ p.labels, h '' L=L) :
    Nonempty (Extension (canonical g d) c p h) := by
  classical
  let S := canonical g d
  have root := canonical_root hg d
  obtain ⟨u,stop,coarse,physical⟩ := placed_map patch h hh keep
  obtain ⟨closed,charts⟩ := first_stop_charts hg cells d c v occ
  obtain ⟨G,lower_eval,held⟩ := extend_inside c closed charts u stop
  obtain ⟨Q,old,rim_eval⟩ := extends_coarse hg g3 g4 S root c u coarse
  let qb : Source ≃ₜ Source := Q.subtype (in_set Q (root_image root Q old))
  let correction := G.trans qb.symm
  have fixed : EqOn correction id (Subtype.val ⁻¹' frontier sourceSolid) := by
    intro z hz
    let x : lower c := ⟨z,root_in_lower c hz⟩
    have agree : G z = qb z := by
      apply Subtype.ext
      change (G x.val).val=Q x.val.val
      rw [lower_eval x,rim_eval x hz]
    change qb.symm (G z)=z
    rw [agree,qb.symm_apply_apply]
  obtain ⟨L,leval,exterior⟩ := extend_by_identity sourceSolid source_compact.isClosed correction fixed
  let A := L.trans Q
  have inside (z : Source) : A z.val=(G z).val := by
    change Q (L z.val)=(G z).val
    rw [leval]
    exact congrArg Subtype.val (qb.apply_symm_apply (G z))
  have outside : EqOn A Q (interior sourceSolid)ᶜ := by
    intro x hx
    change Q (L x)=Q x
    exact congrArg Q (exterior hx)
  have lower_image : G '' lower c = lower c := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [lower_eval ⟨z,hz⟩]
      exact (u ⟨z,hz⟩).property
    · intro hy
      obtain ⟨w,ew⟩ := u.surjective ⟨y,hy⟩
      exact ⟨w.val,w.property,(lower_eval w).trans (congrArg Subtype.val ew)⟩
  let within (i : Fin c.count) := G.subtype (in_set G (held i))
  refine ⟨⟨A,old_sets root c G held A Q old inside outside,within,?_,?_,?_⟩⟩
  · intro i x
    exact inside x.val
  · intro i
    apply image_set_of_mem_iff
    intro z
    rw [← mem_lower_iff c i z,← mem_lower_iff c i (within i z)]
    exact in_set G lower_image z.val
  · intro x hx
    let w := patch.chart ⟨x,hx⟩
    calc
      A (p.placement x) = A w.val.val := congrArg A (patch.value ⟨x,hx⟩).symm
      _ = (G w.val).val := inside w.val
      _ = (u w).val.val := congrArg Subtype.val (lower_eval w)
      _ = p.placement (h x) := physical ⟨x,hx⟩

def actualStops {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ) :
    Stops (canonical g d) := (exists_first_stops hg cells d).choose

def actualIndex {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ) :
    Fin (actualStops hg cells d).count ≃ ↥(cut colourThree.val d) :=
  (exists_first_stops hg cells d).choose_spec.choose

theorem actualOccurrences {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ)
    (i : Fin (actualStops hg cells d).count) :
    (actualStops hg cells d).cell i =
      (Subtype.val : Source → E3) ⁻¹' stopCell g 0 d (actualIndex hg cells d i).val ∧
    (actualStops hg cells d).wall i =
      {z : (actualStops hg cells d).cell i | z.val.val ∈ frontier (stopCell g 0 d (actualIndex hg cells d i).val)} :=
  (exists_first_stops hg cells d).choose_spec.choose_spec i

def from_named_patch {g : Ambient} (hg : Advances g) (g3 : FrameGeometry 3) (g4 : FrameGeometry 4)
    (cells : IndividualCells 3) (d : ℕ) (p : Reference)
    (patch : MarkedPatch (canonical g d) (actualStops hg cells d) p)
    (faces : ReadsGenuineWallFaces g d p) : Geometry g (canonical g d) where
  stops := actualStops hg cells d
  reference := p
  tables := actual_deep_table hg d _ (actualIndex hg cells d) (actualOccurrences hg cells d)
    p (reads_all_pairs g d p faces)
  extend := actual_extension hg g3 g4 cells d _ (actualIndex hg cells d)
    (actualOccurrences hg cells d) p patch

end RauzyN4.R148ActualCanonicalGeometry
