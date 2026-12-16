import RauzyN4.RecursiveExtensorOperator
import RauzyN4.ClosedCarrierSkeletonExtension

/-! Construct the simultaneous extension operator from exact original covers.
The only absolute extensor inputs are PROPER intersections. No original
single child or parent is assumed to be an ANR, an extensor or contractible.
Every source overlap is anchored before any recursive choice is made. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.RecursiveExtensor
universe u v
set_option maxHeartbeats 7000000
variable {S : Type v} (D : Family S)

structure Atlas where
  cover : ∀ s : S,ClosedCarrier.Cover (V := Slot) (D.K s)
  next : S → Slot → S
  shift : S → Slot → Z4
  image : ∀ s i,((cover s).sets i).Nonempty →
    (cover s).sets i=branchAffine (shift s i) '' D.K (next s i)
  proper : ∀ s (t : Finset Slot),2≤ t.card →
    (ClosedCarrier.joint (cover s).sets t).Nonempty →
    TietzeExtension.{u,0} (ClosedCarrier.joint (cover s).sets t)
  bound : ℝ
  shift_bound : ∀ s i,‖proj (shift s i)‖≤ bound

namespace Atlas
variable {D} (T : Atlas.{u,v} D)

theorem plan_exists (p : Problem.{u,v} D) : Nonempty (Plan D T.bound p) := by
  letI : TopologicalSpace p.Source := p.topology
  letI : NormalSpace p.Source := p.normal
  let C := T.cover p.state
  let f : C(p.A,D.K p.state) := ⟨fun a => ⟨p.boundary a,p.boundary_mem a⟩,
    p.boundary.continuous.subtype_mk _⟩
  let R := Classical.choice (C.exists_refinement p.A p.closed f)
  have hf : ClosedCarrier.Compatible R.piece C.sets p.A p.boundary := by
    intro a i hai
    exact (R.trace a i).mp hai
  obtain ⟨E,hE⟩ := ClosedCarrier.extend_overlap_skeleton R.piece C.sets R.closed R.positive
    (T.proper p.state) p.A p.closed p.boundary hf
  have htarget (i : Slot) (x : R.piece i) (hx : x.val∈E.domain) : E.map ⟨x.val,hx⟩∈C.sets i :=
    E.compatible ⟨x.val,hx⟩ i x.property
  have hnorm (i : Slot) (x : R.piece i) (hx : x.val∈E.domain) :
      G (E.map ⟨x.val,hx⟩-proj (T.shift p.state i))∈D.K (T.next p.state i) := by
    have hm := htarget i x hx
    have he := T.image p.state i ⟨E.map ⟨x.val,hx⟩,hm⟩
    rw [he] at hm
    obtain ⟨y,hy,hyy⟩ := hm
    rw [← hyy]
    change G (proj (T.shift p.state i)+H y-proj (T.shift p.state i))∈_
    rw [add_sub_cancel_left,G_H,P_eq_self (D.plane _ hy)]
    exact hy
  have hrestore (i : Slot) (x : R.piece i) (hx : x.val∈E.domain) :
      branchAffine (T.shift p.state i) (G (E.map ⟨x.val,hx⟩-proj (T.shift p.state i)))=E.map ⟨x.val,hx⟩ := by
    have hm := htarget i x hx
    rw [T.image p.state i ⟨_,hm⟩] at hm
    obtain ⟨y,hy,he⟩ := hm
    rw [← he]
    change branchAffine (T.shift p.state i) (G (proj (T.shift p.state i)+H y-proj (T.shift p.state i)))=
      branchAffine (T.shift p.state i) y
    rw [add_sub_cancel_left,G_H,P_eq_self (D.plane _ hy)]
  have childNormal (i : Slot) : NormalSpace (R.piece i) :=
    @Topology.IsClosedEmbedding.normalSpace (R.piece i) p.Source
      (@instTopologicalSpaceSubtype p.Source (R.piece i) p.topology) p.topology p.normal
      (@Subtype.val p.Source (R.piece i))
      (@Topology.IsClosedEmbedding.subtypeVal p.Source p.topology (R.piece i) (R.closed i))
  let child : Slot → Problem.{u,v} D := fun i => {
    state := T.next p.state i
    Source := R.piece i
    topology := TopologicalSpace.induced (Subtype.val : R.piece i → p.Source) p.topology
    normal := childNormal i
    A := Subtype.val ⁻¹' E.domain
    closed := E.closed.preimage continuous_subtype_val
    boundary := {
      toFun x := G (E.map ⟨x.val.val,x.property⟩-proj (T.shift p.state i))
      continuous_toFun := continuous_G.comp ((E.map.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).sub continuous_const) }
    boundary_mem := fun x => hnorm i x.val x.property }
  let coordinate : ∀ i,C(R.piece i,(child i).Source) := fun _ => ContinuousMap.id _
  refine ⟨{
    piece := R.piece
    closed := R.closed
    covers := R.covers
    child := child
    coordinate := coordinate
    shift := T.shift p.state
    shift_bound := T.shift_bound p.state
    subset := ?_
    boundary := ?_
    overlap := ?_ }⟩
  · intro i hnon
    obtain ⟨x,hx⟩ := hnon
    have hc : (C.sets i).Nonempty := by
      obtain ⟨y,hy⟩ := R.positive {i} ⟨x,by intro j hj;simpa only [Finset.mem_singleton.mp hj] using hx⟩
      exact ⟨y,hy i (Finset.mem_singleton_self i)⟩
    rw [← T.image p.state i hc]
    intro y hy
    rw [C.covers]
    exact mem_iUnion.mpr ⟨i,hy⟩
  · intro i a hai
    refine ⟨⟨⟨a.val,hai⟩,E.contains a.property⟩,rfl,?_⟩
    exact (hrestore i ⟨a.val,hai⟩ (E.contains a.property)).trans (E.agrees a)
  · intro i j hij x hi hj
    have hcard : 2≤({i,j} : Finset Slot).card := by simp [hij]
    have hxE : x∈E.domain := hE {i,j} hcard (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hi
      · have hk' : k=j := Finset.mem_singleton.mp hk
        simpa only [hk'] using hj)
    refine ⟨⟨⟨x,hi⟩,hxE⟩,⟨⟨x,hj⟩,hxE⟩,rfl,rfl,?_⟩
    exact (hrestore i ⟨x,hi⟩ hxE).trans (hrestore j ⟨x,hj⟩ hxE).symm

/-- Chosen from the just-proved existence theorem, not an extra hypothesis. -/
def plan (p : Problem.{u,v} D) : Plan D T.bound p := Classical.choice (T.plan_exists p)

end Atlas
end RauzyN4.RecursiveExtensor
