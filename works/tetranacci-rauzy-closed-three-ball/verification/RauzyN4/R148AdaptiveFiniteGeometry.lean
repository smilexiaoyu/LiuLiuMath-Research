import RauzyN4.R148AdaptivePlanarRead
import RauzyN4.BingStoppedCellProtection

/-! Finite, metric-free marked data for a single frozen block. Deep tables
are selected without knowing the surface edit, the mesh, or any protected
compact set. Distances and cap homeomorphisms are absent from these tables. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.R148AdaptiveFiniteGeometry

open R148AmbientMacroStages R148AdaptiveBlockCoordinates R148AdaptiveFrozenSequence
open R148AdaptiveRootPartition R148AdaptivePlanarRead R148PhysicalAmbientModelCells
open R148GlobalFacetParents R148LiteralPhysicalStageTerminal R148ColourThreeSourceChart
open BingPhysicalColouredTileTransport BingStoppedCellProtection

set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Source := ↥sourceSolid
def rim : Set Source := Subtype.val ⁻¹' frontier sourceSolid

structure Stops (S : State) where
  count : ℕ
  cell : Fin count → Set Source
  closed : ∀ i, IsClosed (cell i)
  cover : ⋃ i, cell i = univ
  wall : ∀ i, Set (cell i)
  meet : ∀ i j, i ≠ j → ∀ (x : Source) (hi : x ∈ cell i), x ∈ cell j → (⟨x,hi⟩ : cell i) ∈ wall i
  trace_in : ∀ i, (Subtype.val : cell i → Source) ⁻¹' rim ⊆ wall i
  trace_chart : ∀ i, (Subtype.val : cell i → Source) ⁻¹' rim = ∅ ∨
    Nonempty (TraceChart (cell i) (wall i) ((Subtype.val : cell i → Source) ⁻¹' rim))
  old_union : ∀ s : ValidAddress, s.val ∈ mark S → ∃ I : Set (Fin count),
    (Subtype.val : Source → E3) ⁻¹' S.cell s = ⋃ i ∈ I, cell i

def location {S : State} (c : Stops S) (i : Fin c.count) (x : c.cell i) : E3 := x.val.val

/-- Finite table before any planar edit. The frame of *each* second stop
is connected (or empty), with at most 82 closed pieces. A piece may be an
edge or a vertex of its containing closed reference face. -/
structure Deep (g : Ambient) (S : State) (c : Stops S) (p : Reference) (N : ℕ) where
  length : ℕ
  positive : 0 < length
  a : Fin c.count → ℕ
  b : Fin c.count → ℕ
  W : ∀ i, Fin (a i) → Set (c.cell i)
  V : ∀ i, Fin (b i) → Set (c.cell i)
  parent : ∀ i, Fin (a i) → Fin (b i)
  compact : ∀ i w, IsCompact (W i w)
  nesting : ∀ i w, W i w ⊆ V i (parent i w)
  frames : ∀ i v, ∃ (n : ℕ) (P : Fin n → Set (c.cell i)), n ≤ 82 ∧
    V i v ∩ c.wall i = ⋃ k, P k ∧ (∀ k, IsClosed (P k)) ∧
    (∀ k, ∃ j ≥ N, ∃ f : p.A.face j, location c i '' P k ⊆ p.placement '' p.A.closedFace j f) ∧
    IsPreconnected (V i v ∩ c.wall i)
  finest : ∀ s : ValidAddress, ancestor s.val (S.depth+length) = colourThree.val →
    ∃ i w, location c i '' W i w = preliminary g S length s
  pair : ∀ s t : ValidAddress, ancestor s.val (S.depth+length) = colourThree.val →
    ancestor t.val (S.depth+length) ≠ colourThree.val →
    (preliminary g S length s ∩ preliminary g S length t).Nonempty →
    ∃ j ≥ N, ∃ f : p.A.face j, preliminary g S length s ∩ preliminary g S length t ⊆
      p.placement '' p.A.closedFace j f

/-- A surface map extended through the old closed balls. Its restriction
to a named first stop is recorded so that deep tables can be transported
without a PL hypothesis on the current source coordinates. -/
structure Extension (S : State) (c : Stops S) (p : Reference) (h : E3 → E3) where
  ambient : E3 ≃ₜ E3
  old : Holds S ambient
  localMap : ∀ i, c.cell i ≃ₜ c.cell i
  eval : ∀ i x, ambient (location c i x) = location c i (localMap i x)
  wall : ∀ i, localMap i '' c.wall i = c.wall i
  patch : ∀ x ∈ p.A.carrier, ambient (p.placement x) = p.placement (h x)

structure Geometry (g : Ambient) (S : State) where
  stops : Stops S
  reference : Reference
  tables : ∀ N, Nonempty (Deep g S stops reference N)
  extend : ∀ h : E3 → E3, IsPLHomeomorphOn h reference.A.carrier reference.A.carrier →
    (∀ L ∈ reference.labels, h '' L = L) → Nonempty (Extension S stops reference h)

theorem image_pair {X Y : Type*} (e : X → Y) (inj : Function.Injective e) (A B : Set X) :
    (e '' A) ∩ (e '' B) = e '' (A ∩ B) := by
  ext x
  constructor
  · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    have ab := inj (ea.trans eb.symm)
    exact ⟨a,⟨ha,ab.symm ▸ hb⟩,ea⟩
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,⟨a,hb,rfl⟩⟩

theorem placed {S : State} {c : Stops S} {p : Reference} {h : E3 → E3}
    (e : Extension S c p h) {j : ℕ} {f : p.A.face j} {A : Set E3}
    (sub : A ⊆ p.placement '' p.A.closedFace j f) : e.ambient '' A ⊆ Whole p h j f := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := sub hy
  exact ⟨x,hx,(e.patch x (p.A.faces_in j f hx)).symm⟩

theorem transported_frame {g : Ambient} {S : State} {c : Stops S} {p : Reference} {N : ℕ}
    (d : Deep g S c p N) {h : E3 → E3} (e : Extension S c p h) {δ : ℝ}
    (small : ∀ j ≥ N, ∀ f : p.A.face j, ∀ x ∈ Whole p h j f, ∀ y ∈ Whole p h j f, dist x y ≤ δ)
    (i : Fin c.count) (v : Fin (d.b i)) :
    ∃ (n : ℕ) (P : Fin n → Set (c.cell i)), n ≤ 82 ∧
      (e.localMap i '' d.V i v) ∩ c.wall i = ⋃ k, P k ∧ (∀ k, IsClosed (P k)) ∧
      (∀ k, ∀ x ∈ P k, ∀ y ∈ P k, dist x y ≤ δ) ∧
      IsPreconnected ((e.localMap i '' d.V i v) ∩ c.wall i) := by
  obtain ⟨n,P,hn,frame,closed,inc,conn⟩ := d.frames i v
  have inter : (e.localMap i '' d.V i v) ∩ c.wall i =
      e.localMap i '' (d.V i v ∩ c.wall i) := by
    rw [← image_pair (e.localMap i) (e.localMap i).injective,e.wall]
  rw [inter]
  refine ⟨n,fun k => e.localMap i '' P k,hn,?_,fun k => (e.localMap i).isClosedMap _ (closed k),?_,
    conn.image _ (e.localMap i).continuous.continuousOn⟩
  · rw [frame,Set.image_iUnion]
  · intro k
    obtain ⟨j,hj,f,sub⟩ := inc k
    have mapped (x : c.cell i) (hx : x ∈ P k) : location c i (e.localMap i x) ∈ Whole p h j f := by
      rw [← e.eval]
      exact placed e sub ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact small j hj f _ (mapped x hx) _ (mapped y hy)

end RauzyN4.R148AdaptiveFiniteGeometry
