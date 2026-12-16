import RauzyN4.PlanarOriginalWallLevels
import RauzyN4.PlanarOriginalNineContact

/-! Transport of the original nine-step support into the same regional
coordinates used by the dart drawing. The coordinate only has to be
injective on the region. Support points live in that region whenever
an indexed old edge is met. -/
noncomputable section
open Set
namespace RauzyN4.PlanarOriginalRegionalSupport
open PlanarOriginalWallLevels PlanarLiteralBinding R148AmbientMacroCover R148SteppedSurfaceProjection
open R148AmbientMacroStages R148GlobalFacetParents R148LiteralMacroVertexOracle
open R148ActualStoppedHierarchy R148LiteralFrameRealization R148ActualSphereCompactification
open BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
set_option autoImplicit false

def oldSet (g : Ambient) (k : ℕ) (L : Set Addr) : Set E3 :=
  {x | ∀ s ∈ L, x ∈ cellAt g k s}

theorem nine_canonical {g : Ambient} (hg : Advances g) (k r : ℕ) (p : Addr) (valid : ValidFacet p.1 p.2) :
    ∃ v : E3, ∀ L : Set Addr, (cellAt g (k+9+r) p ∩ oldSet g k L).Nonempty → v ∈ oldSet g k L := by
  let a := ancestor p r
  have va := ancestor_valid p valid r
  have reach : p ∈ tiles a r := (mem_tiles_iff a p r).mpr (ancestor_reaches p valid r)
  obtain ⟨v,hv⟩ := nine_body_contacts a va
  refine ⟨(R148ActualStoppedHierarchy.level g k).symm v,?_⟩
  rintro L ⟨x,fx,hx⟩ s hs
  have old := hx s hs
  have validS := ((mem_body_iff 3 s _).mp old).1
  have close : x ∈ cellAt g (k+9) a := (R148ActualStoppedHierarchy.descendants hg (k+9) r a va x).mpr ⟨p,reach,fx⟩
  rw [old_image hg k 9 s validS] at old
  change R148ActualStoppedHierarchy.level g k ((R148ActualStoppedHierarchy.level g k).symm v) ∈ R148AmbientMacroCover.body 3 s
  rw [Homeomorph.apply_symm_apply]
  exact hv s ⟨R148ActualStoppedHierarchy.level g (k+9) x,close,old⟩

abbrev Parent := {p : Addr // ValidFacet p.1 p.2}

def regionalBody {X : Type} (g : Ambient) (k : ℕ) (D : Set X) (φ : X → E3) (p : Parent) : Set X :=
  D ∩ φ ⁻¹' cellAt g k p.val

/-- A shared witness exists in plane coordinates, even for a chart defined
only on the one regional disk. The support index s may range over arbitrary
old complete edges; neither a support point nor an excluded path is input. -/
theorem regional_witness {X S : Type} [Nonempty X] {g : Ambient} (hg : Advances g) (k r : ℕ)
    (D : Set X) (φ : X → E3) (inj : InjOn φ D)
    (edge : S → Set X) (inD : ∀ s, edge s ⊆ D) (row : S → Set Addr)
    (eq : ∀ s, φ '' edge s = oldSet g k (row s)) (p : Parent) :
    ∃ w : X, ∀ s, (regionalBody g (k+9+r) D φ p ∩ edge s).Nonempty → w ∈ edge s := by
  classical
  obtain ⟨v,hv⟩ := nine_canonical hg k r p.val p.property
  have all (s : S) (hit : (regionalBody g (k+9+r) D φ p ∩ edge s).Nonempty) :
      v ∈ φ '' edge s := by
    obtain ⟨x,hx,he⟩ := hit
    rw [eq]
    exact hv (row s) ⟨φ x,hx.2,(eq s).subset (mem_image_of_mem φ he)⟩
  by_cases hit : ∃ s, (regionalBody g (k+9+r) D φ p ∩ edge s).Nonempty
  · obtain ⟨e,he⟩ := hit
    obtain ⟨w,hw,eqw⟩ := all e he
    refine ⟨w,?_⟩
    intro s h
    obtain ⟨t,ht,eqt⟩ := all s h
    exact (inj (inD e hw) (inD s ht) (eqw.trans eqt.symm)).symm ▸ ht
  · exact ⟨Classical.choice (inferInstance : Nonempty X),fun s h => (hit ⟨s,h⟩).elim⟩

theorem row_body (g : Ambient) (l : ℕ) (f : Row 2) :
    ∃ p : Parent, whole g l f ⊆ cellAt g l p.val := by
  obtain ⟨y,hy⟩ := f.property.1
  have covered : y ∈ ⋃ a, body 3 a := by rw [iUnion_body]; trivial
  obtain ⟨a,ha⟩ := mem_iUnion.mp covered
  have am : a ∈ f.val := hy ▸ (show a ∈ name 3 y from ha)
  exact ⟨⟨a,((mem_body_iff 3 a y).mp ha).1⟩,fun x hx => ((whole_iff g l f x).mp hx) am⟩

/-- These are exactly GateFrame.parent and GateFrame.inEdge on a regional
drawing made of whole original faces. Each parent is an actual valid
absolute body. k may be the depth of the two complete depth-27 gates. -/
theorem regional_parent_fields {X S F : Type} [Nonempty X] {g : Ambient} (hg : Advances g) (k r : ℕ)
    (D : Set X) (φ : X → E3) (inj : InjOn φ D)
    (edge : S → Set X) (inD : ∀ s, edge s ⊆ D) (row : S → Set Addr)
    (eq : ∀ s, φ '' edge s = oldSet g k (row s))
    (face : F → Row 2) (tile : F → Set X) (tileIn : ∀ f, tile f ⊆ D)
    (actual : ∀ f, MapsTo φ (tile f) (whole g (k+9+r) (face f))) :
    ∃ support : Parent → X → Set X,
      (∀ f, ∃ p : Parent, tile f ⊆ regionalBody g (k+9+r) D φ p ∧
        ∃ v, ∀ x ∈ tile f, v ∈ support p x) ∧
      ∀ p s x, x ∈ regionalBody g (k+9+r) D φ p → x ∈ edge s → support p x ⊆ edge s := by
  classical
  choose w hw using regional_witness hg k r D φ inj edge inD row eq
  refine ⟨fun p _ => {w p},?_,?_⟩
  · intro f
    obtain ⟨p,hp⟩ := row_body g (k+9+r) (face f)
    exact ⟨p,fun x hx => ⟨tileIn f hx,hp (actual f hx)⟩,w p,fun _ _ => rfl⟩
  · intro p s x hx he
    exact singleton_subset_iff.mpr (hw p s ⟨x,hx,he⟩)

end RauzyN4.PlanarOriginalRegionalSupport
