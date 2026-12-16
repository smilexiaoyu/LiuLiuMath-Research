import RauzyN4.R148NineVertexSupport
import RauzyN4.R148AmbientMacroStages

/-! Common-point witnesses for whole intersections of actual old body labels,
in the coordinates of the nested reference. -/
noncomputable section

namespace RauzyN4.PlanarLiteralBinding

open Set Coloured R148LiteralMacroVertexOracle R148SteppedSurfaceProjection
open R148EqualDepthMacroTranslation R148OriginalStripTable R148CompleteMacroContexts
open R148MarkedNeighbourParents R148GlobalFacetParents R148NineVertexSupport
open R148AmbientMacroCover R148AmbientMacroStages

set_option autoImplicit false

abbrev FacetLabel := R148LiteralMacroVertexOracle.Address

private theorem slot_of_meeting (d : Context) (z : Z4) (h : InInterval d (height z))
    (y : stablePlane) (hy : y ∈ body 3 (z, sourceColour d))
    (t : FacetLabel) (ht : y ∈ body 3 t) :
    ∃ u : Neighbour, active d u = true ∧ wPlacement z u = t := by
  rcases t with ⟨q,i⟩
  have ez : translateRoot z (0, sourceColour d) = (z, sourceColour d) := by
    simp [translateRoot]
  have eq : z + (q - z) = q := by abel
  have et : translateRoot z (q-z,i) = (q,i) := Prod.ext eq rfl
  obtain ⟨_, src⟩ := (mem_body_iff 3 (z,sourceColour d) y).mp hy
  obtain ⟨valid, dst⟩ := (mem_body_iff 3 (q,i) y).mp ht
  have l := (projected_translate_mem z (0,sourceColour d) 3 y.val).mp (ez.symm ▸ src)
  have r := (projected_translate_mem z (q-z,i) 3 y.val).mp (et.symm ▸ dst)
  have heightOK : 0 ≤ height z + height (q-z) ∧
      height z + height (q-z) < R148SteppedSurfaceProjection.weight i := by
    rw [← height_addition, eq]
    exact valid
  obtain ⟨k,hk,hm⟩ := (entire_projected_context d _ h (q-z) i).mp
    ⟨heightOK, _, l, r⟩
  exact ⟨(k,i), hm, Prod.ext ((congrArg (z+·) hk).trans eq) rfl⟩

/-- A single old point covers every coarse label whose macro-twelve body
meets this fine macro-three body, even when the contact points differ. The
output witness is in macro-three coordinates. -/
theorem nine_body_contacts (p : FacetLabel) (valid : ValidFacet p.1 p.2) :
    ∃ v : stablePlane, ∀ s : FacetLabel, (body 3 p ∩ body 12 s).Nonempty →
      v ∈ body 3 s := by
  let a := ancestor p 9
  have ha : ValidFacet a.1 a.2 := ancestor_valid p valid 9
  obtain ⟨c,ec,hc⟩ := intervals_cover a.2 (height a.1) ha
  have before : p ∈ tiles a 9 := (mem_tiles_iff a p 9).mpr (ancestor_reaches p valid 9)
  have hp : p ∈ tiles (a.1, sourceColour c) 9 := by simpa only [ec] using before
  obtain ⟨d,ed,hd,w,_,_,hw⟩ := actual_nine_support a.1 c hc p hp
  let v := latticeVec (w.2.1 + linearIter a.1 3)
  refine ⟨⟨P v,total_P v⟩,?_⟩
  rintro s ⟨x, hxp, hxs⟩
  have hs := ((mem_body_iff 12 s x).mp hxs).1
  obtain ⟨t,ht,hxt⟩ := (body_split s hs 9 3 x).mp hxs
  have src : x ∈ body 3 (p.1,sourceColour d) := by simpa only [ed] using hxp
  obtain ⟨u,hu,eu⟩ := slot_of_meeting d p.1 hd x src t hxt
  have anc := ancestor_of_descendant hs ((mem_tiles_iff s t 9).mp ht)
  have hv := hw u hu
  rw [eu,anc] at hv
  exact (mem_body_iff 3 s _).mpr ⟨hs, v, hv, rfl⟩

/-- Whole closed label intersections in one fixed realization of the
original nested subdivision. -/
def labelCell (g : Ambient) (a : ℕ → Ambient) (j : ℕ) (L : Set FacetLabel) :
    Set stablePlane := {x | ∀ s ∈ L, x ∈ model g a j s}

def labelUnion (g : Ambient) (a : ℕ → Ambient) (j : ℕ) (rows : Set (Set FacetLabel)) :
    Set stablePlane := {x | ∃ L ∈ rows, x ∈ labelCell g a j L}

/-- One reference point belongs to every old closed label cell met by
the entire fine body. The reference can include arbitrary old-body
preserving corrections, shared by all the cells. -/
theorem nine_model_contacts {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) (j : ℕ) (p : FacetLabel) (hp : ValidFacet p.1 p.2) :
    ∃ v : stablePlane, ∀ L : Set FacetLabel,
      (model g a (j+9) p ∩ labelCell g a j L).Nonempty → v ∈ labelCell g a j L := by
  obtain ⟨v,hv⟩ := nine_body_contacts p hp
  refine ⟨(raw g a j).symm v,?_⟩
  rintro L ⟨x,hxp,hx⟩ s hs
  have atOld : raw g a j x ∈ body 3 s := hx s hs
  have valid := ((mem_body_iff 3 s _).mp atOld).1
  have atNew : raw g a (j+9) x ∈ body 12 s := by
    rw [← raw_later hg ha s valid j 9]
    exact mem_image_of_mem _ (hx s hs)
  change raw g a j ((raw g a j).symm v) ∈ body 3 s
  rw [(raw g a j).apply_symm_apply]
  exact hv s ⟨raw g a (j+9) x,hxp,atNew⟩

/-- This gives a simultaneous witness for arbitrary unions of whole
closed old strata, at all later depths. No separation table is input. -/
theorem later_model_contacts {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) (j r : ℕ) (p : FacetLabel) (hp : ValidFacet p.1 p.2) :
    ∃ v : stablePlane, ∀ rows : Set (Set FacetLabel),
      (model g a (j+9+r) p ∩ labelUnion g a j rows).Nonempty → v ∈ labelUnion g a j rows := by
  let q := ancestor p r
  have hq : ValidFacet q.1 q.2 := ancestor_valid p hp r
  have ht : p ∈ tiles q r := (mem_tiles_iff q p r).mpr (ancestor_reaches p hp r)
  obtain ⟨v,hv⟩ := nine_model_contacts hg ha j q hq
  refine ⟨v,?_⟩
  rintro rows ⟨x,hx,L,hL,xc⟩
  have prev := (nested_addresses hg ha q hq (j+9) r x).mpr ⟨p,ht,hx⟩
  exact ⟨L,hL,hv L ⟨x,prev,xc⟩⟩

/-- Each entire fine body, and hence every subset of it, misses at least
one of two disjoint unions of closed old label intersections. -/
theorem opposite_paths_excluded {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) (j r : ℕ) (p : FacetLabel) (hp : ValidFacet p.1 p.2)
    (A B : Set (Set FacetLabel)) (apart : Disjoint (labelUnion g a j A) (labelUnion g a j B))
    (hits : (model g a (j+9+r) p ∩ labelUnion g a j A).Nonempty) :
    Disjoint (model g a (j+9+r) p) (labelUnion g a j B) := by
  obtain ⟨v,hv⟩ := later_model_contacts hg ha j r p hp
  exact disjoint_left.mpr fun x hx hB => disjoint_left.mp apart (hv A hits) (hv B ⟨x,hx,hB⟩)

end RauzyN4.PlanarLiteralBinding
