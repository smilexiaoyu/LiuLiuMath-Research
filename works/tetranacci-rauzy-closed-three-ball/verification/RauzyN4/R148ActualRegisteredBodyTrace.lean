import RauzyN4.R148MarkedTraceConnectivity
import RauzyN4.R148AmbientMacroStages
import RauzyN4.R148MacroTilingFrontier

/-! The stored 375-state trace is the whole topological boundary contact
in the common unnormalised stable-plane tiling. Distinct witnesses of
projected membership are identified on the *translated valid surface*. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualRegisteredBodyTrace

open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148EqualDepthMacroTranslation
open R148AmbientMacroCover R148AmbientMacroStages R148GlobalFacetParents R148MacroTilingFrontier
open R148OriginalStripTable R148CompleteMacroContexts R148ReachableRootMarkings
open R148MarkedNeighbourParents R148MarkedTraceRegions R148MarkedTraceConnectivity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev Addr := R148LiteralMacroVertexOracle.Address

def offset (z : Z4) : R4 := latticeVec (linearIter z 3)
def placement (z : Z4) (x : R4) : stablePlane := ⟨P (x+offset z),total_P _⟩

theorem placement_continuous (z : Z4) : Continuous (placement z) :=
  (continuous_P.comp (continuous_id.add continuous_const)).subtype_mk _

private theorem central (z : Z4) (i : Fin 4) : translateRoot z (0,i) = (z,i) :=
  Prod.ext (add_zero z) rfl

private theorem translate_mem (z : Z4) (a : Addr) (x : R4) :
    x+offset z ∈ macroCarrier (translateRoot z a) 3 ↔ x ∈ macroCarrier a 3 := by
  rw [macroCarrier_translate_mem]
  change x+offset z-offset z ∈ _ ↔ _
  rw [add_sub_cancel_right]

theorem placement_injective (z : Z4) (i : Fin 4) (v : ValidFacet z i) :
    InjOn (placement z) (macroCarrier (0,i) 3) := by
  intro x hx y hy e
  have inSurf (w : R4) (hw : w ∈ macroCarrier (0,i) 3) : w+offset z ∈ surface := by
    apply macroCarrier_subset_surface (s := (z,i)) v 3
    rw [← central z i]
    exact (translate_mem z _ _).mpr hw
  have eq := projection_injOn_surface (inSurf x hx) (inSurf y hy) (congrArg Subtype.val e)
  exact add_right_cancel eq

theorem valid_neighbour (c : Context) (z : Z4) (h : InInterval c (height z))
    (v : Neighbour) (on : active c v = true) : ValidFacet (wPlacement z v).1 (wPlacement z v).2 := by
  have ok := ((mark_iff c v.1 v.2 (height z) h).mp on).2
  change 0 ≤ height (z+RauzyN4.Coloured.Kernel.carryVector v.1) ∧ height (z+RauzyN4.Coloured.Kernel.carryVector v.1) < R148SteppedSurfaceProjection.weight v.2
  rwa [height_addition]

theorem full_pair (z : Z4) (i : Fin 4) (v : Neighbour) (vz : ValidFacet z i)
    (vv : ValidFacet (wPlacement z v).1 (wPlacement z v).2) :
    body 3 (z,i) ∩ body 3 (wPlacement z v) = placement z ''
      (macroCarrier (0,i) 3 ∩ macroCarrier (RauzyN4.Coloured.Kernel.carryVector v.1,v.2) 3) := by
  ext y
  constructor
  · rintro ⟨yc,yv⟩
    obtain ⟨x,hx,ex⟩ := ((mem_body_iff _ _ _).mp yc).2
    obtain ⟨w,hw,ew⟩ := ((mem_body_iff _ _ _).mp yv).2
    have xw : x = w := projection_injOn_surface (macroCarrier_subset_surface vz 3 hx)
      (macroCarrier_subset_surface vv 3 hw) (ex.trans ew.symm)
    subst w
    have center := (macroCarrier_translate_mem z (0,i) 3 x).mp ((central z i).symm ▸ hx)
    have neighbour := (macroCarrier_translate_mem z (RauzyN4.Coloured.Kernel.carryVector v.1,v.2) 3 x).mp hw
    refine ⟨x-offset z,⟨center,neighbour⟩,Subtype.ext ?_⟩
    change P ((x-offset z)+offset z) = _
    rwa [sub_add_cancel]
  · rintro ⟨x,⟨hx,hw⟩,rfl⟩
    have center := (central z i) ▸ ((translate_mem z (0,i) x).mpr hx)
    have neighbour : x + offset z ∈ macroCarrier (wPlacement z v) 3 := by
      simpa only [wPlacement, translateRoot] using
        (translate_mem z (RauzyN4.Coloured.Kernel.carryVector v.1, v.2) x).mpr hw
    have hitCentral : placement z x ∈ body 3 (z, i) :=
      (mem_body_iff 3 (z, i) (placement z x)).mpr ⟨vz, x + offset z, center, rfl⟩
    have hitNeighbour : placement z x ∈ body 3 (wPlacement z v) :=
      (mem_body_iff 3 (wPlacement z v) (placement z x)).mpr ⟨vv, x + offset z, neighbour, rfl⟩
    exact ⟨hitCentral, hitNeighbour⟩

theorem all_neighbours (c : Context) (z : Z4) (h : InInterval c (height z))
    (w : Addr) {y : stablePlane} (center : y ∈ body 3 (z,sourceColour c)) (other : y ∈ body 3 w) :
    ∃ v : Neighbour, active c v = true ∧ wPlacement z v = w := by
  let q := w.1-z
  have eq : translateRoot z (q,w.2) = w := Prod.ext (show z+q=w.1 by dsimp [q]; abel) rfl
  have yy := ((mem_body_iff _ _ _).mp center).2
  have yo := (mem_body_iff _ _ _).mp other
  have yc := (projected_translate_mem z (0,sourceColour c) 3 y.val).mp ((central z _).symm ▸ yy)
  have yw := (projected_translate_mem z (q,w.2) 3 y.val).mp (eq.symm ▸ yo.2)
  have hh : height z+height q=height w.1 := by
    rw [← height_addition,show z+q=w.1 by dsimp [q]; abel]
  have vq : 0 ≤ height z+height q ∧ height z+height q < R148SteppedSurfaceProjection.weight w.2 := hh.symm ▸ yo.1
  obtain ⟨k,hk,on⟩ := (entire_projected_context c (height z) h q w.2).mp ⟨vq,_,yc,yw⟩
  exact ⟨(k,w.2),on,(show wPlacement z (k,w.2) = translateRoot z (q,w.2) from
    Prod.ext (congrArg (fun b => z+b) hk) rfl).trans eq⟩

theorem body_group (root : Addr) (v : ValidFacet root.1 root.2) (n : ℕ) :
    body (n+3) root = group 3 (↑(tiles root n) : Set Addr) := by
  ext y
  exact body_split root v n 3 y

/-- The equality is onto the complete solid/frontier intersection for
the chosen ancestor, not just onto its marked corners or open faces. -/
theorem trace_eq (root p : Addr) (n : ℕ) (s : StateId) (vr : ValidFacet root.1 root.2)
    (hs : Describes root n p s) : placement p.1 '' traceSet s =
    body 3 p ∩ frontier (body (n+3) root) := by
  let c := context s
  let J : Set Addr := ↑(tiles root n)
  have ec : (p.1,sourceColour c) = p := Prod.ext rfl hs.colour.symm
  have vp := descendant_valid vr ((mem_tiles_iff _ _ _).mp hs.descendant)
  have vc : ValidFacet p.1 (sourceColour c) :=
    Eq.mp (congrArg (ValidFacet p.1) (show p.2 = sourceColour c from hs.colour)) vp
  have self : wPlacement p.1 (18,sourceColour c) = p := by
    simpa only [wPlacement,(zero_carry_iff 18).mpr rfl,add_zero] using ec
  rw [body_group root vr n,frontier_group]
  ext y
  constructor
  · rintro ⟨x,⟨v,on,_,flagged,hx⟩,rfl⟩
    have vw := valid_neighbour c p.1 hs.height_mem v on
    have contact := (full_pair p.1 (sourceColour c) v vc vw).symm.subset ⟨x,hx,rfl⟩
    have cp : placement p.1 x ∈ body 3 p := ec ▸ contact.1
    exact ⟨cp,⟨p,hs.descendant,cp⟩,⟨wPlacement p.1 v,(hs.outside v on).mp flagged,contact.2⟩⟩
  · rintro ⟨yp,_,w,wo,yw⟩
    have yc : y ∈ body 3 (p.1,sourceColour c) := ec.symm ▸ yp
    obtain ⟨v,on,ev⟩ := all_neighbours c p.1 hs.height_mem w yc yw
    have flags := (hs.outside v on).mpr (show wPlacement p.1 v ∉ tiles root n by rw [ev]; exact wo)
    have ns : v ≠ (18,sourceColour c) := by
      intro e
      have wp : w = p := ev.symm.trans ((congrArg (wPlacement p.1) e).trans self)
      exact wo (wp.symm ▸ hs.descendant)
    have vv := valid_neighbour c p.1 hs.height_mem v on
    obtain ⟨x,hx,ex⟩ := (full_pair p.1 (sourceColour c) v vc vv).subset ⟨yc,ev.symm ▸ yw⟩
    exact ⟨x,⟨v,on,ns,flags,hx⟩,ex⟩

private theorem root_trace (c : Context) : traceSet (rootState c) = wholeBoundary c := by
  have ce := (root_checked c).1
  ext x
  constructor
  · rintro ⟨v,on,ne,_,cx⟩
    rw [ce] at on ne cx
    exact ⟨v,on,ne,rfl,cx⟩
  · rintro ⟨v,on,ne,_,cx⟩
    have f := ((root_checked c).2 v on).mpr ne
    exact ⟨v,by simpa only [ce] using on,by simpa only [ce] using ne,f,by simpa only [ce] using cx⟩

theorem boundary_eq (z : Z4) (c : Context) (h : InInterval c (height z)) :
    placement z '' wholeBoundary c = frontier (body 3 (z,sourceColour c)) := by
  let p : Addr := (z,sourceColour c)
  have v : ValidFacet z (sourceColour c) := interval_in_source _ _ h
  have at0 := trace_eq p p 0 (rootState c) v (initial p c rfl h)
  have cls := isClosed_body 3 p
  have sub : frontier (body 3 p) ⊆ body 3 p := frontier_subset_closure.trans cls.closure_eq.subset
  simpa only [root_trace,Nat.zero_add,Set.inter_eq_right.mpr sub] using at0

theorem complement_eq (root p : Addr) (n : ℕ) (s : StateId) (vr : ValidFacet root.1 root.2)
    (hs : Describes root n p s) : placement p.1 '' remainingSet s =
      frontier (body 3 p) \ (body 3 p ∩ frontier (body (n+3) root)) := by
  let c := context s
  have ep : (p.1,sourceColour c)=p := Prod.ext rfl hs.colour.symm
  have wall := (boundary_eq p.1 c hs.height_mem).trans (congrArg (fun w : Addr => frontier (body 3 w)) ep)
  have tr := trace_eq root p n s vr hs
  have v : ValidFacet p.1 (sourceColour c) := interval_in_source _ _ hs.height_mem
  have inj := placement_injective p.1 (sourceColour c) v
  have inc (x : R4) (hx : x ∈ wholeBoundary c) : x ∈ macroCarrier (0,sourceColour c) 3 := by
    obtain ⟨_,_,_,_,mem⟩ := hx
    exact mem.1
  have ins (x : R4) (hx : x ∈ traceSet s) : x ∈ macroCarrier (0,sourceColour c) 3 := by
    obtain ⟨_,_,_,_,mem⟩ := hx
    exact mem.1
  rw [← wall,← tr]
  ext y
  constructor
  · rintro ⟨x,⟨hw,ht⟩,rfl⟩
    refine ⟨⟨x,hw,rfl⟩,?_⟩
    rintro ⟨u,hu,eu⟩
    exact ht ((inj (ins u hu) (inc x hw) eu) ▸ hu)
  · rintro ⟨⟨x,hx,rfl⟩,out⟩
    exact ⟨x,⟨hx,fun ht => out ⟨x,ht,rfl⟩⟩,rfl⟩

theorem actual_good_contacts (root p : Addr) (n : ℕ) (s : StateId) (vr : ValidFacet root.1 root.2)
    (hs : Describes root n p s) (good : kind s = 0 ∨ kind s = 2) :
    body 3 p ∩ frontier (body (n+3) root) = ∅ ∨
      (IsPathConnected (body 3 p ∩ frontier (body (n+3) root)) ∧
       IsPathConnected (frontier (body 3 p) \ (body 3 p ∩ frontier (body (n+3) root)))) := by
  rcases good with empty | connected
  · left
    rw [← trace_eq root p n s vr hs,empty_trace s empty,Set.image_empty]
  · right
    have tc := (connected_trace s connected).image (placement_continuous p.1)
    have cc := (connected_relative_complement s (by omega)).image (placement_continuous p.1)
    exact ⟨(trace_eq root p n s vr hs) ▸ tc,(complement_eq root p n s vr hs) ▸ cc⟩


/-- Every closed piece is a whole actual same-level pair contact. Using
the neighbour list needs at most 27 entries, including the self entry.
Thus empty, edge-only or vertex-only traces need no amplification. -/
def activeList (c : Context) : Finset Neighbour := Finset.univ.filter (fun v => active c v = true)

theorem active_count : ∀ c : Context, (activeList c).card ≤ 27 := by decide

def contacts (s : StateId) : Finset Neighbour := (activeList (context s)).filter
  (fun v => v ≠ (18,sourceColour (context s)) ∧ flag s v = true)

theorem contacts_count (s : StateId) : (contacts s).card ≤ 27 :=
  (Finset.card_filter_le _ _).trans (active_count _)

theorem actual_finite_frame (root p : Addr) (n : ℕ) (s : StateId) (vr : ValidFacet root.1 root.2)
    (hs : Describes root n p s) : body 3 p ∩ frontier (body (n+3) root) =
    ⋃ v : {v : Neighbour // v ∈ contacts s}, body 3 p ∩ body 3 (wPlacement p.1 v.val) := by
  have vc : ValidFacet p.1 (sourceColour (context s)) := interval_in_source _ _ hs.height_mem
  have ec : (p.1,sourceColour (context s)) = p := Prod.ext rfl hs.colour.symm
  rw [← trace_eq root p n s vr hs]
  ext x
  constructor
  · rintro ⟨a,⟨v,on,ne,flagged,hbody⟩,rfl⟩
    have hv : v ∈ contacts s := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩,ne,flagged⟩
    have b := (full_pair p.1 _ v vc (valid_neighbour _ _ hs.height_mem v on)).symm.subset ⟨a,hbody,rfl⟩
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,ec ▸ b.1,b.2⟩
  · intro hx
    obtain ⟨v,hcen,hne⟩ := mem_iUnion.mp hx
    obtain ⟨hon,ns,hflag⟩ := Finset.mem_filter.mp v.property
    have on := (Finset.mem_filter.mp hon).2
    obtain ⟨y,hy,ey⟩ := (full_pair p.1 _ v.val vc (valid_neighbour _ _ hs.height_mem v.val on)).subset ⟨ec.symm ▸ hcen,hne⟩
    exact ⟨y,⟨v.val,on,ns,hflag,hy⟩,ey⟩

end RauzyN4.R148ActualRegisteredBodyTrace
