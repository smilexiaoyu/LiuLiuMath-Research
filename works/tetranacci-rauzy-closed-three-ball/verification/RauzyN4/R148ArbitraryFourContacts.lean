import RauzyN4.R148PhysicalFamilyTable
import RauzyN4.R148OriginalProjectedCornerRanks

/-! A true four-body contact at arbitrary commonly admissible placements
forces a shared point of all four entire projected macro-three bodies.
Translations and repeated placements are permitted. -/

noncomputable section
namespace RauzyN4.R148ArbitraryFourContacts

open Set Coloured Coloured.Common R148SteppedSurfaceProjection R148PhysicalPairWindow
open R148PhysicalCarrySieve R148PhysicalFamilyTable R148OriginalProjectedCornerRanks
open R148EqualDepthMacroTranslation R148LiteralMacroVertexOracle

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def FamilyCommonLevel (L : Coloured.Common.Family) : Prop :=
  ∃ t : ℝ, ∀ p ∈ L, 0 ≤ t+height p.2 ∧ t+height p.2<R148SteppedSurfaceProjection.weight p.1

def PairwisePhysical (L : Coloured.Common.Family) : Prop :=
  ∀ p ∈ L, ∀ u ∈ L, Physical p.1 (u.2-p.2) u.1

theorem pairwise_of_contact {L : Coloured.Common.Family} (hl : (realize L).Nonempty)
    (hc : FamilyCommonLevel L) : PairwisePhysical L := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨h,hh⟩ := hc
  intro p hp u hu
  refine ⟨⟨x-proj p.2,hx.2 p hp,?_⟩,h+height p.2,hh p hp,?_⟩
  · change x-proj p.2-proj (u.2-p.2) ∈ tile u.1
    rw [proj_sub]
    have eq : x-proj p.2-(proj u.2-proj p.2)=x-proj u.2 := by abel
    rw [eq]
    exact hx.2 u hu
  · rw [R148OriginalStripTable.height_subtraction]
    have eq : h+height p.2+(height u.2-height p.2)=h+height u.2 := by ring
    rw [eq]
    exact hh u hu

private def place (z : Z4) (p : Placement) : Placement := (p.1,z+p.2)
private def offset (z : Z4) (p : Placement) : Placement := (p.1,p.2-z)

private theorem place_offset (z : Z4) (p : Placement) : place z (offset z p)=p := by
  apply Prod.ext
  · rfl
  · change z+(p.2-z)=p.2
    abel

private theorem offset_place (z : Z4) (p : Placement) : offset z (place z p)=p := by
  apply Prod.ext
  · rfl
  · change z+p.2-z=p.2
    abel

private theorem offset_add (z w : Z4) (p : Placement) : offset w (offset z p)=offset (z+w) p := by
  apply Prod.ext
  · rfl
  · change p.2-z-w=p.2-(z+w)
    abel

private theorem offset_inj (z : Z4) (p a : Placement) : offset z p=offset z a ↔ p=a := by
  constructor
  · intro e
    simpa only [place_offset] using congrArg (place z) e
  · exact congrArg (offset z)

private theorem in_translate (z : Z4) (F : Coloured.Common.Family) (a : Placement) :
    a ∈ translated z F ↔ offset z a ∈ F := by
  change a ∈ F.map (place z) ↔ _
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    simpa only [offset_place] using hp
  · intro h
    exact List.mem_map.mpr ⟨offset z a,h,place_offset z a⟩

private theorem same_members {L F : Coloured.Common.Family} (h : SamePlacements L F) (a : Placement) :
    a ∈ L ↔ a ∈ F := by
  change L.toFinset=F.toFinset at h
  simpa only [List.mem_toFinset] using
    Iff.of_eq (congrArg (fun X : Finset Placement => a∈X) h)

private def Registered (L : Coloured.Common.Family) (n : ℕ) : Prop :=
  ∃ t : TemplateId, ∃ z : Z4, arity t≤n ∧ ∀ a : Placement, a∈L ↔ offset z a∈template t

private theorem singleton_registered (p : Placement) : Registered [p] 1 := by
  let t : TemplateId := ⟨p.1.val,by omega⟩
  have ht : t.val<4 := p.1.isLt
  have eq : template t=[(p.1,0)] := by simp only [template,dif_pos ht]; rfl
  have ar : arity t=1 := by simp only [arity,if_pos ht]
  have off : offset p.2 p=(p.1,0) := by simp [offset]
  refine ⟨t,p.2,ar.le,?_⟩
  intro a
  rw [eq,List.mem_singleton,List.mem_singleton,← off]
  exact (offset_inj p.2 a p).symm

private theorem extend_registered (L : Coloured.Common.Family) (p : Placement) (n : ℕ)
    (old : Registered L n) (hn : n≤3) (physical : PairwisePhysical (p::L)) :
    Registered (p::L) (n+1) := by
  obtain ⟨t,z,ht,hL⟩ := old
  obtain ⟨s,es⟩ := old_node (ht.trans hn)
  subst t
  by_cases existed : p∈L
  · refine ⟨seedNode s,z,by omega,?_⟩
    intro a
    have eq : a∈p::L ↔ a∈L := by
      constructor
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact existed
        · exact ha
      · exact List.mem_cons_of_mem _
    exact eq.trans (hL a)
  · let v := offset z p
    have old_mem (u : Placement) (hu : u∈template (seedNode s)) : place z u∈L :=
      (hL _).mpr (by simpa only [offset_place] using hu)
    have against (u : Placement) (hu : u∈template (seedNode s)) :
        Physical u.1 (v.2-u.2) v.1 := by
      have h := physical (place z u) (List.mem_cons_of_mem _ (old_mem u hu)) p (by simp)
      change Physical u.1 (p.2-(z+u.2)) p.1 at h
      change Physical u.1 (p.2-z-u.2) p.1
      have e : p.2-(z+u.2)=p.2-z-u.2 := by abel
      rwa [e] at h
    have hz : Physical (anchor s) v.2 v.1 := by
      simpa only [sub_zero] using against (anchor s,0) (anchor_mem s)
    obtain ⟨k,ek,hr,_,_⟩ := physical_original hz
    let u : Slot := (k,v.1)
    have ev : slotPlace u=v := Prod.ext rfl ek
    have hnew : slotPlace u ∉ template (seedNode s) := by
      rw [ev]
      exact fun hv => existed ((hL p).mpr hv)
    have hold : contactsOld s u=true := by
      apply List.all_eq_true.mpr
      intro a ha
      change live a.1 ((slotPlace u).2-a.2) (slotPlace u).1=true
      rw [ev]
      exact live_of_physical (against a ha)
    obtain ⟨d,w,hsize,hext⟩ := extend_checked s u hr hnew hold
    refine ⟨catalogNode d,z+w,by omega,?_⟩
    intro a
    have hstep : a∈p::L ↔ offset z a∈slotPlace u::template (seedNode s) := by
      rw [List.mem_cons,List.mem_cons,ev]
      exact or_congr (offset_inj z a p).symm (hL a)
    have hfull := hstep.trans ((same_members hext (offset z a)).trans
      (in_translate w (template (catalogNode d)) (offset z a)))
    simpa only [offset_add] using hfull

private theorem registered_of_physical (L : Coloured.Common.Family) :
    L≠[] → L.length≤4 → PairwisePhysical L → Registered L L.length := by
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons p L ih =>
    intro _ hlen ph
    by_cases empty : L=[]
    · subst L
      exact singleton_registered p
    · have hlen' : L.length≤3 := by
        simp only [List.length_cons] at hlen
        omega
      have sub : PairwisePhysical L := fun a ha u hu =>
        ph a (List.mem_cons_of_mem _ ha) u (List.mem_cons_of_mem _ hu)
      exact extend_registered L p L.length (ih empty (by omega) sub) hlen' ph

private theorem template_projected (t : TemplateId) (h : (realize (template t)).Nonempty) :
    ProjectedFamily (template t) := by
  by_cases hs : t.val<4
  · let i : Colour := ⟨t.val,hs⟩
    have eq : template t=[(i,0)] := by simp only [template,dif_pos hs]; rfl
    rw [eq]
    obtain ⟨y,hy⟩ := all_colours_three_contact
    refine ⟨by simp,y,?_⟩
    intro p hp
    have e : p=(i,0) := List.mem_singleton.mp hp
    subst p
    rw [macroCarrier_zero]
    exact mem_iInter.mp hy i
  · let s : OutputId := ⟨t.val-4,by omega⟩
    have es : catalogNode s=t := by apply Fin.ext; dsimp [catalogNode,s]; omega
    rw [← es,template_catalog] at h ⊢
    exact (original_common_contact_iff_projected (originalId s)).mp h

/-- Every nonempty list of up to four arbitrary original physical placements
with a common level inherits a simultaneous projected macro-three contact. -/
theorem arbitrary_contact_to_projected (L : Coloured.Common.Family) (hne : L≠[])
    (hlen : L.length≤4) (hc : FamilyCommonLevel L) (h : (realize L).Nonempty) :
    ProjectedFamily L := by
  obtain ⟨t,z,_,hr⟩ := registered_of_physical L hne hlen (pairwise_of_contact h hc)
  have same : SamePlacements L (translated z (template t)) := by
    apply Finset.ext
    intro a
    simp only [List.mem_toFinset]
    exact (hr a).trans (in_translate z (template t) a).symm
  rw [realize_same same,realize_translated] at h
  obtain ⟨_,y,hy,_⟩ := h
  obtain ⟨_,w,hw⟩ := template_projected t ⟨y,hy⟩
  let v := P (latticeVec (linearIter z 3))
  refine ⟨hne,w+v,?_⟩
  intro p hp
  let u := offset z p
  have eq : (p.2,p.1)=translateRoot z (u.2,u.1) := by
    apply Prod.ext
    · change p.2=z+(p.2-z)
      abel
    · rfl
  rw [eq]
  apply (projected_translate_mem z (u.2,u.1) 3 _).mpr
  have e : w+v-P (latticeVec (linearIter z 3))=w := by dsimp [v]; abel
  rw [e]
  exact hw u ((hr p).mp hp)

/-- The endpoint for actual equal-depth valid roots. The four indices may
repeat and can represent different colours at an identical numerator. -/
theorem actual_four_roots (r : Fin 4 → R148LiteralMacroVertexOracle.Address)
    (valid : ∀ k, ValidFacet (r k).1 (r k).2) {x : R4}
    (hits : ∀ k, x-proj (r k).1∈tile (r k).2) :
    (⋂ k : Fin 4, P '' macroCarrier (r k) 3).Nonempty := by
  let a (k : Fin 4) : Placement := ((r k).2,(r k).1)
  let L : Coloured.Common.Family := [a 0,a 1,a 2,a 3]
  have origin (p : Placement) (hp : p ∈ L) : ∃ k, p=a k := by
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  have every (k : Fin 4) : a k∈L := by fin_cases k <;> simp [L]
  have hc : FamilyCommonLevel L := by
    refine ⟨0,?_⟩
    intro p hp
    obtain ⟨k,rfl⟩ := origin p hp
    simpa only [a, R148SteppedSurfaceProjection.ValidFacet, zero_add] using valid k
  have hx0 := originalTile_subset_plane (tile_subset _ (hits 0))
  have hx : x∈stablePlane := by
    have eq : x=(x-proj (r 0).1)+proj (r 0).1 := by abel
    change total (x-proj (r 0).1)=0 at hx0
    change total x=0
    rw [eq,total_add,hx0,proj,total_P,zero_add]
  have hit : x∈realize L := by
    refine ⟨hx,?_⟩
    intro p hp
    obtain ⟨k,rfl⟩ := origin p hp
    exact hits k
  obtain ⟨_,y,hy⟩ := arbitrary_contact_to_projected L (by simp [L]) (by simp [L]) hc ⟨x,hit⟩
  refine ⟨y,mem_iInter.mpr fun k => ?_⟩
  simpa only [a,Prod.mk.eta] using hy (a k) (every k)

end RauzyN4.R148ArbitraryFourContacts

