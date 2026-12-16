import RauzyN4.PlanarOriginalRegionalFaces

/-! All fine two-faces on a whole fine rank-one edge in one coarse
face. The three-address incidence, including at an old rim, comes from
the complete original names. -/
noncomputable section
open Set
namespace RauzyN4.PlanarOriginalEdgeCofaces
open Coloured PlanarOriginalRegionalFaces PlanarOriginalGlobalFlags R148SteppedSurfaceProjection
open R148CompleteMacroContexts R148FaceBoundaryWitnessData R148WholeMacroFaces
open R148MarkedNeighbourParents R148EqualDepthMacroTranslation
open R148LiteralFrameRealization R148AmbientMacroStages R148AmbientMacroCover R148GlobalFacetParents
open R148ActualSphereCompactification BingPhysicalColouredTileTransport BingLiteralPLFrameRealization
open PlanarOriginalWallLevels (whole whole_iff name_ancestor_image genuine_row)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

private def memberOK (c : Context) (t : Fin 37 × Fin 4) : Bool :=
  decide (t=(18,sourceColour c)) || (List.finRange 76).any (fun f =>
    decide (IsFaceAt c f ∧ (faceState f).2=t))

private theorem triple_table (c : Context) : (R148CompleteLocalNames.rows c).all
    (fun r => !(decide (r.label.toFinset.card=3)) || r.label.all (memberOK c)) = true := by
  fin_cases c <;> decide

/-- Each pair of distinct labels in a genuine three-address row has a
genuine two-face. A pair merely meeting at some vertex would not suffice. -/
theorem pair_on_triple (e : Row 1) {a b : Addr} (ha : a∈e.val) (hb : b∈e.val) (ne : a≠b) :
    ∃ f : Row 2, f.val={a,b} := by
  obtain ⟨y,hy⟩ := e.property.1
  have ay := hy.symm.subset ha
  have by' := hy.symm.subset hb
  have valid := ((mem_body_iff 3 a y).mp ay).1
  obtain ⟨c,ec,ht⟩ := intervals_cover a.2 (height a.1) valid
  obtain ⟨z,hz,world⟩ := R148ActualFrameNames.inside_chart false a c ec ht y ay
  obtain ⟨r,hr,er⟩ := R148CompleteLocalNames.every_local_point false c hz
  rw [er] at world
  change name 3 y =
    R148ActualFrameNames.address a '' (r.label.toFinset : Set R148ActualWholeMacroEdges.Slot) at world
  have rk := e.property.2
  unfold rank at rk
  have three : e.val.ncard=3 := by omega
  have cnt := congrArg Set.ncard world
  rw [hy,three,Set.ncard_image_of_injective _ (R148ActualFrameNames.address_inj a),Set.ncard_coe_finset] at cnt
  obtain ⟨p,hp,ep⟩ := world.subset by'
  have tab := List.all_eq_true.mp (triple_table c) r hr
  have good : r.label.all (memberOK c)=true := by
    simpa only [decide_eq_true cnt.symm,Bool.not_true,Bool.false_or] using tab
  have on := List.all_eq_true.mp good p (List.mem_toFinset.mp hp)
  have notSelf : p ≠ (18,sourceColour c) := by
    rintro rfl
    have eq : R148ActualFrameNames.address a (18,sourceColour c)=a :=
      Prod.ext (by change a.1+Kernel.carryVector 18=a.1; rw [show Kernel.carryVector 18=0 by decide,add_zero]) ec
    exact ne (eq.symm.trans ep)
  have found : (List.finRange 76).any (fun f =>
      decide (IsFaceAt c f ∧ (faceState f).2=p))=true := by
    simpa only [memberOK,decide_eq_false notSelf,Bool.false_or] using on
  obtain ⟨f,_,hf⟩ := List.any_eq_true.mp found
  obtain ⟨atF,slot⟩ := of_decide_eq_true hf
  have absolute : R148ActualFrameNames.address a (faceState f).2=b :=
    (congrArg (R148ActualFrameNames.address a) slot).trans ep
  exact genuine_row a b f ne (ec.symm.trans atF.1) (congrArg Prod.snd absolute).symm
    (congrArg Prod.fst absolute) ⟨y,ay,by'⟩

theorem whole_parent_iff {g : Ambient} (hg : Advances g) (k r : ℕ) (old fine : Row 2) :
    whole g (k+r) fine ⊆ whole g k old ↔ (fun p : Addr => ancestor p r) '' fine.val=old.val := by
  refine ⟨parent_name hg k r old fine,?_⟩
  intro eq x hx
  apply (whole_iff g k old x).mpr
  rw [name_ancestor_image hg k r x,←eq]
  exact image_mono ((whole_iff g (k+r) fine x).mp hx)

/-- All coface names of e in the given old disk. -/
def cofaces (g : Ambient) (k r : ℕ) (old : Row 2) (e : Row 1) : Set (Set Addr) :=
  {L | ∃ f : Row 2, f.val=L ∧ f.val⊆e.val ∧ whole g (k+r) f ⊆ whole g k old}

theorem coface_iff {g : Ambient} (hg : Advances g) (k r : ℕ) (old : Row 2) (e : Row 1)
    {s t : Addr} (ne : s≠t) (parentPair : old.val={s,t}) (L : Set Addr) :
    L ∈ cofaces g k r old e ↔ ∃ a∈e.val, ∃ b∈e.val,
      ancestor a r=s ∧ ancestor b r=t ∧ L={a,b} := by
  constructor
  · rintro ⟨f,rfl,sub,within⟩
    have hs : s∈old.val := parentPair.symm ▸ (by simp : s∈({s,t}:Set Addr))
    obtain ⟨v,eq⟩ := orient_row hg k r old f s hs within
    let a := v.val.1
    let b := v.val.2
    have ap : ancestor a r=s := v.property.1
    have bp : ancestor b r≠s := v.property.2.1
    have pe := parent_name hg k r old f within
    rw [←eq,Set.image_pair,parentPair] at pe
    have bmem : ancestor b r∈({s,t}:Set Addr) := pe.subset (by simp [b])
    have be := mem_singleton_iff.mp ((mem_insert_iff.mp bmem).resolve_left bp)
    exact ⟨a,sub (eq.subset (by simp [a])),b,sub (eq.subset (by simp [b])),ap,be,eq.symm⟩
  · rintro ⟨a,ha,b,hb,pa,pb,rfl⟩
    have ab : a≠b := by rintro rfl; exact ne (pa.symm.trans pb)
    obtain ⟨f,ef⟩ := pair_on_triple e ha hb ab
    exact ⟨f,ef,by rw [ef]; exact insert_subset ha (singleton_subset_iff.mpr hb),
      (whole_parent_iff hg k r old f).mpr (by rw [ef,Set.image_pair,pa,pb,parentPair])⟩

/-- The third parent's identity decides the closed cofaces. In particular
there is exactly one when the old name has a third address. -/
theorem list_cofaces {g : Ambient} (hg : Advances g) (k r : ℕ) (old : Row 2) (e : Row 1)
    {s t a b c : Addr} (st : s≠t) (parents : old.val={s,t}) (triple : e.val={a,b,c})
    (pa : ancestor a r=s) (pb : ancestor b r=t) :
    cofaces g k r old e = {{a,b}} ∪
      (if ancestor c r=s then {{c,b}} else ∅) ∪
      (if ancestor c r=t then {{a,c}} else ∅) := by
  classical
  ext L
  rw [coface_iff hg k r old e st parents,triple]
  by_cases cs : ancestor c r=s <;> by_cases ct : ancestor c r=t <;>
    simp only [cs,ct,if_true,if_false,mem_insert_iff,mem_singleton_iff,mem_union,notMem_empty,
      or_false,pa,pb] <;> grind

end RauzyN4.PlanarOriginalEdgeCofaces
