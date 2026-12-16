import RauzyN4.PlanarOriginalEdgeCofaces

/-! Exact correspondence between regional signed flags and entire absolute
rank-one rows. Checked at all 448 occurrences against the 1996 complete
local names. -/
noncomputable section
open Set
namespace RauzyN4.PlanarOriginalFlagRows
open Coloured PlanarMesh PlanarOriginalGlobalFlags R148CompleteMacroContexts R148FaceBoundaryWitnessData
open R148RegisteredEdgeEndpoints R148ActualWholeMacroEdges R148WholeMacroFaces R148SteppedSurfaceProjection
open R148MarkedNeighbourParents R148AmbientMacroCover R148LiteralFrameRealization R148EqualDepthMacroTranslation
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 20000000
set_option Elab.async false

abbrev Tag := Fin 37 × Fin 4
def tags (o : OccId) (j : Fin (order o)) : Finset Tag :=
  {(18,sourceColour (occurrence o).1),side (occurrence o).2,side (otherFace (kind ⟨o,j⟩))}

private def requirements (o : OccId) : Prop :=
  (∀ j : Fin (order o), (tags o j).card=3 ∧
    (R148CompleteLocalNames.rows (occurrence o).1).any (fun u => decide (u.label.toFinset=tags o j))=true ∧
    ∀ h, tags o h=tags o j → h=j) ∧
  (R148CompleteLocalNames.rows (occurrence o).1).all (fun u =>
    !(decide (u.label.toFinset.card=3 ∧ side (occurrence o).2∈u.label.toFinset)) ||
      (List.finRange (order o)).any (fun h => decide (tags o h=u.label.toFinset)))=true

private instance (o : OccId) : Decidable (requirements o) := by unfold requirements; infer_instance
private def checked (m : ℕ) := (((List.finRange 448).drop (4*m)).take 4).all fun o => decide (requirements o)
private theorem b0 : checked 0 = true := by decide +kernel
private theorem b1 : checked 1 = true := by decide +kernel
private theorem b2 : checked 2 = true := by decide +kernel
private theorem b3 : checked 3 = true := by decide +kernel
private theorem b4 : checked 4 = true := by decide +kernel
private theorem b5 : checked 5 = true := by decide +kernel
private theorem b6 : checked 6 = true := by decide +kernel
private theorem b7 : checked 7 = true := by decide +kernel
private theorem b8 : checked 8 = true := by decide +kernel
private theorem b9 : checked 9 = true := by decide +kernel
private theorem b10 : checked 10 = true := by decide +kernel
private theorem b11 : checked 11 = true := by decide +kernel
private theorem b12 : checked 12 = true := by decide +kernel
private theorem b13 : checked 13 = true := by decide +kernel
private theorem b14 : checked 14 = true := by decide +kernel
private theorem b15 : checked 15 = true := by decide +kernel
private theorem b16 : checked 16 = true := by decide +kernel
private theorem b17 : checked 17 = true := by decide +kernel
private theorem b18 : checked 18 = true := by decide +kernel
private theorem b19 : checked 19 = true := by decide +kernel
private theorem b20 : checked 20 = true := by decide +kernel
private theorem b21 : checked 21 = true := by decide +kernel
private theorem b22 : checked 22 = true := by decide +kernel
private theorem b23 : checked 23 = true := by decide +kernel
private theorem b24 : checked 24 = true := by decide +kernel
private theorem b25 : checked 25 = true := by decide +kernel
private theorem b26 : checked 26 = true := by decide +kernel
private theorem b27 : checked 27 = true := by decide +kernel
private theorem b28 : checked 28 = true := by decide +kernel
private theorem b29 : checked 29 = true := by decide +kernel
private theorem b30 : checked 30 = true := by decide +kernel
private theorem b31 : checked 31 = true := by decide +kernel
private theorem b32 : checked 32 = true := by decide +kernel
private theorem b33 : checked 33 = true := by decide +kernel
private theorem b34 : checked 34 = true := by decide +kernel
private theorem b35 : checked 35 = true := by decide +kernel
private theorem b36 : checked 36 = true := by decide +kernel
private theorem b37 : checked 37 = true := by decide +kernel
private theorem b38 : checked 38 = true := by decide +kernel
private theorem b39 : checked 39 = true := by decide +kernel
private theorem b40 : checked 40 = true := by decide +kernel
private theorem b41 : checked 41 = true := by decide +kernel
private theorem b42 : checked 42 = true := by decide +kernel
private theorem b43 : checked 43 = true := by decide +kernel
private theorem b44 : checked 44 = true := by decide +kernel
private theorem b45 : checked 45 = true := by decide +kernel
private theorem b46 : checked 46 = true := by decide +kernel
private theorem b47 : checked 47 = true := by decide +kernel
private theorem b48 : checked 48 = true := by decide +kernel
private theorem b49 : checked 49 = true := by decide +kernel
private theorem b50 : checked 50 = true := by decide +kernel
private theorem b51 : checked 51 = true := by decide +kernel
private theorem b52 : checked 52 = true := by decide +kernel
private theorem b53 : checked 53 = true := by decide +kernel
private theorem b54 : checked 54 = true := by decide +kernel
private theorem b55 : checked 55 = true := by decide +kernel
private theorem b56 : checked 56 = true := by decide +kernel
private theorem b57 : checked 57 = true := by decide +kernel
private theorem b58 : checked 58 = true := by decide +kernel
private theorem b59 : checked 59 = true := by decide +kernel
private theorem b60 : checked 60 = true := by decide +kernel
private theorem b61 : checked 61 = true := by decide +kernel
private theorem b62 : checked 62 = true := by decide +kernel
private theorem b63 : checked 63 = true := by decide +kernel
private theorem b64 : checked 64 = true := by decide +kernel
private theorem b65 : checked 65 = true := by decide +kernel
private theorem b66 : checked 66 = true := by decide +kernel
private theorem b67 : checked 67 = true := by decide +kernel
private theorem b68 : checked 68 = true := by decide +kernel
private theorem b69 : checked 69 = true := by decide +kernel
private theorem b70 : checked 70 = true := by decide +kernel
private theorem b71 : checked 71 = true := by decide +kernel
private theorem b72 : checked 72 = true := by decide +kernel
private theorem b73 : checked 73 = true := by decide +kernel
private theorem b74 : checked 74 = true := by decide +kernel
private theorem b75 : checked 75 = true := by decide +kernel
private theorem b76 : checked 76 = true := by decide +kernel
private theorem b77 : checked 77 = true := by decide +kernel
private theorem b78 : checked 78 = true := by decide +kernel
private theorem b79 : checked 79 = true := by decide +kernel
private theorem b80 : checked 80 = true := by decide +kernel
private theorem b81 : checked 81 = true := by decide +kernel
private theorem b82 : checked 82 = true := by decide +kernel
private theorem b83 : checked 83 = true := by decide +kernel
private theorem b84 : checked 84 = true := by decide +kernel
private theorem b85 : checked 85 = true := by decide +kernel
private theorem b86 : checked 86 = true := by decide +kernel
private theorem b87 : checked 87 = true := by decide +kernel
private theorem b88 : checked 88 = true := by decide +kernel
private theorem b89 : checked 89 = true := by decide +kernel
private theorem b90 : checked 90 = true := by decide +kernel
private theorem b91 : checked 91 = true := by decide +kernel
private theorem b92 : checked 92 = true := by decide +kernel
private theorem b93 : checked 93 = true := by decide +kernel
private theorem b94 : checked 94 = true := by decide +kernel
private theorem b95 : checked 95 = true := by decide +kernel
private theorem b96 : checked 96 = true := by decide +kernel
private theorem b97 : checked 97 = true := by decide +kernel
private theorem b98 : checked 98 = true := by decide +kernel
private theorem b99 : checked 99 = true := by decide +kernel
private theorem b100 : checked 100 = true := by decide +kernel
private theorem b101 : checked 101 = true := by decide +kernel
private theorem b102 : checked 102 = true := by decide +kernel
private theorem b103 : checked 103 = true := by decide +kernel
private theorem b104 : checked 104 = true := by decide +kernel
private theorem b105 : checked 105 = true := by decide +kernel
private theorem b106 : checked 106 = true := by decide +kernel
private theorem b107 : checked 107 = true := by decide +kernel
private theorem b108 : checked 108 = true := by decide +kernel
private theorem b109 : checked 109 = true := by decide +kernel
private theorem b110 : checked 110 = true := by decide +kernel
private theorem b111 : checked 111 = true := by decide +kernel

private theorem blocks (n : Fin 112) : checked n.val=true := by
  fin_cases n
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41
  · exact b42
  · exact b43
  · exact b44
  · exact b45
  · exact b46
  · exact b47
  · exact b48
  · exact b49
  · exact b50
  · exact b51
  · exact b52
  · exact b53
  · exact b54
  · exact b55
  · exact b56
  · exact b57
  · exact b58
  · exact b59
  · exact b60
  · exact b61
  · exact b62
  · exact b63
  · exact b64
  · exact b65
  · exact b66
  · exact b67
  · exact b68
  · exact b69
  · exact b70
  · exact b71
  · exact b72
  · exact b73
  · exact b74
  · exact b75
  · exact b76
  · exact b77
  · exact b78
  · exact b79
  · exact b80
  · exact b81
  · exact b82
  · exact b83
  · exact b84
  · exact b85
  · exact b86
  · exact b87
  · exact b88
  · exact b89
  · exact b90
  · exact b91
  · exact b92
  · exact b93
  · exact b94
  · exact b95
  · exact b96
  · exact b97
  · exact b98
  · exact b99
  · exact b100
  · exact b101
  · exact b102
  · exact b103
  · exact b104
  · exact b105
  · exact b106
  · exact b107
  · exact b108
  · exact b109
  · exact b110
  · exact b111

private theorem allChecked (o : OccId) : requirements o := by
  have pos : ∀ o : OccId, o∈(((List.finRange 448).drop (4*(o.val/4))).take 4) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (blocks ⟨o.val/4,by have := o.isLt; omega⟩) o (pos o))

theorem key {S : Set Addr} (f : Face S) (j : Fin (size f)) :
    (words false S).edge ⟨f,j⟩=R148ActualFrameNames.address f.val.1 '' (tags (proto f) j : Set Tag) := by
  let d : WordDart (@size S) := ⟨f,j⟩
  obtain ⟨_,col,other⟩ := f.property.2.2.choose_spec
  have self : R148ActualFrameNames.address f.val.1 (18,sourceColour (occurrence (proto f)).1)=f.val.1 :=
    Prod.ext (by change _+Kernel.carryVector 18=_; rw [show Kernel.carryVector 18=0 by decide +kernel,add_zero]) col
  unfold tags
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,self]
  change edgeset (triple (seed d))=_
  unfold edgeset
  rw [(roots d).1,(roots d).2]
  change {f.val.1,f.val.2,_}={f.val.1,translateRoot f.val.1.1 (rel (occurrence (proto f)).2),_}
  change translateRoot f.val.1.1 (rel (occurrence (proto f)).2)=f.val.2 at other
  rw [other] <;> rfl

/-- Every registered signed flag has a realized three-address name and the
entire edge is incident to this two-address face. -/
theorem dart_row {S : Set Addr} (f : Face S) (j : Fin (size f)) :
    ∃ e : Row 1, e.val=(words false S).edge ⟨f,j⟩ ∧ {f.val.1,f.val.2}⊆e.val := by
  let o := proto f
  let a := f.val.1
  obtain ⟨hc,col,_⟩ := f.property.2.2.choose_spec
  have valid : ValidFacet a.1 a.2 := col ▸ interval_in_source (occurrence o).1 (height a.1) hc
  obtain ⟨r,hr,data⟩ := List.any_eq_true.mp ((allChecked o).1 j).2.1
  have et := of_decide_eq_true data
  obtain ⟨hit,exactLocal⟩ := R148CompleteLocalNames.actual_name_witness false (occurrence o).1 r hr
  let z := R148CubicalAtomPaths.centre (R148CompleteLocalNames.site false r)
  have world := R148ActualFrameNames.world_name false a valid (occurrence o).1 col hc z hit
  rw [exactLocal,et,←key f j] at world
  let L := (words false S).edge ⟨f,j⟩
  have count : L.ncard=3 := by
    rw [show L=_ from key f j,Set.ncard_image_of_injective _ (R148ActualFrameNames.address_inj a),Set.ncard_coe_finset]
    exact ((allChecked o).1 j).1
  refine ⟨⟨L,⟨_,world⟩,by unfold rank; rw [count]⟩,rfl,?_⟩
  let d : WordDart (@size S) := ⟨f,j⟩
  change {f.val.1,f.val.2}⊆edgeset (triple (seed d))
  unfold edgeset
  rw [(roots d).1,(roots d).2]
  exact insert_subset (by simp [d]) (singleton_subset_iff.mpr (by simp [d]))

/-- The full flag list at one face contains the edge exactly once if both
of that face's labels are in the exact edge name. -/
theorem flag_iff {S : Set Addr} (f : Face S) (e : Row 1) :
    {f.val.1,f.val.2}⊆e.val ↔ ∃! j : Fin (size f), (words false S).edge ⟨f,j⟩=e.val := by
  constructor
  · intro sub
    let a := f.val.1
    let o := proto f
    obtain ⟨hc,col,sec⟩ := f.property.2.2.choose_spec
    obtain ⟨x,hx⟩ := e.property.1
    have ha : a∈name 3 x := hx.symm.subset (sub (by simp [a]))
    obtain ⟨z,hz,loc⟩ := R148ActualFrameNames.inside_chart false a (occurrence o).1 col hc x ha
    obtain ⟨r,hr,er⟩ := R148CompleteLocalNames.every_local_point false (occurrence o).1 hz
    rw [er] at loc
    change name 3 x =
      R148ActualFrameNames.address a '' (r.label.toFinset : Set R148ActualWholeMacroEdges.Slot) at loc
    rw [hx] at loc
    have rk := e.property.2
    unfold rank at rk
    have three : e.val.ncard=3 := by omega
    have ct := congrArg Set.ncard loc
    rw [three,Set.ncard_image_of_injective _ (R148ActualFrameNames.address_inj a),Set.ncard_coe_finset] at ct
    change R148ActualFrameNames.address a (side (occurrence o).2)=f.val.2 at sec
    have named : R148ActualFrameNames.address a (side (occurrence o).2)∈e.val := sec.symm ▸ sub (by simp)
    obtain ⟨p,hm,ep⟩ := loc.subset named
    have on : side (occurrence o).2∈r.label.toFinset := (R148ActualFrameNames.address_inj a ep) ▸ hm
    have table := List.all_eq_true.mp (allChecked o).2 r hr
    have accept : (List.finRange (order o)).any (fun h => decide (tags o h=r.label.toFinset))=true := by
      simpa only [decide_eq_true (And.intro ct.symm on),Bool.not_true,Bool.false_or] using table
    obtain ⟨j,_,ej⟩ := List.any_eq_true.mp accept
    have matchTag := of_decide_eq_true ej
    have same : (words false S).edge ⟨f,j⟩=e.val :=
      (key (S := S) f j).trans
        ((congrArg (fun L : Finset Tag => R148ActualFrameNames.address a '' (L : Set Tag))
          matchTag).trans loc.symm)
    refine ⟨j,same,?_⟩
    intro h dh
    have matchE : R148ActualFrameNames.address a '' (tags o h : Set Tag) =
        R148ActualFrameNames.address a '' (tags o j : Set Tag) :=
      (key (S := S) f h).symm.trans
        (dh.trans (same.symm.trans (key (S := S) f j)))
    have coe := (Set.image_injective.mpr (R148ActualFrameNames.address_inj a)) matchE
    exact ((allChecked o).1 j).2.2 h (Finset.coe_injective coe)
  · rintro ⟨j,h,_⟩
    obtain ⟨p,pj,hp⟩ := dart_row f j
    exact (pj.trans h) ▸ hp

end RauzyN4.PlanarOriginalFlagRows
