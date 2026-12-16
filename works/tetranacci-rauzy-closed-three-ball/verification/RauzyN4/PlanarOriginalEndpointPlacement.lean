import RauzyN4.PlanarOriginalBoundaryFlags
import RauzyN4.R148RegisteredEdgeEndpoints

/-! The lattice starts and ends of the signed macroedge words are the
two physical zero cells on exactly the indicated complete edge. -/
noncomputable section
open Set
namespace RauzyN4.PlanarOriginalEndpointPlacement
open Coloured PlanarMesh PlanarOriginalGlobalFlags R148SteppedSurfaceProjection
open R148SteppedSurfaceHomeomorph R148LiteralMacroVertexOracle R148EqualDepthMacroTranslation
open R148CompleteMacroContexts R148MarkedNeighbourParents R148WholeMacroFaces
open R148FaceBoundaryWitnessData R148ActualWholeMacroEdges R148RegisteredEdgeEndpoints
open R148EdgeContactAtoms R148AmbientMacroCover R148LiteralFrameRealization
open BingLiteralPLFrameRealization R148ActualSphereCompactification
open BingPhysicalColouredTileTransport
open PlanarOriginalGlobalPatch (skel interval_data)
open PlanarOriginalFlagRows (tags)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 14000000

def drawingPoint (v : Z4) : E3 := planeEuclideanHomeomorph (R148ActualFrameNames.project (latticeVec v))

private def bit (k : PlanarOriginalGlobalFlags.Kind) (b : Bool) : Bool :=
  if b then forwards k else !(forwards k)
private def vertexId (d : WordDart order) (b : Bool) :=
  endpoint (occurrenceFlag d).1 (bit (kind d) b)
private def endpointData (o : OccId) : Prop := ∀ j : Fin (order o),
  let d : WordDart order := ⟨o,j⟩
  let u := (occurrenceFlag d).1
  (row u).context=(occurrence o).1 ∧ colour (row u).kind=sourceColour (occurrence o).1 ∧
  site false (kind d) false≠site false (kind d) true ∧
  ∀ b : Bool, site false (kind d) b=atStage false (vertexId d b) ∧
    tags o j⊆(vertex (vertexId d b)).label.toFinset ∧ 4≤(vertex (vertexId d b)).label.toFinset.card

private instance (o : OccId) : Decidable (endpointData o) := by unfold endpointData; infer_instance
private def chunk (n : ℕ) := (((List.finRange 448).drop (4*n)).take 4).all fun o => decide (endpointData o)
private theorem c0 : chunk 0=true := by decide +kernel
private theorem c1 : chunk 1=true := by decide +kernel
private theorem c2 : chunk 2=true := by decide +kernel
private theorem c3 : chunk 3=true := by decide +kernel
private theorem c4 : chunk 4=true := by decide +kernel
private theorem c5 : chunk 5=true := by decide +kernel
private theorem c6 : chunk 6=true := by decide +kernel
private theorem c7 : chunk 7=true := by decide +kernel
private theorem c8 : chunk 8=true := by decide +kernel
private theorem c9 : chunk 9=true := by decide +kernel
private theorem c10 : chunk 10=true := by decide +kernel
private theorem c11 : chunk 11=true := by decide +kernel
private theorem c12 : chunk 12=true := by decide +kernel
private theorem c13 : chunk 13=true := by decide +kernel
private theorem c14 : chunk 14=true := by decide +kernel
private theorem c15 : chunk 15=true := by decide +kernel
private theorem c16 : chunk 16=true := by decide +kernel
private theorem c17 : chunk 17=true := by decide +kernel
private theorem c18 : chunk 18=true := by decide +kernel
private theorem c19 : chunk 19=true := by decide +kernel
private theorem c20 : chunk 20=true := by decide +kernel
private theorem c21 : chunk 21=true := by decide +kernel
private theorem c22 : chunk 22=true := by decide +kernel
private theorem c23 : chunk 23=true := by decide +kernel
private theorem c24 : chunk 24=true := by decide +kernel
private theorem c25 : chunk 25=true := by decide +kernel
private theorem c26 : chunk 26=true := by decide +kernel
private theorem c27 : chunk 27=true := by decide +kernel
private theorem c28 : chunk 28=true := by decide +kernel
private theorem c29 : chunk 29=true := by decide +kernel
private theorem c30 : chunk 30=true := by decide +kernel
private theorem c31 : chunk 31=true := by decide +kernel
private theorem c32 : chunk 32=true := by decide +kernel
private theorem c33 : chunk 33=true := by decide +kernel
private theorem c34 : chunk 34=true := by decide +kernel
private theorem c35 : chunk 35=true := by decide +kernel
private theorem c36 : chunk 36=true := by decide +kernel
private theorem c37 : chunk 37=true := by decide +kernel
private theorem c38 : chunk 38=true := by decide +kernel
private theorem c39 : chunk 39=true := by decide +kernel
private theorem c40 : chunk 40=true := by decide +kernel
private theorem c41 : chunk 41=true := by decide +kernel
private theorem c42 : chunk 42=true := by decide +kernel
private theorem c43 : chunk 43=true := by decide +kernel
private theorem c44 : chunk 44=true := by decide +kernel
private theorem c45 : chunk 45=true := by decide +kernel
private theorem c46 : chunk 46=true := by decide +kernel
private theorem c47 : chunk 47=true := by decide +kernel
private theorem c48 : chunk 48=true := by decide +kernel
private theorem c49 : chunk 49=true := by decide +kernel
private theorem c50 : chunk 50=true := by decide +kernel
private theorem c51 : chunk 51=true := by decide +kernel
private theorem c52 : chunk 52=true := by decide +kernel
private theorem c53 : chunk 53=true := by decide +kernel
private theorem c54 : chunk 54=true := by decide +kernel
private theorem c55 : chunk 55=true := by decide +kernel
private theorem c56 : chunk 56=true := by decide +kernel
private theorem c57 : chunk 57=true := by decide +kernel
private theorem c58 : chunk 58=true := by decide +kernel
private theorem c59 : chunk 59=true := by decide +kernel
private theorem c60 : chunk 60=true := by decide +kernel
private theorem c61 : chunk 61=true := by decide +kernel
private theorem c62 : chunk 62=true := by decide +kernel
private theorem c63 : chunk 63=true := by decide +kernel
private theorem c64 : chunk 64=true := by decide +kernel
private theorem c65 : chunk 65=true := by decide +kernel
private theorem c66 : chunk 66=true := by decide +kernel
private theorem c67 : chunk 67=true := by decide +kernel
private theorem c68 : chunk 68=true := by decide +kernel
private theorem c69 : chunk 69=true := by decide +kernel
private theorem c70 : chunk 70=true := by decide +kernel
private theorem c71 : chunk 71=true := by decide +kernel
private theorem c72 : chunk 72=true := by decide +kernel
private theorem c73 : chunk 73=true := by decide +kernel
private theorem c74 : chunk 74=true := by decide +kernel
private theorem c75 : chunk 75=true := by decide +kernel
private theorem c76 : chunk 76=true := by decide +kernel
private theorem c77 : chunk 77=true := by decide +kernel
private theorem c78 : chunk 78=true := by decide +kernel
private theorem c79 : chunk 79=true := by decide +kernel
private theorem c80 : chunk 80=true := by decide +kernel
private theorem c81 : chunk 81=true := by decide +kernel
private theorem c82 : chunk 82=true := by decide +kernel
private theorem c83 : chunk 83=true := by decide +kernel
private theorem c84 : chunk 84=true := by decide +kernel
private theorem c85 : chunk 85=true := by decide +kernel
private theorem c86 : chunk 86=true := by decide +kernel
private theorem c87 : chunk 87=true := by decide +kernel
private theorem c88 : chunk 88=true := by decide +kernel
private theorem c89 : chunk 89=true := by decide +kernel
private theorem c90 : chunk 90=true := by decide +kernel
private theorem c91 : chunk 91=true := by decide +kernel
private theorem c92 : chunk 92=true := by decide +kernel
private theorem c93 : chunk 93=true := by decide +kernel
private theorem c94 : chunk 94=true := by decide +kernel
private theorem c95 : chunk 95=true := by decide +kernel
private theorem c96 : chunk 96=true := by decide +kernel
private theorem c97 : chunk 97=true := by decide +kernel
private theorem c98 : chunk 98=true := by decide +kernel
private theorem c99 : chunk 99=true := by decide +kernel
private theorem c100 : chunk 100=true := by decide +kernel
private theorem c101 : chunk 101=true := by decide +kernel
private theorem c102 : chunk 102=true := by decide +kernel
private theorem c103 : chunk 103=true := by decide +kernel
private theorem c104 : chunk 104=true := by decide +kernel
private theorem c105 : chunk 105=true := by decide +kernel
private theorem c106 : chunk 106=true := by decide +kernel
private theorem c107 : chunk 107=true := by decide +kernel
private theorem c108 : chunk 108=true := by decide +kernel
private theorem c109 : chunk 109=true := by decide +kernel
private theorem c110 : chunk 110=true := by decide +kernel
private theorem c111 : chunk 111=true := by decide +kernel

private theorem chunks (n : Fin 112) : chunk n.val=true := by
  fin_cases n
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111

private theorem endpointFinRangeBlockMember {n k : Nat} (hk : 0 < k) (t : Fin n) :
    t ∈ ((List.finRange n).drop (k * (t.val / k))).take k := by
  let a := k * (t.val / k)
  let r := t.val % k
  have hsum : r + a = t.val := Nat.mod_add_div t.val k
  have hindex : a + r = t.val := (Nat.add_comm a r).trans hsum
  have hlt : r + a < n := by
    rw [hsum]
    exact t.isLt
  have htail : r < n - a := Nat.lt_sub_of_add_lt hlt
  have hi : r < (((List.finRange n).drop a).take k).length := by
    rw [List.length_take, List.length_drop, List.length_finRange]
    exact Nat.lt_min.mpr ⟨Nat.mod_lt _ hk, htail⟩
  change t ∈ ((List.finRange n).drop a).take k
  apply List.mem_iff_getElem.mpr
  refine ⟨r, hi, ?_⟩
  apply Fin.ext
  simpa only [List.getElem_take, List.getElem_drop, List.getElem_finRange,
    Fin.val_cast] using hindex

private theorem sampleBlock (o : OccId) : o∈(((List.finRange 448).drop (4*(o.val/4))).take 4) := by
  exact endpointFinRangeBlockMember (k := 4) (by decide) o
private theorem verified (o : OccId) : endpointData o :=
  of_decide_eq_true (List.all_eq_true.mp (chunks ⟨o.val/4,by have := o.isLt; omega⟩) o (sampleBlock o))

private theorem lat_add (x y : Z4) : latticeVec (x+y)=latticeVec x+latticeVec y := by
  funext i
  exact Int.cast_add _ _

private theorem lat_inj : Function.Injective latticeVec := by
  intro x y eq
  funext i
  have h := congrFun eq i
  change (x i : ℝ)=(y i : ℝ) at h
  exact_mod_cast h

/-- Injectivity is needed only on the actual projected stepped surface. -/
theorem physical_inj {x y : Z4} (hx : latticeVec x∈surface) (hy : latticeVec y∈surface)
    (h : drawingPoint x=drawingPoint y) : x=y :=
  lat_inj (projection_injOn_surface hx hy (congrArg Subtype.val (planeEuclideanHomeomorph.injective h)))

private theorem local_vertex_name (u : EdgeOccurrence) (b : Bool) :
    R148CompleteLocalNames.localName false (row u).context (latticeVec (atStage false (endpoint u b)))=
      ((vertex (endpoint u b)).label.toFinset : Set (Fin 37 × Fin 4)) := by
  ext p
  change (p∈activeSlots (row u).context ∧ _ ) ↔ _
  rw [(active_ok (row u).context p)]
  simpa only [Finset.mem_coe,List.mem_toFinset] using full_endpoint_label false u b p

theorem registered_point {S : Set PlanarOriginalGlobalFlags.Addr} (d : WordDart (@size S)) (b : Bool) :
    let v := point false (seed d) b
    latticeVec v∈surface ∧ rank (physicalName 3 (drawingPoint v))=0 ∧
      (words false S).edge d⊆physicalName 3 (drawingPoint v) := by
  rcases d with ⟨f,j⟩
  let o := proto f
  let a := f.val.1
  let d : WordDart order := ⟨o,j⟩
  let u := (occurrenceFlag d).1
  let c := (occurrence o).1
  let v := vertexId d b
  let p := point false (seed (⟨f,j⟩ : WordDart (@size S))) b
  let L := ((vertex v).label.toFinset : Set (Fin 37 × Fin 4))
  obtain ⟨ht,col,_⟩ := f.property.2.2.choose_spec
  have valid : ValidFacet a.1 a.2 := col ▸ interval_in_source c (height a.1) ht
  obtain ⟨ctx,colourEq,_,flags⟩ := verified o j
  obtain ⟨atV,sub,num⟩ := flags b
  have rel : latticeVec (atStage false v)∈macroCarrier (0,sourceColour c) (stage false) := by
    rw [←colourEq]
    exact R148ActualWholeMacroEdges.root_mem (endpoint_on_edge false u (bit (kind d) b))
  have lifted : latticeVec p=R148ActualFrameNames.point false a (latticeVec (atStage false v)) := by
    change latticeVec (linearIter a.1 (stage false)+site false (kind d) b)=_
    rw [atV,lat_add] <;> rfl
  have rootEq : translateRoot a.1 ((0:Z4),sourceColour c)=a := by
    apply Prod.ext
    · change a.1 + 0 = a.1
      exact add_zero a.1
    · change sourceColour c = a.2
      exact col
  have onS : latticeVec p∈surface := by
    apply macroCarrier_subset_surface valid (stage false)
    rw [←rootEq,macroCarrier_translate_mem]
    change latticeVec p-latticeVec (linearIter a.1 (stage false))∈macroCarrier ((0:Z4),sourceColour c) (stage false)
    rw [lifted]
    unfold R148ActualFrameNames.point
    rw [show latticeVec (linearIter a.1 (stage false))+latticeVec (atStage false v)-latticeVec (linearIter a.1 (stage false))=latticeVec (atStage false v) by abel]
    exact rel
  have localEq : R148CompleteLocalNames.localName false c (latticeVec (atStage false v))=L := by
    change (row u).context = c at ctx
    rw [←ctx]
    exact local_vertex_name u (bit (kind d) b)
  have world : physicalName 3 (drawingPoint p)=R148ActualFrameNames.address a '' L := by
    change name 3 (planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph
      (R148ActualFrameNames.project (latticeVec p))))=_
    rw [Homeomorph.symm_apply_apply,lifted]
    exact (R148ActualFrameNames.world_name false a valid c col ht _ rel).trans (congrArg _ localEq)
  refine ⟨onS,?_,?_⟩
  · unfold rank
    rw [world,Set.ncard_image_of_injective _ (R148ActualFrameNames.address_inj a)]
    change 4-((vertex v).label.toFinset : Set (Fin 37 × Fin 4)).ncard=0
    rw [Set.ncard_coe_finset]
    change 4 ≤ (vertex v).label.toFinset.card at num
    omega
  · rw [world]
    exact (PlanarOriginalFlagRows.key (S := S) f j).subset.trans
      (image_mono (show (tags o j : Set (Fin 37 × Fin 4))⊆L from sub))

/-- Both flags of a physical macroedge yield different points even when an
opposite incident face uses a different central root. -/
theorem two_points {S : Set PlanarOriginalGlobalFlags.Addr} (d : WordDart (@size S)) :
    drawingPoint (point false (seed d) false)≠drawingPoint (point false (seed d) true) := by
  intro eq
  have pp := physical_inj (registered_point d false).1 (registered_point d true).1 eq
  exact (verified (proto d.1) d.2).2.2.1 (add_left_cancel pp)

/-- Whole edge and exact two-point lower trace in the actual physical
reference. The head is the next dart's signed lattice start. -/
theorem edge_endpoints {S : Set PlanarOriginalGlobalFlags.Addr} (d : WordDart (@size S)) :
    let w := words false S
    ∃ e : Row 1, e.val=w.edge d ∧
      skel 1 ∩ PlanarOriginalGlobalPatch.body e=
        {drawingPoint (w.start d),drawingPoint (w.start (wordNext w.size d))} ∧
      drawingPoint (w.start d)≠drawingPoint (w.start (wordNext w.size d)) ∧
      latticeVec (w.start d)∈surface := by
  obtain ⟨e,key,_⟩ := PlanarOriginalFlagRows.dart_row d.1 d.2
  let p (b : Bool) := drawingPoint (point false (seed d) b)
  have hit (b : Bool) : p b∈skel 1 ∩ PlanarOriginalGlobalPatch.body e := by
    have h := (registered_point d b).2
    refine ⟨show rank (physicalName 3 (p b))<1 from h.1.trans_lt (by decide +kernel),?_⟩
    change e.val ⊆ physicalName 3 (p b)
    have named : (words false S).edge d ⊆ physicalName 3 (p b) := h.2
    exact key.subset.trans named
  have ne : p false≠p true := two_points d
  obtain ⟨q,_,ends⟩ := interval_data e
  have pair : skel 1 ∩ PlanarOriginalGlobalPatch.body e={p false,p true} := by
    rw [ends]
    have h0 := ends.subset (hit false)
    have h1 := ends.subset (hit true)
    simp only [mem_insert_iff,mem_singleton_iff] at h0 h1
    rcases h0 with a | a <;> rcases h1 with b | b
    · exact False.elim (ne (a.trans b.symm))
    · rw [a,b]
    · rw [a,b,pair_comm]
    · exact False.elim (ne (a.trans b.symm))
  change ∃ e : Row 1, e.val=(words false S).edge d ∧
    skel 1 ∩ PlanarOriginalGlobalPatch.body e={p false,drawingPoint (point false (seed (wordNext size d)) false)} ∧
    p false≠drawingPoint (point false (seed (wordNext size d)) false) ∧ latticeVec _∈surface
  rw [turned]
  exact ⟨e,key,pair,ne,(registered_point d false).1⟩

end RauzyN4.PlanarOriginalEndpointPlacement
