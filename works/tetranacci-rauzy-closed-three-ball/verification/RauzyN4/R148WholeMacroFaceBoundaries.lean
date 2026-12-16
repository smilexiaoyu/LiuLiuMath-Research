import RauzyN4.R148FaceBoundaryWitnessData

/-! Each entire third-body intersection with a macro-three whole face is exactly
the union of its incidence-one boundary edges. All 448 face occurrences are
covered by their effective 32-context table. -/

noncomputable section

namespace RauzyN4.R148WholeMacroFaceBoundaries

open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148MacroThreeCornerTables R148CubicalCellSemantics
open R148WholeMacroFaces R148CompleteMacroContexts R148FaceBoundaryWitnessData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem andTrueParts {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

theorem clipped_bounds {u d : Z4} {a : FacetAddress} (hs : subcell d u) (ha : InCube a d) (k : Fin 4) :
    2*max (squareLow u k) (a.1 k) ≤ d k ∧ d k ≤ 2*min (squareHigh u k) (cubeTop a k) := by
  have s : 2*squareLow u k ≤ d k ∧ d k ≤ 2*squareHigh u k := hs k
  have b := ha k
  constructor
  · rcases le_total (squareLow u k) (a.1 k) with he | he
    · simpa [max_eq_right he] using b.1
    · simpa [max_eq_left he] using s.1
  · rcases le_total (squareHigh u k) (cubeTop a k) with he | he
    · simpa [min_eq_left he] using s.2
    · simpa [min_eq_right he] using b.2

theorem smallCell_trans {e u d : Z4} (h : smallCellInside e u) (hd : subcell d e) : subcell d u := by
  intro k
  have b := h k
  have q : 2*squareLow e k ≤ d k ∧ d k ≤ 2*squareHigh e k := hd k
  change 2*squareLow u k ≤ d k ∧ d k ≤ 2*squareHigh u k
  constructor <;> omega

private theorem exclusion_sound (f : FaceId) (row : ThirdRow) (m n : ℕ) (d : Z4)
    (check : exclusionTest f row m n = true)
    (hu : subcell d (nthOr 0 (faceSquares f) m))
    (ha : InCube (externalCube row.1 (nthOr ((0 : Z4),0) (cubeList row.1.2) n)) d) :
    ∃ e ∈ faceEdges f, subcell d e := by
  let u := nthOr 0 (faceSquares f) m
  let a := externalCube row.1 (nthOr ((0 : Z4),0) (cubeList row.1.2) n)
  let z := row.2 / 16^(m*(cubeList row.1.2).length+n) % 16
  change (if h : z < 4 then decide (apartOn u a ⟨z,h⟩)
    else decide (z-4 < (faceEdges f).length ∧ overlapInside u a (nthOr 0 (faceEdges f) (z-4)))) = true at check
  split at check
  next hz =>
    let k : Fin 4 := ⟨z,hz⟩
    have apart : apartOn u a k := of_decide_eq_true check
    have both := clipped_bounds (u := u) (a := a) hu ha k
    unfold apartOn at apart
    omega
  next _ =>
    obtain ⟨ne,good⟩ := of_decide_eq_true check
    refine ⟨nthOr 0 (faceEdges f) (z-4),nthOr_mem _ _ _ ne,?_⟩
    intro k
    let e := nthOr 0 (faceEdges f) (z-4)
    have hp : squareLow e k ≤ max (squareLow u k) (a.1 k) ∧
        min (squareHigh u k) (cubeTop a k) ≤ squareHigh e k := good k
    have hb := clipped_bounds (u := u) (a := a) hu ha k
    change 2*squareLow e k ≤ d k ∧ d k ≤ 2*squareHigh e k
    constructor <;> omega

def edgeBoundary (f : FaceId) : Set R4 := ⋃ e ∈ faceEdges f, closedCell e

def thirdBodyAt (c : Context) (f : FaceId) : Set R4 := {x |
  ∃ r : PlacementId,
    (mark c r.1 r.2 = true ∧ r ≠ (18,(faceState f).1) ∧ r ≠ (faceState f).2) ∧
    x ∈ macroCarrier (Kernel.carryVector r.1,r.2) 3}

private theorem thirdBody_occurrence (o : OccId) (x : R4) :
    x ∈ thirdBodyAt (occurrence o).1 (occurrence o).2 ↔
      ∃ r : PlacementId, IsThird o r ∧ x ∈ macroCarrier (Kernel.carryVector r.1,r.2) 3 := Iff.rfl

theorem whole_face_boundary_at_occurrence (o : OccId) :
    pairBody (occurrence o).2 ∩ thirdBodyAt (occurrence o).1 (occurrence o).2 = edgeBoundary (occurrence o).2 := by
  let f := (occurrence o).2
  ext x
  constructor
  · rintro ⟨hf,ht⟩
    change x ∈ pairBody f at hf
    rw [whole_face_eq_squares] at hf
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hf
    obtain ⟨hu,hux⟩ := Set.mem_iUnion.mp hu
    obtain ⟨r,hr,hrx⟩ := (thirdBody_occurrence o x).mp ht
    have rows : ∀ r : PlacementId, IsThird o r → (thirdRows f).any (fun p => decide (p.1=r)) = true :=
      of_decide_eq_true (checkedOccurrence o).2
    obtain ⟨row,hrow,eqr⟩ := List.any_eq_true.mp (rows r hr)
    have er : row.1 = r := of_decide_eq_true eqr
    subst r
    obtain ⟨b,hb,hbx⟩ := (literal_cubes_at _ _ _).mp hrx
    obtain ⟨m,hm,hu'⟩ := index_of_mem (0 : Z4) (faceSquares f) hu
    obtain ⟨n,hn,hb'⟩ := index_of_mem ((0 : Z4),0) (cubeList row.1.2) hb
    have cert := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (checkedFace f).1 row hrow) m (List.mem_range.mpr hm)) n (List.mem_range.mpr hn)
    obtain ⟨e,he,ex⟩ := exclusion_sound f row m n (atom x) cert
      (by rw [hu']; exact (mem_closedCell _ _).mp hux) (by rw [hb']; exact hbx)
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he,(mem_closedCell _ _).mpr ex⟩⟩
  · intro hx
    obtain ⟨e,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨he,hex⟩ := Set.mem_iUnion.mp hx
    have hsub := (mem_closedCell _ _).mp hex
    have ec := List.all_eq_true.mp (checkedFace f).2.1 e he
    obtain ⟨_,uc⟩ := andTrueParts ec
    obtain ⟨u,hu,contained⟩ := List.any_eq_true.mp uc
    have hface : x ∈ pairBody f := by
      rw [whole_face_eq_squares]
      exact Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨hu,(mem_closedCell _ _).mpr
        (smallCell_trans (of_decide_eq_true contained) hsub)⟩⟩
    obtain ⟨n,hn,eqn⟩ := index_of_mem (0 : Z4) (faceEdges f) he
    have sc := List.all_eq_true.mp (checkedOccurrence o).1 n (List.mem_range.mpr hn)
    let s := supplier o n
    have checked : IsThird o s.1 ∧ s.2 < (cubeList s.1.2).length ∧
        cellInside (externalCube s.1 (nthOr ((0 : Z4),0) (cubeList s.1.2) s.2)) (nthOr 0 (faceEdges f) n) :=
      of_decide_eq_true sc
    obtain ⟨hs,hindex,hcontained⟩ := checked
    rw [eqn] at hcontained
    refine ⟨hface,(thirdBody_occurrence o x).mpr ⟨s.1,hs,(literal_cubes_at _ _ _).mpr ?_⟩⟩
    exact ⟨_,nthOr_mem ((0 : Z4),0) _ _ hindex,cellInside_sound hcontained hsub⟩

/-- The two checked indices correspond to one of the 448 actual face occurrences. -/
theorem whole_face_third_boundary (c : Context) (f : FaceId) (hf : IsFaceAt c f) :
    pairBody f ∩ thirdBodyAt c f = edgeBoundary f := by
  have h := whole_face_boundary_at_occurrence (registered c f)
  simpa only [(registered_iff c f).mp hf] using h

end RauzyN4.R148WholeMacroFaceBoundaries
