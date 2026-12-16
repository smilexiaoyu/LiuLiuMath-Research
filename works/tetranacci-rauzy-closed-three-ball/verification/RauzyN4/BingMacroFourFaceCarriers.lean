import RauzyN4.R148WholeMacroFaces

/-! Complete macro-four pair intersections from the literal seven-edge
substitution. Every full real intersection, including all lower-dimensional
parts, is checked against the displayed finite closed-square carrier. -/
noncomputable section
namespace RauzyN4.BingMacroFourFaceCarriers
open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148CubicalCellSemantics R148WholeMacroFaces
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

def cubeList : Fin 4 → List FacetAddress :=
  ![[(![0, 0, 0, 0], 0), (![0, 0, 0, 0], 1), (![0, 0, 0, 0], 2), (![0, 0, 0, 0], 3), (![0, 0, 0, 1], 0), (![0, 0, 0, 1], 1), (![0, 0, 0, 1], 2), (![0, 0, 1, -1], 0), (![0, 0, 1, -1], 1), (![0, 0, 1, -1], 2), (![0, 0, 1, -1], 3), (![0, 0, 1, 0], 0), (![0, 0, 1, 0], 1), (![0, 1, -1, 0], 0), (![0, 1, -1, 0], 1), (![0, 1, -1, 0], 2), (![0, 1, -1, 0], 3), (![0, 1, -1, 1], 0), (![0, 1, -1, 1], 1), (![0, 1, -1, 1], 2), (![0, 1, 0, -1], 0), (![0, 1, 0, -1], 1), (![0, 1, 0, -1], 2), (![0, 1, 0, -1], 3), (![0, 1, 0, 0], 0)],
    [(![1, -1, 0, 0], 0), (![1, -1, 0, 0], 1), (![1, -1, 0, 0], 2), (![1, -1, 0, 0], 3), (![1, -1, 0, 1], 0), (![1, -1, 0, 1], 1), (![1, -1, 0, 1], 2), (![1, -1, 1, -1], 0), (![1, -1, 1, -1], 1), (![1, -1, 1, -1], 2), (![1, -1, 1, -1], 3), (![1, -1, 1, 0], 0), (![1, -1, 1, 0], 1)],
    [(![1, 0, -1, 0], 0), (![1, 0, -1, 0], 1), (![1, 0, -1, 0], 2), (![1, 0, -1, 0], 3), (![1, 0, -1, 1], 0), (![1, 0, -1, 1], 1), (![1, 0, -1, 1], 2)],
    [(![1, 0, 0, -1], 0), (![1, 0, 0, -1], 1), (![1, 0, 0, -1], 2), (![1, 0, 0, -1], 3)]]

theorem four_cube_list (i : Fin 4) : tiles (0,i) 4 = (cubeList i).toFinset := by
  fin_cases i <;> decide

def shift4 (q : Z4) : Z4 := linearIter q 4

theorem four_tiles_translate (q : Z4) (i : Fin 4) :
    tiles (q,i) 4 = (cubeList i).toFinset.image (translateRoot (shift4 q)) := by
  have h := tiles_translate q ((0 : Z4),i) 4
  simpa only [translateRoot,add_zero,four_cube_list,shift4] using h

def faceSquares : FaceId → List Z4 :=
  ![[![0, 1, 1, 4], ![0, 1, 2, 3], ![0, 1, 3, 2]],
    [![0, 3, -1, 4]],
    [![0, 2, 1, 3], ![0, 3, 0, 3], ![0, 3, 1, 2]],
    [![1, 1, 4, -2]],
    [![1, 2, 3, -2], ![1, 3, 2, -2]],
    [![0, 1, 4, -1], ![0, 1, 4, 1]],
    [![0, 2, 3, -1], ![0, 2, 3, 1], ![0, 3, 2, -1], ![0, 3, 2, 1]],
    [![1, 4, -2, 1], ![1, 4, -2, 3]],
    [![1, 4, -1, 0], ![1, 4, 0, -1], ![1, 4, 1, -2]],
    [![0, 4, -1, 1], ![0, 4, -1, 3], ![0, 4, 1, -1], ![0, 4, 1, 1]],
    [![2, 0, 1, 1], ![2, 0, 1, 3], ![2, 0, 3, -1], ![2, 0, 3, 1]],
    [![1, 0, 1, 4], ![1, 0, 2, 3], ![1, 0, 3, 2]],
    [![1, 0, 4, -1], ![1, 0, 4, 1]],
    [![2, 1, 0, 1], ![2, 1, 0, 3], ![2, 2, -1, 1], ![2, 2, -1, 3], ![2, 3, -2, 1], ![2, 3, -2, 3]],
    [![1, 1, 0, 4], ![1, 2, -1, 4], ![1, 3, -2, 4]],
    [![2, 1, 1, 0], ![2, 1, 2, -1], ![2, 1, 3, -2], ![2, 2, 1, -1], ![2, 3, -1, 0], ![2, 3, 0, -1], ![2, 3, 1, -2]],
    [![2, 0, 1, 1], ![2, 0, 1, 3], ![2, 0, 3, -1], ![2, 0, 3, 1]],
    [![2, 1, 0, 1], ![2, 1, 0, 3], ![2, 2, -1, 1], ![2, 2, -1, 3]],
    [![2, 1, 1, 0], ![2, 1, 2, -1], ![2, 2, 1, -1]],
    [![0, 1, 1, 4], ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 3, -1, 4], ![0, 3, 0, 3], ![0, 3, 1, 2]],
    [![1, 0, 1, 4], ![1, 0, 2, 3], ![1, 0, 3, 2]],
    [![1, 1, 0, 4], ![1, 2, -1, 4]],
    [![1, 1, 4, -2], ![1, 2, 3, -2], ![1, 3, 2, -2]],
    [![2, 1, 3, -2]],
    [![0, 1, 4, -1], ![0, 1, 4, 1], ![0, 2, 3, -1], ![0, 2, 3, 1], ![0, 3, 2, -1], ![0, 3, 2, 1]],
    [![1, 0, 4, -1], ![1, 0, 4, 1]],
    [![1, 4, -2, 1], ![1, 4, -2, 3]],
    [![2, 3, -2, 1], ![2, 3, -2, 3]],
    [![1, 3, -2, 4]],
    [![1, 4, -1, 0], ![1, 4, 0, -1], ![1, 4, 1, -2]],
    [![2, 3, -1, 0], ![2, 3, 0, -1], ![2, 3, 1, -2]],
    [![0, 4, -1, 1], ![0, 4, -1, 3], ![0, 4, 1, -1], ![0, 4, 1, 1]],
    [![2, -1, 1, 4], ![2, -1, 2, 3], ![2, -1, 3, 2]],
    [![3, -2, 1, 4]],
    [![3, -2, 2, 3], ![3, -2, 3, 2]],
    [![3, -1, 4, -2]],
    [![2, -1, 4, -1], ![2, -1, 4, 1]],
    [![3, -2, 4, -1], ![3, -2, 4, 1]],
    [![3, 0, 0, 1], ![3, 0, 0, 3]],
    [![4, -1, 0, 1], ![4, -1, 0, 3]],
    [![3, -1, 0, 4]],
    [![3, 0, 1, 0], ![3, 0, 2, -1], ![3, 0, 3, -2]],
    [![4, -1, 1, 0], ![4, -1, 2, -1], ![4, -1, 3, -2]],
    [![2, 0, 1, 1], ![2, 0, 1, 3], ![2, 0, 3, -1], ![2, 0, 3, 1]],
    [![3, 0, 0, 1], ![3, 0, 0, 3]],
    [![3, 0, 1, 0], ![3, 0, 2, -1]],
    [![2, -1, 1, 4], ![2, -1, 2, 3], ![2, -1, 3, 2]],
    [![3, -1, 4, -2]],
    [![3, 0, 3, -2]],
    [![2, -1, 4, -1], ![2, -1, 4, 1]],
    [![4, -2, 1, 1], ![4, -2, 1, 3], ![4, -2, 3, -1], ![4, -2, 3, 1]],
    [![3, -2, 1, 4], ![3, -2, 2, 3], ![3, -2, 3, 2]],
    [![3, -2, 4, -1], ![3, -2, 4, 1]],
    [![4, -1, 0, 1], ![4, -1, 0, 3]],
    [![3, -1, 0, 4]],
    [![4, -1, 1, 0], ![4, -1, 2, -1], ![4, -1, 3, -2]],
    [![2, 1, -1, 4]],
    [![3, 0, -1, 4]],
    [![3, 1, -2, 4]],
    [![3, 1, 0, 0], ![3, 2, -1, 0]],
    [![4, 1, -1, 0]],
    [![2, 1, 0, 1], ![2, 1, 0, 3], ![2, 2, -1, 1], ![2, 2, -1, 3]],
    [![3, 0, 0, 1], ![3, 0, 0, 3]],
    [![3, 1, 0, 0]],
    [![2, 1, -1, 4]],
    [![3, 2, -2, 1], ![3, 2, -2, 3]],
    [![3, 2, -1, 0]],
    [![4, 0, -1, 1], ![4, 0, -1, 3], ![4, 1, -2, 1], ![4, 1, -2, 3]],
    [![3, 0, -1, 4], ![3, 1, -2, 4]],
    [![4, 1, -1, 0]],
    [![2, 1, 1, 0], ![2, 1, 2, -1], ![2, 2, 1, -1]],
    [![3, 0, 1, 0], ![3, 0, 2, -1]],
    [![3, 1, 0, 0]],
    [![3, 1, 2, -2]],
    [![3, 2, 0, -1], ![3, 2, 1, -2]],
    [![4, 0, 1, -1], ![4, 1, 0, -1], ![4, 1, 1, -2]]]

def rightCube (f : FaceId) (b : FacetAddress) : FacetAddress :=
  translateRoot (shift4 (Kernel.carryVector (faceState f).2.1)) b

def insideCheck (f : FaceId) : Bool :=
  (faceSquares f).all fun u =>
    (decide (degree u = 2) &&
      (cubeList (faceState f).1).any (fun a => decide (cellInside a u))) &&
      (cubeList (faceState f).2.2).any (fun b => decide (cellInside (rightCube f b) u))

def coverCheck (f : FaceId) : Bool :=
  (cubeList (faceState f).1).all fun a =>
    (cubeList (faceState f).2.2).all fun b =>
      decide (cubesApart a (rightCube f b)) ||
      (faceSquares f).any (fun u => decide (liesUnder a (rightCube f b) u))

private theorem checked0 : insideCheck 0 = true ∧ coverCheck 0 = true := by decide
private theorem checked1 : insideCheck 1 = true ∧ coverCheck 1 = true := by decide
private theorem checked2 : insideCheck 2 = true ∧ coverCheck 2 = true := by decide
private theorem checked3 : insideCheck 3 = true ∧ coverCheck 3 = true := by decide
private theorem checked4 : insideCheck 4 = true ∧ coverCheck 4 = true := by decide
private theorem checked5 : insideCheck 5 = true ∧ coverCheck 5 = true := by decide
private theorem checked6 : insideCheck 6 = true ∧ coverCheck 6 = true := by decide
private theorem checked7 : insideCheck 7 = true ∧ coverCheck 7 = true := by decide
private theorem checked8 : insideCheck 8 = true ∧ coverCheck 8 = true := by decide
private theorem checked9 : insideCheck 9 = true ∧ coverCheck 9 = true := by decide
private theorem checked10 : insideCheck 10 = true ∧ coverCheck 10 = true := by decide
private theorem checked11 : insideCheck 11 = true ∧ coverCheck 11 = true := by decide
private theorem checked12 : insideCheck 12 = true ∧ coverCheck 12 = true := by decide
private theorem checked13 : insideCheck 13 = true ∧ coverCheck 13 = true := by decide
private theorem checked14 : insideCheck 14 = true ∧ coverCheck 14 = true := by decide
private theorem checked15 : insideCheck 15 = true ∧ coverCheck 15 = true := by decide
private theorem checked16 : insideCheck 16 = true ∧ coverCheck 16 = true := by decide
private theorem checked17 : insideCheck 17 = true ∧ coverCheck 17 = true := by decide
private theorem checked18 : insideCheck 18 = true ∧ coverCheck 18 = true := by decide
private theorem checked19 : insideCheck 19 = true ∧ coverCheck 19 = true := by decide
private theorem checked20 : insideCheck 20 = true ∧ coverCheck 20 = true := by decide
private theorem checked21 : insideCheck 21 = true ∧ coverCheck 21 = true := by decide
private theorem checked22 : insideCheck 22 = true ∧ coverCheck 22 = true := by decide
private theorem checked23 : insideCheck 23 = true ∧ coverCheck 23 = true := by decide
private theorem checked24 : insideCheck 24 = true ∧ coverCheck 24 = true := by decide
private theorem checked25 : insideCheck 25 = true ∧ coverCheck 25 = true := by decide
private theorem checked26 : insideCheck 26 = true ∧ coverCheck 26 = true := by decide
private theorem checked27 : insideCheck 27 = true ∧ coverCheck 27 = true := by decide
private theorem checked28 : insideCheck 28 = true ∧ coverCheck 28 = true := by decide
private theorem checked29 : insideCheck 29 = true ∧ coverCheck 29 = true := by decide
private theorem checked30 : insideCheck 30 = true ∧ coverCheck 30 = true := by decide
private theorem checked31 : insideCheck 31 = true ∧ coverCheck 31 = true := by decide
private theorem checked32 : insideCheck 32 = true ∧ coverCheck 32 = true := by decide
private theorem checked33 : insideCheck 33 = true ∧ coverCheck 33 = true := by decide
private theorem checked34 : insideCheck 34 = true ∧ coverCheck 34 = true := by decide
private theorem checked35 : insideCheck 35 = true ∧ coverCheck 35 = true := by decide
private theorem checked36 : insideCheck 36 = true ∧ coverCheck 36 = true := by decide
private theorem checked37 : insideCheck 37 = true ∧ coverCheck 37 = true := by decide
private theorem checked38 : insideCheck 38 = true ∧ coverCheck 38 = true := by decide
private theorem checked39 : insideCheck 39 = true ∧ coverCheck 39 = true := by decide
private theorem checked40 : insideCheck 40 = true ∧ coverCheck 40 = true := by decide
private theorem checked41 : insideCheck 41 = true ∧ coverCheck 41 = true := by decide
private theorem checked42 : insideCheck 42 = true ∧ coverCheck 42 = true := by decide
private theorem checked43 : insideCheck 43 = true ∧ coverCheck 43 = true := by decide
private theorem checked44 : insideCheck 44 = true ∧ coverCheck 44 = true := by decide
private theorem checked45 : insideCheck 45 = true ∧ coverCheck 45 = true := by decide
private theorem checked46 : insideCheck 46 = true ∧ coverCheck 46 = true := by decide
private theorem checked47 : insideCheck 47 = true ∧ coverCheck 47 = true := by decide
private theorem checked48 : insideCheck 48 = true ∧ coverCheck 48 = true := by decide
private theorem checked49 : insideCheck 49 = true ∧ coverCheck 49 = true := by decide
private theorem checked50 : insideCheck 50 = true ∧ coverCheck 50 = true := by decide
private theorem checked51 : insideCheck 51 = true ∧ coverCheck 51 = true := by decide
private theorem checked52 : insideCheck 52 = true ∧ coverCheck 52 = true := by decide
private theorem checked53 : insideCheck 53 = true ∧ coverCheck 53 = true := by decide
private theorem checked54 : insideCheck 54 = true ∧ coverCheck 54 = true := by decide
private theorem checked55 : insideCheck 55 = true ∧ coverCheck 55 = true := by decide
private theorem checked56 : insideCheck 56 = true ∧ coverCheck 56 = true := by decide
private theorem checked57 : insideCheck 57 = true ∧ coverCheck 57 = true := by decide
private theorem checked58 : insideCheck 58 = true ∧ coverCheck 58 = true := by decide
private theorem checked59 : insideCheck 59 = true ∧ coverCheck 59 = true := by decide
private theorem checked60 : insideCheck 60 = true ∧ coverCheck 60 = true := by decide
private theorem checked61 : insideCheck 61 = true ∧ coverCheck 61 = true := by decide
private theorem checked62 : insideCheck 62 = true ∧ coverCheck 62 = true := by decide
private theorem checked63 : insideCheck 63 = true ∧ coverCheck 63 = true := by decide
private theorem checked64 : insideCheck 64 = true ∧ coverCheck 64 = true := by decide
private theorem checked65 : insideCheck 65 = true ∧ coverCheck 65 = true := by decide
private theorem checked66 : insideCheck 66 = true ∧ coverCheck 66 = true := by decide
private theorem checked67 : insideCheck 67 = true ∧ coverCheck 67 = true := by decide
private theorem checked68 : insideCheck 68 = true ∧ coverCheck 68 = true := by decide
private theorem checked69 : insideCheck 69 = true ∧ coverCheck 69 = true := by decide
private theorem checked70 : insideCheck 70 = true ∧ coverCheck 70 = true := by decide
private theorem checked71 : insideCheck 71 = true ∧ coverCheck 71 = true := by decide
private theorem checked72 : insideCheck 72 = true ∧ coverCheck 72 = true := by decide
private theorem checked73 : insideCheck 73 = true ∧ coverCheck 73 = true := by decide
private theorem checked74 : insideCheck 74 = true ∧ coverCheck 74 = true := by decide
private theorem checked75 : insideCheck 75 = true ∧ coverCheck 75 = true := by decide

theorem faceChecks (f : FaceId) : insideCheck f = true ∧ coverCheck f = true := by
  fin_cases f
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75

theorem literal_cubes_at (q : Z4) (i : Fin 4) (x : R4) :
    x ∈ macroCarrier (q,i) 4 ↔
      ∃ a ∈ cubeList i, InCube (translateRoot (shift4 q) a) (atom x) := by
  constructor
  · rintro ⟨s,hs,hx⟩
    rw [four_tiles_translate] at hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨a,List.mem_toFinset.mp ha,(facet_iff_atom _ _).mp hx⟩
  · rintro ⟨a,ha,hx⟩
    refine ⟨translateRoot (shift4 q) a,?_,(facet_iff_atom _ _).mpr hx⟩
    rw [four_tiles_translate]
    exact Finset.mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩

theorem shift4_zero : shift4 (0 : Z4) = 0 := by
  funext k
  fin_cases k <;> norm_num [shift4,linearIter,linearStep,carryNext,Matrix.cons_val_two,Matrix.cons_val_three]

theorem translate_zero (s : FacetAddress) : translateRoot 0 s = s := by
  rcases s with ⟨q,i⟩
  simp [translateRoot]

theorem literal_cubes_zero (i : Fin 4) (x : R4) :
    x ∈ macroCarrier (0,i) 4 ↔ ∃ a ∈ cubeList i, InCube a (atom x) := by
  simpa only [shift4_zero,translate_zero] using literal_cubes_at 0 i x

def pairBody (f : FaceId) : Set R4 :=
  macroCarrier (0,(faceState f).1) 4 ∩
    macroCarrier (Kernel.carryVector (faceState f).2.1,(faceState f).2.2) 4

theorem faceSquare_degree (f : FaceId) {u : Z4} (hu : u ∈ faceSquares f) : degree u = 2 := by
  have h := List.all_eq_true.mp (faceChecks f).1 u hu
  obtain ⟨hh,_⟩ := bool_and_true h
  exact of_decide_eq_true (bool_and_true hh).1

/-- This includes the zero- and one-dimensional components of the full intersection. -/
theorem whole_face_eq_squares (f : FaceId) : pairBody f = ⋃ u ∈ faceSquares f, closedCell u := by
  ext x
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨a,ha,hax⟩ := (literal_cubes_zero _ _).mp hl
    obtain ⟨b,hb,hbx⟩ := (literal_cubes_at _ _ _).mp hr
    have check := List.all_eq_true.mp (List.all_eq_true.mp (faceChecks f).2 a ha) b hb
    rcases bool_or_true check with apart | under
    · exact (cubesApart_sound (of_decide_eq_true apart) ⟨hax,hbx⟩).elim
    · obtain ⟨u,hu,good⟩ := List.any_eq_true.mp under
      exact Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨hu,(mem_closedCell _ _).mpr
        (liesUnder_sound (of_decide_eq_true good) hax hbx)⟩⟩
  · intro hx
    obtain ⟨u,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hu,hx⟩ := Set.mem_iUnion.mp hx
    have h := List.all_eq_true.mp (faceChecks f).1 u hu
    obtain ⟨left,right⟩ := bool_and_true h
    obtain ⟨_,al⟩ := bool_and_true left
    obtain ⟨a,ha,au⟩ := List.any_eq_true.mp al
    obtain ⟨b,hb,bu⟩ := List.any_eq_true.mp right
    have hc := (mem_closedCell _ _).mp hx
    exact ⟨(literal_cubes_zero _ _).mpr ⟨a,ha,cellInside_sound (of_decide_eq_true au) hc⟩,
      (literal_cubes_at _ _ _).mpr ⟨b,hb,cellInside_sound (of_decide_eq_true bu) hc⟩⟩

end RauzyN4.BingMacroFourFaceCarriers
