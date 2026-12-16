import RauzyN4.R148CubicalCellSemantics

/-! A bit of a finite cubical mask decides the entire relatively open atom of
a real point. The mask is built from the literal grid-cell coordinates. -/
noncomputable section
open Set
namespace RauzyN4.R148LiteralMaskSemantics
open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148CubicalCellSemantics
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

abbrev MacroAddress := R148LiteralMacroVertexOracle.Address
def depth : Bool → ℕ | false => 3 | true => 4

def Grid (d : Z4) : Prop := ∀ j : Fin 4, -2 ≤ d j ∧ d j ≤ 4
instance (d : Z4) : Decidable (Grid d) := by unfold Grid; infer_instance

def key (d : Z4) : ℕ :=
  ((d 0 + 2) + 7 * ((d 1 + 2) + 7 * ((d 2 + 2) + 7 * (d 3 + 2)))).toNat

private theorem unpair {a b c e : ℤ} (ha : -2 ≤ a ∧ a ≤ 4)
    (hb : -2 ≤ b ∧ b ≤ 4) (h : a + 2 + 7*c = b + 2 + 7*e) : a = b ∧ c = e := by omega

theorem key_injective {a b : Z4} (ha : Grid a) (hb : Grid b) (h : key a = key b) : a = b := by
  have A0 := (ha 0).1
  have A1 := (ha 1).1
  have A2 := (ha 2).1
  have A3 := (ha 3).1
  have B0 := (hb 0).1
  have B1 := (hb 1).1
  have B2 := (hb 2).1
  have B3 := (hb 3).1
  have h' : a 0+2+7*(a 1+2+7*(a 2+2+7*(a 3+2))) =
      b 0+2+7*(b 1+2+7*(b 2+2+7*(b 3+2))) := by unfold key at h; omega
  obtain ⟨h0,h'⟩ := unpair (ha 0) (hb 0) h'
  obtain ⟨h1,h'⟩ := unpair (ha 1) (hb 1) h'
  obtain ⟨h2,h'⟩ := unpair (ha 2) (hb 2) h'
  have h3 : a 3 = b 3 := by omega
  funext j
  fin_cases j <;> assumption

def axis (n : ℤ) : List ℤ := if n % 2 = 0 then [n] else [n-1,n,n+1]

theorem axis_spec (d n : ℤ) :
    d ∈ axis n ↔ 2*(n/2) ≤ d ∧ d ≤ 2*((n+1)/2) := by
  by_cases h : n % 2 = 0 <;> simp [axis,h] <;> omega

def points (u : Z4) : List Z4 :=
  (axis (u 0)).flatMap fun a => (axis (u 1)).flatMap fun b =>
  (axis (u 2)).flatMap fun c => (axis (u 3)).map fun d => ![a,b,c,d]

theorem points_spec (d u : Z4) : d ∈ points u ↔ subcell d u := by
  simp only [points, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,f,hf,rfl⟩ j
    fin_cases j
    · exact (axis_spec _ _).mp ha
    · exact (axis_spec _ _).mp hb
    · exact (axis_spec _ _).mp hc
    · exact (axis_spec _ _).mp hf
  · intro h
    refine ⟨d 0, (axis_spec _ _).mpr (h 0), d 1, (axis_spec _ _).mpr (h 1),
      d 2, (axis_spec _ _).mpr (h 2), d 3, (axis_spec _ _).mpr (h 3), ?_⟩
    funext j
    fin_cases j <;> rfl

noncomputable def pack : List Z4 → ℕ
  | [] => 0
  | a :: l => if Grid a then 2^(key a) ||| pack l else pack l

theorem pack_spec (d : Z4) (hd : Grid d) (l : List Z4) :
    (pack l).testBit (key d) = true ↔ d ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    by_cases ha : Grid a
    · have he : key a = key d ↔ d = a :=
        ⟨fun e => (key_injective ha hd e).symm, fun e => congrArg key e.symm⟩
      simp [pack,ha,Nat.testBit_or,Nat.testBit_two_pow,ih,he]
    · have hne : d ≠ a := fun h => ha (h ▸ hd)
      simp [pack,ha,ih,hne]

def mask (cells : List Z4) : ℕ := pack (cells.flatMap points)

theorem mask_spec (cells : List Z4) (x : R4) (hx : Grid (atom x)) :
    (mask cells).testBit (key (atom x)) = true ↔ ∃ u ∈ cells, x ∈ closedCell u := by
  rw [mask,pack_spec _ hx,List.mem_flatMap]
  exact exists_congr fun u => and_congr_right fun _ =>
    (points_spec _ _).trans (mem_closedCell _ _).symm

def cubeCode (s : MacroAddress) : Z4 := fun j => 2*s.1 j + if j = s.2 then 0 else 1

theorem cubeCode_spec (s : MacroAddress) (x : R4) :
    x ∈ closedCell (cubeCode s) ↔ x ∈ facet s.1 s.2 := by
  rw [mem_closedCell,facet_iff_atom]
  constructor <;> intro h j <;> have hj := h j <;>
    by_cases he : j = s.2 <;> simp [cubeCode,cubeTop,he] at hj ⊢ <;> omega

def fourCubes : Fin 4 → List MacroAddress := ![
  [(![0,0,0,0],0), (![0,0,0,0],1), (![0,0,0,0],2), (![0,0,0,0],3), (![0,0,0,1],0), (![0,0,0,1],1), (![0,0,0,1],2), (![0,0,1,-1],0), (![0,0,1,-1],1), (![0,0,1,-1],2), (![0,0,1,-1],3), (![0,0,1,0],0), (![0,0,1,0],1), (![0,1,-1,0],0), (![0,1,-1,0],1), (![0,1,-1,0],2), (![0,1,-1,0],3), (![0,1,-1,1],0), (![0,1,-1,1],1), (![0,1,-1,1],2), (![0,1,0,-1],0), (![0,1,0,-1],1), (![0,1,0,-1],2), (![0,1,0,-1],3), (![0,1,0,0],0)],
  [(![1,-1,0,0],0), (![1,-1,0,0],1), (![1,-1,0,0],2), (![1,-1,0,0],3), (![1,-1,0,1],0), (![1,-1,0,1],1), (![1,-1,0,1],2), (![1,-1,1,-1],0), (![1,-1,1,-1],1), (![1,-1,1,-1],2), (![1,-1,1,-1],3), (![1,-1,1,0],0), (![1,-1,1,0],1)],
  [(![1,0,-1,0],0), (![1,0,-1,0],1), (![1,0,-1,0],2), (![1,0,-1,0],3), (![1,0,-1,1],0), (![1,0,-1,1],1), (![1,0,-1,1],2)],
  [(![1,0,0,-1],0), (![1,0,0,-1],1), (![1,0,0,-1],2), (![1,0,0,-1],3)]
]

def proto : Bool → Fin 4 → List MacroAddress
  | false => cubeList
  | true => fourCubes

theorem proto_spec (b : Bool) (i : Fin 4) : tiles (0,i) (depth b) = (proto b i).toFinset := by
  cases b with
  | false => exact three_cube_list i
  | true => fin_cases i <;> decide

def atRoot (b : Bool) (s : MacroAddress) : List MacroAddress :=
  (proto b s.2).map (translateRoot (linearIter s.1 (depth b)))

theorem mem_atRoot (b : Bool) (s t : MacroAddress) :
    t ∈ atRoot b s ↔ t ∈ tiles s (depth b) := by
  obtain ⟨z,i⟩ := s
  have h := tiles_translate z ((0 : Z4),i) (depth b)
  have he : translateRoot z ((0 : Z4),i) = (z,i) := by simp [translateRoot]
  rw [he,proto_spec] at h
  simp [atRoot,h]

def rawMask (b : Bool) (s : MacroAddress) : ℕ := mask ((atRoot b s).map cubeCode)

theorem rawMask_spec (b : Bool) (s : MacroAddress) (x : R4) (hx : Grid (atom x)) :
    (rawMask b s).testBit (key (atom x)) = true ↔ x ∈ macroCarrier s (depth b) := by
  rw [rawMask, mask_spec _ _ hx]
  constructor
  · rintro ⟨u,hu,hx⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact ⟨t,(mem_atRoot b _ _).mp ht,(cubeCode_spec _ _).mp hx⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨_, List.mem_map.mpr ⟨t,(mem_atRoot b _ _).mpr ht,rfl⟩,(cubeCode_spec _ _).mpr hx⟩

def fits (s : MacroAddress) : Prop := ∀ j : Fin 4, -2 ≤ 2*s.1 j ∧ 2*cubeTop s j ≤ 4
instance (s : MacroAddress) : Decidable (fits s) := by unfold fits; infer_instance

theorem proto_fits (b : Bool) (i : Fin 4) : (proto b i).all (fun s => decide (fits s)) = true := by
  cases b <;> fin_cases i <;> decide

theorem central_grid (b : Bool) (i : Fin 4) (x : R4) (hx : x ∈ macroCarrier (0,i) (depth b)) :
    Grid (atom x) := by
  obtain ⟨t,ht,hx⟩ := hx
  rw [proto_spec] at ht
  have h := of_decide_eq_true ((List.all_eq_true.mp (proto_fits b i)) t (List.mem_toFinset.mp ht))
  intro j
  obtain ⟨hl,hu⟩ := h j
  obtain ⟨h0,h1⟩ := (facet_iff_atom t x).mp hx j
  exact ⟨hl.trans h0, h1.trans hu⟩

end RauzyN4.R148LiteralMaskSemantics
