import RauzyN4.R148CubicalCellSemantics

/-! A bounded, faithful encoding of every relatively open primitive cell of
each actual macro-three body. The four bit vectors are verified pointwise. -/

noncomputable section
namespace RauzyN4.R148CubicalGridMasks
open R148CubicalCellSemantics
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

abbrev GridId := Fin 735
def GridBox (d : Z4) : Prop :=
  (0≤d 0 ∧ d 0≤2) ∧ (0≤d 1 ∧ d 1≤4) ∧ (-2≤d 2 ∧ d 2≤4) ∧ (-2≤d 3 ∧ d 3≤4)
instance (d : Z4) : Decidable (GridBox d) := by unfold GridBox; infer_instance

def cellCode (d : Z4) : ℕ := ((d 0 |>.toNat)*5+(d 1).toNat)*49+((d 2+2).toNat)*7+(d 3+2).toNat
def gridAtom (i : GridId) : Z4 :=
  ![((i.val/245:ℕ):ℤ),((i.val/49%5:ℕ):ℤ),((i.val/7%7:ℕ):ℤ)-2,((i.val%7:ℕ):ℤ)-2]

theorem grid_code_lt (d : Z4) (h : GridBox d) : cellCode d<735 := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,⟨f,g⟩,⟨j,k⟩⟩ := h
  dsimp [cellCode]
  omega

theorem atom_of_code (d : Z4) (h : GridBox d) :
    gridAtom ⟨cellCode d,grid_code_lt d h⟩=d := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,⟨f,g⟩,⟨j,k⟩⟩ := h
  funext i
  fin_cases i <;> simp [gridAtom,cellCode,Matrix.cons_val_two,Matrix.cons_val_three] <;> omega

theorem code_of_atom (i : GridId) : cellCode (gridAtom i)=i.val := by
  simp [cellCode,gridAtom,Matrix.cons_val_two,Matrix.cons_val_three]
  <;> omega

theorem gridAtom_box (i : GridId) : GridBox (gridAtom i) := by
  simp [GridBox,gridAtom,Matrix.cons_val_two,Matrix.cons_val_three]
  <;> omega

private def CubeFits (s : FacetAddress) : Prop :=
  (0≤2*s.1 0 ∧ 2*cubeTop s 0≤2) ∧ (0≤2*s.1 1 ∧ 2*cubeTop s 1≤4) ∧
  (-2≤2*s.1 2 ∧ 2*cubeTop s 2≤4) ∧ (-2≤2*s.1 3 ∧ 2*cubeTop s 3≤4)
private instance (s : FacetAddress) : Decidable (CubeFits s) := by unfold CubeFits; infer_instance
private theorem every_cube_fits : ∀ i : Fin 4, (cubeList i).all (fun s => decide (CubeFits s))=true := by decide

theorem proto_bounded {i : Fin 4} {d : Z4} (h : protoContains i d=true) : GridBox d := by
  obtain ⟨s,hs,hin⟩ := List.any_eq_true.mp h
  have q : InCube s d := of_decide_eq_true hin
  have fit : CubeFits s := of_decide_eq_true (List.all_eq_true.mp (every_cube_fits i) s hs)
  obtain ⟨⟨a,b⟩,⟨c,e⟩,⟨f,g⟩,⟨j,k⟩⟩ := fit
  exact ⟨⟨a.trans (q 0).1,(q 0).2.trans b⟩,⟨c.trans (q 1).1,(q 1).2.trans e⟩,
    ⟨f.trans (q 2).1,(q 2).2.trans g⟩,⟨j.trans (q 3).1,(q 3).2.trans k⟩⟩

def bodyMask : Fin 4 → ℕ := ![4492231230077785173117449655093206175136869256521675020895902768934089895620403716247179400794952860209117915834552423241399722838060228566232566044580233884366812812937838780650799715254272,21244733451981176148942338105587010362332484184693403241123886487277170152141032080209804578520964646267630688436354214290318440874343637158521028817709292951312522743644381864845692538002093872468745558647898112,86892184957677736317640951879351120712952323976359826760762826889612243298865975361618106639198746843161783398798417583925832012262257892342090320524502951583123731455408187141048207818106384234117602449113829343232,760822069141263461966426256857541284687605270882406594733268384350208]
private def baseBlock (b : Fin 92) : Bool := decide (∀ d : Fin 8, ∀ h : 8*b.val+d.val<735,
  ∀ i : Fin 4, protoContains i (gridAtom ⟨8*b.val+d.val,h⟩)=(bodyMask i).testBit (8*b.val+d.val))

private theorem baseBlock_0 : baseBlock 0 = true := by decide
private theorem baseBlock_1 : baseBlock 1 = true := by decide
private theorem baseBlock_2 : baseBlock 2 = true := by decide
private theorem baseBlock_3 : baseBlock 3 = true := by decide
private theorem baseBlock_4 : baseBlock 4 = true := by decide
private theorem baseBlock_5 : baseBlock 5 = true := by decide
private theorem baseBlock_6 : baseBlock 6 = true := by decide
private theorem baseBlock_7 : baseBlock 7 = true := by decide
private theorem baseBlock_8 : baseBlock 8 = true := by decide
private theorem baseBlock_9 : baseBlock 9 = true := by decide
private theorem baseBlock_10 : baseBlock 10 = true := by decide
private theorem baseBlock_11 : baseBlock 11 = true := by decide
private theorem baseBlock_12 : baseBlock 12 = true := by decide
private theorem baseBlock_13 : baseBlock 13 = true := by decide
private theorem baseBlock_14 : baseBlock 14 = true := by decide
private theorem baseBlock_15 : baseBlock 15 = true := by decide
private theorem baseBlock_16 : baseBlock 16 = true := by decide
private theorem baseBlock_17 : baseBlock 17 = true := by decide
private theorem baseBlock_18 : baseBlock 18 = true := by decide
private theorem baseBlock_19 : baseBlock 19 = true := by decide
private theorem baseBlock_20 : baseBlock 20 = true := by decide
private theorem baseBlock_21 : baseBlock 21 = true := by decide
private theorem baseBlock_22 : baseBlock 22 = true := by decide
private theorem baseBlock_23 : baseBlock 23 = true := by decide
private theorem baseBlock_24 : baseBlock 24 = true := by decide
private theorem baseBlock_25 : baseBlock 25 = true := by decide
private theorem baseBlock_26 : baseBlock 26 = true := by decide
private theorem baseBlock_27 : baseBlock 27 = true := by decide
private theorem baseBlock_28 : baseBlock 28 = true := by decide
private theorem baseBlock_29 : baseBlock 29 = true := by decide
private theorem baseBlock_30 : baseBlock 30 = true := by decide
private theorem baseBlock_31 : baseBlock 31 = true := by decide
private theorem baseBlock_32 : baseBlock 32 = true := by decide
private theorem baseBlock_33 : baseBlock 33 = true := by decide
private theorem baseBlock_34 : baseBlock 34 = true := by decide
private theorem baseBlock_35 : baseBlock 35 = true := by decide
private theorem baseBlock_36 : baseBlock 36 = true := by decide
private theorem baseBlock_37 : baseBlock 37 = true := by decide
private theorem baseBlock_38 : baseBlock 38 = true := by decide
private theorem baseBlock_39 : baseBlock 39 = true := by decide
private theorem baseBlock_40 : baseBlock 40 = true := by decide
private theorem baseBlock_41 : baseBlock 41 = true := by decide
private theorem baseBlock_42 : baseBlock 42 = true := by decide
private theorem baseBlock_43 : baseBlock 43 = true := by decide
private theorem baseBlock_44 : baseBlock 44 = true := by decide
private theorem baseBlock_45 : baseBlock 45 = true := by decide
private theorem baseBlock_46 : baseBlock 46 = true := by decide
private theorem baseBlock_47 : baseBlock 47 = true := by decide
private theorem baseBlock_48 : baseBlock 48 = true := by decide
private theorem baseBlock_49 : baseBlock 49 = true := by decide
private theorem baseBlock_50 : baseBlock 50 = true := by decide
private theorem baseBlock_51 : baseBlock 51 = true := by decide
private theorem baseBlock_52 : baseBlock 52 = true := by decide
private theorem baseBlock_53 : baseBlock 53 = true := by decide
private theorem baseBlock_54 : baseBlock 54 = true := by decide
private theorem baseBlock_55 : baseBlock 55 = true := by decide
private theorem baseBlock_56 : baseBlock 56 = true := by decide
private theorem baseBlock_57 : baseBlock 57 = true := by decide
private theorem baseBlock_58 : baseBlock 58 = true := by decide
private theorem baseBlock_59 : baseBlock 59 = true := by decide
private theorem baseBlock_60 : baseBlock 60 = true := by decide
private theorem baseBlock_61 : baseBlock 61 = true := by decide
private theorem baseBlock_62 : baseBlock 62 = true := by decide
private theorem baseBlock_63 : baseBlock 63 = true := by decide
private theorem baseBlock_64 : baseBlock 64 = true := by decide
private theorem baseBlock_65 : baseBlock 65 = true := by decide
private theorem baseBlock_66 : baseBlock 66 = true := by decide
private theorem baseBlock_67 : baseBlock 67 = true := by decide
private theorem baseBlock_68 : baseBlock 68 = true := by decide
private theorem baseBlock_69 : baseBlock 69 = true := by decide
private theorem baseBlock_70 : baseBlock 70 = true := by decide
private theorem baseBlock_71 : baseBlock 71 = true := by decide
private theorem baseBlock_72 : baseBlock 72 = true := by decide
private theorem baseBlock_73 : baseBlock 73 = true := by decide
private theorem baseBlock_74 : baseBlock 74 = true := by decide
private theorem baseBlock_75 : baseBlock 75 = true := by decide
private theorem baseBlock_76 : baseBlock 76 = true := by decide
private theorem baseBlock_77 : baseBlock 77 = true := by decide
private theorem baseBlock_78 : baseBlock 78 = true := by decide
private theorem baseBlock_79 : baseBlock 79 = true := by decide
private theorem baseBlock_80 : baseBlock 80 = true := by decide
private theorem baseBlock_81 : baseBlock 81 = true := by decide
private theorem baseBlock_82 : baseBlock 82 = true := by decide
private theorem baseBlock_83 : baseBlock 83 = true := by decide
private theorem baseBlock_84 : baseBlock 84 = true := by decide
private theorem baseBlock_85 : baseBlock 85 = true := by decide
private theorem baseBlock_86 : baseBlock 86 = true := by decide
private theorem baseBlock_87 : baseBlock 87 = true := by decide
private theorem baseBlock_88 : baseBlock 88 = true := by decide
private theorem baseBlock_89 : baseBlock 89 = true := by decide
private theorem baseBlock_90 : baseBlock 90 = true := by decide
private theorem baseBlock_91 : baseBlock 91 = true := by decide

private theorem all_baseBlock (i : Fin 92) : baseBlock i=true := by
  fin_cases i
  · exact baseBlock_0
  · exact baseBlock_1
  · exact baseBlock_2
  · exact baseBlock_3
  · exact baseBlock_4
  · exact baseBlock_5
  · exact baseBlock_6
  · exact baseBlock_7
  · exact baseBlock_8
  · exact baseBlock_9
  · exact baseBlock_10
  · exact baseBlock_11
  · exact baseBlock_12
  · exact baseBlock_13
  · exact baseBlock_14
  · exact baseBlock_15
  · exact baseBlock_16
  · exact baseBlock_17
  · exact baseBlock_18
  · exact baseBlock_19
  · exact baseBlock_20
  · exact baseBlock_21
  · exact baseBlock_22
  · exact baseBlock_23
  · exact baseBlock_24
  · exact baseBlock_25
  · exact baseBlock_26
  · exact baseBlock_27
  · exact baseBlock_28
  · exact baseBlock_29
  · exact baseBlock_30
  · exact baseBlock_31
  · exact baseBlock_32
  · exact baseBlock_33
  · exact baseBlock_34
  · exact baseBlock_35
  · exact baseBlock_36
  · exact baseBlock_37
  · exact baseBlock_38
  · exact baseBlock_39
  · exact baseBlock_40
  · exact baseBlock_41
  · exact baseBlock_42
  · exact baseBlock_43
  · exact baseBlock_44
  · exact baseBlock_45
  · exact baseBlock_46
  · exact baseBlock_47
  · exact baseBlock_48
  · exact baseBlock_49
  · exact baseBlock_50
  · exact baseBlock_51
  · exact baseBlock_52
  · exact baseBlock_53
  · exact baseBlock_54
  · exact baseBlock_55
  · exact baseBlock_56
  · exact baseBlock_57
  · exact baseBlock_58
  · exact baseBlock_59
  · exact baseBlock_60
  · exact baseBlock_61
  · exact baseBlock_62
  · exact baseBlock_63
  · exact baseBlock_64
  · exact baseBlock_65
  · exact baseBlock_66
  · exact baseBlock_67
  · exact baseBlock_68
  · exact baseBlock_69
  · exact baseBlock_70
  · exact baseBlock_71
  · exact baseBlock_72
  · exact baseBlock_73
  · exact baseBlock_74
  · exact baseBlock_75
  · exact baseBlock_76
  · exact baseBlock_77
  · exact baseBlock_78
  · exact baseBlock_79
  · exact baseBlock_80
  · exact baseBlock_81
  · exact baseBlock_82
  · exact baseBlock_83
  · exact baseBlock_84
  · exact baseBlock_85
  · exact baseBlock_86
  · exact baseBlock_87
  · exact baseBlock_88
  · exact baseBlock_89
  · exact baseBlock_90
  · exact baseBlock_91

private theorem base_true (i : Fin 4) (g : GridId) :
    protoContains i (gridAtom g)=(bodyMask i).testBit g.val := by
  let b : Fin 92 := ⟨g.val/8,by omega⟩
  let d : Fin 8 := ⟨g.val%8,Nat.mod_lt _ (by decide)⟩
  have eq : 8*b.val+d.val=g.val := by dsimp [b,d]; omega
  have h : 8*b.val+d.val<735 := by omega
  have e : (⟨8*b.val+d.val,h⟩:GridId)=g := Fin.ext eq
  have hh : ∀ d : Fin 8, ∀ h : 8*b.val+d.val<735, ∀ i : Fin 4,
    protoContains i (gridAtom ⟨8*b.val+d.val,h⟩)=(bodyMask i).testBit (8*b.val+d.val) :=
    of_decide_eq_true (all_baseBlock b)
  simpa only [e,eq] using hh d h i

def quickProto (i : Fin 4) (d : Z4) : Bool :=
  if GridBox d then (bodyMask i).testBit (cellCode d) else false

theorem quickProto_iff (i : Fin 4) (d : Z4) : quickProto i d=true ↔ protoContains i d=true := by
  by_cases h : GridBox d
  · have e := base_true i ⟨cellCode d,grid_code_lt d h⟩
    rw [atom_of_code d h] at e
    simp only [quickProto,if_pos h,←e]
  · have hn : protoContains i d≠true := fun hp => h (proto_bounded hp)
    simp [quickProto,h,hn]

end RauzyN4.R148CubicalGridMasks

