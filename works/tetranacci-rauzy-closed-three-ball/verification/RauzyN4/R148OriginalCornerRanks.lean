import RauzyN4.R148MacroThreeCornerTables
import RauzyN4.ColouredPairKernel
import RauzyN4.CommonPointSemantics

/-! All 592 original pairs and 441 original families. Each live row has an
explicit corner witness. Every dead pair has disjoint coordinate intervals.
Every dead common family has one possible bounding-box point, explicitly
excluded by one actual member. The kernel checks at most four rows per block. -/

noncomputable section

namespace RauzyN4.R148OriginalCornerRanks

open Coloured R148MacroThreeCornerTables

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private theorem andTrueParts {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

def pairFamily (s : Kernel.StateId) : R148MacroThreeCornerTables.Family :=
  [(s.1,0), (s.2.2,Kernel.carryVector s.2.1)]

private def protoLo : Fin 4 → Z4 := ![![0,0,0,-1],![0,1,-1,0],![0,1,0,-1],![0,1,0,0]]
private def protoHi : Fin 4 → Z4 := ![![1,1,2,2],![1,2,0,2],![1,2,1,0],![0,2,1,1]]

private theorem protoBounds : ∀ i : Fin 4, (gridList i).all (fun g =>
    decide (∀ k : Fin 4, protoLo i k ≤ gridVec g k ∧ gridVec g k ≤ protoHi i k)) = true := by decide

private def lowerP (p : Fin 4 × Z4) (k : Fin 4) : ℤ := shift3 p.2 k + protoLo p.1 k
private def upperP (p : Fin 4 × Z4) (k : Fin 4) : ℤ := shift3 p.2 k + protoHi p.1 k

private theorem placementBounds (p : Fin 4 × Z4) (w : Z4) (hw : w - shift3 p.2 ∈ tableVertices p.1)
    (k : Fin 4) : lowerP p k ≤ w k ∧ w k ≤ upperP p k := by
  obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hw
  have hgr : ∀ k : Fin 4, protoLo p.1 k ≤ gridVec g k ∧ gridVec g k ≤ protoHi p.1 k :=
    of_decide_eq_true (List.all_eq_true.mp (protoBounds p.1) g (List.mem_toFinset.mp hg))
  have hlo := (hgr k).1
  have hhi := (hgr k).2
  have e := congrFun he k
  change gridVec g k = w k - shift3 p.2 k at e
  dsimp [lowerP,upperP]
  constructor <;> omega

private def witnessed (F : R148MacroThreeCornerTables.Family) (w : Z4) : Bool :=
  decide (F ≠ []) && F.all (fun p => fastMem p.1 (w-shift3 p.2))

private theorem witnessed_sound (F : R148MacroThreeCornerTables.Family) (w : Z4) (hh : witnessed F w = true) :
    RawFamily F := by
  obtain ⟨hne,hall⟩ := andTrueParts hh
  exact ⟨of_decide_eq_true hne,w,fun p hp => (fastMem_iff _ _).mp (List.all_eq_true.mp hall p hp)⟩

private def separated (s : Kernel.StateId) : Bool :=
  let l : Fin 4 × Z4 := (s.1,0)
  let r : Fin 4 × Z4 := (s.2.2,Kernel.carryVector s.2.1)
  decide (∃ k : Fin 4, upperP l k < lowerP r k ∨ upperP r k < lowerP l k)

private theorem separated_sound (s : Kernel.StateId) (hh : separated s = true) : ¬RawFamily (pairFamily s) := by
  have hbad : ∃ k : Fin 4, upperP (s.1,0) k < lowerP (s.2.2,Kernel.carryVector s.2.1) k ∨
      upperP (s.2.2,Kernel.carryVector s.2.1) k < lowerP (s.1,0) k := by
    simpa [separated] using hh
  obtain ⟨k,bad⟩ := hbad
  rintro ⟨_,w,hw⟩
  have a := placementBounds (s.1,0) w (hw _ (by simp [pairFamily])) k
  have bnd := placementBounds (s.2.2,Kernel.carryVector s.2.1) w (hw _ (by simp [pairFamily])) k
  rcases bad with b | b <;> omega

private def forcesAt (F : R148MacroThreeCornerTables.Family) (v : Z4) (k : Fin 4) : Bool :=
  (F.any fun p => decide (v k ≤ lowerP p k)) && (F.any fun p => decide (upperP p k ≤ v k))

private def refuted (F : R148MacroThreeCornerTables.Family) (v : Z4) : Bool :=
  decide (∀ k : Fin 4, forcesAt F v k = true) && F.any (fun p => !(fastMem p.1 (v-shift3 p.2)))

private theorem refuted_sound (F : R148MacroThreeCornerTables.Family) (v : Z4) (hh : refuted F v = true) :
    ¬RawFamily F := by
  obtain ⟨all,wrong⟩ := andTrueParts hh
  have hforce : ∀ k : Fin 4, forcesAt F v k = true := of_decide_eq_true all
  obtain ⟨p,hp,hpbad⟩ := List.any_eq_true.mp wrong
  rintro ⟨_,w,hw⟩
  have eq : w = v := by
    funext k
    obtain ⟨lb,ub⟩ := andTrueParts (hforce k)
    obtain ⟨l,hl,lh⟩ := List.any_eq_true.mp lb
    obtain ⟨r,hr,rh⟩ := List.any_eq_true.mp ub
    exact le_antisymm ((placementBounds r w (hw _ hr) k).2.trans (of_decide_eq_true rh))
      ((of_decide_eq_true lh).trans (placementBounds l w (hw _ hl) k).1)
  subst w
  have present := (fastMem_iff p.1 (v-shift3 p.2)).mpr (hw _ hp)
  simp [present] at hpbad

private def decodeGrid (code : ℕ) : Grid :=
  (⟨code / 48 % 2,Nat.mod_lt _ (by decide)⟩,⟨code / 16 % 3,Nat.mod_lt _ (by decide)⟩,
   ⟨code / 4 % 4,Nat.mod_lt _ (by decide)⟩,⟨code % 4,Nat.mod_lt _ (by decide)⟩)

private def slotVec (word slot : ℕ) : Z4 :=
  gridVec (decodeGrid (word / 2^(7*slot) % 128))

private def pairWords : Fin 4 → Fin 4 → Fin 10 → ℕ := ![![![23069824,0,111493120,44942231,111233717,25625479,198204,0,44049024,0],![15549056,26150407,1804,0,111493189,50332567,134200,0,0,0],![21890103,10,0,0,111493120,790,200192,0,0,0],![935040,11,0,0,111493192,896,196608,0,0,0]],![![0,0,136593408,44042643,346821,23,169869312,40427681,36200609,0],![48237184,0,0,69206016,136597697,2451,0,0,69216384,0],![0,0,136855552,1100195,145052288,2838,0,0,69206016,0],![0,0,138969088,0,145047552,2944,0,0,69206016,0]],![![0,0,145047552,41943040,346820,0,0,0,42541604,40],![2688,0,0,75497472,145052356,50987008,396360,0,0,0],![3072,0,0,0,142938624,0,0,0,75497472,0],![3200,0,0,75497472,145047620,0,0,0,77605376,0]],![![0,0,344064,44040192,346752,26,0,0,44646437,0],![2688,0,0,77594624,348800,0,412800,0,0,0],![54529152,0,0,0,348800,2838,0,0,77594624,0],![3200,0,0,0,344064,0,0,0,77594624,0]]]

private def commonWords : Fin 111 → ℕ := ![
  111495829, 48356021, 58835862, 118426636, 25627660, 136661701, 46451653, 136865939, 136858019, 145051857, 151393348, 76616216,
  52792616, 44389029, 48620229, 45173654, 151397061, 46572184, 116218521, 118431287, 116251324, 145630277, 14797719, 48467214,
  15109015, 59180814, 126291484, 59180604, 50799628, 126821404, 59188284, 145051148, 78729925, 78203670, 141582789, 48620225,
  73714583, 48810403, 170189222, 171206865, 170414499, 170971345, 73984193, 70543523, 78204113, 152183493, 84546628, 84288552,
  151655496, 176821288, 55186468, 86609178, 145052329, 46506693, 145843141, 48614295, 145116055, 145892421, 152177736, 111578394,
  116267959, 126819902, 145694268, 152183863, 54905751, 63145735, 58952590, 59182620, 59188764, 126819868, 58920476, 59182664,
  78204476, 179397317, 78220069, 141615557, 48614337, 73716631, 73978275, 171205027, 171206865, 171206867, 170447267, 171200721,
  170453201, 145314985, 85075016, 84546600, 84550696, 84552744, 84546600, 86674728, 47276741, 48614341, 152183447, 115778632,
  126819900, 58952648, 59182620, 59706908, 141644444, 73978263, 171206819, 171206865, 87320739, 84546632, 84546600, 49370152,
  59186760, 85223587, 40]

private def pairAt (i j : Fin 4) (n : ℕ) : Bool :=
  if hn : n < 37 then
    let k : Fin 37 := ⟨n,hn⟩
    let s : Kernel.StateId := (i,k,j)
    if Kernel.rank s = 0 then
      witnessed (pairFamily s) (slotVec (pairWords i j ⟨n/4,by omega⟩) (n%4))
    else separated s
  else true

private def commonAt (n : ℕ) : Bool :=
  if hn : n < 441 then
    let s : Common.Data.StateId := ⟨n,hn⟩
    let v := slotVec (commonWords ⟨n/4,by omega⟩) (n%4)
    if Common.Data.rank s = 0 then witnessed (Common.Data.config s) v else refuted (Common.Data.config s) v
  else true

private def pairBlock (i j : Fin 4) (block : Fin 10) : Bool :=
  (List.range 4).all fun r => pairAt i j (4*block.val+r)

private def commonBlock (block : Fin 111) : Bool :=
  (List.range 4).all fun r => commonAt (4*block.val+r)

private theorem pairBlock_0_0_0 : pairBlock 0 0 0 = true := by decide
private theorem pairBlock_0_0_1 : pairBlock 0 0 1 = true := by decide
private theorem pairBlock_0_0_2 : pairBlock 0 0 2 = true := by decide
private theorem pairBlock_0_0_3 : pairBlock 0 0 3 = true := by decide
private theorem pairBlock_0_0_4 : pairBlock 0 0 4 = true := by decide
private theorem pairBlock_0_0_5 : pairBlock 0 0 5 = true := by decide
private theorem pairBlock_0_0_6 : pairBlock 0 0 6 = true := by decide
private theorem pairBlock_0_0_7 : pairBlock 0 0 7 = true := by decide
private theorem pairBlock_0_0_8 : pairBlock 0 0 8 = true := by decide
private theorem pairBlock_0_0_9 : pairBlock 0 0 9 = true := by decide
private theorem pairBlock_0_1_0 : pairBlock 0 1 0 = true := by decide
private theorem pairBlock_0_1_1 : pairBlock 0 1 1 = true := by decide
private theorem pairBlock_0_1_2 : pairBlock 0 1 2 = true := by decide
private theorem pairBlock_0_1_3 : pairBlock 0 1 3 = true := by decide
private theorem pairBlock_0_1_4 : pairBlock 0 1 4 = true := by decide
private theorem pairBlock_0_1_5 : pairBlock 0 1 5 = true := by decide
private theorem pairBlock_0_1_6 : pairBlock 0 1 6 = true := by decide
private theorem pairBlock_0_1_7 : pairBlock 0 1 7 = true := by decide
private theorem pairBlock_0_1_8 : pairBlock 0 1 8 = true := by decide
private theorem pairBlock_0_1_9 : pairBlock 0 1 9 = true := by decide
private theorem pairBlock_0_2_0 : pairBlock 0 2 0 = true := by decide
private theorem pairBlock_0_2_1 : pairBlock 0 2 1 = true := by decide
private theorem pairBlock_0_2_2 : pairBlock 0 2 2 = true := by decide
private theorem pairBlock_0_2_3 : pairBlock 0 2 3 = true := by decide
private theorem pairBlock_0_2_4 : pairBlock 0 2 4 = true := by decide
private theorem pairBlock_0_2_5 : pairBlock 0 2 5 = true := by decide
private theorem pairBlock_0_2_6 : pairBlock 0 2 6 = true := by decide
private theorem pairBlock_0_2_7 : pairBlock 0 2 7 = true := by decide
private theorem pairBlock_0_2_8 : pairBlock 0 2 8 = true := by decide
private theorem pairBlock_0_2_9 : pairBlock 0 2 9 = true := by decide
private theorem pairBlock_0_3_0 : pairBlock 0 3 0 = true := by decide
private theorem pairBlock_0_3_1 : pairBlock 0 3 1 = true := by decide
private theorem pairBlock_0_3_2 : pairBlock 0 3 2 = true := by decide
private theorem pairBlock_0_3_3 : pairBlock 0 3 3 = true := by decide
private theorem pairBlock_0_3_4 : pairBlock 0 3 4 = true := by decide
private theorem pairBlock_0_3_5 : pairBlock 0 3 5 = true := by decide
private theorem pairBlock_0_3_6 : pairBlock 0 3 6 = true := by decide
private theorem pairBlock_0_3_7 : pairBlock 0 3 7 = true := by decide
private theorem pairBlock_0_3_8 : pairBlock 0 3 8 = true := by decide
private theorem pairBlock_0_3_9 : pairBlock 0 3 9 = true := by decide
private theorem pairBlock_1_0_0 : pairBlock 1 0 0 = true := by decide
private theorem pairBlock_1_0_1 : pairBlock 1 0 1 = true := by decide
private theorem pairBlock_1_0_2 : pairBlock 1 0 2 = true := by decide
private theorem pairBlock_1_0_3 : pairBlock 1 0 3 = true := by decide
private theorem pairBlock_1_0_4 : pairBlock 1 0 4 = true := by decide
private theorem pairBlock_1_0_5 : pairBlock 1 0 5 = true := by decide
private theorem pairBlock_1_0_6 : pairBlock 1 0 6 = true := by decide
private theorem pairBlock_1_0_7 : pairBlock 1 0 7 = true := by decide
private theorem pairBlock_1_0_8 : pairBlock 1 0 8 = true := by decide
private theorem pairBlock_1_0_9 : pairBlock 1 0 9 = true := by decide
private theorem pairBlock_1_1_0 : pairBlock 1 1 0 = true := by decide
private theorem pairBlock_1_1_1 : pairBlock 1 1 1 = true := by decide
private theorem pairBlock_1_1_2 : pairBlock 1 1 2 = true := by decide
private theorem pairBlock_1_1_3 : pairBlock 1 1 3 = true := by decide
private theorem pairBlock_1_1_4 : pairBlock 1 1 4 = true := by decide
private theorem pairBlock_1_1_5 : pairBlock 1 1 5 = true := by decide
private theorem pairBlock_1_1_6 : pairBlock 1 1 6 = true := by decide
private theorem pairBlock_1_1_7 : pairBlock 1 1 7 = true := by decide
private theorem pairBlock_1_1_8 : pairBlock 1 1 8 = true := by decide
private theorem pairBlock_1_1_9 : pairBlock 1 1 9 = true := by decide
private theorem pairBlock_1_2_0 : pairBlock 1 2 0 = true := by decide
private theorem pairBlock_1_2_1 : pairBlock 1 2 1 = true := by decide
private theorem pairBlock_1_2_2 : pairBlock 1 2 2 = true := by decide
private theorem pairBlock_1_2_3 : pairBlock 1 2 3 = true := by decide
private theorem pairBlock_1_2_4 : pairBlock 1 2 4 = true := by decide
private theorem pairBlock_1_2_5 : pairBlock 1 2 5 = true := by decide
private theorem pairBlock_1_2_6 : pairBlock 1 2 6 = true := by decide
private theorem pairBlock_1_2_7 : pairBlock 1 2 7 = true := by decide
private theorem pairBlock_1_2_8 : pairBlock 1 2 8 = true := by decide
private theorem pairBlock_1_2_9 : pairBlock 1 2 9 = true := by decide
private theorem pairBlock_1_3_0 : pairBlock 1 3 0 = true := by decide
private theorem pairBlock_1_3_1 : pairBlock 1 3 1 = true := by decide
private theorem pairBlock_1_3_2 : pairBlock 1 3 2 = true := by decide
private theorem pairBlock_1_3_3 : pairBlock 1 3 3 = true := by decide
private theorem pairBlock_1_3_4 : pairBlock 1 3 4 = true := by decide
private theorem pairBlock_1_3_5 : pairBlock 1 3 5 = true := by decide
private theorem pairBlock_1_3_6 : pairBlock 1 3 6 = true := by decide
private theorem pairBlock_1_3_7 : pairBlock 1 3 7 = true := by decide
private theorem pairBlock_1_3_8 : pairBlock 1 3 8 = true := by decide
private theorem pairBlock_1_3_9 : pairBlock 1 3 9 = true := by decide
private theorem pairBlock_2_0_0 : pairBlock 2 0 0 = true := by decide
private theorem pairBlock_2_0_1 : pairBlock 2 0 1 = true := by decide
private theorem pairBlock_2_0_2 : pairBlock 2 0 2 = true := by decide
private theorem pairBlock_2_0_3 : pairBlock 2 0 3 = true := by decide
private theorem pairBlock_2_0_4 : pairBlock 2 0 4 = true := by decide
private theorem pairBlock_2_0_5 : pairBlock 2 0 5 = true := by decide
private theorem pairBlock_2_0_6 : pairBlock 2 0 6 = true := by decide
private theorem pairBlock_2_0_7 : pairBlock 2 0 7 = true := by decide
private theorem pairBlock_2_0_8 : pairBlock 2 0 8 = true := by decide
private theorem pairBlock_2_0_9 : pairBlock 2 0 9 = true := by decide
private theorem pairBlock_2_1_0 : pairBlock 2 1 0 = true := by decide
private theorem pairBlock_2_1_1 : pairBlock 2 1 1 = true := by decide
private theorem pairBlock_2_1_2 : pairBlock 2 1 2 = true := by decide
private theorem pairBlock_2_1_3 : pairBlock 2 1 3 = true := by decide
private theorem pairBlock_2_1_4 : pairBlock 2 1 4 = true := by decide
private theorem pairBlock_2_1_5 : pairBlock 2 1 5 = true := by decide
private theorem pairBlock_2_1_6 : pairBlock 2 1 6 = true := by decide
private theorem pairBlock_2_1_7 : pairBlock 2 1 7 = true := by decide
private theorem pairBlock_2_1_8 : pairBlock 2 1 8 = true := by decide
private theorem pairBlock_2_1_9 : pairBlock 2 1 9 = true := by decide
private theorem pairBlock_2_2_0 : pairBlock 2 2 0 = true := by decide
private theorem pairBlock_2_2_1 : pairBlock 2 2 1 = true := by decide
private theorem pairBlock_2_2_2 : pairBlock 2 2 2 = true := by decide
private theorem pairBlock_2_2_3 : pairBlock 2 2 3 = true := by decide
private theorem pairBlock_2_2_4 : pairBlock 2 2 4 = true := by decide
private theorem pairBlock_2_2_5 : pairBlock 2 2 5 = true := by decide
private theorem pairBlock_2_2_6 : pairBlock 2 2 6 = true := by decide
private theorem pairBlock_2_2_7 : pairBlock 2 2 7 = true := by decide
private theorem pairBlock_2_2_8 : pairBlock 2 2 8 = true := by decide
private theorem pairBlock_2_2_9 : pairBlock 2 2 9 = true := by decide
private theorem pairBlock_2_3_0 : pairBlock 2 3 0 = true := by decide
private theorem pairBlock_2_3_1 : pairBlock 2 3 1 = true := by decide
private theorem pairBlock_2_3_2 : pairBlock 2 3 2 = true := by decide
private theorem pairBlock_2_3_3 : pairBlock 2 3 3 = true := by decide
private theorem pairBlock_2_3_4 : pairBlock 2 3 4 = true := by decide
private theorem pairBlock_2_3_5 : pairBlock 2 3 5 = true := by decide
private theorem pairBlock_2_3_6 : pairBlock 2 3 6 = true := by decide
private theorem pairBlock_2_3_7 : pairBlock 2 3 7 = true := by decide
private theorem pairBlock_2_3_8 : pairBlock 2 3 8 = true := by decide
private theorem pairBlock_2_3_9 : pairBlock 2 3 9 = true := by decide
private theorem pairBlock_3_0_0 : pairBlock 3 0 0 = true := by decide
private theorem pairBlock_3_0_1 : pairBlock 3 0 1 = true := by decide
private theorem pairBlock_3_0_2 : pairBlock 3 0 2 = true := by decide
private theorem pairBlock_3_0_3 : pairBlock 3 0 3 = true := by decide
private theorem pairBlock_3_0_4 : pairBlock 3 0 4 = true := by decide
private theorem pairBlock_3_0_5 : pairBlock 3 0 5 = true := by decide
private theorem pairBlock_3_0_6 : pairBlock 3 0 6 = true := by decide
private theorem pairBlock_3_0_7 : pairBlock 3 0 7 = true := by decide
private theorem pairBlock_3_0_8 : pairBlock 3 0 8 = true := by decide
private theorem pairBlock_3_0_9 : pairBlock 3 0 9 = true := by decide
private theorem pairBlock_3_1_0 : pairBlock 3 1 0 = true := by decide
private theorem pairBlock_3_1_1 : pairBlock 3 1 1 = true := by decide
private theorem pairBlock_3_1_2 : pairBlock 3 1 2 = true := by decide
private theorem pairBlock_3_1_3 : pairBlock 3 1 3 = true := by decide
private theorem pairBlock_3_1_4 : pairBlock 3 1 4 = true := by decide
private theorem pairBlock_3_1_5 : pairBlock 3 1 5 = true := by decide
private theorem pairBlock_3_1_6 : pairBlock 3 1 6 = true := by decide
private theorem pairBlock_3_1_7 : pairBlock 3 1 7 = true := by decide
private theorem pairBlock_3_1_8 : pairBlock 3 1 8 = true := by decide
private theorem pairBlock_3_1_9 : pairBlock 3 1 9 = true := by decide
private theorem pairBlock_3_2_0 : pairBlock 3 2 0 = true := by decide
private theorem pairBlock_3_2_1 : pairBlock 3 2 1 = true := by decide
private theorem pairBlock_3_2_2 : pairBlock 3 2 2 = true := by decide
private theorem pairBlock_3_2_3 : pairBlock 3 2 3 = true := by decide
private theorem pairBlock_3_2_4 : pairBlock 3 2 4 = true := by decide
private theorem pairBlock_3_2_5 : pairBlock 3 2 5 = true := by decide
private theorem pairBlock_3_2_6 : pairBlock 3 2 6 = true := by decide
private theorem pairBlock_3_2_7 : pairBlock 3 2 7 = true := by decide
private theorem pairBlock_3_2_8 : pairBlock 3 2 8 = true := by decide
private theorem pairBlock_3_2_9 : pairBlock 3 2 9 = true := by decide
private theorem pairBlock_3_3_0 : pairBlock 3 3 0 = true := by decide
private theorem pairBlock_3_3_1 : pairBlock 3 3 1 = true := by decide
private theorem pairBlock_3_3_2 : pairBlock 3 3 2 = true := by decide
private theorem pairBlock_3_3_3 : pairBlock 3 3 3 = true := by decide
private theorem pairBlock_3_3_4 : pairBlock 3 3 4 = true := by decide
private theorem pairBlock_3_3_5 : pairBlock 3 3 5 = true := by decide
private theorem pairBlock_3_3_6 : pairBlock 3 3 6 = true := by decide
private theorem pairBlock_3_3_7 : pairBlock 3 3 7 = true := by decide
private theorem pairBlock_3_3_8 : pairBlock 3 3 8 = true := by decide
private theorem pairBlock_3_3_9 : pairBlock 3 3 9 = true := by decide
private theorem commonBlock_0 : commonBlock 0 = true := by decide
private theorem commonBlock_1 : commonBlock 1 = true := by decide
private theorem commonBlock_2 : commonBlock 2 = true := by decide
private theorem commonBlock_3 : commonBlock 3 = true := by decide
private theorem commonBlock_4 : commonBlock 4 = true := by decide
private theorem commonBlock_5 : commonBlock 5 = true := by decide
private theorem commonBlock_6 : commonBlock 6 = true := by decide
private theorem commonBlock_7 : commonBlock 7 = true := by decide
private theorem commonBlock_8 : commonBlock 8 = true := by decide
private theorem commonBlock_9 : commonBlock 9 = true := by decide
private theorem commonBlock_10 : commonBlock 10 = true := by decide
private theorem commonBlock_11 : commonBlock 11 = true := by decide
private theorem commonBlock_12 : commonBlock 12 = true := by decide
private theorem commonBlock_13 : commonBlock 13 = true := by decide
private theorem commonBlock_14 : commonBlock 14 = true := by decide
private theorem commonBlock_15 : commonBlock 15 = true := by decide
private theorem commonBlock_16 : commonBlock 16 = true := by decide
private theorem commonBlock_17 : commonBlock 17 = true := by decide
private theorem commonBlock_18 : commonBlock 18 = true := by decide
private theorem commonBlock_19 : commonBlock 19 = true := by decide
private theorem commonBlock_20 : commonBlock 20 = true := by decide
private theorem commonBlock_21 : commonBlock 21 = true := by decide
private theorem commonBlock_22 : commonBlock 22 = true := by decide
private theorem commonBlock_23 : commonBlock 23 = true := by decide
private theorem commonBlock_24 : commonBlock 24 = true := by decide
private theorem commonBlock_25 : commonBlock 25 = true := by decide
private theorem commonBlock_26 : commonBlock 26 = true := by decide
private theorem commonBlock_27 : commonBlock 27 = true := by decide
private theorem commonBlock_28 : commonBlock 28 = true := by decide
private theorem commonBlock_29 : commonBlock 29 = true := by decide
private theorem commonBlock_30 : commonBlock 30 = true := by decide
private theorem commonBlock_31 : commonBlock 31 = true := by decide
private theorem commonBlock_32 : commonBlock 32 = true := by decide
private theorem commonBlock_33 : commonBlock 33 = true := by decide
private theorem commonBlock_34 : commonBlock 34 = true := by decide
private theorem commonBlock_35 : commonBlock 35 = true := by decide
private theorem commonBlock_36 : commonBlock 36 = true := by decide
private theorem commonBlock_37 : commonBlock 37 = true := by decide
private theorem commonBlock_38 : commonBlock 38 = true := by decide
private theorem commonBlock_39 : commonBlock 39 = true := by decide
private theorem commonBlock_40 : commonBlock 40 = true := by decide
private theorem commonBlock_41 : commonBlock 41 = true := by decide
private theorem commonBlock_42 : commonBlock 42 = true := by decide
private theorem commonBlock_43 : commonBlock 43 = true := by decide
private theorem commonBlock_44 : commonBlock 44 = true := by decide
private theorem commonBlock_45 : commonBlock 45 = true := by decide
private theorem commonBlock_46 : commonBlock 46 = true := by decide
private theorem commonBlock_47 : commonBlock 47 = true := by decide
private theorem commonBlock_48 : commonBlock 48 = true := by decide
private theorem commonBlock_49 : commonBlock 49 = true := by decide
private theorem commonBlock_50 : commonBlock 50 = true := by decide
private theorem commonBlock_51 : commonBlock 51 = true := by decide
private theorem commonBlock_52 : commonBlock 52 = true := by decide
private theorem commonBlock_53 : commonBlock 53 = true := by decide
private theorem commonBlock_54 : commonBlock 54 = true := by decide
private theorem commonBlock_55 : commonBlock 55 = true := by decide
private theorem commonBlock_56 : commonBlock 56 = true := by decide
private theorem commonBlock_57 : commonBlock 57 = true := by decide
private theorem commonBlock_58 : commonBlock 58 = true := by decide
private theorem commonBlock_59 : commonBlock 59 = true := by decide
private theorem commonBlock_60 : commonBlock 60 = true := by decide
private theorem commonBlock_61 : commonBlock 61 = true := by decide
private theorem commonBlock_62 : commonBlock 62 = true := by decide
private theorem commonBlock_63 : commonBlock 63 = true := by decide
private theorem commonBlock_64 : commonBlock 64 = true := by decide
private theorem commonBlock_65 : commonBlock 65 = true := by decide
private theorem commonBlock_66 : commonBlock 66 = true := by decide
private theorem commonBlock_67 : commonBlock 67 = true := by decide
private theorem commonBlock_68 : commonBlock 68 = true := by decide
private theorem commonBlock_69 : commonBlock 69 = true := by decide
private theorem commonBlock_70 : commonBlock 70 = true := by decide
private theorem commonBlock_71 : commonBlock 71 = true := by decide
private theorem commonBlock_72 : commonBlock 72 = true := by decide
private theorem commonBlock_73 : commonBlock 73 = true := by decide
private theorem commonBlock_74 : commonBlock 74 = true := by decide
private theorem commonBlock_75 : commonBlock 75 = true := by decide
private theorem commonBlock_76 : commonBlock 76 = true := by decide
private theorem commonBlock_77 : commonBlock 77 = true := by decide
private theorem commonBlock_78 : commonBlock 78 = true := by decide
private theorem commonBlock_79 : commonBlock 79 = true := by decide
private theorem commonBlock_80 : commonBlock 80 = true := by decide
private theorem commonBlock_81 : commonBlock 81 = true := by decide
private theorem commonBlock_82 : commonBlock 82 = true := by decide
private theorem commonBlock_83 : commonBlock 83 = true := by decide
private theorem commonBlock_84 : commonBlock 84 = true := by decide
private theorem commonBlock_85 : commonBlock 85 = true := by decide
private theorem commonBlock_86 : commonBlock 86 = true := by decide
private theorem commonBlock_87 : commonBlock 87 = true := by decide
private theorem commonBlock_88 : commonBlock 88 = true := by decide
private theorem commonBlock_89 : commonBlock 89 = true := by decide
private theorem commonBlock_90 : commonBlock 90 = true := by decide
private theorem commonBlock_91 : commonBlock 91 = true := by decide
private theorem commonBlock_92 : commonBlock 92 = true := by decide
private theorem commonBlock_93 : commonBlock 93 = true := by decide
private theorem commonBlock_94 : commonBlock 94 = true := by decide
private theorem commonBlock_95 : commonBlock 95 = true := by decide
private theorem commonBlock_96 : commonBlock 96 = true := by decide
private theorem commonBlock_97 : commonBlock 97 = true := by decide
private theorem commonBlock_98 : commonBlock 98 = true := by decide
private theorem commonBlock_99 : commonBlock 99 = true := by decide
private theorem commonBlock_100 : commonBlock 100 = true := by decide
private theorem commonBlock_101 : commonBlock 101 = true := by decide
private theorem commonBlock_102 : commonBlock 102 = true := by decide
private theorem commonBlock_103 : commonBlock 103 = true := by decide
private theorem commonBlock_104 : commonBlock 104 = true := by decide
private theorem commonBlock_105 : commonBlock 105 = true := by decide
private theorem commonBlock_106 : commonBlock 106 = true := by decide
private theorem commonBlock_107 : commonBlock 107 = true := by decide
private theorem commonBlock_108 : commonBlock 108 = true := by decide
private theorem commonBlock_109 : commonBlock 109 = true := by decide
private theorem commonBlock_110 : commonBlock 110 = true := by decide

private theorem pairBlock_all (i j : Fin 4) (b : Fin 10) : pairBlock i j b = true := by
  fin_cases i <;> fin_cases j <;> fin_cases b
  · exact pairBlock_0_0_0
  · exact pairBlock_0_0_1
  · exact pairBlock_0_0_2
  · exact pairBlock_0_0_3
  · exact pairBlock_0_0_4
  · exact pairBlock_0_0_5
  · exact pairBlock_0_0_6
  · exact pairBlock_0_0_7
  · exact pairBlock_0_0_8
  · exact pairBlock_0_0_9
  · exact pairBlock_0_1_0
  · exact pairBlock_0_1_1
  · exact pairBlock_0_1_2
  · exact pairBlock_0_1_3
  · exact pairBlock_0_1_4
  · exact pairBlock_0_1_5
  · exact pairBlock_0_1_6
  · exact pairBlock_0_1_7
  · exact pairBlock_0_1_8
  · exact pairBlock_0_1_9
  · exact pairBlock_0_2_0
  · exact pairBlock_0_2_1
  · exact pairBlock_0_2_2
  · exact pairBlock_0_2_3
  · exact pairBlock_0_2_4
  · exact pairBlock_0_2_5
  · exact pairBlock_0_2_6
  · exact pairBlock_0_2_7
  · exact pairBlock_0_2_8
  · exact pairBlock_0_2_9
  · exact pairBlock_0_3_0
  · exact pairBlock_0_3_1
  · exact pairBlock_0_3_2
  · exact pairBlock_0_3_3
  · exact pairBlock_0_3_4
  · exact pairBlock_0_3_5
  · exact pairBlock_0_3_6
  · exact pairBlock_0_3_7
  · exact pairBlock_0_3_8
  · exact pairBlock_0_3_9
  · exact pairBlock_1_0_0
  · exact pairBlock_1_0_1
  · exact pairBlock_1_0_2
  · exact pairBlock_1_0_3
  · exact pairBlock_1_0_4
  · exact pairBlock_1_0_5
  · exact pairBlock_1_0_6
  · exact pairBlock_1_0_7
  · exact pairBlock_1_0_8
  · exact pairBlock_1_0_9
  · exact pairBlock_1_1_0
  · exact pairBlock_1_1_1
  · exact pairBlock_1_1_2
  · exact pairBlock_1_1_3
  · exact pairBlock_1_1_4
  · exact pairBlock_1_1_5
  · exact pairBlock_1_1_6
  · exact pairBlock_1_1_7
  · exact pairBlock_1_1_8
  · exact pairBlock_1_1_9
  · exact pairBlock_1_2_0
  · exact pairBlock_1_2_1
  · exact pairBlock_1_2_2
  · exact pairBlock_1_2_3
  · exact pairBlock_1_2_4
  · exact pairBlock_1_2_5
  · exact pairBlock_1_2_6
  · exact pairBlock_1_2_7
  · exact pairBlock_1_2_8
  · exact pairBlock_1_2_9
  · exact pairBlock_1_3_0
  · exact pairBlock_1_3_1
  · exact pairBlock_1_3_2
  · exact pairBlock_1_3_3
  · exact pairBlock_1_3_4
  · exact pairBlock_1_3_5
  · exact pairBlock_1_3_6
  · exact pairBlock_1_3_7
  · exact pairBlock_1_3_8
  · exact pairBlock_1_3_9
  · exact pairBlock_2_0_0
  · exact pairBlock_2_0_1
  · exact pairBlock_2_0_2
  · exact pairBlock_2_0_3
  · exact pairBlock_2_0_4
  · exact pairBlock_2_0_5
  · exact pairBlock_2_0_6
  · exact pairBlock_2_0_7
  · exact pairBlock_2_0_8
  · exact pairBlock_2_0_9
  · exact pairBlock_2_1_0
  · exact pairBlock_2_1_1
  · exact pairBlock_2_1_2
  · exact pairBlock_2_1_3
  · exact pairBlock_2_1_4
  · exact pairBlock_2_1_5
  · exact pairBlock_2_1_6
  · exact pairBlock_2_1_7
  · exact pairBlock_2_1_8
  · exact pairBlock_2_1_9
  · exact pairBlock_2_2_0
  · exact pairBlock_2_2_1
  · exact pairBlock_2_2_2
  · exact pairBlock_2_2_3
  · exact pairBlock_2_2_4
  · exact pairBlock_2_2_5
  · exact pairBlock_2_2_6
  · exact pairBlock_2_2_7
  · exact pairBlock_2_2_8
  · exact pairBlock_2_2_9
  · exact pairBlock_2_3_0
  · exact pairBlock_2_3_1
  · exact pairBlock_2_3_2
  · exact pairBlock_2_3_3
  · exact pairBlock_2_3_4
  · exact pairBlock_2_3_5
  · exact pairBlock_2_3_6
  · exact pairBlock_2_3_7
  · exact pairBlock_2_3_8
  · exact pairBlock_2_3_9
  · exact pairBlock_3_0_0
  · exact pairBlock_3_0_1
  · exact pairBlock_3_0_2
  · exact pairBlock_3_0_3
  · exact pairBlock_3_0_4
  · exact pairBlock_3_0_5
  · exact pairBlock_3_0_6
  · exact pairBlock_3_0_7
  · exact pairBlock_3_0_8
  · exact pairBlock_3_0_9
  · exact pairBlock_3_1_0
  · exact pairBlock_3_1_1
  · exact pairBlock_3_1_2
  · exact pairBlock_3_1_3
  · exact pairBlock_3_1_4
  · exact pairBlock_3_1_5
  · exact pairBlock_3_1_6
  · exact pairBlock_3_1_7
  · exact pairBlock_3_1_8
  · exact pairBlock_3_1_9
  · exact pairBlock_3_2_0
  · exact pairBlock_3_2_1
  · exact pairBlock_3_2_2
  · exact pairBlock_3_2_3
  · exact pairBlock_3_2_4
  · exact pairBlock_3_2_5
  · exact pairBlock_3_2_6
  · exact pairBlock_3_2_7
  · exact pairBlock_3_2_8
  · exact pairBlock_3_2_9
  · exact pairBlock_3_3_0
  · exact pairBlock_3_3_1
  · exact pairBlock_3_3_2
  · exact pairBlock_3_3_3
  · exact pairBlock_3_3_4
  · exact pairBlock_3_3_5
  · exact pairBlock_3_3_6
  · exact pairBlock_3_3_7
  · exact pairBlock_3_3_8
  · exact pairBlock_3_3_9

private theorem commonBlock_all (b : Fin 111) : commonBlock b = true := by
  fin_cases b
  · exact commonBlock_0
  · exact commonBlock_1
  · exact commonBlock_2
  · exact commonBlock_3
  · exact commonBlock_4
  · exact commonBlock_5
  · exact commonBlock_6
  · exact commonBlock_7
  · exact commonBlock_8
  · exact commonBlock_9
  · exact commonBlock_10
  · exact commonBlock_11
  · exact commonBlock_12
  · exact commonBlock_13
  · exact commonBlock_14
  · exact commonBlock_15
  · exact commonBlock_16
  · exact commonBlock_17
  · exact commonBlock_18
  · exact commonBlock_19
  · exact commonBlock_20
  · exact commonBlock_21
  · exact commonBlock_22
  · exact commonBlock_23
  · exact commonBlock_24
  · exact commonBlock_25
  · exact commonBlock_26
  · exact commonBlock_27
  · exact commonBlock_28
  · exact commonBlock_29
  · exact commonBlock_30
  · exact commonBlock_31
  · exact commonBlock_32
  · exact commonBlock_33
  · exact commonBlock_34
  · exact commonBlock_35
  · exact commonBlock_36
  · exact commonBlock_37
  · exact commonBlock_38
  · exact commonBlock_39
  · exact commonBlock_40
  · exact commonBlock_41
  · exact commonBlock_42
  · exact commonBlock_43
  · exact commonBlock_44
  · exact commonBlock_45
  · exact commonBlock_46
  · exact commonBlock_47
  · exact commonBlock_48
  · exact commonBlock_49
  · exact commonBlock_50
  · exact commonBlock_51
  · exact commonBlock_52
  · exact commonBlock_53
  · exact commonBlock_54
  · exact commonBlock_55
  · exact commonBlock_56
  · exact commonBlock_57
  · exact commonBlock_58
  · exact commonBlock_59
  · exact commonBlock_60
  · exact commonBlock_61
  · exact commonBlock_62
  · exact commonBlock_63
  · exact commonBlock_64
  · exact commonBlock_65
  · exact commonBlock_66
  · exact commonBlock_67
  · exact commonBlock_68
  · exact commonBlock_69
  · exact commonBlock_70
  · exact commonBlock_71
  · exact commonBlock_72
  · exact commonBlock_73
  · exact commonBlock_74
  · exact commonBlock_75
  · exact commonBlock_76
  · exact commonBlock_77
  · exact commonBlock_78
  · exact commonBlock_79
  · exact commonBlock_80
  · exact commonBlock_81
  · exact commonBlock_82
  · exact commonBlock_83
  · exact commonBlock_84
  · exact commonBlock_85
  · exact commonBlock_86
  · exact commonBlock_87
  · exact commonBlock_88
  · exact commonBlock_89
  · exact commonBlock_90
  · exact commonBlock_91
  · exact commonBlock_92
  · exact commonBlock_93
  · exact commonBlock_94
  · exact commonBlock_95
  · exact commonBlock_96
  · exact commonBlock_97
  · exact commonBlock_98
  · exact commonBlock_99
  · exact commonBlock_100
  · exact commonBlock_101
  · exact commonBlock_102
  · exact commonBlock_103
  · exact commonBlock_104
  · exact commonBlock_105
  · exact commonBlock_106
  · exact commonBlock_107
  · exact commonBlock_108
  · exact commonBlock_109
  · exact commonBlock_110

private theorem pairAt_all (i j : Fin 4) (k : Fin 37) : pairAt i j k.val = true := by
  let b : Fin 10 := ⟨k.val/4,by omega⟩
  have hr : k.val%4 ∈ List.range 4 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (pairBlock_all i j b) _ hr
  have e : 4*b.val+k.val%4=k.val := by dsimp [b]; omega
  simpa only [e] using h

private theorem commonAt_all (s : Common.Data.StateId) : commonAt s.val = true := by
  let b : Fin 111 := ⟨s.val/4,by omega⟩
  have hr : s.val%4 ∈ List.range 4 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (commonBlock_all b) _ hr
  have e : 4*b.val+s.val%4=s.val := by dsimp [b]; omega
  simpa only [e] using h

theorem all_pair_tests (s : Kernel.StateId) : familyTest (pairFamily s) = true ↔ Kernel.rank s = 0 := by
  rcases s with ⟨i,k,j⟩
  have hh := pairAt_all i j k
  by_cases hz : Kernel.rank (i,k,j) = 0
  · have wh := witnessed_sound (pairFamily (i,k,j)) _ (by simpa [pairAt,k.isLt,hz] using hh)
    exact ⟨fun _ => hz,fun _ => (familyTest_iff_raw _).mpr wh⟩
  · have emp := separated_sound (i,k,j) (by simpa [pairAt,k.isLt,hz] using hh)
    exact ⟨fun ht => (emp ((familyTest_iff_raw _).mp ht)).elim,fun h => (hz h).elim⟩

theorem all_common_tests (s : Common.Data.StateId) :
    familyTest (Common.Data.config s) = true ↔ Common.Data.rank s = 0 := by
  have hh := commonAt_all s
  by_cases hz : Common.Data.rank s = 0
  · have wh := witnessed_sound (Common.Data.config s) _ (by simpa [commonAt,s.isLt,hz] using hh)
    exact ⟨fun _ => hz,fun _ => (familyTest_iff_raw _).mpr wh⟩
  · have emp := refuted_sound (Common.Data.config s) _ (by simpa [commonAt,s.isLt,hz] using hh)
    exact ⟨fun ht => (emp ((familyTest_iff_raw _).mp ht)).elim,fun h => (hz h).elim⟩

theorem originalPair_iff_raw (s : Kernel.StateId) :
    (Coloured.pairSet (Kernel.state s)).Nonempty ↔ RawFamily (pairFamily s) :=
  (Kernel.pair_nonempty_iff_rank_zero s).trans
    ((all_pair_tests s).symm.trans (familyTest_iff_raw (pairFamily s)))

theorem originalCommon_iff_raw (s : Common.Data.StateId) :
    (Common.contact s).Nonempty ↔ RawFamily (Common.Data.config s) :=
  (Common.original_common_point_nonempty_iff s).trans
    ((all_common_tests s).symm.trans (familyTest_iff_raw (Common.Data.config s)))

theorem original_pair_live_count :
    ((Finset.univ : Finset Kernel.StateId).filter fun s => Kernel.rank s = 0).card = 162 := by decide

theorem original_common_live_count :
    ((Finset.univ : Finset Common.Data.StateId).filter fun s => Common.Data.rank s = 0).card = 433 := by decide

theorem original_empty_family_ids :
    ((Finset.univ : Finset Common.Data.StateId).filter fun s => Common.Data.rank s ≠ 0) =
      {132,207,214,297,340,367,371,419} := by decide

end RauzyN4.R148OriginalCornerRanks
