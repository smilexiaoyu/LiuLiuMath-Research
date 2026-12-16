import RauzyN4.PlanarOriginalChildren

/-! The oriented polygon words of arbitrary two-colour cuts of the
actual tiling. Distinct central roots can share one outside root. The
finite flip and translation certificates handle the two-root case. -/
noncomputable section
open Set
namespace RauzyN4.PlanarOriginalGlobalFlags
open Coloured PlanarMesh R148SteppedSurfaceProjection R148GlobalFacetParents
open R148LiteralMacroVertexOracle R148EqualDepthMacroTranslation R148WholeMacroFaces
open R148ActualWholeMacroEdges R148RegisteredEdgeEndpoints R148FaceBoundaryWitnessData
open R148CompleteMacroContexts R148MarkedNeighbourParents R148EdgeContactAtoms

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

abbrev Addr := R148LiteralMacroVertexOracle.Address
abbrev Kind := Fin 408
abbrev Tri := Addr × Addr × Addr
def flip : Context → Bool :=
![false,false,false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]
def forwards : Kind → Bool :=
![true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,true,false]
def swapInside : Kind → Kind :=
![396,288,254,302,334,304,70,314,40,322,400,368,206,378,46,382,338,404,210,406,364,284,268,294,62,318,38,320,348,370,232,376,44,380,362,282,68,312,26,321,8,323,230,374,32,381,14,383,252,300,246,306,66,310,60,316,266,292,64,308,54,317,24,319,58,309,52,311,36,313,6,315,122,154,102,174,94,182,86,190,110,168,92,180,200,189,78,191,222,177,216,179,82,181,76,183,118,150,106,164,240,173,74,175,328,163,98,165,238,167,80,169,196,171,258,147,342,149,96,151,212,153,72,155,351,271,385,273,257,275,325,277,235,279,387,353,341,355,221,357,193,359,327,389,195,391,259,115,343,117,97,119,213,121,73,123,345,261,237,263,215,347,329,105,99,107,239,109,81,111,197,113,241,101,75,103,223,89,217,91,83,93,77,95,219,225,199,227,201,85,79,87,358,140,390,144,112,170,226,186,84,188,398,366,228,372,12,379,336,402,18,407,120,152,346,160,90,178,224,184,356,138,88,176,218,185,198,187,204,373,42,375,30,377,278,132,262,158,108,166,100,172,264,290,250,298,50,307,332,297,244,299,48,301,2,303,274,128,114,146,344,157,236,159,242,291,56,293,22,295,350,125,384,127,256,129,324,131,234,133,393,361,35,363,21,365,331,395,1,397,243,265,57,267,23,269,333,249,245,251,49,253,3,255,5,335,51,247,59,65,53,67,37,69,7,71,55,61,25,63,27,39,9,41,276,130,388,142,104,162,394,286,248,296,4,305,208,403,16,405,354,136,116,148,260,156,214,161,28,371,270,124,386,135,340,137,220,139,192,141,392,281,34,283,20,285,203,399,11,401,29,349,205,229,43,231,31,233,13,207,33,45,15,47,272,126,352,134,326,143,194,145,360,280,330,287,0,289,202,367,10,369,209,337,17,339,19,211]

def kindEdge (k : Kind) : EdgeId := ⟨k.val/2,by have := k.isLt; omega⟩
def faceOf (k : Kind) := if k.val%2=1 then second (kindEdge k) else first (kindEdge k)
def otherFace (k : Kind) := if k.val%2=1 then first (kindEdge k) else second (kindEdge k)
def swapOutside (k : Kind) : Kind := ⟨2*(k.val/2)+(1-k.val%2),by have := k.isLt; omega⟩
def rel (f : FaceId) : Addr := (Kernel.carryVector (side f).1,(side f).2)
def desc (k : Kind) : Tri := ((0,colour (kindEdge k)),rel (faceOf k),rel (otherFace k))
def dis (t : Tri) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
private instance (t : Tri) : Decidable (dis t) := by unfold dis; infer_instance
def inSwap (p : Tri) : Tri := (p.2.2,p.2.1,p.1)
def outSwap (p : Tri) : Tri := (p.1,p.2.2,p.2.1)
def move (z : Z4) (p : Tri) : Tri := (translateRoot z p.1,translateRoot z p.2.1,translateRoot z p.2.2)
def site (l : Bool) (k : Kind) (endFlag : Bool) :=
  endZn l (kindEdge k) (if endFlag then forwards k else !(forwards k))

private def kindOK (k : Kind) : Prop :=
  dis (desc k) ∧ (∀ p : Kind, desc p = desc k → p=k) ∧
  desc (swapOutside k) = outSwap (desc k) ∧
  move (desc k).2.2.1 (desc (swapInside k)) = inSwap (desc k) ∧
  ∀ l b : Bool, site l (swapOutside k) b = site l k (!b) ∧
    linearIter (desc k).2.2.1 (stage l) + site l (swapInside k) b = site l k (!b)
private instance (k : Kind) : Decidable (kindOK k) := by
  letI : DecidableEq Z4 := inferInstance
  letI : DecidableEq Addr := inferInstance
  letI : DecidableEq Tri := inferInstance
  letI : Decidable (∀ p : Kind, desc p = desc k → p = k) := inferInstance
  letI : Decidable (∀ l b : Bool, site l (swapOutside k) b = site l k (!b) ∧
      linearIter (desc k).2.2.1 (stage l) + site l (swapInside k) b = site l k (!b)) :=
    inferInstance
  unfold kindOK
  infer_instance

def table (o : OccId) : List (EdgeOccurrence × Bool) :=
  let w := PlanarRegisteredWords.word o
  if flip (occurrence o).1 then w.reverse.map (fun p => (p.1,!p.2)) else w
def order (o : OccId) := (table o).length
def occurrenceFlag (d : WordDart order) := (table d.1).get d.2
def kind (d : WordDart order) : Kind :=
  let e := (row (occurrenceFlag d).1).kind
  ⟨2*e.val+(if second e=(occurrence d.1).2 then 1 else 0),by
    have h := e.isLt
    split <;> omega⟩

private def wordOK (o : OccId) : Prop :=
  ∀ k : Fin (order o), let d : WordDart order := ⟨o,k⟩
    (desc (kind d)).1 = ((0 : Z4),sourceColour (occurrence o).1) ∧
    (desc (kind d)).2.1 = rel (occurrence o).2 ∧
    (∀ j : Fin (order o), kind ⟨o,j⟩ = kind d → j=k) ∧
    (row (occurrenceFlag d).1).context = (occurrence o).1 ∧
    (row (occurrenceFlag d).1).kind = kindEdge (kind d) ∧ (occurrenceFlag d).2=forwards (kind d) ∧
    ∀ l : Bool, site l (kind (wordNext order d)) false = site l (kind d) true
private instance (o : OccId) : Decidable (wordOK o) := by unfold wordOK; infer_instance
private def kindBlock (n : ℕ) := (((List.finRange 408).drop (4*n)).take 4).all fun k => decide (kindOK k)
private def wordBlock (n : ℕ) := (((List.finRange 448).drop (4*n)).take 4).all fun o => decide (wordOK o)

private def flagAddressKey (p : Addr) : ℕ :=
  let digit (i : Fin 4) : ℕ := (p.1 i + 1).toNat
  (((digit 0 * 3 + digit 1) * 3 + digit 2) * 3 + digit 3) * 4 + p.2.val

private def flagDescriptorKey (t : Tri) : ℕ :=
  (t.1.2.val * 324 + flagAddressKey t.2.1) * 324 + flagAddressKey t.2.2

private def recordedFlagKeys : List ℕ :=
  [18527, 19173, 18533, 21117, 18534, 21441, 18596, 41529, 18620, 49305, 18851, 19174,
   18881, 28894, 18944, 49306, 19182, 21443, 19205, 28895, 19826, 20149, 19829, 21121,
   19900, 44125, 19920, 50605, 20154, 21446, 20173, 27602, 20244, 50606, 21126, 21449,
   21196, 44129, 21224, 53201, 21228, 54497, 21473, 28902, 21548, 53202, 21552, 54498,
   25033, 27617, 25037, 28913, 25096, 48029, 25100, 49325, 27629, 28921, 27696, 50629,
   27708, 54517, 27724, 59701, 29000, 53225, 29008, 55817, 29020, 59705, 29028, 62297,
   40304, 41596, 40312, 44188, 40324, 48076, 40332, 50668, 41608, 44192, 41624, 49376,
   41633, 52292, 41636, 53264, 44225, 52300, 44229, 53596, 44232, 54568, 44236, 55864,
   48104, 49396, 48108, 50692, 48113, 52312, 48136, 59764, 49410, 52640, 49412, 53288,
   49413, 53612, 49432, 59768, 49433, 60092, 50705, 52320, 50706, 52644, 50712, 54588,
   50729, 60096, 50736, 62364, 52326, 52649, 52327, 52973, 52329, 53621, 52334, 55241,
   52337, 56213, 52651, 52974, 52654, 53946, 52673, 60102, 52681, 62694, 52982, 55243,
   53005, 62695, 53301, 53624, 53302, 53948, 53308, 55892, 53325, 61400, 53332, 63668,
   53626, 53949, 53633, 56217, 53973, 61402, 54602, 55248, 54604, 55896, 54605, 56220,
   54624, 62376, 54625, 62700, 55901, 56224, 55924, 63676, 59801, 60124, 59805, 61420,
   59808, 62392, 59812, 63688, 60129, 61421, 60133, 62717, 62401, 62724, 62404, 63696,
   146578, 147224, 146579, 147548, 146584, 149168, 146601, 154676, 146608, 156944, 147227, 147550,
   147249, 154678, 147328, 180274, 147558, 149819, 147652, 180275, 147880, 149172, 147882, 149820,
   147900, 155652, 147901, 155976, 149178, 149824, 149200, 156952, 149205, 158572, 149209, 159868,
   149857, 159870, 149920, 180282, 149924, 181578, 153077, 153400, 153081, 154696, 153084, 155668,
   153088, 156964, 153405, 154697, 153409, 155993, 153484, 180293, 154710, 157617, 154713, 158589,
   154784, 181593, 154804, 188073, 155677, 156000, 155680, 156972, 155682, 157620, 155689, 159888,
   156013, 159889, 156076, 180301, 156100, 188077, 156978, 157624, 156979, 157948, 156981, 158596,
   156986, 160216, 156989, 161188, 157627, 157950, 157720, 188082, 157724, 189378, 157958, 160219,
   158052, 190675, 158609, 161193, 158672, 181605, 158696, 189381, 159902, 160225, 159905, 161197,
   159976, 184201, 159996, 190681, 160320, 190682, 161272, 184205, 180380, 181672, 180388, 184264,
   180400, 188152, 180408, 190744, 181684, 184268, 181700, 189452, 188180, 189472, 188184, 190768,
   259353, 259676, 259355, 260324, 259360, 261944, 259679, 260325, 259685, 262269, 259780, 293049,
   260357, 270047, 260428, 293051, 260654, 261300, 260656, 261948, 260657, 262272, 260681, 270048,
   261400, 293054, 261953, 262276, 261955, 262924, 261958, 263896, 261977, 270052, 261985, 272644,
   262279, 262925, 262372, 293057, 262376, 294353, 262957, 272647, 263028, 295651, 263996, 294358,
   270085, 272669, 270148, 293081, 270152, 294377, 272748, 295681, 293156, 294448, 293160, 295744,
   366929, 367252, 366930, 367576, 366938, 370168, 366961, 377620, 367254, 367577, 367262, 370169,
   367356, 400625, 367609, 377622, 367680, 400626, 370201, 377630, 370272, 400634, 377724, 400657]

private theorem recordedFlagKeys_bind :
    List.ofFn (fun k : Kind => flagDescriptorKey (desc k)) = recordedFlagKeys := by decide +kernel

private theorem recordedFlagKeys_nodup : recordedFlagKeys.Nodup := by decide +kernel

private theorem descInjective : Function.Injective desc := by
  have h : (List.ofFn (fun k : Kind => flagDescriptorKey (desc k))).Nodup := by
    rw [recordedFlagKeys_bind]
    exact recordedFlagKeys_nodup
  have hi : Function.Injective (fun k : Kind => flagDescriptorKey (desc k)) :=
    List.nodup_ofFn.mp h
  intro p q hpq
  exact hi (congrArg flagDescriptorKey hpq)

private def localKindOK (k : Kind) : Prop :=
  dis (desc k) ∧
  desc (swapOutside k) = outSwap (desc k) ∧
  move (desc k).2.2.1 (desc (swapInside k)) = inSwap (desc k) ∧
  ∀ l b : Bool, site l (swapOutside k) b = site l k (!b) ∧
    linearIter (desc k).2.2.1 (stage l) + site l (swapInside k) b = site l k (!b)

private instance (k : Kind) : Decidable (localKindOK k) := by
  letI : DecidableEq Z4 := inferInstance
  letI : DecidableEq Addr := inferInstance
  letI : DecidableEq Tri := inferInstance
  letI : Decidable (∀ l b : Bool, site l (swapOutside k) b = site l k (!b) ∧
      linearIter (desc k).2.2.1 (stage l) + site l (swapInside k) b = site l k (!b)) :=
    inferInstance
  unfold localKindOK
  infer_instance

private theorem localKindOK_iff (k : Kind) : localKindOK k ↔ kindOK k := by
  constructor
  · intro h
    exact ⟨h.1, (fun p hp => descInjective hp), h.2⟩
  · intro h
    exact ⟨h.1, h.2.2⟩

private def localKindBlock (n : ℕ) : Bool :=
  (((List.finRange 408).drop (4*n)).take 4).all (fun k => decide (localKindOK k))

private theorem originalKindBlock_of_local (n : ℕ) (h : localKindBlock n = true) :
    kindBlock n = true := by
  let group := ((List.finRange 408).drop (4*n)).take 4
  have hg : group.all (fun k => decide (localKindOK k)) = true := h
  change group.all (fun k => decide (kindOK k)) = true
  apply List.all_eq_true.mpr
  intro k hk
  apply decide_eq_true
  exact (localKindOK_iff k).mp (of_decide_eq_true (List.all_eq_true.mp hg k hk))

private theorem kind_0 : kindBlock 0=true :=
  originalKindBlock_of_local 0 (by decide +kernel)
private theorem kind_1 : kindBlock 1=true :=
  originalKindBlock_of_local 1 (by decide +kernel)
private theorem kind_2 : kindBlock 2=true :=
  originalKindBlock_of_local 2 (by decide +kernel)
private theorem kind_3 : kindBlock 3=true :=
  originalKindBlock_of_local 3 (by decide +kernel)
private theorem kind_4 : kindBlock 4=true :=
  originalKindBlock_of_local 4 (by decide +kernel)
private theorem kind_5 : kindBlock 5=true :=
  originalKindBlock_of_local 5 (by decide +kernel)
private theorem kind_6 : kindBlock 6=true :=
  originalKindBlock_of_local 6 (by decide +kernel)
private theorem kind_7 : kindBlock 7=true :=
  originalKindBlock_of_local 7 (by decide +kernel)
private theorem kind_8 : kindBlock 8=true :=
  originalKindBlock_of_local 8 (by decide +kernel)
private theorem kind_9 : kindBlock 9=true :=
  originalKindBlock_of_local 9 (by decide +kernel)
private theorem kind_10 : kindBlock 10=true :=
  originalKindBlock_of_local 10 (by decide +kernel)
private theorem kind_11 : kindBlock 11=true :=
  originalKindBlock_of_local 11 (by decide +kernel)
private theorem kind_12 : kindBlock 12=true :=
  originalKindBlock_of_local 12 (by decide +kernel)
private theorem kind_13 : kindBlock 13=true :=
  originalKindBlock_of_local 13 (by decide +kernel)
private theorem kind_14 : kindBlock 14=true :=
  originalKindBlock_of_local 14 (by decide +kernel)
private theorem kind_15 : kindBlock 15=true :=
  originalKindBlock_of_local 15 (by decide +kernel)
private theorem kind_16 : kindBlock 16=true :=
  originalKindBlock_of_local 16 (by decide +kernel)
private theorem kind_17 : kindBlock 17=true :=
  originalKindBlock_of_local 17 (by decide +kernel)
private theorem kind_18 : kindBlock 18=true :=
  originalKindBlock_of_local 18 (by decide +kernel)
private theorem kind_19 : kindBlock 19=true :=
  originalKindBlock_of_local 19 (by decide +kernel)
private theorem kind_20 : kindBlock 20=true :=
  originalKindBlock_of_local 20 (by decide +kernel)
private theorem kind_21 : kindBlock 21=true :=
  originalKindBlock_of_local 21 (by decide +kernel)
private theorem kind_22 : kindBlock 22=true :=
  originalKindBlock_of_local 22 (by decide +kernel)
private theorem kind_23 : kindBlock 23=true :=
  originalKindBlock_of_local 23 (by decide +kernel)
private theorem kind_24 : kindBlock 24=true :=
  originalKindBlock_of_local 24 (by decide +kernel)
private theorem kind_25 : kindBlock 25=true :=
  originalKindBlock_of_local 25 (by decide +kernel)
private theorem kind_26 : kindBlock 26=true :=
  originalKindBlock_of_local 26 (by decide +kernel)
private theorem kind_27 : kindBlock 27=true :=
  originalKindBlock_of_local 27 (by decide +kernel)
private theorem kind_28 : kindBlock 28=true :=
  originalKindBlock_of_local 28 (by decide +kernel)
private theorem kind_29 : kindBlock 29=true :=
  originalKindBlock_of_local 29 (by decide +kernel)
private theorem kind_30 : kindBlock 30=true :=
  originalKindBlock_of_local 30 (by decide +kernel)
private theorem kind_31 : kindBlock 31=true :=
  originalKindBlock_of_local 31 (by decide +kernel)
private theorem kind_32 : kindBlock 32=true :=
  originalKindBlock_of_local 32 (by decide +kernel)
private theorem kind_33 : kindBlock 33=true :=
  originalKindBlock_of_local 33 (by decide +kernel)
private theorem kind_34 : kindBlock 34=true :=
  originalKindBlock_of_local 34 (by decide +kernel)
private theorem kind_35 : kindBlock 35=true :=
  originalKindBlock_of_local 35 (by decide +kernel)
private theorem kind_36 : kindBlock 36=true :=
  originalKindBlock_of_local 36 (by decide +kernel)
private theorem kind_37 : kindBlock 37=true :=
  originalKindBlock_of_local 37 (by decide +kernel)
private theorem kind_38 : kindBlock 38=true :=
  originalKindBlock_of_local 38 (by decide +kernel)
private theorem kind_39 : kindBlock 39=true :=
  originalKindBlock_of_local 39 (by decide +kernel)
private theorem kind_40 : kindBlock 40=true :=
  originalKindBlock_of_local 40 (by decide +kernel)
private theorem kind_41 : kindBlock 41=true :=
  originalKindBlock_of_local 41 (by decide +kernel)
private theorem kind_42 : kindBlock 42=true :=
  originalKindBlock_of_local 42 (by decide +kernel)
private theorem kind_43 : kindBlock 43=true :=
  originalKindBlock_of_local 43 (by decide +kernel)
private theorem kind_44 : kindBlock 44=true :=
  originalKindBlock_of_local 44 (by decide +kernel)
private theorem kind_45 : kindBlock 45=true :=
  originalKindBlock_of_local 45 (by decide +kernel)
private theorem kind_46 : kindBlock 46=true :=
  originalKindBlock_of_local 46 (by decide +kernel)
private theorem kind_47 : kindBlock 47=true :=
  originalKindBlock_of_local 47 (by decide +kernel)
private theorem kind_48 : kindBlock 48=true :=
  originalKindBlock_of_local 48 (by decide +kernel)
private theorem kind_49 : kindBlock 49=true :=
  originalKindBlock_of_local 49 (by decide +kernel)
private theorem kind_50 : kindBlock 50=true :=
  originalKindBlock_of_local 50 (by decide +kernel)
private theorem kind_51 : kindBlock 51=true :=
  originalKindBlock_of_local 51 (by decide +kernel)
private theorem kind_52 : kindBlock 52=true :=
  originalKindBlock_of_local 52 (by decide +kernel)
private theorem kind_53 : kindBlock 53=true :=
  originalKindBlock_of_local 53 (by decide +kernel)
private theorem kind_54 : kindBlock 54=true :=
  originalKindBlock_of_local 54 (by decide +kernel)
private theorem kind_55 : kindBlock 55=true :=
  originalKindBlock_of_local 55 (by decide +kernel)
private theorem kind_56 : kindBlock 56=true :=
  originalKindBlock_of_local 56 (by decide +kernel)
private theorem kind_57 : kindBlock 57=true :=
  originalKindBlock_of_local 57 (by decide +kernel)
private theorem kind_58 : kindBlock 58=true :=
  originalKindBlock_of_local 58 (by decide +kernel)
private theorem kind_59 : kindBlock 59=true :=
  originalKindBlock_of_local 59 (by decide +kernel)
private theorem kind_60 : kindBlock 60=true :=
  originalKindBlock_of_local 60 (by decide +kernel)
private theorem kind_61 : kindBlock 61=true :=
  originalKindBlock_of_local 61 (by decide +kernel)
private theorem kind_62 : kindBlock 62=true :=
  originalKindBlock_of_local 62 (by decide +kernel)
private theorem kind_63 : kindBlock 63=true :=
  originalKindBlock_of_local 63 (by decide +kernel)
private theorem kind_64 : kindBlock 64=true :=
  originalKindBlock_of_local 64 (by decide +kernel)
private theorem kind_65 : kindBlock 65=true :=
  originalKindBlock_of_local 65 (by decide +kernel)
private theorem kind_66 : kindBlock 66=true :=
  originalKindBlock_of_local 66 (by decide +kernel)
private theorem kind_67 : kindBlock 67=true :=
  originalKindBlock_of_local 67 (by decide +kernel)
private theorem kind_68 : kindBlock 68=true :=
  originalKindBlock_of_local 68 (by decide +kernel)
private theorem kind_69 : kindBlock 69=true :=
  originalKindBlock_of_local 69 (by decide +kernel)
private theorem kind_70 : kindBlock 70=true :=
  originalKindBlock_of_local 70 (by decide +kernel)
private theorem kind_71 : kindBlock 71=true :=
  originalKindBlock_of_local 71 (by decide +kernel)
private theorem kind_72 : kindBlock 72=true :=
  originalKindBlock_of_local 72 (by decide +kernel)
private theorem kind_73 : kindBlock 73=true :=
  originalKindBlock_of_local 73 (by decide +kernel)
private theorem kind_74 : kindBlock 74=true :=
  originalKindBlock_of_local 74 (by decide +kernel)
private theorem kind_75 : kindBlock 75=true :=
  originalKindBlock_of_local 75 (by decide +kernel)
private theorem kind_76 : kindBlock 76=true :=
  originalKindBlock_of_local 76 (by decide +kernel)
private theorem kind_77 : kindBlock 77=true :=
  originalKindBlock_of_local 77 (by decide +kernel)
private theorem kind_78 : kindBlock 78=true :=
  originalKindBlock_of_local 78 (by decide +kernel)
private theorem kind_79 : kindBlock 79=true :=
  originalKindBlock_of_local 79 (by decide +kernel)
private theorem kind_80 : kindBlock 80=true :=
  originalKindBlock_of_local 80 (by decide +kernel)
private theorem kind_81 : kindBlock 81=true :=
  originalKindBlock_of_local 81 (by decide +kernel)
private theorem kind_82 : kindBlock 82=true :=
  originalKindBlock_of_local 82 (by decide +kernel)
private theorem kind_83 : kindBlock 83=true :=
  originalKindBlock_of_local 83 (by decide +kernel)
private theorem kind_84 : kindBlock 84=true :=
  originalKindBlock_of_local 84 (by decide +kernel)
private theorem kind_85 : kindBlock 85=true :=
  originalKindBlock_of_local 85 (by decide +kernel)
private theorem kind_86 : kindBlock 86=true :=
  originalKindBlock_of_local 86 (by decide +kernel)
private theorem kind_87 : kindBlock 87=true :=
  originalKindBlock_of_local 87 (by decide +kernel)
private theorem kind_88 : kindBlock 88=true :=
  originalKindBlock_of_local 88 (by decide +kernel)
private theorem kind_89 : kindBlock 89=true :=
  originalKindBlock_of_local 89 (by decide +kernel)
private theorem kind_90 : kindBlock 90=true :=
  originalKindBlock_of_local 90 (by decide +kernel)
private theorem kind_91 : kindBlock 91=true :=
  originalKindBlock_of_local 91 (by decide +kernel)
private theorem kind_92 : kindBlock 92=true :=
  originalKindBlock_of_local 92 (by decide +kernel)
private theorem kind_93 : kindBlock 93=true :=
  originalKindBlock_of_local 93 (by decide +kernel)
private theorem kind_94 : kindBlock 94=true :=
  originalKindBlock_of_local 94 (by decide +kernel)
private theorem kind_95 : kindBlock 95=true :=
  originalKindBlock_of_local 95 (by decide +kernel)
private theorem kind_96 : kindBlock 96=true :=
  originalKindBlock_of_local 96 (by decide +kernel)
private theorem kind_97 : kindBlock 97=true :=
  originalKindBlock_of_local 97 (by decide +kernel)
private theorem kind_98 : kindBlock 98=true :=
  originalKindBlock_of_local 98 (by decide +kernel)
private theorem kind_99 : kindBlock 99=true :=
  originalKindBlock_of_local 99 (by decide +kernel)
private theorem kind_100 : kindBlock 100=true :=
  originalKindBlock_of_local 100 (by decide +kernel)
private theorem kind_101 : kindBlock 101=true :=
  originalKindBlock_of_local 101 (by decide +kernel)
private theorem kindBlocks (b : Fin 102) : kindBlock b.val=true := by
  fin_cases b
  · exact kind_0
  · exact kind_1
  · exact kind_2
  · exact kind_3
  · exact kind_4
  · exact kind_5
  · exact kind_6
  · exact kind_7
  · exact kind_8
  · exact kind_9
  · exact kind_10
  · exact kind_11
  · exact kind_12
  · exact kind_13
  · exact kind_14
  · exact kind_15
  · exact kind_16
  · exact kind_17
  · exact kind_18
  · exact kind_19
  · exact kind_20
  · exact kind_21
  · exact kind_22
  · exact kind_23
  · exact kind_24
  · exact kind_25
  · exact kind_26
  · exact kind_27
  · exact kind_28
  · exact kind_29
  · exact kind_30
  · exact kind_31
  · exact kind_32
  · exact kind_33
  · exact kind_34
  · exact kind_35
  · exact kind_36
  · exact kind_37
  · exact kind_38
  · exact kind_39
  · exact kind_40
  · exact kind_41
  · exact kind_42
  · exact kind_43
  · exact kind_44
  · exact kind_45
  · exact kind_46
  · exact kind_47
  · exact kind_48
  · exact kind_49
  · exact kind_50
  · exact kind_51
  · exact kind_52
  · exact kind_53
  · exact kind_54
  · exact kind_55
  · exact kind_56
  · exact kind_57
  · exact kind_58
  · exact kind_59
  · exact kind_60
  · exact kind_61
  · exact kind_62
  · exact kind_63
  · exact kind_64
  · exact kind_65
  · exact kind_66
  · exact kind_67
  · exact kind_68
  · exact kind_69
  · exact kind_70
  · exact kind_71
  · exact kind_72
  · exact kind_73
  · exact kind_74
  · exact kind_75
  · exact kind_76
  · exact kind_77
  · exact kind_78
  · exact kind_79
  · exact kind_80
  · exact kind_81
  · exact kind_82
  · exact kind_83
  · exact kind_84
  · exact kind_85
  · exact kind_86
  · exact kind_87
  · exact kind_88
  · exact kind_89
  · exact kind_90
  · exact kind_91
  · exact kind_92
  · exact kind_93
  · exact kind_94
  · exact kind_95
  · exact kind_96
  · exact kind_97
  · exact kind_98
  · exact kind_99
  · exact kind_100
  · exact kind_101
private theorem word_0 : wordBlock 0=true := by decide +kernel
private theorem word_1 : wordBlock 1=true := by decide +kernel
private theorem word_2 : wordBlock 2=true := by decide +kernel
private theorem word_3 : wordBlock 3=true := by decide +kernel
private theorem word_4 : wordBlock 4=true := by decide +kernel
private theorem word_5 : wordBlock 5=true := by decide +kernel
private theorem word_6 : wordBlock 6=true := by decide +kernel
private theorem word_7 : wordBlock 7=true := by decide +kernel
private theorem word_8 : wordBlock 8=true := by decide +kernel
private theorem word_9 : wordBlock 9=true := by decide +kernel
private theorem word_10 : wordBlock 10=true := by decide +kernel
private theorem word_11 : wordBlock 11=true := by decide +kernel
private theorem word_12 : wordBlock 12=true := by decide +kernel
private theorem word_13 : wordBlock 13=true := by decide +kernel
private theorem word_14 : wordBlock 14=true := by decide +kernel
private theorem word_15 : wordBlock 15=true := by decide +kernel
private theorem word_16 : wordBlock 16=true := by decide +kernel
private theorem word_17 : wordBlock 17=true := by decide +kernel
private theorem word_18 : wordBlock 18=true := by decide +kernel
private theorem word_19 : wordBlock 19=true := by decide +kernel
private theorem word_20 : wordBlock 20=true := by decide +kernel
private theorem word_21 : wordBlock 21=true := by decide +kernel
private theorem word_22 : wordBlock 22=true := by decide +kernel
private theorem word_23 : wordBlock 23=true := by decide +kernel
private theorem word_24 : wordBlock 24=true := by decide +kernel
private theorem word_25 : wordBlock 25=true := by decide +kernel
private theorem word_26 : wordBlock 26=true := by decide +kernel
private theorem word_27 : wordBlock 27=true := by decide +kernel
private theorem word_28 : wordBlock 28=true := by decide +kernel
private theorem word_29 : wordBlock 29=true := by decide +kernel
private theorem word_30 : wordBlock 30=true := by decide +kernel
private theorem word_31 : wordBlock 31=true := by decide +kernel
private theorem word_32 : wordBlock 32=true := by decide +kernel
private theorem word_33 : wordBlock 33=true := by decide +kernel
private theorem word_34 : wordBlock 34=true := by decide +kernel
private theorem word_35 : wordBlock 35=true := by decide +kernel
private theorem word_36 : wordBlock 36=true := by decide +kernel
private theorem word_37 : wordBlock 37=true := by decide +kernel
private theorem word_38 : wordBlock 38=true := by decide +kernel
private theorem word_39 : wordBlock 39=true := by decide +kernel
private theorem word_40 : wordBlock 40=true := by decide +kernel
private theorem word_41 : wordBlock 41=true := by decide +kernel
private theorem word_42 : wordBlock 42=true := by decide +kernel
private theorem word_43 : wordBlock 43=true := by decide +kernel
private theorem word_44 : wordBlock 44=true := by decide +kernel
private theorem word_45 : wordBlock 45=true := by decide +kernel
private theorem word_46 : wordBlock 46=true := by decide +kernel
private theorem word_47 : wordBlock 47=true := by decide +kernel
private theorem word_48 : wordBlock 48=true := by decide +kernel
private theorem word_49 : wordBlock 49=true := by decide +kernel
private theorem word_50 : wordBlock 50=true := by decide +kernel
private theorem word_51 : wordBlock 51=true := by decide +kernel
private theorem word_52 : wordBlock 52=true := by decide +kernel
private theorem word_53 : wordBlock 53=true := by decide +kernel
private theorem word_54 : wordBlock 54=true := by decide +kernel
private theorem word_55 : wordBlock 55=true := by decide +kernel
private theorem word_56 : wordBlock 56=true := by decide +kernel
private theorem word_57 : wordBlock 57=true := by decide +kernel
private theorem word_58 : wordBlock 58=true := by decide +kernel
private theorem word_59 : wordBlock 59=true := by decide +kernel
private theorem word_60 : wordBlock 60=true := by decide +kernel
private theorem word_61 : wordBlock 61=true := by decide +kernel
private theorem word_62 : wordBlock 62=true := by decide +kernel
private theorem word_63 : wordBlock 63=true := by decide +kernel
private theorem word_64 : wordBlock 64=true := by decide +kernel
private theorem word_65 : wordBlock 65=true := by decide +kernel
private theorem word_66 : wordBlock 66=true := by decide +kernel
private theorem word_67 : wordBlock 67=true := by decide +kernel
private theorem word_68 : wordBlock 68=true := by decide +kernel
private theorem word_69 : wordBlock 69=true := by decide +kernel
private theorem word_70 : wordBlock 70=true := by decide +kernel
private theorem word_71 : wordBlock 71=true := by decide +kernel
private theorem word_72 : wordBlock 72=true := by decide +kernel
private theorem word_73 : wordBlock 73=true := by decide +kernel
private theorem word_74 : wordBlock 74=true := by decide +kernel
private theorem word_75 : wordBlock 75=true := by decide +kernel
private theorem word_76 : wordBlock 76=true := by decide +kernel
private theorem word_77 : wordBlock 77=true := by decide +kernel
private theorem word_78 : wordBlock 78=true := by decide +kernel
private theorem word_79 : wordBlock 79=true := by decide +kernel
private theorem word_80 : wordBlock 80=true := by decide +kernel
private theorem word_81 : wordBlock 81=true := by decide +kernel
private theorem word_82 : wordBlock 82=true := by decide +kernel
private theorem word_83 : wordBlock 83=true := by decide +kernel
private theorem word_84 : wordBlock 84=true := by decide +kernel
private theorem word_85 : wordBlock 85=true := by decide +kernel
private theorem word_86 : wordBlock 86=true := by decide +kernel
private theorem word_87 : wordBlock 87=true := by decide +kernel
private theorem word_88 : wordBlock 88=true := by decide +kernel
private theorem word_89 : wordBlock 89=true := by decide +kernel
private theorem word_90 : wordBlock 90=true := by decide +kernel
private theorem word_91 : wordBlock 91=true := by decide +kernel
private theorem word_92 : wordBlock 92=true := by decide +kernel
private theorem word_93 : wordBlock 93=true := by decide +kernel
private theorem word_94 : wordBlock 94=true := by decide +kernel
private theorem word_95 : wordBlock 95=true := by decide +kernel
private theorem word_96 : wordBlock 96=true := by decide +kernel
private theorem word_97 : wordBlock 97=true := by decide +kernel
private theorem word_98 : wordBlock 98=true := by decide +kernel
private theorem word_99 : wordBlock 99=true := by decide +kernel
private theorem word_100 : wordBlock 100=true := by decide +kernel
private theorem word_101 : wordBlock 101=true := by decide +kernel
private theorem word_102 : wordBlock 102=true := by decide +kernel
private theorem word_103 : wordBlock 103=true := by decide +kernel
private theorem word_104 : wordBlock 104=true := by decide +kernel
private theorem word_105 : wordBlock 105=true := by decide +kernel
private theorem word_106 : wordBlock 106=true := by decide +kernel
private theorem word_107 : wordBlock 107=true := by decide +kernel
private theorem word_108 : wordBlock 108=true := by decide +kernel
private theorem word_109 : wordBlock 109=true := by decide +kernel
private theorem word_110 : wordBlock 110=true := by decide +kernel
private theorem word_111 : wordBlock 111=true := by decide +kernel
private theorem wordBlocks (b : Fin 112) : wordBlock b.val=true := by
  fin_cases b
  · exact word_0
  · exact word_1
  · exact word_2
  · exact word_3
  · exact word_4
  · exact word_5
  · exact word_6
  · exact word_7
  · exact word_8
  · exact word_9
  · exact word_10
  · exact word_11
  · exact word_12
  · exact word_13
  · exact word_14
  · exact word_15
  · exact word_16
  · exact word_17
  · exact word_18
  · exact word_19
  · exact word_20
  · exact word_21
  · exact word_22
  · exact word_23
  · exact word_24
  · exact word_25
  · exact word_26
  · exact word_27
  · exact word_28
  · exact word_29
  · exact word_30
  · exact word_31
  · exact word_32
  · exact word_33
  · exact word_34
  · exact word_35
  · exact word_36
  · exact word_37
  · exact word_38
  · exact word_39
  · exact word_40
  · exact word_41
  · exact word_42
  · exact word_43
  · exact word_44
  · exact word_45
  · exact word_46
  · exact word_47
  · exact word_48
  · exact word_49
  · exact word_50
  · exact word_51
  · exact word_52
  · exact word_53
  · exact word_54
  · exact word_55
  · exact word_56
  · exact word_57
  · exact word_58
  · exact word_59
  · exact word_60
  · exact word_61
  · exact word_62
  · exact word_63
  · exact word_64
  · exact word_65
  · exact word_66
  · exact word_67
  · exact word_68
  · exact word_69
  · exact word_70
  · exact word_71
  · exact word_72
  · exact word_73
  · exact word_74
  · exact word_75
  · exact word_76
  · exact word_77
  · exact word_78
  · exact word_79
  · exact word_80
  · exact word_81
  · exact word_82
  · exact word_83
  · exact word_84
  · exact word_85
  · exact word_86
  · exact word_87
  · exact word_88
  · exact word_89
  · exact word_90
  · exact word_91
  · exact word_92
  · exact word_93
  · exact word_94
  · exact word_95
  · exact word_96
  · exact word_97
  · exact word_98
  · exact word_99
  · exact word_100
  · exact word_101
  · exact word_102
  · exact word_103
  · exact word_104
  · exact word_105
  · exact word_106
  · exact word_107
  · exact word_108
  · exact word_109
  · exact word_110
  · exact word_111
private theorem kchecked (k : Kind) : kindOK k := by
  have mem : ∀ k : Kind, k ∈ (((List.finRange 408).drop (4*(k.val/4))).take 4) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (kindBlocks ⟨k.val/4,by have := k.isLt; omega⟩) k (mem k))
private theorem wchecked (o : OccId) : wordOK o := by
  have mem : ∀ o : OccId, o ∈ (((List.finRange 448).drop (4*(o.val/4))).take 4) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (wordBlocks ⟨o.val/4,by have := o.isLt; omega⟩) o (mem o))

def triple (s : Z4 × Kind) := move s.1 (desc s.2)
def point (l : Bool) (s : Z4 × Kind) (b : Bool) := linearIter s.1 (stage l)+site l s.2 b
def outer (s : Z4 × Kind) := (s.1,swapOutside s.2)
def inner (s : Z4 × Kind) := (s.1+(desc s.2).2.2.1,swapInside s.2)
def edgeset (t : Tri) : Set Addr := {t.1,t.2.1,t.2.2}

private theorem move_inj (z : Z4) : Function.Injective (move z) := by
  have hinj : Function.Injective (translateRoot z) := by
    intro a b h
    have hcolour := congrArg (fun p : Addr => p.2) h
    change a.2 = b.2 at hcolour
    exact Prod.ext (add_left_cancel (congrArg Prod.fst h)) hcolour
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  exact Prod.ext (hinj (congrArg Prod.fst h)) (Prod.ext (hinj (congrArg (fun t : Tri => t.2.1) h))
    (hinj (congrArg (fun t : Tri => t.2.2) h)))

theorem triple_injective : Function.Injective triple := by
  rintro ⟨z,k⟩ ⟨z',j⟩ h
  have ez : z=z' := by simpa [triple,move,desc,translateRoot] using congrArg (fun t : Tri => t.1.1) h
  subst z'
  exact Prod.ext rfl ((kchecked j).2.1 k (move_inj z h))

theorem triple_distinct (s : Z4 × Kind) : dis (triple s) := by
  have hinj : Function.Injective (translateRoot s.1) := by
    intro a b h
    have hcolour := congrArg (fun p : Addr => p.2) h
    change a.2 = b.2 at hcolour
    exact Prod.ext (add_left_cancel (congrArg Prod.fst h)) hcolour
  obtain ⟨h₁,h₂,h₃⟩ := (kchecked s.2).1
  exact ⟨fun e => h₁ (hinj e),fun e => h₂ (hinj e),fun e => h₃ (hinj e)⟩

private theorem move_add (z w : Z4) (t : Tri) : move (z+w) t=move z (move w t) := by
  rcases t with ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩⟩
  simp [move,translateRoot,add_assoc]

theorem triple_outer (s : Z4 × Kind) : triple (outer s)=outSwap (triple s) := by
  change move s.1 (desc (swapOutside s.2)) = _
  rw [(kchecked s.2).2.2.1]
  rfl

theorem triple_inner (s : Z4 × Kind) : triple (inner s)=inSwap (triple s) := by
  change move (s.1+(desc s.2).2.2.1) (desc (swapInside s.2)) = _
  rw [move_add,(kchecked s.2).2.2.2.1]
  rfl

private theorem iter_add (z w : Z4) (n : ℕ) : linearIter (z+w) n=linearIter z n+linearIter w n := by
  have add (a b : Z4) : linearStep (a+b)=linearStep a+linearStep b := by
    funext j
    fin_cases j <;> simp [linearStep,carryNext,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  induction n with
  | zero => rfl
  | succ n h => simp only [linearIter,h,add]

theorem opposite_sites (l : Bool) (s : Z4 × Kind) (b : Bool) :
    point l (outer s) b=point l s (!b) ∧ point l (inner s) b=point l s (!b) := by
  have eq := (kchecked s.2).2.2.2.2 l b
  exact ⟨congrArg (linearIter s.1 (stage l)+·) eq.1,by
    unfold point inner
    simp only [iter_add,add_assoc,eq.2]⟩

/-- A face is its two genuine absolute root labels. The actual
normalized occurrence is chosen internally at its valid height. -/
def Face (A : Set Addr) := {f : Addr × Addr //
  f.1 ∈ A ∧ f.2 ∉ A ∧ ∃ o : OccId, InInterval (occurrence o).1 (height f.1.1) ∧
    sourceColour (occurrence o).1=f.1.2 ∧ translateRoot f.1.1 (rel (occurrence o).2)=f.2}

def proto {A : Set Addr} (f : Face A) := f.property.2.2.choose
def size {A : Set Addr} (f : Face A) := order (proto f)
def localDart {A : Set Addr} (d : WordDart (@size A)) : WordDart order := ⟨proto d.1,d.2⟩
def seed {A : Set Addr} (d : WordDart (@size A)) : Z4 × Kind := (d.1.val.1.1,kind (localDart d))

theorem roots {A : Set Addr} (d : WordDart (@size A)) :
    (triple (seed d)).1=d.1.val.1 ∧ (triple (seed d)).2.1=d.1.val.2 := by
  obtain ⟨_,ec,eo⟩ := d.1.property.2.2.choose_spec
  have chk := wchecked (proto d.1) d.2
  change translateRoot _ (desc (kind (localDart d))).1 = _ ∧ translateRoot _ (desc (kind (localDart d))).2.1 = _
  rw [show (desc (kind (localDart d))).1 = _ from chk.1,
    show (desc (kind (localDart d))).2.1 = _ from chk.2.1]
  exact ⟨Prod.ext (add_zero _) ec,eo⟩

private theorem seed_injective (A : Set Addr) : Function.Injective (@seed A) := by
  rintro ⟨f,k⟩ ⟨p,j⟩ he
  have ht := congrArg triple he
  have rf := roots (A:=A) ⟨f,k⟩
  have rp := roots (A:=A) ⟨p,j⟩
  have fp : f=p := Subtype.ext (Prod.ext (rf.1.symm.trans ((congrArg Prod.fst ht).trans rp.1))
    (rf.2.symm.trans ((congrArg (fun t : Tri => t.2.1) ht).trans rp.2)))
  subst p
  have kj := (wchecked (proto f) j).2.2.1 k (congrArg Prod.snd he)
  cases kj
  rfl

private def mate (A : Set Addr) (s : Z4 × Kind) : Z4 × Kind := by
  classical
  exact if (triple s).2.2 ∈ A then inner s else outer s

private theorem other (A : Set Addr) (d e : WordDart (@size A)) (ne : e≠d)
    (same : edgeset (triple (seed e))=edgeset (triple (seed d))) : seed e=mate A (seed d) := by
  classical
  let t := triple (seed d)
  let v := triple (seed e)
  have ed : dis t := triple_distinct _
  have ee : dis v := triple_distinct _
  have marked : t.1∈A ∧ t.2.1∉A ∧ v.1∈A ∧ v.2.1∉A := by
    dsimp only [t,v]
    rw [(roots d).1,(roots d).2,(roots e).1,(roots e).2]
    exact ⟨d.1.property.1,d.1.property.2.1,e.1.property.1,e.1.property.2.1⟩
  have diff : v≠t := fun eq => ne (seed_injective A (triple_injective eq))
  have m : v.1 ∈ edgeset t ∧ v.2.1 ∈ edgeset t ∧ v.2.2 ∈ edgeset t := by
    change edgeset v = edgeset t at same
    rw [←same]
    simp [edgeset]
  simp only [edgeset,mem_insert_iff,mem_singleton_iff] at m
  change v.1≠v.2.1 ∧ v.1≠v.2.2 ∧ v.2.1≠v.2.2 at ee
  change t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 at ed
  apply triple_injective
  change v=triple (mate A (seed d))
  unfold mate
  split_ifs with hc
  · rw [triple_inner]
    change v = (t.2.2,t.2.1,t.1)
    change t.2.2∈A at hc
    grind [Prod.ext_iff]
  · rw [triple_outer]
    change v = (t.1,t.2.2,t.2.1)
    change t.2.2∉A at hc
    grind [Prod.ext_iff]

theorem turned {A : Set Addr} (l : Bool) (d : WordDart (@size A)) :
    point l (seed (wordNext size d)) false = point l (seed d) true :=
  congrArg (linearIter d.1.val.1.1 (stage l)+·) ((wchecked (proto d.1) d.2).2.2.2.2.2.2 l)

/-- All two-colour boundary words, with actual full-triple edge IDs
and absolute lattice endpoints. Restricting to a closed region takes the
ordinary PolygonWords.select subtype and preserves the same edge IDs. -/
def words (l : Bool) (A : Set Addr) : PolygonWords Z4 (Face A) (Set Addr) where
  size := size
  start d := point l (seed d) false
  edge d := edgeset (triple (seed d))
  two := by
    intro a b c ba ca eb ec
    exact seed_injective A ((other A a b ba eb).trans (other A a c ca ec).symm)
  opposed := by
    intro a b ne eq
    simp only [turned]
    rw [other A a b ne eq]
    unfold mate
    split_ifs
    · exact ⟨(opposite_sites l (seed a) false).2,(opposite_sites l (seed a) true).2⟩
    · exact ⟨(opposite_sites l (seed a) false).1,(opposite_sites l (seed a) true).1⟩

end RauzyN4.PlanarOriginalGlobalFlags
