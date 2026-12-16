import RauzyN4.R148PhysicalDisplacementTable

/-! Well-founded elimination of every unrestricted admissible physical pair
outside the original carry alphabet. The finite checks consume at most eight
displacements for one ordered colour pair per declaration. -/

noncomputable section
namespace RauzyN4.R148PhysicalCarrySieve
open Coloured R148OriginalStripTable R148PhysicalPairWindow R148PhysicalDisplacementTable
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private theorem andTrueIff {a b : Bool} : ((a && b)=true) ↔ (a=true ∧ b=true) := by
  cases a <;> cases b <;> decide

private def words : Fin 4 → Fin 4 → ℕ := ![![35831108379899360695050825935241264251676230746474678740107865,29384108031879009026670280040881912651804965442386300996477530,3673197379504537208854011055192729838226050926566136199307890,459027051795942354669095331896235654144460901955503714787946],![61554708179370962347593143493424261600609992061602325806486089,35818541916464260225826189945631025237034676411371660504506969,6899652194467816971137854633665509124912797862218935766655569,477882879929860194282498329425814181809997550243525883372113],![71196336363951844447412891679625832868640989900305494010794568,32604469668517048838270242436769261513443429591722531488576080,10107337001000699328490749024236951240330646061869445755740760,465316416494759902943573392509558466481771686527954670363224],![67982263924495303063714464605217522456946453626091951567704640,32604469476955104780484155166812381366181866929207038758142528,10107238729724139853819268729697185918504550150912261037793856,465316224932815845115471886699889597346631943102803017245248]]
def level (i : Colour) (k : Fin 69) (j : Colour) : ℕ :=
  ((words i j) >>> (3*k.val)) % 8

private def originalIndex : Fin 69 → Fin 37 := ![0,0,0,0,2,0,3,4,0,0,5,6,0,7,8,0,0,9,0,0,0,0,10,11,0,12,13,14,0,0,15,16,0,17,18,19,0,20,21,0,0,22,23,24,0,25,26,0,0,0,0,27,0,0,28,29,0,30,31,0,0,32,33,0,34,0,0,36,0]
def rightList : Colour → List (Fin 37 × Colour) := ![[(0,2),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(4,1),(4,2),(4,3),(5,1),(6,1),(7,1),(8,1),(9,1),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(16,1),(16,3),(17,0),(18,0),(18,1),(18,2),(18,3),(19,0),(19,1),(19,2),(20,0),(20,1),(20,2),(21,0),(21,1),(22,0),(23,0),(23,1),(24,0),(24,1),(25,0),(25,1),(25,2),(26,0),(33,0)],[(3,1),(11,0),(11,2),(11,3),(12,0),(12,2),(13,0),(13,2),(14,2),(15,0),(15,1),(16,0),(16,1),(17,0),(17,1),(17,2),(18,0),(18,1),(18,2),(18,3),(19,1),(19,2),(20,0),(20,1),(20,2),(21,1),(27,0),(28,0),(29,0),(30,0),(31,0),(32,0),(33,0),(33,1),(34,0)],[(11,0),(16,0),(16,1),(16,3),(17,0),(17,1),(17,2),(18,0),(18,1),(18,2),(18,3),(19,1),(19,2),(22,1),(23,1),(24,1),(25,1),(32,0),(33,0),(34,0),(36,0)],[(18,0),(18,1),(18,2),(18,3),(20,0),(20,2),(25,1),(32,0),(34,0)]]
private def outgoing : Colour → List (Fin 7) := ![[0,1,2,3],[4],[5],[6]]
private theorem edge_mem : ∀ a : Fin 7, a ∈ outgoing (edgeSource a) := by decide +kernel

private def signe (i : Colour) (q : Z4) (j : Colour) : Bool :=
  decide (0 < highHeight (q+unitVec i) ∧ 0 < highHeight (unitVec j-q))

private def childTest (q : Z4) (n : ℕ) (a z : Fin 7) : Bool :=
  let v := carryNext q (edgeDigit z) (edgeDigit a)
  let k := guess v
  if candidate k=v then decide (level (edgeTarget a) k (edgeTarget z)<n) else true

private def rankOK (i : Colour) (k : Fin 69) (j : Colour) : Bool :=
  let q := candidate k
  let n := level i k j
  if n=6 then decide (Kernel.carryVector (originalIndex k)=q ∧ (originalIndex k,j) ∈ rightList i)
  else if n=0 then !(signe i q j)
  else decide (n<6) && (outgoing i).all (fun a => (outgoing j).all (fun z => childTest q n a z))

private def rankBlock (i j : Colour) (b : Fin 9) : Bool :=
  decide (∀ d : Fin 8, ∀ h : 8*b.val+d.val < 69,
    rankOK i ⟨8*b.val+d.val,h⟩ j=true)

private theorem rankBlock_0_0_0 : rankBlock 0 0 0 = true := by decide +kernel
private theorem rankBlock_0_0_1 : rankBlock 0 0 1 = true := by decide +kernel
private theorem rankBlock_0_0_2 : rankBlock 0 0 2 = true := by decide +kernel
private theorem rankBlock_0_0_3 : rankBlock 0 0 3 = true := by decide +kernel
private theorem rankBlock_0_0_4 : rankBlock 0 0 4 = true := by decide +kernel
private theorem rankBlock_0_0_5 : rankBlock 0 0 5 = true := by decide +kernel
private theorem rankBlock_0_0_6 : rankBlock 0 0 6 = true := by decide +kernel
private theorem rankBlock_0_0_7 : rankBlock 0 0 7 = true := by decide +kernel
private theorem rankBlock_0_0_8 : rankBlock 0 0 8 = true := by decide +kernel
private theorem rankBlock_0_1_0 : rankBlock 0 1 0 = true := by decide +kernel
private theorem rankBlock_0_1_1 : rankBlock 0 1 1 = true := by decide +kernel
private theorem rankBlock_0_1_2 : rankBlock 0 1 2 = true := by decide +kernel
private theorem rankBlock_0_1_3 : rankBlock 0 1 3 = true := by decide +kernel
private theorem rankBlock_0_1_4 : rankBlock 0 1 4 = true := by decide +kernel
private theorem rankBlock_0_1_5 : rankBlock 0 1 5 = true := by decide +kernel
private theorem rankBlock_0_1_6 : rankBlock 0 1 6 = true := by decide +kernel
private theorem rankBlock_0_1_7 : rankBlock 0 1 7 = true := by decide +kernel
private theorem rankBlock_0_1_8 : rankBlock 0 1 8 = true := by decide +kernel
private theorem rankBlock_0_2_0 : rankBlock 0 2 0 = true := by decide +kernel
private theorem rankBlock_0_2_1 : rankBlock 0 2 1 = true := by decide +kernel
private theorem rankBlock_0_2_2 : rankBlock 0 2 2 = true := by decide +kernel
private theorem rankBlock_0_2_3 : rankBlock 0 2 3 = true := by decide +kernel
private theorem rankBlock_0_2_4 : rankBlock 0 2 4 = true := by decide +kernel
private theorem rankBlock_0_2_5 : rankBlock 0 2 5 = true := by decide +kernel
private theorem rankBlock_0_2_6 : rankBlock 0 2 6 = true := by decide +kernel
private theorem rankBlock_0_2_7 : rankBlock 0 2 7 = true := by decide +kernel
private theorem rankBlock_0_2_8 : rankBlock 0 2 8 = true := by decide +kernel
private theorem rankBlock_0_3_0 : rankBlock 0 3 0 = true := by decide +kernel
private theorem rankBlock_0_3_1 : rankBlock 0 3 1 = true := by decide +kernel
private theorem rankBlock_0_3_2 : rankBlock 0 3 2 = true := by decide +kernel
private theorem rankBlock_0_3_3 : rankBlock 0 3 3 = true := by decide +kernel
private theorem rankBlock_0_3_4 : rankBlock 0 3 4 = true := by decide +kernel
private theorem rankBlock_0_3_5 : rankBlock 0 3 5 = true := by decide +kernel
private theorem rankBlock_0_3_6 : rankBlock 0 3 6 = true := by decide +kernel
private theorem rankBlock_0_3_7 : rankBlock 0 3 7 = true := by decide +kernel
private theorem rankBlock_0_3_8 : rankBlock 0 3 8 = true := by decide +kernel
private theorem rankBlock_1_0_0 : rankBlock 1 0 0 = true := by decide +kernel
private theorem rankBlock_1_0_1 : rankBlock 1 0 1 = true := by decide +kernel
private theorem rankBlock_1_0_2 : rankBlock 1 0 2 = true := by decide +kernel
private theorem rankBlock_1_0_3 : rankBlock 1 0 3 = true := by decide +kernel
private theorem rankBlock_1_0_4 : rankBlock 1 0 4 = true := by decide +kernel
private theorem rankBlock_1_0_5 : rankBlock 1 0 5 = true := by decide +kernel
private theorem rankBlock_1_0_6 : rankBlock 1 0 6 = true := by decide +kernel
private theorem rankBlock_1_0_7 : rankBlock 1 0 7 = true := by decide +kernel
private theorem rankBlock_1_0_8 : rankBlock 1 0 8 = true := by decide +kernel
private theorem rankBlock_1_1_0 : rankBlock 1 1 0 = true := by decide +kernel
private theorem rankBlock_1_1_1 : rankBlock 1 1 1 = true := by decide +kernel
private theorem rankBlock_1_1_2 : rankBlock 1 1 2 = true := by decide +kernel
private theorem rankBlock_1_1_3 : rankBlock 1 1 3 = true := by decide +kernel
private theorem rankBlock_1_1_4 : rankBlock 1 1 4 = true := by decide +kernel
private theorem rankBlock_1_1_5 : rankBlock 1 1 5 = true := by decide +kernel
private theorem rankBlock_1_1_6 : rankBlock 1 1 6 = true := by decide +kernel
private theorem rankBlock_1_1_7 : rankBlock 1 1 7 = true := by decide +kernel
private theorem rankBlock_1_1_8 : rankBlock 1 1 8 = true := by decide +kernel
private theorem rankBlock_1_2_0 : rankBlock 1 2 0 = true := by decide +kernel
private theorem rankBlock_1_2_1 : rankBlock 1 2 1 = true := by decide +kernel
private theorem rankBlock_1_2_2 : rankBlock 1 2 2 = true := by decide +kernel
private theorem rankBlock_1_2_3 : rankBlock 1 2 3 = true := by decide +kernel
private theorem rankBlock_1_2_4 : rankBlock 1 2 4 = true := by decide +kernel
private theorem rankBlock_1_2_5 : rankBlock 1 2 5 = true := by decide +kernel
private theorem rankBlock_1_2_6 : rankBlock 1 2 6 = true := by decide +kernel
private theorem rankBlock_1_2_7 : rankBlock 1 2 7 = true := by decide +kernel
private theorem rankBlock_1_2_8 : rankBlock 1 2 8 = true := by decide +kernel
private theorem rankBlock_1_3_0 : rankBlock 1 3 0 = true := by decide +kernel
private theorem rankBlock_1_3_1 : rankBlock 1 3 1 = true := by decide +kernel
private theorem rankBlock_1_3_2 : rankBlock 1 3 2 = true := by decide +kernel
private theorem rankBlock_1_3_3 : rankBlock 1 3 3 = true := by decide +kernel
private theorem rankBlock_1_3_4 : rankBlock 1 3 4 = true := by decide +kernel
private theorem rankBlock_1_3_5 : rankBlock 1 3 5 = true := by decide +kernel
private theorem rankBlock_1_3_6 : rankBlock 1 3 6 = true := by decide +kernel
private theorem rankBlock_1_3_7 : rankBlock 1 3 7 = true := by decide +kernel
private theorem rankBlock_1_3_8 : rankBlock 1 3 8 = true := by decide +kernel
private theorem rankBlock_2_0_0 : rankBlock 2 0 0 = true := by decide +kernel
private theorem rankBlock_2_0_1 : rankBlock 2 0 1 = true := by decide +kernel
private theorem rankBlock_2_0_2 : rankBlock 2 0 2 = true := by decide +kernel
private theorem rankBlock_2_0_3 : rankBlock 2 0 3 = true := by decide +kernel
private theorem rankBlock_2_0_4 : rankBlock 2 0 4 = true := by decide +kernel
private theorem rankBlock_2_0_5 : rankBlock 2 0 5 = true := by decide +kernel
private theorem rankBlock_2_0_6 : rankBlock 2 0 6 = true := by decide +kernel
private theorem rankBlock_2_0_7 : rankBlock 2 0 7 = true := by decide +kernel
private theorem rankBlock_2_0_8 : rankBlock 2 0 8 = true := by decide +kernel
private theorem rankBlock_2_1_0 : rankBlock 2 1 0 = true := by decide +kernel
private theorem rankBlock_2_1_1 : rankBlock 2 1 1 = true := by decide +kernel
private theorem rankBlock_2_1_2 : rankBlock 2 1 2 = true := by decide +kernel
private theorem rankBlock_2_1_3 : rankBlock 2 1 3 = true := by decide +kernel
private theorem rankBlock_2_1_4 : rankBlock 2 1 4 = true := by decide +kernel
private theorem rankBlock_2_1_5 : rankBlock 2 1 5 = true := by decide +kernel
private theorem rankBlock_2_1_6 : rankBlock 2 1 6 = true := by decide +kernel
private theorem rankBlock_2_1_7 : rankBlock 2 1 7 = true := by decide +kernel
private theorem rankBlock_2_1_8 : rankBlock 2 1 8 = true := by decide +kernel
private theorem rankBlock_2_2_0 : rankBlock 2 2 0 = true := by decide +kernel
private theorem rankBlock_2_2_1 : rankBlock 2 2 1 = true := by decide +kernel
private theorem rankBlock_2_2_2 : rankBlock 2 2 2 = true := by decide +kernel
private theorem rankBlock_2_2_3 : rankBlock 2 2 3 = true := by decide +kernel
private theorem rankBlock_2_2_4 : rankBlock 2 2 4 = true := by decide +kernel
private theorem rankBlock_2_2_5 : rankBlock 2 2 5 = true := by decide +kernel
private theorem rankBlock_2_2_6 : rankBlock 2 2 6 = true := by decide +kernel
private theorem rankBlock_2_2_7 : rankBlock 2 2 7 = true := by decide +kernel
private theorem rankBlock_2_2_8 : rankBlock 2 2 8 = true := by decide +kernel
private theorem rankBlock_2_3_0 : rankBlock 2 3 0 = true := by decide +kernel
private theorem rankBlock_2_3_1 : rankBlock 2 3 1 = true := by decide +kernel
private theorem rankBlock_2_3_2 : rankBlock 2 3 2 = true := by decide +kernel
private theorem rankBlock_2_3_3 : rankBlock 2 3 3 = true := by decide +kernel
private theorem rankBlock_2_3_4 : rankBlock 2 3 4 = true := by decide +kernel
private theorem rankBlock_2_3_5 : rankBlock 2 3 5 = true := by decide +kernel
private theorem rankBlock_2_3_6 : rankBlock 2 3 6 = true := by decide +kernel
private theorem rankBlock_2_3_7 : rankBlock 2 3 7 = true := by decide +kernel
private theorem rankBlock_2_3_8 : rankBlock 2 3 8 = true := by decide +kernel
private theorem rankBlock_3_0_0 : rankBlock 3 0 0 = true := by decide +kernel
private theorem rankBlock_3_0_1 : rankBlock 3 0 1 = true := by decide +kernel
private theorem rankBlock_3_0_2 : rankBlock 3 0 2 = true := by decide +kernel
private theorem rankBlock_3_0_3 : rankBlock 3 0 3 = true := by decide +kernel
private theorem rankBlock_3_0_4 : rankBlock 3 0 4 = true := by decide +kernel
private theorem rankBlock_3_0_5 : rankBlock 3 0 5 = true := by decide +kernel
private theorem rankBlock_3_0_6 : rankBlock 3 0 6 = true := by decide +kernel
private theorem rankBlock_3_0_7 : rankBlock 3 0 7 = true := by decide +kernel
private theorem rankBlock_3_0_8 : rankBlock 3 0 8 = true := by decide +kernel
private theorem rankBlock_3_1_0 : rankBlock 3 1 0 = true := by decide +kernel
private theorem rankBlock_3_1_1 : rankBlock 3 1 1 = true := by decide +kernel
private theorem rankBlock_3_1_2 : rankBlock 3 1 2 = true := by decide +kernel
private theorem rankBlock_3_1_3 : rankBlock 3 1 3 = true := by decide +kernel
private theorem rankBlock_3_1_4 : rankBlock 3 1 4 = true := by decide +kernel
private theorem rankBlock_3_1_5 : rankBlock 3 1 5 = true := by decide +kernel
private theorem rankBlock_3_1_6 : rankBlock 3 1 6 = true := by decide +kernel
private theorem rankBlock_3_1_7 : rankBlock 3 1 7 = true := by decide +kernel
private theorem rankBlock_3_1_8 : rankBlock 3 1 8 = true := by decide +kernel
private theorem rankBlock_3_2_0 : rankBlock 3 2 0 = true := by decide +kernel
private theorem rankBlock_3_2_1 : rankBlock 3 2 1 = true := by decide +kernel
private theorem rankBlock_3_2_2 : rankBlock 3 2 2 = true := by decide +kernel
private theorem rankBlock_3_2_3 : rankBlock 3 2 3 = true := by decide +kernel
private theorem rankBlock_3_2_4 : rankBlock 3 2 4 = true := by decide +kernel
private theorem rankBlock_3_2_5 : rankBlock 3 2 5 = true := by decide +kernel
private theorem rankBlock_3_2_6 : rankBlock 3 2 6 = true := by decide +kernel
private theorem rankBlock_3_2_7 : rankBlock 3 2 7 = true := by decide +kernel
private theorem rankBlock_3_2_8 : rankBlock 3 2 8 = true := by decide +kernel
private theorem rankBlock_3_3_0 : rankBlock 3 3 0 = true := by decide +kernel
private theorem rankBlock_3_3_1 : rankBlock 3 3 1 = true := by decide +kernel
private theorem rankBlock_3_3_2 : rankBlock 3 3 2 = true := by decide +kernel
private theorem rankBlock_3_3_3 : rankBlock 3 3 3 = true := by decide +kernel
private theorem rankBlock_3_3_4 : rankBlock 3 3 4 = true := by decide +kernel
private theorem rankBlock_3_3_5 : rankBlock 3 3 5 = true := by decide +kernel
private theorem rankBlock_3_3_6 : rankBlock 3 3 6 = true := by decide +kernel
private theorem rankBlock_3_3_7 : rankBlock 3 3 7 = true := by decide +kernel
private theorem rankBlock_3_3_8 : rankBlock 3 3 8 = true := by decide +kernel

private theorem all_rankBlock (i j : Fin 4) (b : Fin 9) : rankBlock i j b = true := by
  fin_cases i <;> fin_cases j <;> fin_cases b
  · exact rankBlock_0_0_0
  · exact rankBlock_0_0_1
  · exact rankBlock_0_0_2
  · exact rankBlock_0_0_3
  · exact rankBlock_0_0_4
  · exact rankBlock_0_0_5
  · exact rankBlock_0_0_6
  · exact rankBlock_0_0_7
  · exact rankBlock_0_0_8
  · exact rankBlock_0_1_0
  · exact rankBlock_0_1_1
  · exact rankBlock_0_1_2
  · exact rankBlock_0_1_3
  · exact rankBlock_0_1_4
  · exact rankBlock_0_1_5
  · exact rankBlock_0_1_6
  · exact rankBlock_0_1_7
  · exact rankBlock_0_1_8
  · exact rankBlock_0_2_0
  · exact rankBlock_0_2_1
  · exact rankBlock_0_2_2
  · exact rankBlock_0_2_3
  · exact rankBlock_0_2_4
  · exact rankBlock_0_2_5
  · exact rankBlock_0_2_6
  · exact rankBlock_0_2_7
  · exact rankBlock_0_2_8
  · exact rankBlock_0_3_0
  · exact rankBlock_0_3_1
  · exact rankBlock_0_3_2
  · exact rankBlock_0_3_3
  · exact rankBlock_0_3_4
  · exact rankBlock_0_3_5
  · exact rankBlock_0_3_6
  · exact rankBlock_0_3_7
  · exact rankBlock_0_3_8
  · exact rankBlock_1_0_0
  · exact rankBlock_1_0_1
  · exact rankBlock_1_0_2
  · exact rankBlock_1_0_3
  · exact rankBlock_1_0_4
  · exact rankBlock_1_0_5
  · exact rankBlock_1_0_6
  · exact rankBlock_1_0_7
  · exact rankBlock_1_0_8
  · exact rankBlock_1_1_0
  · exact rankBlock_1_1_1
  · exact rankBlock_1_1_2
  · exact rankBlock_1_1_3
  · exact rankBlock_1_1_4
  · exact rankBlock_1_1_5
  · exact rankBlock_1_1_6
  · exact rankBlock_1_1_7
  · exact rankBlock_1_1_8
  · exact rankBlock_1_2_0
  · exact rankBlock_1_2_1
  · exact rankBlock_1_2_2
  · exact rankBlock_1_2_3
  · exact rankBlock_1_2_4
  · exact rankBlock_1_2_5
  · exact rankBlock_1_2_6
  · exact rankBlock_1_2_7
  · exact rankBlock_1_2_8
  · exact rankBlock_1_3_0
  · exact rankBlock_1_3_1
  · exact rankBlock_1_3_2
  · exact rankBlock_1_3_3
  · exact rankBlock_1_3_4
  · exact rankBlock_1_3_5
  · exact rankBlock_1_3_6
  · exact rankBlock_1_3_7
  · exact rankBlock_1_3_8
  · exact rankBlock_2_0_0
  · exact rankBlock_2_0_1
  · exact rankBlock_2_0_2
  · exact rankBlock_2_0_3
  · exact rankBlock_2_0_4
  · exact rankBlock_2_0_5
  · exact rankBlock_2_0_6
  · exact rankBlock_2_0_7
  · exact rankBlock_2_0_8
  · exact rankBlock_2_1_0
  · exact rankBlock_2_1_1
  · exact rankBlock_2_1_2
  · exact rankBlock_2_1_3
  · exact rankBlock_2_1_4
  · exact rankBlock_2_1_5
  · exact rankBlock_2_1_6
  · exact rankBlock_2_1_7
  · exact rankBlock_2_1_8
  · exact rankBlock_2_2_0
  · exact rankBlock_2_2_1
  · exact rankBlock_2_2_2
  · exact rankBlock_2_2_3
  · exact rankBlock_2_2_4
  · exact rankBlock_2_2_5
  · exact rankBlock_2_2_6
  · exact rankBlock_2_2_7
  · exact rankBlock_2_2_8
  · exact rankBlock_2_3_0
  · exact rankBlock_2_3_1
  · exact rankBlock_2_3_2
  · exact rankBlock_2_3_3
  · exact rankBlock_2_3_4
  · exact rankBlock_2_3_5
  · exact rankBlock_2_3_6
  · exact rankBlock_2_3_7
  · exact rankBlock_2_3_8
  · exact rankBlock_3_0_0
  · exact rankBlock_3_0_1
  · exact rankBlock_3_0_2
  · exact rankBlock_3_0_3
  · exact rankBlock_3_0_4
  · exact rankBlock_3_0_5
  · exact rankBlock_3_0_6
  · exact rankBlock_3_0_7
  · exact rankBlock_3_0_8
  · exact rankBlock_3_1_0
  · exact rankBlock_3_1_1
  · exact rankBlock_3_1_2
  · exact rankBlock_3_1_3
  · exact rankBlock_3_1_4
  · exact rankBlock_3_1_5
  · exact rankBlock_3_1_6
  · exact rankBlock_3_1_7
  · exact rankBlock_3_1_8
  · exact rankBlock_3_2_0
  · exact rankBlock_3_2_1
  · exact rankBlock_3_2_2
  · exact rankBlock_3_2_3
  · exact rankBlock_3_2_4
  · exact rankBlock_3_2_5
  · exact rankBlock_3_2_6
  · exact rankBlock_3_2_7
  · exact rankBlock_3_2_8
  · exact rankBlock_3_3_0
  · exact rankBlock_3_3_1
  · exact rankBlock_3_3_2
  · exact rankBlock_3_3_3
  · exact rankBlock_3_3_4
  · exact rankBlock_3_3_5
  · exact rankBlock_3_3_6
  · exact rankBlock_3_3_7
  · exact rankBlock_3_3_8

private theorem rankOK_all (i : Colour) (k : Fin 69) (j : Colour) : rankOK i k j=true := by
  let b : Fin 9 := ⟨k.val/8,by omega⟩
  let d : Fin 8 := ⟨k.val%8,Nat.mod_lt _ (by decide +kernel)⟩
  have he : 8*b.val+d.val=k.val := by dsimp [b,d]; omega
  have hh : 8*b.val+d.val<69 := by rw [he]; exact k.isLt
  have h : (⟨8*b.val+d.val,hh⟩ : Fin 69)=k := Fin.ext he
  have chk : ∀ v : Fin 8, ∀ m : 8*b.val+v.val<69, rankOK i ⟨8*b.val+v.val,m⟩ j=true :=
    of_decide_eq_true (all_rankBlock i j b)
  simpa only [h] using chk d hh

private theorem physical_terminal_aux (n : ℕ) : ∀ i k j, level i k j=n →
    Physical i (candidate k) j → level i k j=6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i k j he hp
    by_cases ht : level i k j=6
    · exact ht
    have ok := rankOK_all i k j
    by_cases hz : level i k j=0
    · have hs : signe i (candidate k) j=true := decide_eq_true (height_compatible_signs hp.2)
      simp [rankOK,ht,hz,hs] at ok
    · have both : decide (level i k j<6) = true ∧
          (outgoing i).all (fun a => (outgoing j).all (fun z => childTest (candidate k) (level i k j) a z))=true := by
        simpa only [rankOK,ht,hz,if_false,andTrueIff] using ok
      have hn : level i k j<6 := of_decide_eq_true both.1
      obtain ⟨a,z,ha,hz',hc⟩ := physical_child hp
      let v := carryNext (candidate k) (edgeDigit z) (edgeDigit a)
      have hv : candidate (guess v)=v := physical_covered hc
      have am : a ∈ outgoing i := ha ▸ edge_mem a
      have zm : z ∈ outgoing j := hz' ▸ edge_mem z
      have check := List.all_eq_true.mp (List.all_eq_true.mp both.2 a am) z zm
      have lt : level (edgeTarget a) (guess v) (edgeTarget z)<level i k j := by
        simpa only [childTest,show carryNext (candidate k) (edgeDigit z) (edgeDigit a)=v from rfl,
          hv,if_true,decide_eq_true_eq] using check
      have hx : Physical (edgeTarget a) (candidate (guess v)) (edgeTarget z) := hv.symm ▸ hc
      have zn := ih _ (lt_of_lt_of_eq lt he) (edgeTarget a) (guess v) (edgeTarget z) rfl hx
      omega

theorem terminal_of_physical {i j : Colour} {q : Z4} (hp : Physical i q j) :
    level i (guess q) j=6 := by
  apply physical_terminal_aux _ _ _ _ rfl
  simpa only [physical_covered hp] using hp

def live (i : Colour) (q : Z4) (j : Colour) : Bool :=
  decide (candidate (guess q)=q ∧ level i (guess q) j=6)

theorem live_of_physical {i j : Colour} {q : Z4} (hp : Physical i q j) :
    live i q j=true := decide_eq_true ⟨physical_covered hp,terminal_of_physical hp⟩

/-- Arbitrary integer displacement. No original carry or macro-three overlap
is a premise. All real, commonly admissible contacts register in the original 112. -/
theorem physical_original {i j : Colour} {q : Z4} (hp : Physical i q j) :
    ∃ t : Fin 37, Kernel.carryVector t=q ∧ (t,j) ∈ rightList i ∧
      Kernel.rank (i,t,j)=0 ∧ pairTest (i,t,j)=true := by
  let k := guess q
  have hq : candidate k=q := physical_covered hp
  have hs : level i k j=6 := terminal_of_physical hp
  have ok := rankOK_all i k j
  have hh : Kernel.carryVector (originalIndex k)=candidate k ∧ (originalIndex k,j) ∈ rightList i := by
    simpa only [rankOK,hs,if_true,decide_eq_true_eq] using ok
  have e := hh.1.trans hq
  refine ⟨originalIndex k,e,hh.2,?_,?_⟩
  · apply (Kernel.pair_nonempty_iff_rank_zero _).mp
    change (Coloured.pairSet (i,Kernel.carryVector (originalIndex k),j)).Nonempty
    rw [e]
    exact hp.1
  · apply (pairTest_iff _).mpr
    change CommonLevel i (Kernel.carryVector (originalIndex k)) j
    rw [e]
    exact hp.2

end RauzyN4.R148PhysicalCarrySieve

