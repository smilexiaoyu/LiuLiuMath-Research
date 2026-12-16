import RauzyN4.R148CubicalContactAtlas
import RauzyN4.R148ReachableRootMarkings
import Mathlib.Data.Nat.Bitwise

/-! A marked trace and its relative complement are equal to explicit
unions of relatively open unit grid cells, pointwise on the actual carriers. -/

noncomputable section
namespace RauzyN4.R148MarkedTraceRegions
open Set Coloured R148CompleteMacroContexts R148MarkedNeighbourParents R148CubicalCellSemantics
open R148ReachableRootMarkings R148CubicalContactAtlas R148CubicalGridMasks R148LiteralMacroVertexOracle
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def region (c : Context) (paint : Neighbour → Bool) : Set R4 := {x |
  ∃ v : Neighbour, active c v=true ∧ v≠(18,sourceColour c) ∧ paint v=true ∧
    x∈macroCarrier (0,sourceColour c) 3 ∩ macroCarrier (Kernel.carryVector v.1,v.2) 3}

def select (c : Context) (paint : Neighbour → Bool) (r : ContactId) : Bool :=
  decide ((row r).1=sourceColour c ∧ active c (row r).2=true ∧
    (row r).2≠(18,sourceColour c) ∧ paint (row r).2=true)

private noncomputable def aggregate (test : ContactId → Bool) : List ContactId → ℕ
  | [] => 0
  | r::rs => if test r then mask r ||| aggregate test rs else aggregate test rs

def regionMask (c : Context) (paint : Neighbour → Bool) : ℕ :=
  aggregate (select c paint) (List.finRange 112)

private theorem orTrue (a b : Bool) : ((a || b)=true) ↔ a=true ∨ b=true := by
  cases a <;> cases b <;> decide

private theorem aggregate_bit (test : ContactId → Bool) (L : List ContactId) (g : ℕ) :
    (aggregate test L).testBit g=true ↔ ∃ r∈L, test r=true ∧ (mask r).testBit g=true := by
  induction L with
  | nil => simp [aggregate]
  | cons a L ih =>
    cases ha : test a with
    | false =>
      simp only [aggregate,ha,Bool.false_eq_true,if_false,ih,List.mem_cons]
      constructor
      · rintro ⟨r,hr,hh⟩
        exact ⟨r,Or.inr hr,hh⟩
      · rintro ⟨r,(rfl|hr),hh⟩
        · simp [ha] at hh
        · exact ⟨r,hr,hh⟩
    | true =>
      simp only [aggregate,ha,if_true,Nat.testBit_lor,orTrue,ih,List.mem_cons]
      constructor
      · rintro (ok|⟨r,hr,hh⟩)
        · exact ⟨a,Or.inl rfl,ha,ok⟩
        · exact ⟨r,Or.inr hr,hh⟩
      · rintro ⟨r,(rfl|hr),hh⟩
        · exact Or.inl hh.2
        · exact Or.inr ⟨r,hr,hh⟩

theorem region_eq_model (c : Context) (paint : Neighbour → Bool) : region c paint=modelSet (regionMask c paint) := by
  ext x
  change _ ↔ GridBox (atom x) ∧ (aggregate (select c paint) (List.finRange 112)).testBit (cellCode (atom x))=true
  rw [aggregate_bit]
  constructor
  · rintro ⟨v,hv,ne,hp,hx⟩
    let r := lookup (sourceColour c) v.1 v.2
    have hr : row r=(sourceColour c,v.1,v.2) := actual_row c v hv
    have hit : x∈pairBody r := by simpa only [pairBody,hr] using hx
    rw [pairBody_eq_model] at hit
    have b : select c paint r=true := by
      apply decide_eq_true
      rw [hr]
      exact ⟨rfl,hv,ne,hp⟩
    exact ⟨hit.1,r,by simp,b,hit.2⟩
  · rintro ⟨hg,r,_,hb,hr⟩
    have picked : (row r).1=sourceColour c ∧ active c (row r).2=true ∧
      (row r).2≠(18,sourceColour c) ∧ paint (row r).2=true := of_decide_eq_true hb
    have hit : x∈pairBody r := by rw [pairBody_eq_model]; exact ⟨hg,hr⟩
    refine ⟨(row r).2,picked.2.1,picked.2.2.1,picked.2.2.2,?_⟩
    simpa only [pairBody,picked.1] using hit

def wholeBoundary (c : Context) : Set R4 := region c (fun _ => true)
def traceSet (s : R148ReachableRootMarkings.StateId) : Set R4 := region (context s) (flag s)
def remainingSet (s : R148ReachableRootMarkings.StateId) : Set R4 := wholeBoundary (context s) \ traceSet s
def paintedMask (s : R148ReachableRootMarkings.StateId) : ℕ := regionMask (context s) (flag s)
def clearMask (s : R148ReachableRootMarkings.StateId) : ℕ :=
  Nat.ldiff (regionMask (context s) (fun _ => true)) (paintedMask s)

theorem trace_eq_mask (s : R148ReachableRootMarkings.StateId) : traceSet s=modelSet (paintedMask s) :=
  region_eq_model _ _

theorem model_diff (m n : ℕ) : modelSet m \ modelSet n=modelSet (Nat.ldiff m n) := by
  ext x
  change ((GridBox (atom x) ∧ m.testBit (cellCode (atom x))=true) ∧
    ¬(GridBox (atom x) ∧ n.testBit (cellCode (atom x))=true)) ↔
    GridBox (atom x) ∧ (Nat.ldiff m n).testBit (cellCode (atom x))=true
  rw [Nat.testBit_ldiff]
  by_cases hb : GridBox (atom x) <;> cases hm : m.testBit (cellCode (atom x)) <;>
    cases hn : n.testBit (cellCode (atom x)) <;> simp [hb,hm,hn]

theorem remaining_eq_mask (s : R148ReachableRootMarkings.StateId) : remainingSet s=modelSet (clearMask s) := by
  rw [remainingSet,wholeBoundary,region_eq_model,trace_eq_mask,model_diff]
  rfl

end RauzyN4.R148MarkedTraceRegions

