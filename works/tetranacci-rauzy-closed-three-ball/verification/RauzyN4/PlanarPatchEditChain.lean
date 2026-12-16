import RauzyN4.PlanarRectangleWhereEnds
import RauzyN4.PlanarGlobalGridForest
import Mathlib.Data.Fintype.Sum

/-! Finite census and composition of actual target edits. -/
noncomputable section
open Set
namespace RauzyN4.PlanarPatchEditChain
open PlanarMesh PlanarTargetRectangleStep
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option autoImplicit false

def census {X Y : Type} [Finite X] (f : X → Y) : Multiset Y :=
  (@Finset.univ X (Fintype.ofFinite X)).val.map f

theorem census_eq {X Y : Type} [Fintype X] (f : X → Y) :
    census f=(Finset.univ : Finset X).val.map f := by
  have e : @Finset.univ X (Fintype.ofFinite X)=(Finset.univ : Finset X) := by ext; simp
  exact congrArg (fun s : Finset X => s.val.map f) e

theorem census_mem {X Y : Type} [Finite X] (f : X → Y) (y : Y) :
    y ∈ census f ↔ ∃ x, f x=y := by
  classical
  letI := Fintype.ofFinite X
  rw [census_eq,Multiset.mem_map]
  simp

private theorem reindex {X Y Z : Type} [Finite X] [Finite Y] (e : X ≃ Y)
    (f : X → Z) (g : Y → Z) (hf : ∀x, f x=g (e x)) : census f=census g := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  have eq : f=g∘e := funext hf
  rw [census_eq,census_eq,eq,← Multiset.map_map,Multiset.map_univ_val_equiv]

private theorem split_sum {X Y Z : Type} [Finite X] [Finite Y] (f : X → Z) (g : Y → Z) :
    census (Sum.elim f g)=census f+census g := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  rw [census_eq,census_eq,census_eq]
  change ((Finset.univ.val.map (Sum.inl : X→X⊕Y) + Finset.univ.val.map (Sum.inr : Y→X⊕Y)).map
    (Sum.elim f g))=_
  simp [Multiset.map_add,Multiset.map_map,Function.comp_def]

private def delete_index {X : Type} (a : X) : X ≃ ({x : X // x≠a} ⊕ Unit) := by
  classical
  exact { toFun := fun x => if h : x=a then .inr () else .inl ⟨x,h⟩
          invFun := Sum.elim Subtype.val (fun _ => a)
          left_inv := by intro x; by_cases h : x=a <;> simp [h]
          right_inv := by
            rintro (x|⟨⟩)
            · simp [x.property]
            · simp }

private theorem remove {X Y : Type} [Finite X] (a : X) (f : X → Y) :
    census f=census (fun x : {x : X // x≠a} => f x.val)+{f a} := by
  classical
  let left (x : {x : X // x≠a}) := f x.val
  let right (_ : Unit) := f a
  have h := reindex (delete_index a) f (Sum.elim left right) (by
    intro x
    by_cases e : x=a <;> simp [delete_index,left,right,e])
  rw [h,split_sum]
  simp [census_eq,right,left]

def disks (T : MeshPatch E) : Multiset (Set E) := @census _ _ T.fC T.X.disk

theorem disk_mem (T : MeshPatch E) (A : Set E) : A∈disks T ↔ ∃c,T.X.disk c=A :=
  @census_mem _ _ T.fC _ _

/-- Multiplicity is preserved on every unaffected disk label, including
other disks on the same physical shared side. -/
theorem next_disks {T : MeshPatch E} {c : T.C} {U V P : Set E} (s : Step T c U V P) :
    disks s.next + {T.X.disk c} = disks T + {U} + {V} := by
  classical
  letI := T.fC
  letI := s.next.fC
  let other (x : {x : T.C // x≠c}) := T.X.disk x.val
  let halves : Bool → Set E := fun b => if b then V else U
  have en : disks s.next = census (Sum.elim other halves) := by
    apply reindex s.index
    intro x
    rw [s.disks]
    cases s.index x with
    | inl u => rfl
    | inr b => cases b <;> rfl
  have eo : disks T = census other + {T.X.disk c} := remove c T.X.disk
  have two : census halves = {U}+{V} := by
    rw [census_eq]
    change ((Finset.univ : Finset Bool).val.map halves)=_
    have all : (Finset.univ : Finset Bool)={false,true} := by decide
    simp [all,halves,Multiset.add_comm]
  rw [en,eo,split_sum,two]
  ac_rfl

/-- A finite sequence contains actual present-stage cuts and the inherited
port, graph, label and carrier identities. -/
inductive Chain : MeshPatch E → ℕ → MeshPatch E → Prop
  | done (T) : Chain T 0 T
  | step {T N R : MeshPatch E} {n} (b : TargetCut T) (car : N.carrier=T.carrier)
      (graph : N.graph=T.graph∪b.curve '' Icc 0 1) (ports : N.ports=T.ports∪{b.curve 0,b.curve 1})
      (keys : ∀B,FromCells T B→FromCells N B) (tail : Chain N n R) : Chain T (n+1) R

private structure View (T R : MeshPatch E) (n : ℕ) where
  stage : ℕ → MeshPatch E
  first : stage 0=T
  last : stage n=R
  carrier : ∀k,(stage k).carrier=T.carrier
  inherited : ∀k B,FromCells T B→FromCells (stage k) B
  cut : ∀k,k<n→TargetCut (stage k)
  graph : ∀k (hk : k<n),(stage (k+1)).graph=(stage k).graph ∪ (cut k hk).curve '' Icc 0 1
  ports : ∀k (hk : k<n),(stage (k+1)).ports=(stage k).ports ∪ {(cut k hk).curve 0,(cut k hk).curve 1}

private theorem view {T R : MeshPatch E} {n} (C : Chain T n R) : Nonempty (View T R n) := by
  induction C with
  | done T =>
    exact ⟨⟨fun _ => T,rfl,rfl,fun _ => rfl,fun _ _ h => h,fun k hk => (Nat.not_lt_zero k hk).elim,
      fun k hk => (Nat.not_lt_zero k hk).elim,fun k hk => (Nat.not_lt_zero k hk).elim⟩⟩
  | @step T N R n b car graph ports keys tail ih =>
    obtain ⟨W⟩ := ih
    let path : ℕ→MeshPatch E | 0=>T | k+1=>W.stage k
    let next : ∀k,k<n+1→TargetCut (path k) := fun k h => by
      cases k with | zero => exact b | succ k => exact W.cut k (by omega)
    refine ⟨⟨path,rfl,W.last,?_,?_,next,?_,?_⟩⟩
    · intro k; cases k with | zero => rfl | succ k => exact (W.carrier k).trans car
    · intro k B h; cases k with | zero => exact h | succ k => exact W.inherited k B (keys B h)
    · intro k hk
      cases k with
      | zero => change (W.stage 0).graph=_; rw [W.first]; exact graph
      | succ k => exact W.graph k (by omega)
    · intro k hk
      cases k with
      | zero => change (W.stage 0).ports=_; rw [W.first]; exact ports
      | succ k => exact W.ports k (by omega)

theorem plan {T R : MeshPatch E} {n} (C : Chain T n R) (A : SurfaceLevels E)
    (ca : T.carrier=A.carrier) (labels : Set (Set E)) (old : ∀B∈labels,FromCells T B) :
    ∃ P : CutPlan A, P.steps=n ∧ P.stage 0=T ∧ P.stage n=R ∧ P.labels=labels := by
  obtain ⟨W⟩ := view C
  exact ⟨
    { steps := n
      stage := W.stage
      cut := W.cut
      carrier := fun k => (W.carrier k).trans ca
      labels := labels
      old := fun k _ B h => W.inherited k B (old B h)
      nextGraph := fun k h => (W.graph k h).subset
      nextPorts := fun k h => (W.ports k h).subset },
    rfl,W.first,W.last,rfl⟩

end RauzyN4.PlanarPatchEditChain
