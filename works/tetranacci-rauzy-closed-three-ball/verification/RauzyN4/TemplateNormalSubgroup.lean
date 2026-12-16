import RauzyN4.RecursiveHomotopyTemplates
import RauzyN4.PathWordGroups
import RauzyN4.RelatorElimination

/-! Classes admitting finite one-child templates form a NORMAL subgroup.
Membership means a finite hole-bearing recipe, not an already existing
carrier-valued contraction. This avoids circularly assuming child fillings. -/
noncomputable section
open Set
namespace RauzyN4.RecursiveFill
open PathWords
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : BoundaryData S) (C : Carriers S)
variable (s : S) (x : C.K s)

def valMap : C(C.K s,R4) := ⟨Subtype.val,continuous_subtype_val⟩

def HasTemplate (p : Path x x) : Prop :=
  Nonempty (Template D C s (p.map continuous_subtype_val) (Path.refl x.val))

variable {D C s x}

def fixedTemplate {a b : C.K s} {p q : Path a b} (H : p.Homotopy q) :
    Template D C s (p.map continuous_subtype_val) (q.map continuous_subtype_val) :=
  Template.constant (H.map (valMap C s)) (fun y => (H y).property)

def reflTemplate {a b : C.K s} (p : Path a b) :
    Template D C s (p.map continuous_subtype_val) (p.map continuous_subtype_val) :=
  fixedTemplate (Path.Homotopy.refl p)

theorem HasTemplate.of_homotopic {p q : Path x x} (h : p.Homotopic q) (hq : HasTemplate D C s x q) :
    HasTemplate D C s x p := by
  obtain ⟨H⟩ := h
  obtain ⟨T⟩ := hq
  exact ⟨(fixedTemplate H).trans T⟩

theorem HasTemplate.refl : HasTemplate D C s x (Path.refl x) := by
  exact ⟨(reflTemplate (D:=D) (Path.refl x)).cast rfl (by ext t; rfl)⟩

theorem HasTemplate.mul {p q : Path x x} (hp : HasTemplate D C s x p) (hq : HasTemplate D C s x q) :
    HasTemplate D C s x (p.trans q) := by
  obtain ⟨T⟩ := hp
  obtain ⟨U⟩ := hq
  refine ⟨(T.hcomp U).cast (Path.map_trans p q continuous_subtype_val).symm ?_⟩
  ext t
  simp [Path.trans_apply]

theorem HasTemplate.inv {p : Path x x} (hp : HasTemplate D C s x p) : HasTemplate D C s x p.symm := by
  obtain ⟨T⟩ := hp
  exact ⟨T.reverse.cast (Path.map_symm p continuous_subtype_val) (by ext t; rfl)⟩

theorem HasTemplate.conjugate {p : Path x x} (hp : HasTemplate D C s x p) (q : Path x x) :
    HasTemplate D C s x ((q.trans p).trans q.symm) := by
  obtain ⟨T⟩ := hp
  let U := ((reflTemplate (D:=D) q).hcomp T).hcomp (reflTemplate (D:=D) q.symm)
  have hnull : ((q.trans (Path.refl x)).trans q.symm).Homotopic (Path.refl x) :=
    ((Path.Homotopic.trans_refl q).hcomp (Path.Homotopic.refl q.symm)).trans (Path.Homotopic.trans_symm q)
  obtain ⟨H⟩ := hnull
  have U' : Template D C s (((q.trans p).trans q.symm).map continuous_subtype_val)
      (((q.trans (Path.refl x)).trans q.symm).map continuous_subtype_val) := by
    have hr : (Path.refl x).map continuous_subtype_val=Path.refl x.val := by ext t; rfl
    simpa only [Path.map_trans,hr] using U
  exact ⟨(U'.trans (fixedTemplate H)).cast rfl (by ext t; rfl)⟩

theorem loopClass_representative {Y : Type*} [TopologicalSpace Y] {y : Y} (g : LoopClass y) :
    ∃ p : Path y y,classOf p=g := by
  rcases g with ⟨g⟩
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => exact ⟨p,rfl⟩

variable (D C s x)

def templateSubgroup : Subgroup (LoopClass x) where
  carrier g := ∃ p : Path x x,classOf p=g ∧ HasTemplate D C s x p
  one_mem' := ⟨Path.refl x,rfl,HasTemplate.refl⟩
  mul_mem' := by
    rintro g h ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
    exact ⟨p.trans q,rfl,hp.mul hq⟩
  inv_mem' := by
    rintro g ⟨p,rfl,hp⟩
    exact ⟨p.symm,rfl,hp.inv⟩

instance templateSubgroup_normal : (templateSubgroup D C s x).Normal where
  conj_mem := by
    rintro g ⟨p,rfl,hp⟩ h
    obtain ⟨q,rfl⟩ := loopClass_representative h
    exact ⟨(q.trans p).trans q.symm,rfl,hp.conjugate q⟩

theorem class_mem_template_iff (p : Path x x) :
    classOf p ∈ templateSubgroup D C s x ↔ HasTemplate D C s x p := by
  constructor
  · rintro ⟨q,hq,hqt⟩
    exact HasTemplate.of_homotopic (classOf_eq_iff.mp hq.symm) hqt
  · intro hp
    exact ⟨p,rfl,hp⟩

/-- Map evaluation preserves the exact noncommutative written order. -/
theorem relator_eval_map {G H : Type*} [Group G] [Group H] (f : G →* H) (v : ℕ → G) (w : Relator.Word) :
    Relator.eval (fun n => f (v n)) w=f (Relator.eval v w) := by
  have h : FreeGroup.lift (fun n => f (v n))=(f.comp (FreeGroup.lift v)) := by
    apply MonoidHom.ext
    intro a
    exact (FreeGroup.lift_unique (f.comp (FreeGroup.lift v)) (fun n => by simp)).symm
  change (FreeGroup.lift (fun n => f (v n))) (FreeGroup.mk w)=_
  rw [h]
  rfl

/-- The original child relations need finite one-child templates, NOT actual
nullhomotopies. The verified noncommutative checker then constructs a finite
template for every target word. Infinite descent is handled only afterwards. -/
theorem checked_templates (v : ℕ → LoopClass x) (rels targets : List Relator.Word)
    (steps : List Relator.Step) (hc : Relator.check rels targets steps=true)
    (hr : ∀ w ∈ rels,Relator.eval v w ∈ templateSubgroup D C s x) :
    ∀ w ∈ targets,Relator.eval v w ∈ templateSubgroup D C s x := by
  let N := templateSubgroup D C s x
  let f := QuotientGroup.mk' N
  have hrel : ∀ w ∈ rels,Relator.eval (fun n => f (v n)) w=1 := by
    intro w hw
    rw [relator_eval_map]
    exact (QuotientGroup.eq_one_iff _).mpr (hr w hw)
  intro w hw
  have h := Relator.check_sound (fun n => f (v n)) rels targets steps hc hrel w hw
  rw [relator_eval_map] at h
  exact (QuotientGroup.eq_one_iff _).mp h

end RauzyN4.RecursiveFill
