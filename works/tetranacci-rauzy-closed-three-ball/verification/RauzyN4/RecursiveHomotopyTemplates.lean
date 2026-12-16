import RauzyN4.RecursiveFillingCarrier

/-! Finite homotopy templates with explicit one-child evaluation rules.
Each point is either fixed in its original carrier or comes from precisely
one strictly deeper original child. Sequential and horizontal composition
preserve this rule, even with reversed boundary orientations. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.RecursiveFill
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : BoundaryData S)

structure Carriers (S : Type*) where
  K : S → Set R4
  compact : ∀ s,IsCompact (K s)
  nonempty : ∀ s,(K s).Nonempty
  plane : ∀ s,K s ⊆ stablePlane
  child : S → S → Z4 → Prop
  child_subset : ∀ s t l,child s t l → branchAffine l '' K t ⊆ K s

variable (C : Carriers S)

def Rule (s : S) (f : Space D → R4) : Prop :=
  (∃ v ∈ C.K s,∀ F,f F=v) ∨
  ∃ t l y,C.child s t l ∧ ∀ F,f F=branchAffine l (F.val t y)

theorem Rule.congr {s : S} {f g : Space D → R4} (h : Rule D C s f) (he : ∀ F,g F=f F) : Rule D C s g := by
  rcases h with ⟨v,hv,hf⟩|⟨t,l,y,ht,hf⟩
  · exact Or.inl ⟨v,hv,fun F => (he F).trans (hf F)⟩
  · exact Or.inr ⟨t,l,y,ht,fun F => (he F).trans (hf F)⟩

structure Template (s : S) {a b : R4} (p q : Path a b) where
  run : Space D → p.Homotopy q
  rule : ∀ x : Square,Rule D C s (fun F => run F x)

variable {D C}

def Template.constant {s : S} {a b : R4} {p q : Path a b} (H : p.Homotopy q)
    (hH : ∀ x,H x ∈ C.K s) : Template D C s p q :=
  ⟨fun _ => H,fun x => Or.inl ⟨H x,hH x,fun _ => rfl⟩⟩

def Template.child (s t : S) (l : Z4) (hl : C.child s t l) :
    Template D C s ((D.loop t).map (continuous_branchAffine l))
      (Path.refl (branchAffine l (D.base t))) where
  run F := ((asHomotopy D F t).map ⟨branchAffine l,continuous_branchAffine l⟩).cast rfl (by ext u; rfl)
  rule x := Or.inr ⟨t,l,x,hl,fun _ => rfl⟩

def Template.cast {s : S} {a b : R4} {p q p' q' : Path a b} (T : Template D C s p q)
    (hp : p=p') (hq : q=q') : Template D C s p' q' :=
  ⟨fun F => (T.run F).cast hp hq,fun x => T.rule x⟩

def Template.pathCast {s : S} {a b a' b' : R4} {p q : Path a b} (T : Template D C s p q)
    (ha : a'=a) (hb : b'=b) : Template D C s (p.cast ha hb) (q.cast ha hb) :=
  ⟨fun F => (T.run F).pathCast ha hb,fun x => T.rule x⟩

def Template.reverse {s : S} {a b : R4} {p q : Path a b} (T : Template D C s p q) :
    Template D C s p.symm q.symm where
  run F := (T.run F).symm₂
  rule x := (T.rule (x.1,unitInterval.symm x.2)).congr D C
    (fun F => Path.Homotopy.symm₂_apply (T.run F) x)

def Template.trans {s : S} {a b : R4} {p q r : Path a b}
    (T : Template D C s p q) (U : Template D C s q r) : Template D C s p r where
  run F := (T.run F).trans (U.run F)
  rule x := by
    by_cases hx : (x.1:ℝ) ≤ 1/2
    · let y : Square := (⟨2*(x.1:ℝ),by constructor <;> linarith [x.1.property.1]⟩,x.2)
      exact (T.rule y).congr D C (fun F => by rw [Path.Homotopy.trans_apply,dif_pos hx])
    · let y : Square := (⟨2*(x.1:ℝ)-1,by constructor <;> linarith [x.1.property.2]⟩,x.2)
      exact (U.rule y).congr D C (fun F => by rw [Path.Homotopy.trans_apply,dif_neg hx])

def Template.hcomp {s : S} {a b c : R4} {p q : Path a b} {r u : Path b c}
    (T : Template D C s p q) (U : Template D C s r u) : Template D C s (p.trans r) (q.trans u) where
  run F := (T.run F).hcomp (U.run F)
  rule x := by
    by_cases hx : (x.2:ℝ) ≤ 1/2
    · let y : Square := (x.1,⟨2*(x.2:ℝ),by constructor <;> linarith [x.2.property.1]⟩)
      apply (T.rule y).congr D C
      intro F
      rw [Path.Homotopy.hcomp_apply,dif_pos hx]
      rfl
    · let y : Square := (x.1,⟨2*(x.2:ℝ)-1,by constructor <;> linarith [x.2.property.2]⟩)
      apply (U.rule y).congr D C
      intro F
      rw [Path.Homotopy.hcomp_apply,dif_neg hx]
      rfl

variable (D C)

/-- No initial target-carrier filling is required. The sole input is the
finite one-child template with exact prescribed square boundary. -/
def templateOperator (T : ∀ s,Template D C s (D.loop s) (Path.refl (D.base s))) : Operator D where
  apply F := ⟨fun s => (T s).run F |>.toHomotopy.toContinuousMap,by
    constructor
    · intro s t
      exact ⟨((T s).run F).apply_zero t,((T s).run F).apply_one t,
        ((T s).run F).source t,((T s).run F).target t⟩
    · intro s x
      rcases (T s).rule x with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
      · change (T s).run F x ∈ stablePlane
        have hf : (T s).run F x=v := he F
        rw [hf]
        exact C.plane s hv
      · change (T s).run F x ∈ stablePlane
        have hf : (T s).run F x=branchAffine l (F.val t y) := he F
        rw [hf]
        change total (proj l+H (F.val t y))=0
        rw [total_add]
        have hproj : total (proj l)=0 := total_P _
        have hh : total (H (F.val t y))=0 := H_mem_plane _
        rw [hproj,hh,add_zero]⟩
  difference F G s x := by
    rcases (T s).rule x with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
    · left
      change (T s).run F x-(T s).run G x=0
      have hf : (T s).run F x=v := he F
      have hg : (T s).run G x=v := he G
      rw [hf,hg,sub_self]
    · right
      refine ⟨t,y,?_⟩
      change (T s).run F x-(T s).run G x=_
      have hf : (T s).run F x=branchAffine l (F.val t y) := he F
      have hg : (T s).run G x=branchAffine l (G.val t y) := he G
      rw [hf,hg,branchAffine_difference]

def templateCarriers (T : ∀ s,Template D C s (D.loop s) (Path.refl (D.base s))) :
    CarrierSystem D (templateOperator D C T) where
  K := C.K
  compact := C.compact
  nonempty := C.nonempty
  plane := C.plane
  child := C.child
  child_subset := C.child_subset
  form F s x := by
    rcases (T s).rule x with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
    · left
      change (T s).run F x ∈ C.K s
      have hf : (T s).run F x=v := he F
      rwa [hf]
    · exact Or.inr ⟨t,l,y,hl,he F⟩

theorem fill_from_finite_templates (T : ∀ s,Template D C s (D.loop s) (Path.refl (D.base s))) :
    ∀ s,∃ H : (D.loop s).Homotopy (Path.refl (D.base s)),∀ x : Square,H x ∈ C.K s :=
  exists_original_contraction D (templateOperator D C T) (templateCarriers D C T)

end RauzyN4.RecursiveFill
