import LiuLiuMath.CRC.SuspensionCech

/-!
# Arbitrary cover presentations of the Čech group

Every class is represented on an ordinary open cover. Two representatives
give the same class exactly when their difference is a vertex coboundary
after pullback to a common open refinement. The common cover may always be
taken indexed by the underlying points. Sufficiency allows any index type.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension.Cech
open Set

variable {X : Type*} [TopologicalSpace X] {ι κ τ : Type*}

/-- An ordinary indexed open cover, without selected centres. -/
structure Family (X : Type*) [TopologicalSpace X] (ι : Type*) where
  sets : ι → Set X
  isOpen : ∀ i, IsOpen (sets i)
  cover : ∀ x, ∃ i, x ∈ sets i

def Cover.family (U : Cover X) : Family X X :=
  ⟨U.sets,U.isOpen,fun x => ⟨x,U.mem x⟩⟩

def Family.index (U : Family X ι) (x : X) := (U.cover x).choose

def Family.center (U : Family X ι) : Cover X :=
  ⟨fun x => U.sets (U.index x),fun _ => U.isOpen _,fun x => (U.cover x).choose_spec⟩

variable {U : Family X ι} {V : Family X κ} {a : ι → ι → ℚ} {b : κ → κ → ℚ}

def nerveClass (U : Family X ι) {a : ι → ι → ℚ} (ha : Triangle U.sets a) : H X :=
  (boundaries X).mkQ (pull ha U.center U.index (fun _ => Subset.rfl))

/-- Refinement maps and a 0-cochain identifying the two pulled back cocycles. -/
def AgreeOn (U : Family X ι) (a : ι → ι → ℚ) (V : Family X κ) (b : κ → κ → ℚ)
    (W : Family X τ) : Prop :=
  ∃ (s : τ → ι) (t : τ → κ) (d : τ → ℚ),
    (∀ i, W.sets i ⊆ U.sets (s i)) ∧ (∀ i, W.sets i ⊆ V.sets (t i)) ∧
    ∀ i j p, p ∈ W.sets i → p ∈ W.sets j →
      a (s i) (s j) - b (t i) (t j) = d i - d j

theorem nerve_eq_of_refinement (ha : Triangle U.sets a) (hb : Triangle V.sets b)
    (W : Family X τ) (h : AgreeOn U a V b W) :
    nerveClass U ha = nerveClass V hb := by
  obtain ⟨s,t,d,hs,ht,hd⟩ := h
  let s' := s ∘ W.index
  let t' := t ∘ W.index
  have hs' : ∀ i, W.center.sets i ⊆ U.sets (s' i) := fun i => hs (W.index i)
  have ht' : ∀ i, W.center.sets i ⊆ V.sets (t' i) := fun i => ht (W.index i)
  refine (refinement_independent ha U.center W.center U.index s' (fun _ => Subset.rfl) hs').trans
    (Eq.trans ?_ (refinement_independent hb W.center V.center t' V.index ht'
      (fun _ => Subset.rfl)))
  exact (class_eq _ _).mpr ⟨W.center,d ∘ W.index,
    fun i j p hi hj => hd (W.index i) (W.index j) p hi hj⟩

theorem nerve_eq_iff (ha : Triangle U.sets a) (hb : Triangle V.sets b) :
    nerveClass U ha = nerveClass V hb ↔ ∃ W : Cover X, AgreeOn U a V b W.family := by
  constructor
  · intro h
    obtain ⟨W,d,hd⟩ := (class_eq _ _).mp h
    exact ⟨W.meet (U.center.meet V.center), U.index,V.index,d,
      fun _ _ hp => hp.2.1,fun _ _ hp => hp.2.2,fun i j p hi hj => hd i j p hi.1 hj.1⟩
  · rintro ⟨W,h⟩
    exact nerve_eq_of_refinement ha hb W.family h

theorem nerve_surjective (x : H X) :
    ∃ (U : Cover X) (a : X → X → ℚ) (ha : Triangle U.sets a), nerveClass U.family ha = x := by
  obtain ⟨c,rfl⟩ := (boundaries X).mkQ_surjective x
  obtain ⟨U,ha⟩ := c.property
  refine ⟨U,c.val,ha,?_⟩
  exact refinement_independent ha U.family.center U U.family.index id
    (fun _ => Subset.rfl) (fun _ => Subset.rfl)

theorem nerve_add {a' : ι → ι → ℚ} (ha : Triangle U.sets a) (ha' : Triangle U.sets a')
    (hs : Triangle U.sets (a + a')) :
    nerveClass U hs = nerveClass U ha + nerveClass U ha' := by
  unfold nerveClass
  rw [← map_add]
  rfl

theorem nerve_smul (q : ℚ) (ha : Triangle U.sets a) (hs : Triangle U.sets (q • a)) :
    nerveClass U hs = q • nerveClass U ha := by
  unfold nerveClass
  rw [← map_smul]
  rfl

end LiuLiuMath.CRC.Suspension.Cech
