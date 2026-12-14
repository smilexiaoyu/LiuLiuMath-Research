import LiuLiuMath.CRC.SuspensionH1

/-!
# Rational Čech cohomology in degree one via nerves of open covers

Use neighbourhood covers indexed by their centres. These are cofinal among
all open covers. A cochain is extended arbitrarily on nonedges. A cocycle
satisfies the triangle identity on some such nerve. It is a boundary if it
becomes a vertex difference on some refinement. Pointwise intersections
supply common refinements. The refinement lemmas below handle reindexing.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension.Cech
open Set
variable (X : Type*) [TopologicalSpace X]

structure Cover where
  sets : X → Set X
  isOpen : ∀ i, IsOpen (sets i)
  mem : ∀ i, i ∈ sets i

variable {X}

def Cover.meet (U V : Cover X) : Cover X :=
  ⟨fun i => U.sets i ∩ V.sets i, fun i => (U.isOpen i).inter (V.isOpen i),
    fun i => ⟨U.mem i,V.mem i⟩⟩

def full (X : Type*) [TopologicalSpace X] : Cover X :=
  ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => trivial⟩

/-- A rational 1-cocycle on a nerve, with repeated vertices allowed. -/
def Triangle {ι : Type*} (U : ι → Set X) (a : ι → ι → ℚ) : Prop :=
  ∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → a i j + a j k = a i k

variable (X) in
def cycles : Submodule ℚ (X → X → ℚ) where
  carrier := {a | ∃ U : Cover X, Triangle U.sets a}
  zero_mem' := ⟨full X,fun _ _ _ _ _ _ _ => zero_add _⟩
  add_mem' := by
    rintro a b ⟨U,ha⟩ ⟨V,hb⟩
    refine ⟨U.meet V,fun i j k p hi hj hk => ?_⟩
    change a i j + b i j + (a j k + b j k) = a i k + b i k
    rw [add_add_add_comm, ha i j k p hi.1 hj.1 hk.1, hb i j k p hi.2 hj.2 hk.2]
  smul_mem' := by
    rintro q a ⟨U,ha⟩
    refine ⟨U, fun i j k p hi hj hk => ?_⟩
    change q • a i j + q • a j k = q • a i k
    rw [← smul_add,ha i j k p hi hj hk]

variable (X) in
def boundaries : Submodule ℚ (cycles X) where
  carrier := {a | ∃ (U : Cover X) (b : X → ℚ),
    ∀ i j p, p ∈ U.sets i → p ∈ U.sets j → a.val i j = b i - b j}
  zero_mem' := ⟨full X,fun _ => 0,fun _ _ _ _ _ => (sub_self _).symm⟩
  add_mem' := by
    rintro a b ⟨U,c,hc⟩ ⟨V,d,hd⟩
    refine ⟨U.meet V,fun i => c i + d i,fun i j p hi hj => ?_⟩
    change a.val i j + b.val i j = _
    rw [hc i j p hi.1 hj.1,hd i j p hi.2 hj.2,add_sub_add_comm]
  smul_mem' := by
    rintro q a ⟨U,c,hc⟩
    refine ⟨U,fun i => q • c i,fun i j p hi hj => ?_⟩
    change q • a.val i j = _
    rw [hc i j p hi hj,smul_sub]

abbrev H (X : Type*) [TopologicalSpace X] := cycles X ⧸ boundaries X

theorem class_eq (a b : cycles X) :
    (boundaries X).mkQ a = (boundaries X).mkQ b ↔
    ∃ (U : Cover X) (d : X → ℚ), ∀ i j p, p ∈ U.sets i → p ∈ U.sets j →
      a.val i j - b.val i j = d i - d j := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

variable {ι : Type*} {U : ι → Set X} {a : ι → ι → ℚ}

/-- Index each neighbourhood by a point it contains, starting from any cover. -/
theorem centered_refinement (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ (V : Cover X) (s : X → ι), ∀ x, V.sets x = U (s x) := by
  choose s hs using hc
  exact ⟨⟨fun x => U (s x),fun x => ho (s x),hs⟩,s,fun _ => rfl⟩

def pull (ha : Triangle U a) (V : Cover X) (s : X → ι)
    (hs : ∀ x, V.sets x ⊆ U (s x)) : cycles X :=
  ⟨fun i j => a (s i) (s j),V,fun i j k p hi hj hk =>
    ha _ _ _ p (hs i hi) (hs j hj) (hs k hk)⟩

/-- Pullback along any two refinement maps gives the same class. -/
theorem refinement_independent (ha : Triangle U a) (V W : Cover X) (s t : X → ι)
    (hs : ∀ x, V.sets x ⊆ U (s x)) (ht : ∀ x, W.sets x ⊆ U (t x)) :
    (boundaries X).mkQ (pull ha V s hs) = (boundaries X).mkQ (pull ha W t ht) := by
  refine (class_eq _ _).mpr ⟨V.meet W,fun i => a (s i) (t i),fun i j p hi hj => ?_⟩
  change a (s i) (s j) - a (t i) (t j) = a (s i) (t i) - a (s j) (t j)
  have h₁ := ha _ _ _ p (hs i hi.1) (hs j hj.1) (ht j hj.2)
  have h₂ := ha _ _ _ p (hs i hi.1) (ht i hi.2) (ht j hj.2)
  rw [sub_eq_sub_iff_add_eq_add, h₁, h₂]

end LiuLiuMath.CRC.Suspension.Cech
