import RauzyN4.R148MonotoneEdgeChart

/-! Integer predicates for complete intersections of lists of closed cubical
cells, and all three possible open-atom codes on one coordinate unit step. -/
noncomputable section
open Set
namespace RauzyN4.R148EdgeCellGeometry
open R148CubicalCellSemantics R148SteppedSurfaceProjection R148MonotoneEdgeChart
set_option autoImplicit false
set_option Elab.async false

def underCell (e a : Z4) : Prop := ∀ k : Fin 4,
  a k/2 ≤ e k/2 ∧ (e k+1)/2 ≤ (a k+1)/2

def disjointCell (a b : Z4) : Prop := ∃ k : Fin 4,
  (a k+1)/2 < b k/2 ∨ (b k+1)/2 < a k/2

def clippedUnder (a b e : Z4) : Prop := ∀ k : Fin 4,
  e k/2 ≤ max (a k/2) (b k/2) ∧ min ((a k+1)/2) ((b k+1)/2) ≤ (e k+1)/2

instance (e a : Z4) : Decidable (underCell e a) := by unfold underCell; infer_instance
instance (a b : Z4) : Decidable (disjointCell a b) := by unfold disjointCell; infer_instance
instance (a b e : Z4) : Decidable (clippedUnder a b e) := by unfold clippedUnder; infer_instance

theorem under_sound {e a d : Z4} (u : underCell e a) (h : subcell d e) : subcell d a := by
  intro k
  obtain ⟨u0,u1⟩ := u k
  obtain ⟨h0,h1⟩ := h k
  constructor <;> omega

theorem apart_sound {a b d : Z4} (u : disjointCell a b) (h : subcell d a) (g : subcell d b) : False := by
  obtain ⟨k,hk⟩ := u
  obtain ⟨h0,h1⟩ := h k
  obtain ⟨g0,g1⟩ := g k
  rcases hk with hk|hk <;> omega

theorem clipped_sound {a b e d : Z4} (u : clippedUnder a b e) (h : subcell d a) (g : subcell d b) :
    subcell d e := by
  intro k
  obtain ⟨u0,u1⟩ := u k
  obtain ⟨h0,h1⟩ := h k
  obtain ⟨g0,g1⟩ := g k
  constructor <;> omega

def unionCells (a : List Z4) : Set R4 := ⋃ z ∈ a, closedCell z

def coverCheck (a b e : List Z4) : Bool := a.all fun x => b.all fun y =>
  decide (disjointCell x y) || e.any fun z => decide (clippedUnder x y z)

def insideCheck (a e : List Z4) : Bool := e.all fun z => a.any fun x => decide (underCell z x)

theorem union_inter (a b e : List Z4) (hc : coverCheck a b e=true)
    (ha : insideCheck a e=true) (hb : insideCheck b e=true) :
    unionCells a ∩ unionCells b = unionCells e := by
  have part {x y : Bool} (h : (x||y)=true) : x=true ∨ y=true := by cases x <;> cases y <;> simp_all
  ext p
  constructor
  · rintro ⟨xa,xb⟩
    obtain ⟨x,hx,xp⟩ := mem_iUnion₂.mp xa
    obtain ⟨y,hy,yp⟩ := mem_iUnion₂.mp xb
    rcases part (List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy) with hd|hu
    · exact (apart_sound (of_decide_eq_true hd) ((mem_closedCell p x).mp xp) ((mem_closedCell p y).mp yp)).elim
    · obtain ⟨z,hz,zu⟩ := List.any_eq_true.mp hu
      exact mem_iUnion₂.mpr ⟨z,hz,(mem_closedCell p z).mpr
        (clipped_sound (of_decide_eq_true zu) ((mem_closedCell p x).mp xp) ((mem_closedCell p y).mp yp))⟩
  · intro pz
    obtain ⟨z,hz,zp⟩ := mem_iUnion₂.mp pz
    have get (l : List Z4) (hl : insideCheck l e=true) : p∈unionCells l := by
      obtain ⟨x,hx,zu⟩ := List.any_eq_true.mp (List.all_eq_true.mp hl z hz)
      exact mem_iUnion₂.mpr ⟨x,hx,(mem_closedCell p x).mpr
        (under_sound (of_decide_eq_true zu) ((mem_closedCell p z).mp zp))⟩
    exact ⟨get a ha,get b hb⟩

private theorem increasing_codes (a b d : Z4) (k : Fin 4) (hup : b k=a k+1)
    (ho : ∀j : Fin 4, j≠k → a j=b j) (hd : subcell d (a+b)) :
    d=a+a ∨ d=a+b ∨ d=b+b := by
  have fixed (j : Fin 4) (hj : j≠k) : d j=a j+a j := by
    obtain ⟨h0,h1⟩ := hd j
    change 2*((a j+b j)/2) ≤ d j at h0
    change d j ≤ 2*((a j+b j+1)/2) at h1
    have h:=ho j hj
    omega
  obtain ⟨h0,h1⟩ := hd k
  change 2*((a k+b k)/2) ≤ d k at h0
  change d k ≤ 2*((a k+b k+1)/2) at h1
  have cc : d k=a k+a k ∨ d k=a k+b k ∨ d k=b k+b k := by omega
  rcases cc with hh|hh|hh
  · left
    funext j
    by_cases hj : j=k
    · subst j; exact hh
    · exact fixed j hj
  · right; left
    funext j
    by_cases hj : j=k
    · subst j; exact hh
    · change d j=a j+b j
      rw [←ho j hj]
      exact fixed j hj
  · right; right
    funext j
    by_cases hj : j=k
    · subst j; exact hh
    · change d j=b j+b j
      rw [←ho j hj]
      exact fixed j hj

theorem unit_codes (a b d : Z4) (hu : axisStep a b) (hd : subcell d (a+b)) :
    d=a+a ∨ d=a+b ∨ d=b+b := by
  obtain ⟨k,hk,ho⟩ := hu
  rcases hk with hk|hk
  · exact increasing_codes a b d k hk ho hd
  · rw [add_comm a b] at hd
    rcases increasing_codes b a d k hk (fun j hj => (ho j hj).symm) hd with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (h.trans (add_comm b a)))
    · exact Or.inl h

theorem atom_lattice (a : Z4) : atom (latticeVec a)=a+a := by
  funext k
  change axisAtom (a k:ℝ) = a k+a k
  simp [axisAtom,two_mul]

theorem lattice_of_atom {x : R4} {a : Z4} (h : atom x=a+a) : x=latticeVec a := by
  funext k
  have eqn : axisAtom (x k) = a k+a k := congrFun h k
  have b := (axisAtom_bounds (a k) (a k) (x k)).mp ⟨by omega,by omega⟩
  exact le_antisymm b.2 b.1

end RauzyN4.R148EdgeCellGeometry
