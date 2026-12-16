import RauzyN4.BingCubicalCornerFans
import RauzyN4.R148CubicalCellSemantics

/-! A signed coordinate sweep is a PL chart on an entire monotone cubical
polygonal chain. Inner cubical vertices are ordinary interior points of the arc. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148MonotoneEdgeChart
open R148SteppedSurfaceProjection R148CubicalCellSemantics BingActualCubicalCells BingCubicalCornerFans
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

abbrev Vect := Fin 4 → ℝ

def between (a b : Vect) (t : ℝ) : Vect := (1-t) • a + t • b

@[simp] theorem between_zero (a b : Vect) : between a b 0 = a := by simp [between]
@[simp] theorem between_one (a b : Vect) : between a b 1 = b := by simp [between]

def chain (v : ℕ → Vect) (n : ℕ) : Set Vect :=
  {x | ∃ i < n, ∃ t ∈ Icc (0:ℝ) 1, x = between (v i) (v (i+1)) t}

def signedDot (s a : Z4) : ℤ := ∑ k : Fin 4, s k * a k

def sweep (s : Z4) : Vect →ₗ[ℝ] ℝ where
  toFun x := ∑ k : Fin 4, (s k : ℝ) * x k
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    change (∑ k : Fin 4, (s k : ℝ) * (r * x k)) = r * ∑ k : Fin 4, (s k : ℝ)*x k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring

theorem sweep_lattice (s a : Z4) : sweep s (latticeVec a) = (signedDot s a : ℝ) := by
  simp [sweep,signedDot,latticeVec]

private theorem split_interval (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : u ∈ Icc (0:ℝ) (n:ℝ)) :
    ∃ i < n, ∃ t ∈ Icc (0:ℝ) 1, (i:ℝ)+t = u := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (n:ℝ) ≤ u
    · refine ⟨n, Nat.lt_succ_self n, u-n, ⟨by linarith,?_⟩,by ring⟩
      have H := hu.2
      push_cast at H
      linarith
    · have hn' : 0 < n := by
        by_contra! hz
        have hh : n = 0 := by omega
        subst n
        exact h (by simpa using hu.1)
      obtain ⟨i,hi,t,ht,he⟩ := ih hn' ⟨hu.1,(lt_of_not_ge h).le⟩
      exact ⟨i,Nat.lt_succ_of_lt hi,t,ht,he⟩

theorem sweep_bijOn (φ : Vect →ₗ[ℝ] ℝ) (v : ℕ → Vect) (n : ℕ) (hn : 0<n)
    (a : ℝ) (hs : ∀ i ≤ n, φ (v i) = a + (i:ℝ)) :
    BijOn φ (chain v n) (Icc a (a+(n:ℝ))) := by
  have height (i : ℕ) (hi : i<n) (t : ℝ) :
      φ (between (v i) (v (i+1)) t) = a+(i:ℝ)+t := by
    simp only [between,map_add,map_smul,hs i hi.le,hs (i+1) (by omega),
      Nat.cast_add,Nat.cast_one,smul_eq_mul]
    ring
  have ordered {i j : ℕ} {t u : ℝ} (ij : i<j) (ht : t ∈ Icc (0:ℝ) 1)
      (hu : u ∈ Icc (0:ℝ) 1) (h : a+(i:ℝ)+t = a+(j:ℝ)+u) :
      j=i+1 ∧ t=1 ∧ u=0 := by
    have realle : (j:ℝ) ≤ ((i+1:ℕ):ℝ) := by push_cast; linarith [ht.2,hu.1]
    have ile : j ≤ i+1 := by exact_mod_cast realle
    have je : j=i+1 := by omega
    subst j
    push_cast at h
    exact ⟨rfl,by linarith [ht.2,hu.1],by linarith [ht.2,hu.1]⟩
  constructor
  · rintro _ ⟨i,hi,t,ht,rfl⟩
    rw [height i hi]
    have hile : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
    constructor <;> linarith [ht.1,ht.2,Nat.cast_nonneg (α:=ℝ) i]
  constructor
  · rintro _ ⟨i,hi,t,ht,rfl⟩ _ ⟨j,hj,u,hu,rfl⟩ he
    rw [height i hi,height j hj] at he
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨rfl,rfl,rfl⟩ := ordered hij ht hu he
      simp
    · have tu : t=u := by linarith
      rw [tu]
    · obtain ⟨rfl,rfl,rfl⟩ := ordered hji hu ht he.symm
      simp
  · intro y hy
    obtain ⟨i,hi,t,ht,he⟩ := split_interval n hn (y-a) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact ⟨between (v i) (v (i+1)) t,⟨i,hi,t,ht,rfl⟩,by rw [height i hi]; linarith⟩

def axisStep (a b : Z4) : Prop := ∃ k : Fin 4,
  (b k = a k + 1 ∨ a k = b k + 1) ∧ ∀ j : Fin 4, j ≠ k → a j = b j
instance (a b : Z4) : Decidable (axisStep a b) := by unfold axisStep; infer_instance

private theorem increasing_cell (a b : Z4) (k : Fin 4) (hab : b k=a k+1)
    (hother : ∀ j : Fin 4, j ≠ k → a j=b j) (x : Vect) :
    x∈closedCell (a+b) ↔ ∃ t ∈ Icc (0:ℝ) 1, x = between (latticeVec a) (latticeVec b) t := by
  have low : (a k+b k)/2=a k := by omega
  have high : (a k+b k+1)/2=b k := by omega
  have bounds {j : Fin 4} (hj : j ≠ k) : (a j+b j)/2=a j ∧ (a j+b j+1)/2=a j := by
    have h := hother j hj
    constructor <;> omega
  have hr : (b k:ℝ)=(a k:ℝ)+1 := by exact_mod_cast hab
  have eval (t : ℝ) (j : Fin 4) : between (latticeVec a) (latticeVec b) t j =
      (1-t)*(a j:ℝ)+t*(b j:ℝ) := rfl
  constructor
  · intro hx
    have hk := hx k
    change (((a k+b k)/2:ℤ):ℝ) ≤ x k ∧ x k ≤ (((a k+b k+1)/2:ℤ):ℝ) at hk
    rw [low,high] at hk
    refine ⟨x k-(a k:ℝ),⟨by linarith [hk.1],by linarith [hk.2]⟩,?_⟩
    ext j
    rw [eval]
    by_cases hj : j=k
    · subst j
      rw [hr]
      ring
    · have h := hx j
      change (((a j+b j)/2:ℤ):ℝ) ≤ x j ∧ x j ≤ (((a j+b j+1)/2:ℤ):ℝ) at h
      rw [(bounds hj).1,(bounds hj).2] at h
      rw [←hother j hj]
      nlinarith [h.1,h.2]
  · rintro ⟨t,ht,rfl⟩ j
    change (((a j+b j)/2:ℤ):ℝ) ≤ _ ∧ _ ≤ (((a j+b j+1)/2:ℤ):ℝ)
    simp only [eval]
    by_cases hj : j=k
    · subst j
      rw [low,high,hr]
      constructor <;> nlinarith [ht.1,ht.2]
    · rw [(bounds hj).1,(bounds hj).2,←hother j hj]
      constructor <;> nlinarith

theorem unit_cell (a b : Z4) (h : axisStep a b) (x : Vect) :
    x ∈ closedCell (a+b) ↔ ∃ t ∈ Icc (0:ℝ) 1, x=between (latticeVec a) (latticeVec b) t := by
  obtain ⟨k,hk,ho⟩ := h
  rcases hk with hk|hk
  · exact increasing_cell a b k hk ho x
  · have flip (A B : Vect) (t : ℝ) : between A B t = between B A (1-t) := by
      ext j
      change (1-t)*A j+t*B j = (1-(1-t))*B j+(1-t)*A j
      ring
    rw [add_comm a b,increasing_cell b a k hk (fun j hj => (ho j hj).symm) x]
    constructor <;> rintro ⟨t,ht,he⟩ <;>
      exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,he.trans (flip _ _ _)⟩

def cellList (v : ℕ → Z4) (n : ℕ) : List Z4 := (List.range n).map fun i => v i+v (i+1)

def cellSet (v : ℕ → Z4) (n : ℕ) : Set Vect := ⋃ e ∈ cellList v n, closedCell e

theorem cellSet_eq_chain (v : ℕ → Z4) (n : ℕ) (hs : ∀i<n, axisStep (v i) (v (i+1))) :
    cellSet v n = chain (fun i => latticeVec (v i)) n := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,hm⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' := List.mem_range.mp hi
    obtain ⟨t,ht,hxt⟩ := (unit_cell _ _ (hs i hi') x).mp hm
    exact ⟨i,hi',t,ht,hxt⟩
  · rintro ⟨i,hi,t,ht,hx⟩
    exact mem_iUnion₂.mpr ⟨v i+v (i+1),List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,
      (unit_cell _ _ (hs i hi) x).mpr ⟨t,ht,hx⟩⟩

private theorem cellPoly (u : Z4) : IsPolyhedron (closedCell u) := by
  let a : Vect := fun k => ((u k/2:ℤ):ℝ)
  let b : Vect := fun k => (((u k+1)/2:ℤ):ℝ)
  have eqn : closedCell u=Icc a b := by
    ext x
    exact ⟨fun h => ⟨fun k => (h k).1,fun k => (h k).2⟩,fun h k => ⟨h.1 k,h.2 k⟩⟩
  rw [eqn]
  exact (box_isHPolytope (Fin 4) a b).isPolyhedron

private theorem cellSetPoly (v : ℕ → Z4) (n : ℕ) (hn : 0<n) : IsPolyhedron (cellSet v n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      simpa [cellSet,cellList] using cellPoly (v 0+v 1)
    · have hn' : 0<n := Nat.pos_of_ne_zero hz
      have eqn : cellSet v (n+1)=cellSet v n ∪ closedCell (v n+v (n+1)) := by
        ext x
        simp [cellSet,cellList,List.range_succ]
      rw [eqn]
      exact (ih hn').union (cellPoly _)

theorem signed_chain_chart (v : ℕ → Z4) (n : ℕ) (hn : 0<n) (s : Z4)
    (hs : ∀i<n, axisStep (v i) (v (i+1)))
    (hd : ∀i≤n, signedDot s (v i)=signedDot s (v 0)+(i:ℤ)) :
    IsPLHomeomorphOn (sweep s) (cellSet v n)
      (Icc (signedDot s (v 0):ℝ) ((signedDot s (v 0):ℝ)+(n:ℝ))) := by
  have hp := cellSetPoly v n hn
  have hg : IsPiecewiseAffineOn (sweep s) (univ : Set Vect) :=
    isPiecewiseAffineOn_of_affine (sweep s).toAffineMap isOpen_univ
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp (hg.mono_of_isPolyhedron hp (subset_univ _))
  rw [cellSet_eq_chain v n hs]
  apply sweep_bijOn _ _ n hn
  intro i hi
  rw [sweep_lattice]
  exact_mod_cast hd i hi

end RauzyN4.R148MonotoneEdgeChart
