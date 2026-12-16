import RauzyN4.PlanarOriginalGridPorts

/-! Every endpoint of every actual grid cut has a separate geometric address,
including endpoints on the common frontier of two consecutive columns. -/
noncomputable section
open Set
namespace RauzyN4.PlanarStaggeredCutFreshness
open PlanarMesh PlanarGridPorts
set_option autoImplicit false

def middle {m : ℕ} (k : Fin (m-1)) : Fin (m+1) := ⟨k.val+1,by have := k.isLt; omega⟩

def columnEnd {m : ℕ} (i : Fin m) (b : Bool) : Fin (m+1) := if b then i.succ else i.castSucc

def endpoint {m : ℕ} (G : SquareGrid m) : GridCuts m → Bool → ℝ × ℝ
  | .inl k,b => (G.columns.x (middle k),portParam b)
  | .inr (i,j),b => (G.columns.x (columnEnd i b),(G.rows i).x (middle j))

private theorem axis_inside {m : ℕ} (A : AxisGrid m) (k : Fin (m-1)) :
    A.x (middle k) ∈ Ioo (0:ℝ) 1 := by
  rw [←A.first,←A.last]
  constructor <;> apply A.strict
  · change 0 < k.val+1
    omega
  · change k.val+1 < m
    have := k.isLt
    omega

private theorem axis_bounds {m : ℕ} (A : AxisGrid m) (k : Fin (m+1)) : A.x k ∈ Icc (0:ℝ) 1 := by
  rw [←A.first,←A.last]
  exact ⟨A.strict.monotone (Fin.zero_le k),A.strict.monotone (Fin.le_last k)⟩

private theorem ends (b : Bool) : portParam b ∈ ({0,1} : Set ℝ) := by cases b <;> simp [portParam]
private theorem interior_not_end {x : ℝ} (h : x ∈ Ioo 0 1) : x ∉ ({0,1} : Set ℝ) := by
  rintro (e|e)
  · exact h.1.ne' e
  · exact h.2.ne (mem_singleton_iff.mp e)

theorem endpoint_square {m : ℕ} (G : SquareGrid m) (k : GridCuts m) (b : Bool) :
    endpoint G k b ∈ squareDomain := by
  rcases k with k|⟨i,j⟩
  · exact ⟨axis_bounds _ _,by cases b <;> norm_num [endpoint,portParam]⟩
  · exact ⟨axis_bounds _ _,axis_bounds _ _⟩

theorem endpoint_node {m : ℕ} (hm : 0 < m) (G : SquareGrid m) (k : GridCuts m) (b : Bool) :
    endpoint G k b ∈ nodes G \ corners := by
  rcases k with k|⟨i,j⟩
  · let i : Fin m := ⟨0,hm⟩
    constructor
    · cases b
      · exact ⟨i,middle k,0,Prod.ext rfl (G.rows i).first.symm⟩
      · exact ⟨i,middle k,Fin.last m,Prod.ext rfl (G.rows i).last.symm⟩
    · intro h
      exact interior_not_end (axis_inside G.columns k) h.1
  · exact ⟨⟨i,columnEnd i b,middle j,rfl⟩,fun h => interior_not_end (axis_inside (G.rows i) j) h.2⟩

private theorem bool_param_inj : Function.Injective portParam := by
  intro a b h
  cases a <;> cases b <;> simp_all [portParam]

private theorem bool_column_inj {m : ℕ} (i : Fin m) : Function.Injective (columnEnd i) := by
  intro a b h
  cases a <;> cases b <;> simp_all [columnEnd,Fin.ext_iff] <;> omega

/-- This uses the staggered ordinates over all columns. Distinct horizontal
cuts on opposite sides of a shared vertical edge have different ordinates. -/
theorem endpoint_injective {m : ℕ} (G : SquareGrid m) (st : staggered G) :
    Function.Injective (fun z : GridCuts m × Bool => endpoint G z.1 z.2) := by
  obtain ⟨v,inj,cols,rows⟩ := st
  rintro ⟨k,b⟩ ⟨r,c⟩ he
  have x := congrArg Prod.fst he
  have y := congrArg Prod.snd he
  rcases k with k|⟨i,k⟩ <;> rcases r with r|⟨j,r⟩
  · have mid := G.columns.strict.injective x
    have e : k=r := Fin.ext (Nat.add_right_cancel (congrArg Fin.val mid))
    exact Prod.ext (congrArg Sum.inl e) (bool_param_inj y)
  · have ey : portParam b = (G.rows j).x (middle r) := y
    exact (interior_not_end (axis_inside (G.rows j) r) (ey ▸ ends b)).elim
  · have ey : (G.rows i).x (middle k) = portParam c := y
    exact (interior_not_end (axis_inside (G.rows i) k) (ey.symm ▸ ends c)).elim
  · have ey : v (.inr (i,k)) = v (.inr (j,r)) := (rows i k).symm.trans (y.trans (rows j r))
    have e : (i,k) = (j,r) := Sum.inr.inj (inj ey)
    cases e
    exact Prod.ext rfl (bool_column_inj i (G.columns.strict.injective x))

/-- Freshness for a completely arbitrary set of earlier distinct cuts in
any faces of the same patch. Include only those already executed in `prior`. -/
theorem fresh_from_prior {F E : Type} {m : ℕ} (hm : 0 < m) (q : F → (ℝ × ℝ) → E)
    (G : F → SquareGrid m) (hq : ∀ f, InjOn (q f) squareDomain)
    (st : ∀ f, staggered (G f)) (old : Set E) (avoid : ∀ f, Disjoint (ports (q f) (G f)) old)
    (between : ∀ f g, f≠g → Disjoint (ports (q f) (G f)) (ports (q g) (G g)))
    (prior : Set (F × GridCuts m)) {f : F} {k : GridCuts m} (notYet : (f,k) ∉ prior) (b : Bool) :
    q f (endpoint (G f) k b) ∉ old ∪ ⋃ h : prior, range (fun d => q h.val.1 (endpoint (G h.val.1) h.val.2 d)) := by
  have mems (f : F) (k : GridCuts m) (b : Bool) : q f (endpoint (G f) k b) ∈ ports (q f) (G f) :=
    mem_image_of_mem (q f) (endpoint_node hm _ _ _)
  rintro (inOld|inPrev)
  · exact disjoint_left.mp (avoid f) (mems f k b) inOld
  · obtain ⟨⟨⟨g,j⟩,used⟩,d,eq⟩ := mem_iUnion.mp inPrev
    by_cases e : g=f
    · subst g
      have same := hq f (endpoint_square _ _ _) (endpoint_square _ _ _) eq
      have ek : (j,d) = (k,b) := endpoint_injective (G f) (st f) (show endpoint (G f) j d = endpoint (G f) k b from same)
      exact notYet ((congrArg (fun p : GridCuts m × Bool => (f,p.1)) ek) ▸ used)
    · change q g (endpoint (G g) j d) = q f (endpoint (G f) k b) at eq
      have inCurrent : q g (endpoint (G g) j d) ∈ ports (q f) (G f) := by
        rw [eq]
        exact mems f k b
      exact disjoint_left.mp (between g f e) (mems g j d) inCurrent

end RauzyN4.PlanarStaggeredCutFreshness
