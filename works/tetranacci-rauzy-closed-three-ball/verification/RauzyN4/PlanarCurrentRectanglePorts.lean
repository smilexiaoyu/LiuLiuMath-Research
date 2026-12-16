import RauzyN4.PlanarSharedEdgeSectors
import RauzyN4.PlanarTargetRectangleStep
import RauzyN4.PlanarTaggedRectangleExecution

/-! Geometric corners, gate locations, and new endpoints of a tagged rectangle cut. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarCurrentRectanglePorts
open PlanarMesh PlanarSharedEdgeSectors PlanarStaggeredCutFreshness PlanarTaggedRectangleExecution
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option autoImplicit false

abbrev Point := ℝ × ℝ
def rect (l r b t : ℝ) := Icc l r ×ˢ Icc b t

def corners (D : Set Point) : Set Point := {p | p∈D ∧
  ((∀x∈D,p.1≤x.1) ∨ (∀x∈D,x.1≤p.1)) ∧
  ((∀x∈D,p.2≤x.2) ∨ (∀x∈D,x.2≤p.2))}

theorem rect_corners {l r b t : ℝ} (lr:l≤r) (bt:b≤t) :
    corners (rect l r b t) = ({l,r} : Set ℝ) ×ˢ ({b,t} : Set ℝ) := by
  ext ⟨x,y⟩
  have lo : (l,b) ∈ rect l r b t := ⟨⟨le_rfl,lr⟩,le_rfl,bt⟩
  have hi : (r,t) ∈ rect l r b t := ⟨⟨lr,le_rfl⟩,bt,le_rfl⟩
  constructor
  · rintro ⟨⟨hx,hy⟩,X,Y⟩
    constructor
    · rcases X with h|h
      · exact Or.inl (le_antisymm (h _ lo) hx.1)
      · exact Or.inr (le_antisymm hx.2 (h _ hi))
    · rcases Y with h|h
      · exact Or.inl (le_antisymm (h _ lo) hy.1)
      · exact Or.inr (le_antisymm hy.2 (h _ hi))
  · simp only [mem_prod,mem_insert_iff,mem_singleton_iff]
    rintro ⟨hl|hr,hb|ht⟩ <;> subst_vars
    · exact ⟨lo,Or.inl (fun _ hx => hx.1.1),Or.inl (fun _ hx => hx.2.1)⟩
    · exact ⟨⟨lo.1,hi.2⟩,Or.inl (fun _ hx => hx.1.1),Or.inr (fun _ hx => hx.2.2)⟩
    · exact ⟨⟨hi.1,lo.2⟩,Or.inr (fun _ hx => hx.1.2),Or.inl (fun _ hx => hx.2.1)⟩
    · exact ⟨hi,Or.inr (fun _ hx => hx.1.2),Or.inr (fun _ hx => hx.2.2)⟩

theorem rect_frontier (l r b t : ℝ) : frontier (rect l r b t) =
    {p | (l≤p.1 ∧ p.1≤r) ∧ (b≤p.2 ∧ p.2≤t) ∧
      (p.1=l ∨ p.1=r ∨ p.2=b ∨ p.2=t)} := by
  unfold rect
  rw [frontier,(isClosed_Icc.prod isClosed_Icc).closure_eq,interior_prod_eq,interior_Icc,interior_Icc]
  ext ⟨x,y⟩
  simp only [mem_diff,mem_prod,mem_Icc,mem_Ioo,mem_setOf_eq]
  grind

theorem child_corners {D U V P : Set Point} (e : RectangleEdit D U V P) :
    corners U ∪ corners V ⊆ corners D ∪ (P ∩ frontier D) := by
  cases e with
  | vertical l a r b t la ar bt =>
    change corners (rect l a b t) ∪ corners (rect a r b t) ⊆ corners (rect l r b t) ∪
      (({a} ×ˢ Icc b t) ∩ frontier (rect l r b t))
    rw [rect_corners la.le bt.le,rect_corners ar.le bt.le,rect_corners (la.trans ar).le bt.le,rect_frontier]
    rintro ⟨x,y⟩ h
    simp only [mem_inter_iff,mem_union,mem_prod,mem_insert_iff,mem_singleton_iff,mem_Icc,mem_setOf_eq] at *
    grind
  | horizontal l r b a t lr ba atp =>
    change corners (rect l r b a) ∪ corners (rect l r a t) ⊆ corners (rect l r b t) ∪
      ((Icc l r ×ˢ {a}) ∩ frontier (rect l r b t))
    rw [rect_corners lr.le ba.le,rect_corners lr.le atp.le,rect_corners lr.le (ba.trans atp).le,rect_frontier]
    rintro ⟨x,y⟩ h
    simp only [mem_inter_iff,mem_union,mem_prod,mem_insert_iff,mem_singleton_iff,mem_Icc,mem_setOf_eq] at *
    grind

private theorem at_mid {m : ℕ} (A : AxisGrid m) (k : Fin (m-1)) :
    A.atNat (k.val+1)=A.x (middle k) := by
  unfold AxisGrid.atNat middle
  apply congrArg A.x
  exact Fin.ext (Nat.min_eq_left (by have := k.isLt; omega))
private theorem at_left {m : ℕ} (A : AxisGrid m) (i : Fin m) : A.atNat i.val=A.x i.castSucc := by
  apply congrArg A.x
  exact Fin.ext (Nat.min_eq_left (by have := i.isLt; omega))
private theorem at_right {m : ℕ} (A : AxisGrid m) (i : Fin m) : A.atNat (i.val+1)=A.x i.succ := by
  apply congrArg A.x
  exact Fin.ext (Nat.min_eq_left (by have := i.isLt; omega))

theorem tagged_ends {m : ℕ} (G : SquareGrid m) (k : GridCuts m) :
    (operation G k).segment ∩ frontier (operation G k).parent =
      {endpoint G k false,endpoint G k true} := by
  rcases k with k|⟨i,k⟩
  · let a := G.columns.atNat k.val
    let s := G.columns.atNat (k.val+1)
    have bounds : a<s ∧ s<1 := by
      constructor
      · apply G.columns.strict
        change min k.val m < min (k.val+1) m
        have := k.isLt; omega
      · rw [show s=G.columns.x (middle k) from at_mid _ _,←G.columns.last]
        apply G.columns.strict
        change k.val+1< m; have := k.isLt; omega
    change ({s} ×ˢ Icc (0:ℝ) 1) ∩ frontier (rect a 1 0 1) =
      {(G.columns.x (middle k),0),(G.columns.x (middle k),1)}
    rw [←at_mid,rect_frontier]
    ext ⟨x,y⟩
    simp only [mem_inter_iff,mem_prod,mem_singleton_iff,mem_Icc,mem_setOf_eq,mem_insert_iff,Prod.mk.injEq]
    dsimp only [s] at *
    grind
  · let l := G.columns.atNat i.val
    let r := G.columns.atNat (i.val+1)
    let b := (G.rows i).atNat k.val
    let a := (G.rows i).atNat (k.val+1)
    have lr : l<r := by
      apply G.columns.strict
      change min i.val m < min (i.val+1) m
      have := i.isLt; omega
    have ba : b<a := by
      apply (G.rows i).strict
      change min k.val m < min (k.val+1) m
      have := k.isLt; omega
    have atp : a<1 := by
      rw [show a=(G.rows i).x (middle k) from at_mid _ _,←(G.rows i).last]
      apply (G.rows i).strict
      change k.val+1< m; have := k.isLt; omega
    change (Icc l r ×ˢ {a}) ∩ frontier (rect l r b 1) =
      {(G.columns.x i.castSucc,(G.rows i).x (middle k)),(G.columns.x i.succ,(G.rows i).x (middle k))}
    rw [←at_left,←at_right,←at_mid,rect_frontier]
    ext ⟨x,y⟩
    simp only [mem_inter_iff,mem_prod,mem_singleton_iff,mem_Icc,mem_setOf_eq,mem_insert_iff,Prod.mk.injEq]
    dsimp only [l,r,a] at *
    grind

end RauzyN4.PlanarCurrentRectanglePorts
