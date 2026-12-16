import RauzyN4.PlanarTaggedRectangleExecution
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Fintype.Basic

/-! An executable finite forest. Multiplicities make replacement of a
selected parent valid even when other cells have the same coordinate value. -/
noncomputable section
open Set
namespace RauzyN4.PlanarGlobalGridForest
open PlanarMesh PlanarTaggedRectangleExecution

abbrev Point := ℝ × ℝ

inductive Forest {K X : Type} (p l r : K → X) : Multiset X → List K → Multiset X → Prop
  | done (s) : Forest p l r s [] s
  | next (k : K) (s : Multiset X) {ks out} (tail : Forest p l r ({l k}+{r k}+s) ks out) :
      Forest p l r ({p k}+s) (k::ks) out

namespace Forest
variable {K X : Type} {p l r : K → X}

theorem followed {u v w : Multiset X} {a b : List K} (A : Forest p l r u a v)
    (B : Forest p l r v b w) : Forest p l r u (a++b) w := by
  induction A with
  | done => exact B
  | next k s _ ih => exact .next k s (ih B)

theorem beside {u v : Multiset X} {a : List K} (A : Forest p l r u a v) (s : Multiset X) :
    Forest p l r (u+s) a (v+s) := by
  induction A with
  | done => exact .done _
  | next k t _ ih =>
    simpa only [add_assoc] using Forest.next (p:=p) (l:=l) (r:=r) k (t+s) (by simpa only [add_assoc] using ih)

theorem transform {J Y : Type} {P L R : J → Y} (f : K → J) (g : X → Y)
    (hp : ∀ k, g (p k)=P (f k)) (hl : ∀ k, g (l k)=L (f k)) (hr : ∀ k, g (r k)=R (f k))
    {u v : Multiset X} {a : List K} (A : Forest p l r u a v) :
    Forest P L R (u.map g) (a.map f) (v.map g) := by
  induction A with
  | done => exact .done _
  | next k s _ ih =>
    simpa only [Multiset.map_add,Multiset.map_singleton,hp,List.map_cons] using
      Forest.next (p:=P) (l:=L) (r:=R) (f k) (s.map g)
        (by simpa only [Multiset.map_add,Multiset.map_singleton,hl,hr] using ih)

theorem with_keys {J : Type} (f : J → K) (ks : List J) {u v : Multiset X}
    (A : Forest p l r u (ks.map f) v) : Forest (p∘f) (l∘f) (r∘f) u ks v := by
  induction ks generalizing u with
  | nil => cases A; exact .done _
  | cons k ks ih =>
    cases A with | next _ s tail => exact .next k s (ih tail)
end Forest

private theorem from_rect {L R : List (Set Point)} {cuts : List RectEditData} (h : RectExecution L cuts R) :
    Forest RectEditData.parent RectEditData.left RectEditData.right (L : Multiset _) cuts (R : Multiset _) := by
  induction h with
  | empty => exact .done _
  | single e =>
    simpa only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_zero,
      Multiset.singleton_add, Multiset.add_zero] using
      Forest.next (p:=RectEditData.parent) (l:=RectEditData.left) (r:=RectEditData.right)
        e 0 (Forest.done _)
  | append _ _ a b => exact a.followed b
  | inside s t _ a =>
    have pad (u : List (Set Point)) :
        ((s ++ u ++ t : List (Set Point)) : Multiset (Set Point)) =
          (u : Multiset (Set Point)) + ((s : Multiset (Set Point)) + (t : Multiset (Set Point))) := by
      calc
        _ = ((s ++ u : List (Set Point)) : Multiset (Set Point)) + (t : Multiset (Set Point)) :=
          (Multiset.coe_add (s ++ u) t).symm
        _ = ((s : Multiset (Set Point)) + (u : Multiset (Set Point))) + (t : Multiset (Set Point)) :=
          congrArg (fun v : Multiset (Set Point) => v + (t : Multiset (Set Point)))
            (Multiset.coe_add s u).symm
        _ = (s : Multiset (Set Point)) + ((u : Multiset (Set Point)) + (t : Multiset (Set Point))) :=
          add_assoc (s : Multiset (Set Point)) (u : Multiset (Set Point)) (t : Multiset (Set Point))
        _ = _ := add_left_comm (s : Multiset (Set Point)) (u : Multiset (Set Point)) (t : Multiset (Set Point))
    simp only [pad]
    exact a.beside ((s : Multiset _) + (t : Multiset _))

abbrev Label (F : Type) := F × Set Point
abbrev Key (F : Type) (m : ℕ) := F × GridCuts m

def parent {F : Type} {m : ℕ} (G : F → SquareGrid m) (k : Key F m) : Label F :=
  (k.1,(operation (G k.1) k.2).parent)
def left {F : Type} {m : ℕ} (G : F → SquareGrid m) (k : Key F m) : Label F :=
  (k.1,(operation (G k.1) k.2).left)
def right {F : Type} {m : ℕ} (G : F → SquareGrid m) (k : Key F m) : Label F :=
  (k.1,(operation (G k.1) k.2).right)
def roots {F : Type} (s : List F) : Multiset (Label F) := ↑(s.map fun f => (f,squareDomain))

private theorem one_face {F : Type} {m : ℕ} (hm : 0< m) (G : F → SquareGrid m) (f : F) :
    ∃ ks : List (Key F m), ∃ leaves : Multiset (Label F),
      Forest (parent G) (left G) (right G) {(f,squareDomain)} ks leaves ∧
      ks.Nodup ∧ ks.length=m*m-1 ∧ (∀k∈ks,k.1=f) ∧
      ∀D∈leaves, ∃i j, D=(f,(G f).box i j) := by
  obtain ⟨keys,B,run,nd,len,_,boxes⟩ := tagged_execution hm (G f)
  let pairK (k : GridCuts m) : Key F m := (f,k)
  let pairD (D : Set Point) : Label F := (f,D)
  have keyedRun := Forest.with_keys (operation (G f)) keys (from_rect run)
  have labelledRun := keyedRun.transform (P:=parent G) (L:=left G) (R:=right G) pairK pairD
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨keys.map pairK,(B : Multiset _).map pairD,by simpa [pairD] using labelledRun,?_,?_,?_,?_⟩
  · exact nd.map (fun _ _ e => congrArg Prod.snd e)
  · simp only [List.length_map]; omega
  · intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    rfl
  · intro D hD
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hD
    obtain ⟨i,j,eq⟩ := boxes b hb
    exact ⟨i,j,congrArg pairD eq⟩

private theorem nd_append {α : Type} {a b : List α} (ha : a.Nodup) (hb : b.Nodup)
    (apart : ∀x∈a,x∉b) : (a++b).Nodup := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    have hx := List.nodup_cons.mp ha
    exact List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim hx.1 (apart _ (List.mem_cons_self ..)),
      ih hx.2 (fun k hk => apart k (List.mem_cons_of_mem _ hk))⟩

/-- This forest runs through all old charts once and gives the actual
terminal metric boxes and all pairwise distinct cut addresses. -/
theorem full_forest {F : Type} {m : ℕ} (hm : 0< m) (G : F → SquareGrid m) (s : List F) (ns : s.Nodup) :
    ∃ ks : List (Key F m), ∃ leaves : Multiset (Label F),
      Forest (parent G) (left G) (right G) (roots s) ks leaves ∧
      ks.Nodup ∧ ks.length=s.length*(m*m-1) ∧ (∀k∈ks,k.1∈s) ∧
      ∀D∈leaves, ∃ f i j, D=(f,(G f).box i j) := by
  induction s with
  | nil =>
    exact ⟨[],0,by simpa [roots] using Forest.done (p:=parent G) (l:=left G) (r:=right G) 0,
      by simp,by simp,by simp,by simp⟩
  | cons f s ih =>
    obtain ⟨nf,ns⟩ := List.nodup_cons.mp ns
    obtain ⟨a,A,ra,an,al,ka,ba⟩ := one_face hm G f
    obtain ⟨b,B,rb,bn,bl,kb,bb⟩ := ih ns
    have joined := (ra.beside (roots s)).followed (by
      simpa only [add_comm] using rb.beside A)
    refine ⟨a++b,A+B,?_,?_,?_,?_,?_⟩
    · simpa [roots,add_comm,add_left_comm,add_assoc] using joined
    · exact nd_append an bn (fun k x y => nf ((ka k x) ▸ kb k y))
    · rw [List.length_append,al,bl,List.length_cons,Nat.add_mul,one_mul]
      omega
    · intro k hk
      rcases List.mem_append.mp hk with h|h
      · exact List.mem_cons.mpr (Or.inl (ka k h))
      · exact List.mem_cons_of_mem _ (kb k h)
    · intro D hD
      rcases Multiset.mem_add.mp hD with h|h
      · obtain ⟨i,j,eq⟩ := ba D h
        exact ⟨f,i,j,eq⟩
      · exact bb D h

end RauzyN4.PlanarGlobalGridForest
