import RauzyN4.PlanarStaggeredCutFreshness

/-! An actual executable rectangle schedule with one distinct original grid
cut address per operation, in column and row order. -/
noncomputable section
open Set
namespace RauzyN4.PlanarTaggedRectangleExecution
open PlanarMesh PlanarStaggeredCutFreshness
set_option autoImplicit false

private theorem at_first {m : ℕ} (A : AxisGrid m) : A.atNat 0=0 := by simpa [AxisGrid.atNat] using A.first
private theorem at_last {m : ℕ} (A : AxisGrid m) : A.atNat m=1 := by simpa [AxisGrid.atNat,Fin.last] using A.last
private theorem at_lt {m : ℕ} (A : AxisGrid m) {i j : ℕ} (hi : i<j) (hj : j≤ m) : A.atNat i < A.atNat j := by
  apply A.strict
  change min i m < min j m
  simpa only [Nat.min_eq_left (hi.le.trans hj),Nat.min_eq_left hj] using hi
private theorem at_index {m : ℕ} (A : AxisGrid m) (i : Fin (m+1)) : A.atNat i.val=A.x i := by
  unfold AxisGrid.atNat
  apply congrArg A.x
  exact Fin.ext (Nat.min_eq_left (by have := i.isLt; omega))

def operation {m : ℕ} (G : SquareGrid m) : GridCuts m → RectEditData
  | .inl k => ⟨_,_,_,_,RectangleEdit.vertical (G.columns.atNat k.val) (G.columns.atNat (k.val+1)) 1 0 1
      (at_lt _ (by omega) (by have := k.isLt; omega))
      (by rw [←at_last G.columns]; exact at_lt _ (by have := k.isLt; omega) le_rfl) zero_lt_one⟩
  | .inr (i,k) => ⟨_,_,_,_,RectangleEdit.horizontal (G.columns.atNat i.val) (G.columns.atNat (i.val+1))
      ((G.rows i).atNat k.val) ((G.rows i).atNat (k.val+1)) 1
      (at_lt _ (by omega) (by have := i.isLt; omega))
      (at_lt _ (by omega) (by have := k.isLt; omega))
      (by rw [←at_last (G.rows i)]; exact at_lt _ (by have := k.isLt; omega) le_rfl)⟩

private def traceColumn {m : ℕ} : GridCuts m → ℕ
  | .inl k => k.val
  | .inr (i,_) => i.val

private def strip {m : ℕ} (G : SquareGrid m) (i : Fin m) : Set (ℝ × ℝ) :=
  Icc (G.columns.atNat i.val) (G.columns.atNat (i.val+1)) ×ˢ Icc 0 1
private def rowTail {m : ℕ} (G : SquareGrid m) (i : Fin m) (j : ℕ) : Set (ℝ × ℝ) :=
  Icc (G.columns.atNat i.val) (G.columns.atNat (i.val+1)) ×ˢ Icc ((G.rows i).atNat j) 1
private def colTail {m : ℕ} (G : SquareGrid m) (i : ℕ) : Set (ℝ × ℝ) :=
  Icc (G.columns.atNat i) 1 ×ˢ Icc 0 1
private def box {m : ℕ} (G : SquareGrid m) (i : Fin m) (j : ℕ) : Set (ℝ × ℝ) :=
  Icc (G.columns.atNat i.val) (G.columns.atNat (i.val+1)) ×ˢ Icc ((G.rows i).atNat j) ((G.rows i).atNat (j+1))
private theorem box_eq {m : ℕ} (G : SquareGrid m) (i j : Fin m) : box G i j.val=G.box i j := by
  change Icc (G.columns.atNat i.castSucc.val) (G.columns.atNat i.succ.val) ×ˢ
    Icc ((G.rows i).atNat j.castSucc.val) ((G.rows i).atNat j.succ.val) = _
  rw [at_index G.columns i.castSucc,at_index G.columns i.succ,at_index (G.rows i) j.castSucc,at_index (G.rows i) j.succ]
  all_goals rfl

private structure Run {m : ℕ} (G : SquareGrid m) (D : Set (ℝ × ℝ)) where
  keys : List (GridCuts m)
  leaves : List (Set (ℝ × ℝ))
  run : RectExecution [D] (keys.map (operation G)) leaves
  unique : keys.Nodup
  count : leaves.length = keys.length+1
  boxes : ∀ A ∈ leaves, ∃ i j, A=G.box i j

private def rebase {m : ℕ} {G : SquareGrid m} {A B : Set (ℝ × ℝ)} (r : Run G A) (eq : B=A) : Run G B where
  keys := r.keys
  leaves := r.leaves
  run := eq.symm ▸ r.run
  unique := r.unique
  count := r.count
  boxes := r.boxes

private def leaf {m : ℕ} (G : SquareGrid m) (D : Set (ℝ × ℝ)) (b : ∃ i j, D=G.box i j) : Run G D where
  keys := []
  leaves := [D]
  run := .empty _
  unique := by simp
  count := rfl
  boxes := by intro A ha; exact (List.mem_singleton.mp ha).symm ▸ b

private theorem append_unique {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (apart : ∀ x ∈ l, x ∉ r) : (l++r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp hl
    exact List.nodup_cons.mpr ⟨by
      intro h
      rcases List.mem_append.mp h with h|h
      · exact na h
      · exact apart a (List.mem_cons_self ..) h,
      ih nl (fun x hx => apart x (List.mem_cons_of_mem _ hx))⟩

private def join {m : ℕ} {G : SquareGrid m} (k : GridCuts m)
    (l : Run G (operation G k).left) (r : Run G (operation G k).right)
    (freshL : k ∉ l.keys) (freshR : k ∉ r.keys) (apart : ∀ t ∈ l.keys, t ∉ r.keys) :
    Run G (operation G k).parent := by
  let e := operation G k
  have left : RectExecution [e.left,e.right] (l.keys.map (operation G)) (l.leaves++[e.right]) := by
    simpa using RectExecution.inside [] [e.right] l.run
  have right : RectExecution (l.leaves++[e.right]) (r.keys.map (operation G)) (l.leaves++r.leaves) := by
    simpa using RectExecution.inside l.leaves [] r.run
  refine ⟨k::(l.keys++r.keys),l.leaves++r.leaves,?_,?_,?_,?_⟩
  · simpa [List.map_append,List.append_assoc] using ((RectExecution.single e).append left).append right
  · exact List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim freshL freshR,
      append_unique l.unique r.unique apart⟩
  · simp only [List.length_append,List.length_cons,l.count,r.count]
    omega
  · intro A h
    exact (List.mem_append.mp h).elim (l.boxes A) (r.boxes A)

private theorem rows {m : ℕ} (G : SquareGrid m) (i : Fin m) (d j : ℕ) (endAt : j+d+1=m) :
    ∃ r : Run G (rowTail G i j), r.keys.length=d ∧
      ∀ t ∈ r.keys, ∃ k : Fin (m-1), t=.inr (i,k) ∧ j≤k.val := by
  induction d generalizing j with
  | zero =>
    let jj : Fin m := ⟨j,by omega⟩
    have eq : rowTail G i j=G.box i jj := by
      rw [←box_eq G i jj]
      change _ = box G i j
      unfold rowTail box
      rw [show j+1=m by omega,at_last]
    exact ⟨leaf G _ ⟨i,jj,eq⟩,rfl,by simp [leaf]⟩
  | succ d ih =>
    let k : Fin (m-1) := ⟨j,by omega⟩
    let key : GridCuts m := .inr (i,k)
    let jj : Fin m := ⟨j,by omega⟩
    let l : Run G (operation G key).left := leaf G _ ⟨i,jj,box_eq G i jj⟩
    obtain ⟨r,rc,rest⟩ := ih (j+1) (by omega)
    have fresh : key ∉ r.keys := by
      intro h
      obtain ⟨b,id,lt⟩ := rest _ h
      have eq : k=b := congrArg Prod.snd (Sum.inr.inj id)
      have val : j=b.val := congrArg Fin.val eq
      omega
    let run := join key l r (by simp [l,leaf]) fresh (by simp [l,leaf])
    refine ⟨run,?_,?_⟩
    · change (key::([]++r.keys)).length=d+1
      simp [rc]
    · intro t ht
      change t ∈ key::([]++r.keys) at ht
      rcases List.mem_cons.mp ht with e|h
      · exact ⟨k,e,le_rfl⟩
      · obtain ⟨a,ha,le⟩ := rest t h
        exact ⟨a,ha,by omega⟩

private theorem strip_run {m : ℕ} (hm : 0< m) (G : SquareGrid m) (i : Fin m) :
    ∃ r : Run G (strip G i), r.keys.length=m-1 ∧ ∀ t∈r.keys, ∃ k, t=.inr (i,k) := by
  obtain ⟨r,rc,mem⟩ := rows G i (m-1) 0 (by omega)
  have gen : strip G i=rowTail G i 0 := by unfold strip rowTail; rw [at_first]
  refine ⟨rebase r gen,rc,?_⟩
  intro t ht
  obtain ⟨k,e,_⟩ := mem t ht
  exact ⟨k,e⟩

private theorem cols {m : ℕ} (hm : 0< m) (G : SquareGrid m) (d i : ℕ) (endAt : i+d+1=m) :
    ∃ r : Run G (colTail G i), r.keys.length+1=(d+1)*m ∧ ∀ t∈r.keys, i≤traceColumn t := by
  induction d generalizing i with
  | zero =>
    let ii : Fin m := ⟨i,by omega⟩
    obtain ⟨r,rc,all⟩ := strip_run hm G ii
    have gen : colTail G i=strip G ii := by
      unfold colTail strip
      change _=Icc (G.columns.atNat i) (G.columns.atNat (i+1)) ×ˢ Icc (0:ℝ) 1
      rw [show i+1=m by omega,at_last]
    refine ⟨rebase r gen,?_,?_⟩
    · change r.keys.length+1=(0+1)*m
      rw [rc, Nat.zero_add, Nat.one_mul]
      exact Nat.sub_add_cancel hm
    · intro t ht
      obtain ⟨k,rfl⟩ := all t ht
      exact le_rfl
  | succ d ih =>
    let k : Fin (m-1) := ⟨i,by omega⟩
    let ii : Fin m := ⟨i,by omega⟩
    let key : GridCuts m := .inl k
    obtain ⟨l,lc,leftTags⟩ := strip_run hm G ii
    obtain ⟨r,rc,rightTags⟩ := ih (i+1) (by omega)
    have fl : key ∉ l.keys := by
      intro hit
      obtain ⟨j,eq⟩ := leftTags _ hit
      change (Sum.inl k : GridCuts m) = Sum.inr (ii, j) at eq
      exact Sum.inl_ne_inr eq
    have fr : key ∉ r.keys := by
      intro hit
      have bad : i+1≤ i := rightTags key hit
      omega
    have apart (t : GridCuts m) (hl : t ∈ l.keys) : t ∉ r.keys := by
      obtain ⟨a,rfl⟩ := leftTags t hl
      intro hit
      have bad : i+1≤ i := rightTags _ hit
      omega
    let run := join key l r fl fr apart
    refine ⟨run,?_,?_⟩
    · change (key::(l.keys++r.keys)).length+1=(d+1+1)*m
      simp only [List.length_cons,List.length_append,Nat.add_mul,one_mul] at rc ⊢
      omega
    · intro t ht
      change t ∈ key::(l.keys++r.keys) at ht
      rcases List.mem_cons.mp ht with e|e
      · rw [e]; exact le_rfl
      · rcases List.mem_append.mp e with hl|hr
        · obtain ⟨a,rfl⟩ := leftTags t hl
          exact le_rfl
        · exact (Nat.le_succ i).trans (rightTags t hr)

/-- The ordinary `RectExecution` now exposes each actually executed cut's
address. A key cannot reappear on any later step, and every final region is
one of the original metric grid boxes. -/
theorem tagged_execution {m : ℕ} (hm : 0< m) (G : SquareGrid m) :
    ∃ (keys : List (GridCuts m)) (leaves : List (Set (ℝ × ℝ))),
      RectExecution [squareDomain] (keys.map (operation G)) leaves ∧
      keys.Nodup ∧ keys.length+1=m*m ∧ leaves.length=m*m ∧
      ∀ B∈leaves, ∃ i j, B=G.box i j := by
  obtain ⟨r,ct,_⟩ := cols hm G (m-1) 0 (by omega)
  have one : m-1+1=m := by omega
  rw [one] at ct
  have root : colTail G 0=squareDomain := by unfold colTail squareDomain; rw [at_first]
  exact ⟨r.keys,r.leaves,root ▸ r.run,r.unique,ct,r.count.trans ct,r.boxes⟩

end RauzyN4.PlanarTaggedRectangleExecution
