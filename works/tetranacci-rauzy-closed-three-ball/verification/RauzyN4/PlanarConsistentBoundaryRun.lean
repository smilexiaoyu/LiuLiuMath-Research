import RauzyN4.PlanarOriginalBoundaryBalance

/-! Orient a nonrepeating run of actual boundary darts. If its orientation
is reversed, reverse every face circuit simultaneously while retaining all
face, edge and vertex labels. -/
noncomputable section
open Set
namespace RauzyN4.PlanarConsistentBoundaryRun
open PlanarMesh PlanarOriginalBoundaryBalance

set_option autoImplicit false
set_option maxHeartbeats 2500000

private def negIndex {n : ℕ} (i : Fin n) : Fin n := by
  letI := i.neZero
  exact -i

def flip {F : Type} {size : F → ℕ} (a : WordDart size) : WordDart size :=
  ⟨a.1, negIndex a.2⟩

theorem flip_flip {F : Type} {size : F → ℕ} (a : WordDart size) : flip (flip a)=a := by
  obtain ⟨f,i⟩ := a
  letI := i.neZero
  exact congrArg (Sigma.mk f) (neg_neg i)

private theorem flip_inj {F : Type} {size : F → ℕ} :
    Function.Injective (@flip F size) :=
  fun x y e => (flip_flip x).symm.trans ((congrArg flip e).trans (flip_flip y))

theorem next_flip_next {F : Type} {size : F → ℕ} (a : WordDart size) :
    wordNext size (flip (wordNext size a)) = flip a := by
  obtain ⟨f,i⟩ := a
  letI := i.neZero
  apply congrArg (Sigma.mk f)
  change finRotate (size f) (-(finRotate (size f) i)) = -i
  simp only [finRotate_apply]
  abel

def reversed {V F I : Type} (w : PolygonWords V F I) : PolygonWords V F I where
  size := w.size
  start d := w.start (wordNext w.size (flip d))
  edge d := w.edge (flip d)
  two := fun ba ca eb ec => flip_inj (w.two (fun e => ba (flip_inj e)) (fun e => ca (flip_inj e)) eb ec)
  opposed := by
    intro a b ne eq
    have z := w.opposed (fun e => ne (flip_inj e)) eq
    change w.start (wordNext _ (flip b)) = w.start (wordNext _ (flip (wordNext _ a))) ∧
      w.start (wordNext _ (flip (wordNext _ b))) = w.start (wordNext _ (flip a))
    rw [next_flip_next,next_flip_next]
    exact ⟨z.2,z.1⟩

theorem reversed_edge {V F I : Type} (w : PolygonWords V F I) (a : WordDart w.size) :
    (reversed w).edge (flip a) = w.edge a := congrArg w.edge (flip_flip a)

theorem reversed_start {V F I : Type} (w : PolygonWords V F I) (a : WordDart w.size) :
    (reversed w).start (flip a) = head w a :=
  congrArg (fun b => w.start (wordNext w.size b)) (flip_flip a)

theorem reversed_head {V F I : Type} (w : PolygonWords V F I) (a : WordDart w.size) :
    head (reversed w) (flip a) = w.start a := by
  change w.start (wordNext _ (flip (wordNext _ (flip a)))) = w.start a
  rw [next_flip_next,flip_flip]

theorem reversed_single {V F I : Type} (w : PolygonWords V F I) (a : WordDart w.size)
    (one : Single w a) : Single (reversed w) (flip a) := by
  intro d eq
  rw [reversed_edge] at eq
  have e := one (flip d) eq
  exact (flip_flip d).symm.trans (congrArg flip e)

/-- At an internal knot the two neighboring single boundary flags are
the only boundary flags incident there. The signed balance then propagates
one direction along the entire ordered chain. -/
theorem uniform_direction {V F I : Type} [Fintype F] (w : PolygonWords V F I)
    {n : ℕ} (positive : 0<n) (v : Fin (n+1) → V) (vi : Function.Injective v)
    (dart : Fin n → WordDart w.size) (di : Function.Injective dart)
    (single : ∀ i, Single w (dart i))
    (ends : ∀ i, (w.start (dart i)=v i.castSucc ∧ head w (dart i)=v i.succ) ∨
      (w.start (dart i)=v i.succ ∧ head w (dart i)=v i.castSucc))
    (rest : ∀ i k : Fin n, i.val+1=k.val → ∀ a, Single w a → a≠dart i → a≠dart k →
      w.start a≠v i.succ ∧ head w a≠v i.succ) :
    (∀ i, w.start (dart i)=v i.castSucc ∧ head w (dart i)=v i.succ) ∨
    (∀ i, w.start (dart i)=v i.succ ∧ head w (dart i)=v i.castSucc) := by
  let forward (i : Fin n) := w.start (dart i)=v i.castSucc
  have distinct (i : Fin n) : v i.castSucc ≠ v i.succ := vi.ne (by
    intro h
    have eq := congrArg Fin.val h
    change i.val = i.val+1 at eq
    omega)
  have notloop (i : Fin n) : w.start (dart i)≠head w (dart i) := by
    rcases ends i with e|e <;> rw [e.1,e.2]
    · exact distinct i
    · exact (distinct i).symm
  have head_iff (i : Fin n) : forward i ↔ head w (dart i)=v i.succ := by
    rcases ends i with e|e
    · exact ⟨fun _ => e.2,fun _ => e.1⟩
    · exact ⟨fun h => ((distinct i) (h.symm.trans e.1)).elim,
        fun h => ((distinct i) (e.2.symm.trans h)).elim⟩
  have next (i k : Fin n) (adj : i.val+1=k.val) : forward i ↔ forward k := by
    have vk : i.succ=k.castSucc := Fin.ext adj
    have nd : dart i≠dart k := di.ne (fun e => by
      have h := congrArg Fin.val e
      omega)
    have one : w.start (dart i)=v i.succ ∨ head w (dart i)=v i.succ :=
      (ends i).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    have two : w.start (dart k)=v i.succ ∨ head w (dart k)=v i.succ := by
      rw [vk]
      exact (ends k).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have step := (joins w (v i.succ) nd (single i) (single k) (notloop i) (notloop k)
      one two (rest i k adj)).2
    exact (head_iff i).trans (step.trans (by simp only [vk,forward]))
  let first : Fin n := ⟨0,positive⟩
  have shared : ∀ j : ℕ, ∀ i : Fin n, i.val=j → (forward i ↔ forward first) := by
    intro j
    induction j with
    | zero =>
      intro i eq
      have e : i=first := Fin.ext eq
      rw [e]
    | succ j ih =>
      intro i eq
      let u : Fin n := ⟨j,by have := i.isLt; omega⟩
      exact (next u i (by change j+1=i.val; omega)).symm.trans (ih u rfl)
  by_cases all : forward first
  · exact Or.inl fun i => ⟨(shared _ i rfl).mpr all,(head_iff i).mp ((shared _ i rfl).mpr all)⟩
  · exact Or.inr fun i => (ends i).resolve_left (fun h => all ((shared _ i rfl).mp h.1))

end RauzyN4.PlanarConsistentBoundaryRun
