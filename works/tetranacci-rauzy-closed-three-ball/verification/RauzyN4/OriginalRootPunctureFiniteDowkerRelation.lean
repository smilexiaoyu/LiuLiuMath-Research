import RauzyN4.OriginalRootPunctureAvoidingNerveFaces

/-! Eliminate every continuum witness from the avoiding-nerve face relation.
The actually realized exact hit labels form a finite type. A family of avoiding
coface labels is an actual nerve face exactly when it has a common realized finite
hit label below all of its vertices. The dual finite face family is also defined.
Thus the remaining H1 computation is reduced to a finite Dowker relation between
avoiding cofaces and realized exact hit strata; no root point remains quantified in
the face predicate. This does not yet prove the two finite relation nerves are
homotopy equivalent or compute either first homology group. -/
noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1

def RealizedHitLabel (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  {C : AvoidingLabel r x n //
    ∃ y : Puncture r x, C.val = exactHitLabel r n y.val}

noncomputable instance realizedHitLabelFintype (r : Fin 12)
    (x : rootContact r) (n : ℕ) : Fintype (RealizedHitLabel r x n) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

noncomputable instance realizedHitLabelDecidableEq (r : Fin 12)
    (x : rootContact r) (n : ℕ) : DecidableEq (RealizedHitLabel r x n) :=
  Classical.decEq _

def HitBelow {r : Fin 12} {x : rootContact r} {n : ℕ}
    (C : RealizedHitLabel r x n) (B : AvoidingLabel r x n) : Prop :=
  C.val.val.val ⊆ B.val.val

theorem faceCenter_is_realized {r : Fin 12} {x : rootContact r} {n : ℕ}
    (S : Finset (AvoidingLabel r x n)) (hS : AvoidingFace r x n S) :
    ∃ C : RealizedHitLabel r x n, C.val = faceCenter S hS := by
  let B0 := Classical.choose hS.1
  have hB0 : B0 ∈ S := Classical.choose_spec hS.1
  let y := Classical.choose hS.2
  have hy := Classical.choose_spec hS.2
  let C : RealizedHitLabel r x n :=
    ⟨faceCenter S hS,⟨y,by rfl⟩⟩
  exact ⟨C,rfl⟩

theorem realizedHitLabel_has_witness {r : Fin 12} {x : rootContact r} {n : ℕ}
    (C : RealizedHitLabel r x n) :
    ∃ y : Puncture r x, C.val.val = exactHitLabel r n y.val :=
  C.property

theorem avoidingFace_iff_finite_hit_lower_bound (r : Fin 12)
    (x : rootContact r) (n : ℕ) (S : Finset (AvoidingLabel r x n)) :
    AvoidingFace r x n S ↔
      S.Nonempty ∧ ∃ C : RealizedHitLabel r x n,
        ∀ B ∈ S, HitBelow C B := by
  constructor
  · intro hS
    obtain ⟨C,hC⟩ := faceCenter_is_realized S hS
    refine ⟨hS.1,C,?_⟩
    intro B hB
    change C.val.val.val ⊆ B.val.val
    rw [hC]
    exact faceCenter_subset S hS B hB
  · rintro ⟨hne,C,hC⟩
    obtain ⟨y,hy⟩ := realizedHitLabel_has_witness C
    refine ⟨hne,⟨y,?_⟩⟩
    intro B hB
    apply (mem_openLabel_iff_hitSet_subset r n B.val y.val).2
    have hCB := hC B hB
    change C.val.val.val ⊆ B.val.val at hCB
    rw [hy] at hCB
    exact hCB

def HitFace (r : Fin 12) (x : rootContact r) (n : ℕ)
    (T : Finset (RealizedHitLabel r x n)) : Prop :=
  T.Nonempty ∧ ∃ B : AvoidingLabel r x n,
    ∀ C ∈ T, HitBelow C B

noncomputable def hitFaces (r : Fin 12) (x : rootContact r) (n : ℕ) :
    NerveCollapse.Faces (RealizedHitLabel r x n) := by
  classical
  exact Finset.univ.filter (HitFace r x n)

theorem mem_hitFaces_iff (r : Fin 12) (x : rootContact r) (n : ℕ)
    (T : Finset (RealizedHitLabel r x n)) :
    T ∈ hitFaces r x n ↔ HitFace r x n T := by
  classical
  simp [hitFaces]

def realizedHitNerve (r : Fin 12) (x : rootContact r) (n : ℕ) :
    Set (RealizedHitLabel r x n → ℝ) :=
  NerveCollapse.realization (hitFaces r x n)

theorem hitFace_mono {r : Fin 12} {x : rootContact r} {n : ℕ}
    {S T : Finset (RealizedHitLabel r x n)}
    (hS : HitFace r x n S) (hT : T.Nonempty) (hTS : T ⊆ S) :
    HitFace r x n T := by
  obtain ⟨_,B,hB⟩ := hS
  exact ⟨hT,B,fun C hC => hB C (hTS hC)⟩

theorem singleton_hitFace (r : Fin 12) (x : rootContact r) (n : ℕ)
    (C : RealizedHitLabel r x n) : HitFace r x n {C} := by
  classical
  refine ⟨by simp,C.val,?_⟩
  intro D hD
  simp only [Finset.mem_singleton] at hD
  subst D
  exact Finset.Subset.rfl

end RauzyN4.PunctureGeometry
