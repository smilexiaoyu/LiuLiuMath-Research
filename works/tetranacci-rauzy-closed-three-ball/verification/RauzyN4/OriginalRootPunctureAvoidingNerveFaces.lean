import RauzyN4.OriginalRootPunctureFullAvoidingNerve

/-! Exact finite hit-set and genuine multiple-intersection semantics of the full
avoiding original-coface nerve. A point belongs to an open coface label exactly
when its complete finite occurrence hit-set is contained in that label; a label
avoids the deleted point exactly when it is disjoint from the deleted point hit-set.
Every actual nerve face has a canonical exact-hit lower vertex and all face/edge
relations retain an actual common punctured-root point. This binds the full nerve
to true original multi-intersections, but does not compute its first homology. -/
noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1

noncomputable def rootHitSet (r : Fin 12) (n : ℕ) (y : rootContact r) :
    Finset (RootCovers.Member r n) := by
  classical
  exact Finset.univ.filter (fun c => y ∈ RootCovers.piece r n c)

theorem mem_rootHitSet_iff (r : Fin 12) (n : ℕ) (y : rootContact r)
    (c : RootCovers.Member r n) :
    c ∈ rootHitSet r n y ↔ y ∈ RootCovers.piece r n c := by
  classical
  simp [rootHitSet]

theorem rootHitSet_nonempty (r : Fin 12) (n : ℕ) (y : rootContact r) :
    (rootHitSet r n y).Nonempty := by
  obtain ⟨c,hc⟩ := RootCovers.piece_cover r n y
  exact ⟨c,(mem_rootHitSet_iff r n y c).2 hc⟩

theorem mem_openLabel_iff_hitSet_subset (r : Fin 12) (n : ℕ)
    (B : RootCovers.Label r n) (y : rootContact r) :
    y ∈ RootCovers.openLabel r n B ↔ rootHitSet r n y ⊆ B.val := by
  constructor
  · intro hy c hc
    exact hy c ((mem_rootHitSet_iff r n y c).1 hc)
  · intro h c hc
    exact h ((mem_rootHitSet_iff r n y c).2 hc)

theorem mem_envelope_iff_hitSet_meets (r : Fin 12) (n : ℕ)
    (B : RootCovers.Label r n) (y : rootContact r) :
    y ∈ RootCovers.envelope r n B ↔
      ∃ c ∈ B.val, c ∈ rootHitSet r n y := by
  constructor
  · intro hy
    obtain ⟨c,hc,hcy⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨c,hc,(mem_rootHitSet_iff r n y c).2 hcy⟩
  · rintro ⟨c,hc,hcy⟩
    exact Set.mem_iUnion₂.mpr
      ⟨c,hc,(mem_rootHitSet_iff r n y c).1 hcy⟩

theorem avoids_envelope_iff_disjoint_hitSet (r : Fin 12) (n : ℕ)
    (B : RootCovers.Label r n) (x : rootContact r) :
    x ∉ RootCovers.envelope r n B ↔
      Disjoint B.val (rootHitSet r n x) := by
  rw [Finset.disjoint_left]
  constructor
  · intro hx c hcB hcx
    exact hx ((mem_envelope_iff_hitSet_meets r n B x).2 ⟨c,hcB,hcx⟩)
  · intro hd hx
    obtain ⟨c,hcB,hcx⟩ := (mem_envelope_iff_hitSet_meets r n B x).1 hx
    exact hd hcB hcx

theorem avoidingLabel_disjoint_deletedHitSet (r : Fin 12)
    (x : rootContact r) (n : ℕ) (B : AvoidingLabel r x n) :
    Disjoint B.val.val (rootHitSet r n x) :=
  (avoids_envelope_iff_disjoint_hitSet r n B.val x).1 B.property

def exactHitLabel (r : Fin 12) (n : ℕ) (y : rootContact r) :
    RootCovers.Label r n :=
  ⟨rootHitSet r n y,rootHitSet_nonempty r n y,y,fun c hc =>
    (mem_rootHitSet_iff r n y c).1 hc⟩

theorem exactHitLabel_open (r : Fin 12) (n : ℕ) (y : rootContact r) :
    y ∈ RootCovers.openLabel r n (exactHitLabel r n y) := by
  apply (mem_openLabel_iff_hitSet_subset r n (exactHitLabel r n y) y).2
  exact Finset.Subset.rfl

theorem exactHitLabel_minimal {r : Fin 12} {n : ℕ}
    {B : RootCovers.Label r n} {y : rootContact r}
    (hy : y ∈ RootCovers.openLabel r n B) :
    (exactHitLabel r n y).val ⊆ B.val :=
  (mem_openLabel_iff_hitSet_subset r n B y).1 hy

def AvoidingFace (r : Fin 12) (x : rootContact r) (n : ℕ)
    (S : Finset (AvoidingLabel r x n)) : Prop :=
  S.Nonempty ∧ ∃ y : Puncture r x,
    ∀ B ∈ S, y ∈ punctureOpenLabel r x n B.val

theorem avoidingFace_iff_hitSet_common_subset (r : Fin 12)
    (x : rootContact r) (n : ℕ) (S : Finset (AvoidingLabel r x n)) :
    AvoidingFace r x n S ↔
      S.Nonempty ∧ ∃ y : Puncture r x,
        ∀ B ∈ S, rootHitSet r n y.val ⊆ B.val.val := by
  constructor
  · rintro ⟨hne,y,hy⟩
    exact ⟨hne,y,fun B hB =>
      (mem_openLabel_iff_hitSet_subset r n B.val y.val).1 (hy B hB)⟩
  · rintro ⟨hne,y,hy⟩
    exact ⟨hne,y,fun B hB =>
      (mem_openLabel_iff_hitSet_subset r n B.val y.val).2 (hy B hB)⟩

theorem avoidingFace_mono {r : Fin 12} {x : rootContact r} {n : ℕ}
    {S T : Finset (AvoidingLabel r x n)}
    (hS : AvoidingFace r x n S) (hT : T.Nonempty) (hTS : T ⊆ S) :
    AvoidingFace r x n T := by
  obtain ⟨_,y,hy⟩ := hS
  exact ⟨hT,y,fun B hB => hy B (hTS hB)⟩

theorem envelope_mono {r : Fin 12} {n : ℕ}
    {A B : RootCovers.Label r n} (hAB : A.val ⊆ B.val) :
    RootCovers.envelope r n A ⊆ RootCovers.envelope r n B := by
  intro y hy
  obtain ⟨c,hc,hcy⟩ := Set.mem_iUnion₂.mp hy
  exact Set.mem_iUnion₂.mpr ⟨c,hAB hc,hcy⟩

def exactAvoidingLabelOfMem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (B : AvoidingLabel r x n) (y : Puncture r x)
    (hy : y ∈ punctureOpenLabel r x n B.val) :
    AvoidingLabel r x n :=
  ⟨exactHitLabel r n y.val,by
    intro hx
    apply B.property
    exact envelope_mono
      ((mem_openLabel_iff_hitSet_subset r n B.val y.val).1 hy) hx⟩

theorem exactAvoidingLabel_val_subset {r : Fin 12} {x : rootContact r} {n : ℕ}
    (B : AvoidingLabel r x n) (y : Puncture r x)
    (hy : y ∈ punctureOpenLabel r x n B.val) :
    (exactAvoidingLabelOfMem B y hy).val.val ⊆ B.val.val :=
  (mem_openLabel_iff_hitSet_subset r n B.val y.val).1 hy

theorem exactAvoidingLabel_open {r : Fin 12} {x : rootContact r} {n : ℕ}
    (B : AvoidingLabel r x n) (y : Puncture r x)
    (hy : y ∈ punctureOpenLabel r x n B.val) :
    y ∈ punctureOpenLabel r x n (exactAvoidingLabelOfMem B y hy).val :=
  exactHitLabel_open r n y.val

noncomputable def faceCenter {r : Fin 12} {x : rootContact r} {n : ℕ}
    (S : Finset (AvoidingLabel r x n)) (hS : AvoidingFace r x n S) :
    AvoidingLabel r x n := by
  let B := Classical.choose hS.1
  have hB : B ∈ S := Classical.choose_spec hS.1
  let y := Classical.choose hS.2
  have hy := Classical.choose_spec hS.2
  exact exactAvoidingLabelOfMem B y (hy B hB)

theorem faceCenter_subset {r : Fin 12} {x : rootContact r} {n : ℕ}
    (S : Finset (AvoidingLabel r x n)) (hS : AvoidingFace r x n S)
    (B : AvoidingLabel r x n) (hB : B ∈ S) :
    (faceCenter S hS).val.val ⊆ B.val.val := by
  let B0 := Classical.choose hS.1
  have hB0 : B0 ∈ S := Classical.choose_spec hS.1
  let y := Classical.choose hS.2
  have hy := Classical.choose_spec hS.2
  change (exactAvoidingLabelOfMem B0 y (hy B0 hB0)).val.val ⊆ B.val.val
  exact (mem_openLabel_iff_hitSet_subset r n B.val y.val).1 (hy B hB)

theorem faceCenter_common_point {r : Fin 12} {x : rootContact r} {n : ℕ}
    (S : Finset (AvoidingLabel r x n)) (hS : AvoidingFace r x n S) :
    ∃ y : Puncture r x,
      y ∈ punctureOpenLabel r x n (faceCenter S hS).val ∧
      ∀ B ∈ S, y ∈ punctureOpenLabel r x n B.val := by
  let B0 := Classical.choose hS.1
  have hB0 : B0 ∈ S := Classical.choose_spec hS.1
  let y := Classical.choose hS.2
  have hy := Classical.choose_spec hS.2
  refine ⟨y,?_,hy⟩
  change y ∈ punctureOpenLabel r x n
    (exactAvoidingLabelOfMem B0 y (hy B0 hB0)).val
  exact exactAvoidingLabel_open B0 y (hy B0 hB0)

noncomputable instance avoidingLabelFintype (r : Fin 12)
    (x : rootContact r) (n : ℕ) : Fintype (AvoidingLabel r x n) :=
  Fintype.ofFinite _

noncomputable instance avoidingLabelDecidableEq (r : Fin 12)
    (x : rootContact r) (n : ℕ) : DecidableEq (AvoidingLabel r x n) :=
  Classical.decEq _

theorem faceCenter_insert_face {r : Fin 12} {x : rootContact r} {n : ℕ}
    (S : Finset (AvoidingLabel r x n)) (hS : AvoidingFace r x n S) :
    AvoidingFace r x n (insert (faceCenter S hS) S) := by
  classical
  obtain ⟨y,hyC,hyS⟩ := faceCenter_common_point S hS
  refine ⟨Finset.insert_nonempty _ _,⟨y,?_⟩⟩
  intro B hB
  rw [Finset.mem_insert] at hB
  rcases hB with rfl|hB
  · exact hyC
  · exact hyS B hB

theorem faceCenter_meets_member {r : Fin 12} {x : rootContact r} {n : ℕ}
    (S : Finset (AvoidingLabel r x n)) (hS : AvoidingFace r x n S)
    (B : AvoidingLabel r x n) (hB : B ∈ S) :
    AvoidingMeet r x n (faceCenter S hS) B := by
  obtain ⟨y,hyC,hyS⟩ := faceCenter_common_point S hS
  exact ⟨y,hyC,hyS B hB⟩

noncomputable def avoidingFaces (r : Fin 12) (x : rootContact r) (n : ℕ) :
    NerveCollapse.Faces (AvoidingLabel r x n) := by
  classical
  exact Finset.univ.filter (AvoidingFace r x n)

theorem mem_avoidingFaces_iff (r : Fin 12) (x : rootContact r) (n : ℕ)
    (S : Finset (AvoidingLabel r x n)) :
    S ∈ avoidingFaces r x n ↔ AvoidingFace r x n S := by
  classical
  simp [avoidingFaces]

def avoidingNerve (r : Fin 12) (x : rootContact r) (n : ℕ) :
    Set (AvoidingLabel r x n → ℝ) :=
  NerveCollapse.realization (avoidingFaces r x n)

noncomputable def pairFaceSet {r : Fin 12} {x : rootContact r} {n : ℕ}
    (A B : AvoidingLabel r x n) : Finset (AvoidingLabel r x n) := by
  classical
  exact {A,B}

@[simp] theorem mem_pairFaceSet {r : Fin 12} {x : rootContact r} {n : ℕ}
    (A B C : AvoidingLabel r x n) :
    C ∈ pairFaceSet A B ↔ C=A ∨ C=B := by
  classical
  simp [pairFaceSet,eq_comm]

theorem avoidingMeet_iff_pairFace (r : Fin 12) (x : rootContact r)
    (n : ℕ) (A B : AvoidingLabel r x n) :
    AvoidingMeet r x n A B ↔ AvoidingFace r x n (pairFaceSet A B) := by
  constructor
  · rintro ⟨y,hyA,hyB⟩
    refine ⟨⟨A,by simp⟩,⟨y,?_⟩⟩
    intro C hC
    rcases (mem_pairFaceSet A B C).1 hC with rfl|rfl
    · exact hyA
    · exact hyB
  · rintro ⟨_,y,hy⟩
    exact ⟨y,hy A (by simp),hy B (by simp)⟩

end RauzyN4.PunctureGeometry
