import RauzyN4.Neighbors
import RauzyN4.R148CarryInputVectors

/-!
  Finite native-coordinate certificates for the six complete singleton
  stars in the frozen R148 replay.

  The JSON artifact is provenance only.  Every adjacency edge below is
  recomputed through `R148CarryCoordinates.toNative` and every deleted
  graph receives explicit `Relation.ReflTransGen` routes to/from a hub.
  This file intentionally stops before the actual-point incident-star
  binding and before any open-side portal or M0 conclusion.
  artifact SHA256: 8c5ae4bc7ccbadfcf47b6ddbebd045dfc14c1ce86830d283e69d3e831eac56e1
-/
noncomputable section
namespace RauzyN4.R148ExteriorSingletonStars
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

open RauzyN4.R148CarryCoordinates

/-- The six labels of each complete singleton anchor star, in the
    artifact's central-first order.  Coordinates are archive coordinates;
    all contact tests use the proved `toNative` change of coordinates. -/
def starTable : Fin 6 → Fin 6 → Z4 :=
  ![
    ![![0,0,0,0],![-1,-2,-1,0],![-1,-1,-1,0],![-1,-1,0,0],![0,-1,-1,0],![0,-1,0,0]],
    ![![0,0,0,0],![-1,-1,-1,0],![-1,0,-1,0],![-1,0,0,0],![0,0,-1,0],![0,1,0,0]],
    ![![0,0,0,0],![-1,-1,0,0],![-1,0,0,0],![-1,0,1,0],![0,0,1,0],![0,1,1,0]],
    ![![0,0,0,0],![0,-1,-1,0],![0,0,-1,0],![1,0,-1,0],![1,0,0,0],![1,1,0,0]],
    ![![0,0,0,0],![0,-1,0,0],![0,0,1,0],![1,0,0,0],![1,0,1,0],![1,1,1,0]],
    ![![0,0,0,0],![0,1,0,0],![0,1,1,0],![1,1,0,0],![1,1,1,0],![1,2,1,0]]
  ]

def starLabel (s : Fin 6) (i : Fin 6) : Z4 := starTable s i

def starMembers (s : Fin 6) : Finset Z4 :=
  (Finset.univ : Finset (Fin 6)).image (starLabel s)

theorem starMember_mem (s i : Fin 6) : starLabel s i ∈ starMembers s := by
  simp [starMembers]

theorem starLabel_injective (s : Fin 6) : Function.Injective (starLabel s) := by
  fin_cases s <;> decide +kernel

theorem starMembers_card (s : Fin 6) : (starMembers s).card = 6 := by
  fin_cases s <;> decide +kernel

def singletonIndex : Fin 6 → Fin 6 := ![1,2,3,3,4,5]
def singletonRoot (s : Fin 6) : Z4 := starLabel s (singletonIndex s)

theorem singletonRoot_native_balanced : ∀ s,
    R148CarryCoordinates.toNative (singletonRoot s) ∈ sixBalanced := by
  intro s
  fin_cases s <;> decide +kernel

theorem noncentral_label_native_neighbor : ∀ s i, i ≠ (0 : Fin 6) →
    Neighbor (R148CarryCoordinates.toNative (starLabel s i)) := by
  have hh : ∀ (s i : Fin 6), i ≠ (0 : Fin 6) →
      R148CarryCoordinates.toNative (starLabel s i) ∈ eighteenShifts := by
    decide +kernel
  intro s i hi
  exact (neighbor_iff_eighteen _).mpr (hh s i hi)

/-- Native difference of two archive-coordinate star labels. -/
def nativeDifference (s i j : Fin 6) : Z4 :=
  R148CarryCoordinates.toNative (starLabel s i - starLabel s j)

/-- Exactly the non-singleton face relation used by the frozen checker.
    The central symmetry of `twelveRoots` makes the orientation immaterial;
    the generated paths nevertheless retain an explicit orientation. -/
def nonSingletonAdj (s : Fin 6) (i j : Fin 6) : Prop :=
  i ≠ j ∧ nativeDifference s i j ∈ twelveRoots

instance nonSingletonAdj_decidable (s i j : Fin 6) :
    Decidable (nonSingletonAdj s i j) := by
  unfold nonSingletonAdj
  infer_instance

def starNeighbors (s i : Fin 6) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter (fun j => nonSingletonAdj s i j)

def starEdges (s : Fin 6) : Finset (Fin 6 × Fin 6) :=
  (Finset.univ : Finset (Fin 6 × Fin 6)).filter
    (fun e => e.1.val < e.2.val ∧ nonSingletonAdj s e.1 e.2)

theorem nonSingletonAdj_symm (s i j : Fin 6) :
    nonSingletonAdj s i j ↔ nonSingletonAdj s j i := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem starDegree_four : ∀ s i, (starNeighbors s i).card = 4 := by
  intro s i; fin_cases s <;> fin_cases i <;> decide +kernel

theorem starEdge_card : ∀ s, (starEdges s).card = 12 := by
  intro s; fin_cases s <;> decide +kernel

theorem nonSingletonAdj_neighbor {s i j : Fin 6}
    (h : nonSingletonAdj s i j) : Neighbor (nativeDifference s i j) := by
  have h18 : nativeDifference s i j ∈ eighteenShifts := by
    rw [(shifts_split).1]
    exact Finset.mem_union.mpr (Or.inl h.2)
  exact ⟨(eighteen_a3_ne_zero h18).1,
    (eighteen_a3_ne_zero h18).2, eighteen_contact h18⟩

theorem nonSingletonAdj_contact {s i j : Fin 6}
    (h : nonSingletonAdj s i j) : Contact (nativeDifference s i j) :=
  (nonSingletonAdj_neighbor h).2.2

theorem nonSingletonAdj_intersection {s i j : Fin 6}
    (h : nonSingletonAdj s i j) :
    (originalTile ∩ translatedTile (nativeDifference s i j)).Nonempty :=
  (contact_iff_intersection _).mp (nonSingletonAdj_contact h)

/-- A member-level edge relation retaining its finite star provenance. -/
def memberAdj (s : Fin 6) (u v : Z4) : Prop :=
  ∃ i j, u = starLabel s i ∧ v = starLabel s j ∧ nonSingletonAdj s i j

def deletedMembers (s d : Fin 6) : Finset Z4 :=
  (starMembers s).erase (starLabel s d)

def deletionAdj (s d i j : Fin 6) : Prop :=
  i ≠ d ∧ j ≠ d ∧ nonSingletonAdj s i j

instance deletionAdj_decidable (s d i j : Fin 6) :
    Decidable (deletionAdj s d i j) := by
  unfold deletionAdj
  infer_instance

def deletedMemberAdj (s d : Fin 6) (u v : Z4) : Prop :=
  ∃ i j, u = starLabel s i ∧ v = starLabel s j ∧ deletionAdj s d i j

theorem deleted_member_mem {s d i : Fin 6} (hi : i ≠ d) :
    starLabel s i ∈ deletedMembers s d := by
  have hne : starLabel s i ≠ starLabel s d := by
    intro h; exact hi (starLabel_injective s h)
  simp [deletedMembers, starMember_mem, hne]

theorem member_reflTransGen_of_index_route
    {s d i j : Fin 6}
    (h : Relation.ReflTransGen (deletionAdj s d) i j) :
    Relation.ReflTransGen (deletedMemberAdj s d)
      (starLabel s i) (starLabel s j) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hstep hedge ih =>
    exact Relation.ReflTransGen.tail ih ⟨b, c, rfl, rfl, hedge⟩

/-- A deletion certificate is a literal two-sided spanning tree rooted at
    `hub`; no `Connected` proposition or graph cardinality is used. -/
structure DeletedStarCertificate (s d : Fin 6) where
  hub : Fin 6
  hub_ne : hub ≠ d
  toHub : ∀ v, v ≠ d →
    Relation.ReflTransGen (deletionAdj s d) v hub
  fromHub : ∀ v, v ≠ d →
    Relation.ReflTransGen (deletionAdj s d) hub v
def deletionCertificate_00_00 : DeletedStarCertificate (0 : Fin 6) (0 : Fin 6) := {
  hub := (1 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (5 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (0 : Fin 6) (1 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_00_01 : DeletedStarCertificate (0 : Fin 6) (1 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (1 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_00_02 : DeletedStarCertificate (0 : Fin 6) (2 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (2 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_00_03 : DeletedStarCertificate (0 : Fin 6) (3 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (3 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_00_04 : DeletedStarCertificate (0 : Fin 6) (4 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (4 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_00_05 : DeletedStarCertificate (0 : Fin 6) (5 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim,
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (0 : Fin 6) (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
}

def deletionCertificate_01_00 : DeletedStarCertificate (1 : Fin 6) (0 : Fin 6) := {
  hub := (1 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (5 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (0 : Fin 6) (2 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_01_01 : DeletedStarCertificate (1 : Fin 6) (1 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (2 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (3 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (1 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_01_02 : DeletedStarCertificate (1 : Fin 6) (2 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (2 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_01_03 : DeletedStarCertificate (1 : Fin 6) (3 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (3 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_01_04 : DeletedStarCertificate (1 : Fin 6) (4 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (4 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_01_05 : DeletedStarCertificate (1 : Fin 6) (5 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim,
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (1 : Fin 6) (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
}

def deletionCertificate_02_00 : DeletedStarCertificate (2 : Fin 6) (0 : Fin 6) := {
  hub := (1 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (5 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (0 : Fin 6) (2 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_02_01 : DeletedStarCertificate (2 : Fin 6) (1 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (3 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (2 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (1 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_02_02 : DeletedStarCertificate (2 : Fin 6) (2 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (2 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_02_03 : DeletedStarCertificate (2 : Fin 6) (3 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (3 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_02_04 : DeletedStarCertificate (2 : Fin 6) (4 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (4 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_02_05 : DeletedStarCertificate (2 : Fin 6) (5 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim,
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (2 : Fin 6) (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
}

def deletionCertificate_03_00 : DeletedStarCertificate (3 : Fin 6) (0 : Fin 6) := {
  hub := (1 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (5 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (0 : Fin 6) (2 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_03_01 : DeletedStarCertificate (3 : Fin 6) (1 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (3 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (2 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (1 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_03_02 : DeletedStarCertificate (3 : Fin 6) (2 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (2 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_03_03 : DeletedStarCertificate (3 : Fin 6) (3 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (3 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_03_04 : DeletedStarCertificate (3 : Fin 6) (4 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (4 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_03_05 : DeletedStarCertificate (3 : Fin 6) (5 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim,
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (3 : Fin 6) (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
}

def deletionCertificate_04_00 : DeletedStarCertificate (4 : Fin 6) (0 : Fin 6) := {
  hub := (1 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (5 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (0 : Fin 6) (2 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_04_01 : DeletedStarCertificate (4 : Fin 6) (1 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (4 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (2 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (1 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_04_02 : DeletedStarCertificate (4 : Fin 6) (2 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (2 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_04_03 : DeletedStarCertificate (4 : Fin 6) (3 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (3 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_04_04 : DeletedStarCertificate (4 : Fin 6) (4 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (5 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (4 : Fin 6) (0 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_04_05 : DeletedStarCertificate (4 : Fin 6) (5 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (4 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim,
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (4 : Fin 6) (5 : Fin 6) (1 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact (hv rfl).elim
}

def deletionCertificate_05_00 : DeletedStarCertificate (5 : Fin 6) (0 : Fin 6) := {
  hub := (1 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (3 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (4 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (2 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (5 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl),
  fromHub := by
      intro v hv
      fin_cases v
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (1 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (1 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (2 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl))
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (0 : Fin 6) (1 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl)
}

def deletionCertificate_05_01 : DeletedStarCertificate (5 : Fin 6) (1 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (5 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (1 : Fin 6) (2 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_05_02 : DeletedStarCertificate (5 : Fin 6) (2 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (5 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (2 : Fin 6) (1 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_05_03 : DeletedStarCertificate (5 : Fin 6) (3 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (5 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (3 : Fin 6) (1 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_05_04 : DeletedStarCertificate (5 : Fin 6) (4 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (5 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)),
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (4 : Fin 6) (1 : Fin 6) (5 : Fin 6)) (Relation.ReflTransGen.refl))
}

def deletionCertificate_05_05 : DeletedStarCertificate (5 : Fin 6) (5 : Fin 6) := {
  hub := (0 : Fin 6),
  hub_ne := by decide +kernel,
  toHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (1 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (2 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (3 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (4 : Fin 6) (0 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim,
  fromHub := by
      intro v hv
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (0 : Fin 6) (1 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (0 : Fin 6) (2 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (0 : Fin 6) (3 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact Relation.ReflTransGen.head (by decide +kernel : deletionAdj (5 : Fin 6) (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)) (Relation.ReflTransGen.refl)
      · exact (hv rfl).elim
}


theorem deletedStar_route {s d : Fin 6}
    (c : DeletedStarCertificate s d) {i j : Fin 6}
    (hi : i ≠ d) (hj : j ≠ d) :
    Relation.ReflTransGen (deletionAdj s d) i j :=
  (c.toHub i hi).trans (c.fromHub j hj)

theorem deletionCertificate_nonempty (s d : Fin 6) : Nonempty (DeletedStarCertificate s d) := by
  fin_cases s <;> fin_cases d
  · exact ⟨deletionCertificate_00_00⟩
  · exact ⟨deletionCertificate_00_01⟩
  · exact ⟨deletionCertificate_00_02⟩
  · exact ⟨deletionCertificate_00_03⟩
  · exact ⟨deletionCertificate_00_04⟩
  · exact ⟨deletionCertificate_00_05⟩
  · exact ⟨deletionCertificate_01_00⟩
  · exact ⟨deletionCertificate_01_01⟩
  · exact ⟨deletionCertificate_01_02⟩
  · exact ⟨deletionCertificate_01_03⟩
  · exact ⟨deletionCertificate_01_04⟩
  · exact ⟨deletionCertificate_01_05⟩
  · exact ⟨deletionCertificate_02_00⟩
  · exact ⟨deletionCertificate_02_01⟩
  · exact ⟨deletionCertificate_02_02⟩
  · exact ⟨deletionCertificate_02_03⟩
  · exact ⟨deletionCertificate_02_04⟩
  · exact ⟨deletionCertificate_02_05⟩
  · exact ⟨deletionCertificate_03_00⟩
  · exact ⟨deletionCertificate_03_01⟩
  · exact ⟨deletionCertificate_03_02⟩
  · exact ⟨deletionCertificate_03_03⟩
  · exact ⟨deletionCertificate_03_04⟩
  · exact ⟨deletionCertificate_03_05⟩
  · exact ⟨deletionCertificate_04_00⟩
  · exact ⟨deletionCertificate_04_01⟩
  · exact ⟨deletionCertificate_04_02⟩
  · exact ⟨deletionCertificate_04_03⟩
  · exact ⟨deletionCertificate_04_04⟩
  · exact ⟨deletionCertificate_04_05⟩
  · exact ⟨deletionCertificate_05_00⟩
  · exact ⟨deletionCertificate_05_01⟩
  · exact ⟨deletionCertificate_05_02⟩
  · exact ⟨deletionCertificate_05_03⟩
  · exact ⟨deletionCertificate_05_04⟩
  · exact ⟨deletionCertificate_05_05⟩

def deletionCertificate (s d : Fin 6) : DeletedStarCertificate s d :=
  Classical.choice (deletionCertificate_nonempty s d)

theorem all36_deletion_route {s d i j : Fin 6}
    (hi : i ≠ d) (hj : j ≠ d) :
    Relation.ReflTransGen (deletionAdj s d) i j :=
  deletedStar_route (deletionCertificate s d) hi hj

theorem all36_deleted_member_route {s d i j : Fin 6}
    (hi : i ≠ d) (hj : j ≠ d) :
    Relation.ReflTransGen (deletedMemberAdj s d)
      (starLabel s i) (starLabel s j) :=
  member_reflTransGen_of_index_route (all36_deletion_route hi hj)

/- Actual-incident binding intentionally remains separate.  The next
   geometric bridge must identify every real boundary point's complete
   incident label set with a translate of one of these six finite stars,
   then use `nonSingletonAdj_intersection` plus the root-face portal
   theorem.  This staging file makes no such all-point assumption. -/

end RauzyN4.R148ExteriorSingletonStars
