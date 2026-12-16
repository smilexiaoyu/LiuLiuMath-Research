import RauzyN4.R148ReferenceZonotope
import RauzyN4.RootNerve

/-! Exact finite labels for the twelve directed faces of the balanced
reference cube quotient used in R148 §9.

The pair `(i,j)` denotes the source face `t i = 1`, `t j = 0`.  The
corresponding original root is `e_i-e_j`; the table below is therefore the
actual `rootAt` order from `RootNerve`, rather than a relabeling inferred from
the cardinality 86 alone. -/
noncomputable section
open Set
namespace RauzyN4.R148Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

/-- The twelve ordered distinct coordinate pairs in the exact `rootAt` order. -/
def facetPair : Fin 12 → Fin 4 × Fin 4 :=
  ![(3,0),(2,0),(1,0),(3,1),(2,1),(3,2),
    (2,3),(1,2),(1,3),(0,1),(0,2),(0,3)]

/-- The integral vector `e_i-e_j` attached to a directed face `(i,j)`. -/
def facetVector (i j : Fin 4) : Z4 :=
  fun k => if k = i then 1 else if k = j then -1 else 0

/-- A family is source-compatible exactly when no coordinate is prescribed
both as a 1-coordinate and as a 0-coordinate. -/
def facetCompatible (U : Finset (Fin 12)) : Prop :=
  ∀ r ∈ U, ∀ s ∈ U, (facetPair r).1 ≠ (facetPair s).2

theorem facetPair_ne (r : Fin 12) :
    (facetPair r).1 ≠ (facetPair r).2 := by
  fin_cases r <;> decide

theorem facetPair_injective : Function.Injective facetPair := by
  decide

abbrev distinctFacetPairTarget :=
  {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

def distinctFacetPair (r : Fin 12) : distinctFacetPairTarget :=
  ⟨facetPair r, facetPair_ne r⟩

theorem distinctFacetPair_surjective : Function.Surjective distinctFacetPair := by
  decide

def distinctPairs : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)

theorem facetPair_image :
    Finset.univ.image facetPair = distinctPairs := by
  decide

theorem rootAt_eq_facetVector : ∀ r : Fin 12,
    rootAt r = facetVector (facetPair r).1 (facetPair r).2 := by
  decide

/- The periodic-star membership of a root is exactly the Boolean face
   condition.  This is the finite bridge from the actual root labels to the
   source cube faces. -/
theorem rootAt_mem_periodicStar_iff : ∀ (r : Fin 12) (a : Fin 4 → Bool),
    rootAt r ∈ periodicStar a ↔
      (a (facetPair r).1 = true ∧ a (facetPair r).2 = false) := by
  decide

/-- The exact 86-family comparison: no counting-only surrogate is used. -/
theorem allowedRootFamilies_iff : ∀ U : Finset (Fin 12),
    U ∈ allowedRootFamilies ↔ U.Nonempty ∧ facetCompatible U := by
  unfold facetCompatible
  intro U
  change U ∈
      (nontrivialPeriods.biUnion (fun a => (rootIndices a).powerset)).erase ∅ ↔
    U.Nonempty ∧ (∀ r ∈ U, ∀ s ∈ U, (facetPair r).1 ≠ (facetPair s).2)
  constructor
  · intro hU
    obtain ⟨hUne, hUbi⟩ := Finset.mem_erase.mp hU
    have hUnonempty : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUne
    refine ⟨hUnonempty, ?_⟩
    obtain ⟨a, ha, hUpow⟩ := Finset.mem_biUnion.mp hUbi
    have hUsub : U ⊆ rootIndices a := Finset.mem_powerset.mp hUpow
    intro r hr s hs hrs
    have hrstar : rootAt r ∈ periodicStar a :=
      (Finset.mem_filter.mp (hUsub hr)).2
    have hsstar : rootAt s ∈ periodicStar a :=
      (Finset.mem_filter.mp (hUsub hs)).2
    have hrface := (rootAt_mem_periodicStar_iff r a).mp hrstar
    have hsface := (rootAt_mem_periodicStar_iff s a).mp hsstar
    have htrue : a (facetPair s).2 = true := by
      simpa [hrs] using hrface.1
    have hfalse : a (facetPair s).2 = false := hsface.2
    have : (true : Bool) = false := htrue.symm.trans hfalse
    cases this
  · rintro ⟨hUnonempty, hcompat⟩
    apply Finset.mem_erase.mpr
    refine ⟨hUnonempty.ne_empty, ?_⟩
    let a : Fin 4 → Bool :=
      fun k => decide (∃ r ∈ U, (facetPair r).1 = k)
    have ha : a ∈ nontrivialPeriods := by
      simp only [nontrivialPeriods, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨r, hr⟩ := hUnonempty
      have htrue : a (facetPair r).1 = true := by
        simp only [a, decide_eq_true_eq]
        exact ⟨r, hr, rfl⟩
      have hfalse : a (facetPair r).2 = false := by
        simp only [a, decide_eq_false_iff_not]
        intro hbad
        obtain ⟨s, hs, hEq⟩ := hbad
        exact (hcompat s hs r hr) hEq
      exact ⟨⟨(facetPair r).1, htrue⟩, ⟨(facetPair r).2, hfalse⟩⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_powerset.mpr ?_⟩
    intro r hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ r, ?_⟩
    apply (rootAt_mem_periodicStar_iff r a).mpr
    constructor
    · simp only [a, decide_eq_true_eq]
      exact ⟨r, hr, rfl⟩
    · simp only [a, decide_eq_false_iff_not]
      intro hbad
      obtain ⟨s, hs, hEq⟩ := hbad
      exact (hcompat s hs r hr) hEq

end RauzyN4.R148Reference
