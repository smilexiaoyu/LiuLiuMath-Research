import RauzyN4.OriginalRootIntegralHomology
import RauzyN4.SingularRelativeNaturality
import RauzyN4.RootPointAtlas

/-! Actual integral local pairs at EVERY point of ALL twelve original roots.
The quotient is C_*(rootContact r;Z)/C_*(rootContact r minus {x};Z).
This is a reduction theorem, NOT the point-type classification or disk theorem. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
namespace RauzyN4.OriginalIntegralHomology
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A genuine point deletion within the original root, not an ambient complement. -/
def puncturedRoot (r : Fin 12) (x : rootContact r) : Set (rootSpace r) := {y | y ≠ x}

abbrev puncturedRootHomology (r : Fin 12) (x : rootContact r) (n : ℕ) : ModuleCat.{0} ℤ :=
  IntegerHomology.homology (TopCat.of (puncturedRoot r x)) n

abbrev rootLocalChains (r : Fin 12) (x : rootContact r) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  IntegerHomology.relativeChains (rootSpace r) (puncturedRoot r x)

abbrev rootLocalHomology (r : Fin 12) (x : rootContact r) (n : ℕ) : ModuleCat.{0} ℤ :=
  IntegerHomology.relativeHomology (rootSpace r) (puncturedRoot r x) n

@[simp] theorem mem_puncturedRoot (r : Fin 12) (x y : rootContact r) :
    y ∈ puncturedRoot r x ↔ y ≠ x := Iff.rfl

theorem original_puncture_pair_shortExact (r : Fin 12) (x : rootContact r) :
    (IntegerHomology.pairSequence (rootSpace r) (puncturedRoot r x)).ShortExact :=
  IntegerHomology.pairSequence_shortExact _ _

/-- Both ambient vanishing hypotheses are discharged by the VERIFIED original
root contraction. No unknown contractibility, disk or manifold input remains. -/
def original_local_dimension_shift (r : Fin 12) (x : rootContact r) (n : ℕ) (hn : n ≠ 0) :
    rootLocalHomology r x (n+1) ≅ puncturedRootHomology r x n := by
  letI := OriginalExtensor.original_roots_contractible r
  exact IntegerHomology.relativeSuccIso (rootSpace r) (puncturedRoot r x) n hn

/-- The forward map is the actual connecting morphism, not an arbitrary
isomorphism selected from a rank calculation. -/
theorem original_local_dimension_shift_hom (r : Fin 12) (x : rootContact r)
    (n : ℕ) (hn : n ≠ 0) :
    (original_local_dimension_shift r x n hn).hom =
      IntegerHomology.connecting (rootSpace r) (puncturedRoot r x) n := rfl

def original_local_H2_iso_punctured_H1 (r : Fin 12) (x : rootContact r) :
    rootLocalHomology r x 2 ≅ puncturedRootHomology r x 1 :=
  original_local_dimension_shift r x 1 (by decide)

/-- In degree one only monicity is concluded, not the false H1(pair)=H0(puncture). -/
theorem original_local_H1_connecting_mono (r : Fin 12) (x : rootContact r) :
    Mono (IntegerHomology.connecting (rootSpace r) (puncturedRoot r x) 0) :=
  (original_puncture_pair_shortExact r x).mono_δ 1 0 (by simp)
    (original_root_positive_homology_zero r 1 (by decide))

theorem root_singleton_family (r : Fin 12) :
    rootJointSet {r} = rootContact r := by
  ext x
  simp [rootJointSet, jointSet, rootFamily, rootContact, translatedTile_zero]

/-- Two original periodic corners certify that the complete root is not a point. -/
theorem original_root_nontrivial (r : Fin 12) : (rootContact r).Nontrivial := by
  have h : ∀ r : Fin 12, ({r} : Finset (Fin 12)) ∈ nonpointRootFamilies := by decide
  rw [← root_singleton_family]
  exact nonpoint_root_joint_nontrivial (h r)

/-- Every original root remains NONEMPTY after deletion of any one of its points.
This does not assert that the puncture is connected or contractible. -/
theorem original_punctured_root_nonempty (r : Fin 12) (x : rootContact r) :
    (puncturedRoot r x).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := original_root_nontrivial r
  by_cases hax : (⟨a,ha⟩ : rootContact r) = x
  · refine ⟨⟨b,hb⟩, ?_⟩
    intro hbx
    exact hab (congrArg Subtype.val (hax.trans hbx.symm))
  · exact ⟨⟨a,ha⟩, hax⟩

end RauzyN4.OriginalIntegralHomology
