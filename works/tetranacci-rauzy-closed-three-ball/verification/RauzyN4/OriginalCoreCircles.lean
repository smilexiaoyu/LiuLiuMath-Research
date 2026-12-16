import RauzyN4.PerimeterSeams
import RauzyN4.RootLocalTopology
import RauzyN4.RationalProjectionInjective
import RauzyN4.CirclePunctures

/-! Genuine original circles in every complete core carrier, with exact
integer corner certificates. No disk or noncut property is assumed. -/
noncomputable section
open Set Topology
namespace RauzyN4.Noncut
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

structure MarkedCircle (A : Set R4) where
  curve : C(Circle, R4)
  injective : Function.Injective curve
  mem : ∀ t, curve t ∈ A
  corner : Fin 4 → Z4
  corner_mem : ∀ k, thirdPoint (corner k) ∈ Set.range curve

def baseCore : Fin 6 → Fin 10 := ![0,1,3,4,7,9]
def baseRoot : Fin 6 → Fin 12 := ![6,7,8,9,10,11]

theorem baseCore_eq_root (k : Fin 6) :
    coreSet (baseCore k) = rootContact (baseRoot k) := by
  have hi : rootCoreIndex (baseRoot k) = baseCore k := by fin_cases k <;> decide
  have hr : rootCoreReverse (baseRoot k) = false := by fin_cases k <;> decide
  simpa only [rootCoreTransport, hr, Bool.false_eq_true, if_false, Homeomorph.refl_apply,
    Set.image_id, hi, rootContact] using rootCoreTransport_image (baseRoot k)

def baseCircle (k : Fin 6) : MarkedCircle (coreSet (baseCore k)) where
  curve := ⟨fun t => (rootPerimeterCircle (baseRoot k) t : R4),
    continuous_subtype_val.comp (rootPerimeterCircle (baseRoot k)).continuous⟩
  injective := fun _ _ h => (rootPerimeterCircle (baseRoot k)).injective (Subtype.ext h)
  mem t := by
    rw [baseCore_eq_root]
    have sub : rootPerimeter (baseRoot k) ⊆ rootContact (baseRoot k) := by
      intro x hx
      rw [← fullRootSeam_eq_perimeter] at hx
      exact ⟨hx.1,hx.2.1⟩
    exact sub (rootPerimeterCircle (baseRoot k) t).property
  corner j := periodNumerator (perimeterMask (baseRoot k) j)
  corner_mem j := by
    have h : perimeterVertex (baseRoot k) j ∈ rootPerimeter (baseRoot k) := by
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      rw [← perimeter_left]
      exact (perimeterHomeomorph (baseRoot k) j ReversingZipper.leftEnd).property
    obtain ⟨t, ht⟩ := (rootPerimeterCircle (baseRoot k)).surjective ⟨_,h⟩
    refine ⟨t, ?_⟩
    exact (congrArg Subtype.val ht).trans (periodicPoint_as_thirdPoint _)

def childCircle (i : Fin 10) (k : Fin 3)
    (D : MarkedCircle (coreSet (coreNext i k))) : MarkedCircle (coreSet i) where
  curve := ⟨fun t => branchAffine (pairLabel (coreEdge i k)) (D.curve t),
    (continuous_branchAffine _).comp D.curve.continuous⟩
  injective := fun t u he => D.injective ((branchAffine_injOn _)
    (pairSet_plane _ (D.mem t)) (pairSet_plane _ (D.mem u)) he)
  mem t := coreChild_subset i k ⟨D.curve t,D.mem t,rfl⟩
  corner j := let l := pairLabel (coreEdge i k); (l+l+l)+integerM (D.corner j)
  corner_mem j := by
    obtain ⟨t,ht⟩ := D.corner_mem j
    exact ⟨t, by change branchAffine _ (D.curve t) = _; rw [ht,root_branch_thirdPoint]⟩

def coreCircle : (i : Fin 10) → MarkedCircle (coreSet i)
  | 0 => baseCircle 0
  | 1 => baseCircle 1
  | 2 => childCircle 2 0 (childCircle 6 0 (baseCircle 3))
  | 3 => baseCircle 2
  | 4 => baseCircle 3
  | 5 => childCircle 5 0 (baseCircle 4)
  | 6 => childCircle 6 0 (baseCircle 3)
  | 7 => baseCircle 4
  | 8 => childCircle 8 0 (baseCircle 1)
  | 9 => baseCircle 5

def slotCircle (i : Fin 10) : Fin 4 → MarkedCircle (coreSet i) :=
  Fin.cases (coreCircle i) (fun k => childCircle i k (coreCircle (coreNext i k)))

def coreCircleSet (i : Fin 10) : Set R4 := Set.range (coreCircle i).curve
def slotCircleSet (i : Fin 10) (a : Fin 4) : Set R4 := Set.range (slotCircle i a).curve

@[simp] theorem slot_zero (i : Fin 10) : slotCircleSet i 0 = coreCircleSet i := rfl
@[simp] theorem slot_succ (i : Fin 10) (k : Fin 3) :
    slotCircleSet i k.succ = branchAffine (pairLabel (coreEdge i k)) ''
      coreCircleSet (coreNext i k) := by
  exact Set.range_comp (branchAffine (pairLabel (coreEdge i k))) (coreCircle (coreNext i k)).curve

theorem coreCircle_subset (i : Fin 10) : coreCircleSet i ⊆ coreSet i := by
  rintro x ⟨t,rfl⟩; exact (coreCircle i).mem t

theorem coreCircle_puncture (i : Fin 10) (p : R4) :
    IsPathConnected (coreCircleSet i \ {p}) :=
  circle_image_puncture (coreCircle i).curve (coreCircle i).injective p

theorem slotCircle_puncture (i : Fin 10) (a : Fin 4) (p : R4) :
    IsPathConnected (slotCircleSet i a \ {p}) :=
  circle_image_puncture (slotCircle i a).curve (slotCircle i a).injective p

theorem thirdPoint_injective : Function.Injective thirdPoint := by
  intro q r h
  apply proj_integer_injective
  have he := congrArg (fun x : R4 => (3 : ℝ) • x) h
  simpa [thirdPoint,smul_smul] using he

end RauzyN4.Noncut
