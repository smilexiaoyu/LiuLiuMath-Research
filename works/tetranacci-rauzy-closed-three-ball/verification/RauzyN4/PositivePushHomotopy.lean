import RauzyN4.OriginalFaithfulSlabRelativeAnnulus

/-!
A positive-time inward push reflects homotopy of maps whose values already
lie in the interior.  End maps remain the same actual maps.  The actual
slab consumer constructs the push internally from the same triangulation.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval

namespace RauzyN4.PositivePushHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Homotopies between interior-valued maps can be kept in the interior.
No compactness or connectivity of the source is required. -/
theorem homotopic_interior_of_positive_push
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {K : Set X} (r : C(I × K, K))
    (hr0 : ∀ x, r (0, x) = x)
    (hrpos : ∀ t : I, 0 < t.val → ∀ x, (r (t, x)).val ∈ interior K)
    (f g : C(A, interior K))
    (h : ((ContinuousMap.inclusion interior_subset : C(interior K, K)).comp f).Homotopic
      ((ContinuousMap.inclusion interior_subset : C(interior K, K)).comp g)) :
    f.Homotopic g := by
  let ι : C(interior K, K) := ContinuousMap.inclusion interior_subset
  let p : C(K, interior K) :=
    ⟨fun x => ⟨(r (1, x)).val, hrpos 1 (by norm_num) x⟩,
      (continuous_subtype_val.comp (r.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hfpush (a : C(A, interior K)) : a.Homotopic (p.comp (ι.comp a)) := by
    have hmem (q : I × A) : (r (q.1, ι (a q.2))).val ∈ interior K := by
      by_cases ht : 0 < q.1.val
      · exact hrpos q.1 ht (ι (a q.2))
      · have hz : q.1 = 0 :=
          Subtype.ext (le_antisymm (le_of_not_gt ht) q.1.property.1)
        rw [hz, hr0]
        exact (a q.2).property
    refine ⟨{
      toFun := fun q => ⟨(r (q.1, ι (a q.2))).val, hmem q⟩
      continuous_toFun := (continuous_subtype_val.comp
        (r.continuous.comp (continuous_fst.prodMk
          (ι.continuous.comp (a.continuous.comp continuous_snd))))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      change (r (0, ι (a x))).val = (a x).val
      exact congrArg (fun y : K => y.val) (hr0 (ι (a x)))
    · intro x
      rfl
  exact (hfpush f).trans
    (((ContinuousMap.Homotopic.refl p).comp h).trans (hfpush g).symm)

end RauzyN4.PositivePushHomotopy

namespace RauzyN4.OriginalFaithfulEndSystem

open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open FiniteCapDecomposition OriginalFaithfulTailCollar GeometricEngulfingGoal

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

/-- Homotopy of maps into the same actual slab interior is detected by
the literal inclusion into the same closed slab. -/
theorem System.homotopic_interior_iff (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    {A : Type*} [TopologicalSpace A]
    (f g : C(A, interior (d.slab j k i))) :
    f.Homotopic g ↔
      ((ContinuousMap.inclusion interior_subset :
        C(interior (d.slab j k i), d.slab j k i)).comp f).Homotopic
      ((ContinuousMap.inclusion interior_subset :
        C(interior (d.slab j k i), d.slab j k i)).comp g) := by
  constructor
  · intro h
    exact (ContinuousMap.Homotopic.refl
      (ContinuousMap.inclusion interior_subset :
        C(interior (d.slab j k i), d.slab j k i))).comp h
  · intro h
    obtain ⟨r, hr0, hrpos⟩ := d.exists_positive_inward_push hjk i
    exact PositivePushHomotopy.homotopic_interior_of_positive_push r hr0 hrpos f g h

/-- An actual annular homotopy with interior-valued ends can be replaced
by one taking all values in the same slab interior, preserving both ends. -/
theorem System.exists_interior_annular_map (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (α β : freeLoop (interior (d.slab j k i)))
    (H : C(I × loopCircle, d.slab j k i))
    (h0 : ∀ θ, H (0, θ) =
      (ContinuousMap.inclusion interior_subset :
        C(interior (d.slab j k i), d.slab j k i)) (α θ))
    (h1 : ∀ θ, H (1, θ) =
      (ContinuousMap.inclusion interior_subset :
        C(interior (d.slab j k i), d.slab j k i)) (β θ)) :
    ∃ G : C(I × loopCircle, interior (d.slab j k i)),
      (∀ θ, G (0, θ) = α θ) ∧ (∀ θ, G (1, θ) = β θ) := by
  have h : ((ContinuousMap.inclusion interior_subset :
      C(interior (d.slab j k i), d.slab j k i)).comp α).Homotopic
      ((ContinuousMap.inclusion interior_subset :
      C(interior (d.slab j k i), d.slab j k i)).comp β) :=
    ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := h0
      map_one_left := h1
    }⟩
  obtain ⟨G⟩ := (d.homotopic_interior_iff hjk i α β).mpr h
  exact ⟨G.toContinuousMap, G.apply_zero, G.apply_one⟩

end RauzyN4.OriginalFaithfulEndSystem
