import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
import Mathlib.Tactic

/-!
Research candidate; native elaboration and foundation audit are pending.

Choose a relatively compact open working domain before any later
polyhedral surface is known. The domain is the union of interiors of
finitely many compact convex three-dimensional PL balls. Its complement
in every later polyhedron is polyhedral, by actual finite induction using
the paid single-ball complement theorem.

An arbitrary additional set O need not be polyhedral. If the later
polyhedron S is contained in O, then S minus (W intersect O) equals
S minus W. No polyhedral claim is made without that containment.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPolyhedralWorkingDomain

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

private theorem polyhedral_complement_of_finite_ball_interiors
    {ι : Type} [Finite ι] {P : Set Space3} (hP : IsPolyhedron P)
    (B : ι → Set Space3) (hB : ∀ i, IsPLBall 3 (B i)) :
    IsPolyhedron (P \ ⋃ i, interior (B i)) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  have hind : ∀ t : Finset ι, IsPolyhedron (P \ ⋃ i ∈ t, interior (B i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hP
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert]
      convert ih.sdiff_interior_of_isPLBall (hB i) using 1
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
  simpa only [Finset.mem_univ, iUnion_true] using hind Finset.univ

/-- Produce a fixed open neighborhood whose compact closure stays in U
and whose complements in all future polyhedra are genuinely polyhedral. -/
theorem exists_open_working_domain_with_universal_polyhedral_complements
    {C U : Set Space3} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ W : Set Space3, IsOpen W ∧ C ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      ∀ (O S : Set Space3), IsPolyhedron S → S ⊆ O →
        IsPolyhedron (S \ (W ∩ O)) := by
  classical
  have hboxes : ∀ x : C, ∃ B : Set Space3,
      IsHPolytope B ∧ B ⊆ U ∧ (x : Space3) ∈ interior B := by
    intro x
    obtain ⟨B, hB, hBU, hBx⟩ :=
      exists_isHPolytope_subset_mem_nhds (hU.mem_nhds (hCU x.property))
    exact ⟨B, hB, hBU, mem_interior_iff_mem_nhds.mpr hBx⟩
  choose B hB hBU hxB using hboxes
  have hcover : C ⊆ ⋃ x : C, interior (B x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun x : C => interior (B x)) (fun _ => isOpen_interior) hcover
  let W : Set Space3 := ⋃ i : ↥t, interior (B i.val)
  let K : Set Space3 := ⋃ i : ↥t, B i.val
  have hK : IsCompact K := isCompact_iUnion fun i : ↥t => (hB i.val).isCompact
  have hWK : W ⊆ K := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, interior_subset hi⟩
  have hclK : closure W ⊆ K := closure_minimal hWK hK.isClosed
  have hKU : K ⊆ U := iUnion_subset fun i : ↥t => hBU i.val
  have hballs : ∀ i : ↥t, IsPLBall 3 (B i.val) := by
    intro i
    simpa [Space3] using
      (hB i.val).isPLBall ⟨i.val.val, hxB i.val⟩
  refine ⟨W, isOpen_iUnion (fun _ => isOpen_interior), ?_,
    hK.of_isClosed_subset isClosed_closure hclK, hclK.trans hKU, ?_⟩
  · intro x hx
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hxi⟩
  · intro O S hS hSO
    have heq : S \ (W ∩ O) = S \ W := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, fun hxW => hx.2 ⟨hxW, hSO hx.1⟩⟩
      · intro hx
        exact ⟨hx.1, fun h => hx.2 h.1⟩
    rw [heq]
    exact polyhedral_complement_of_finite_ball_interiors hS
      (fun i : ↥t => B i.val) hballs

end RauzyN4.BingPolyhedralWorkingDomain
