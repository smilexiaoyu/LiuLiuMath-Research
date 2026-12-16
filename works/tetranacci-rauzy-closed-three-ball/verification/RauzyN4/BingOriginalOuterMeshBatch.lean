import RauzyN4.BingFiniteOuterCoverage
import RauzyN4.BingOriginalFiniteTaskBatch

noncomputable section
open Set Metric Topology TopologicalSpace

namespace RauzyN4.BingOriginalOuterMeshBatch
open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedOpenHit
open BingFiniteOuterCoverage BingOriginalFiniteTaskBatch R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

/-- Select the boundary mesh before the seed and all the tolerances. The
calibrated stage has a thin omitted physical layer. It specifies a finite
batch of genuinely unhit basis members independently of the next changes.
One actual successor hits all those members and keeps the preceding carrier.
The block's budgets are the explicit whole-working-region budgets; the
local comparison tolerances of the mesh are a separate quantified input. -/
theorem actual_batch_for_outer_mesh {𝓑 : Set (Set E)} (h𝓑 : IsTopologicalBasis 𝓑)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (Q : Finset E) (leb : ℝ), 0 < leb ∧ (Q : Set E) ⊆ range e ∧
      (∀ x ∈ range e, ∃ q ∈ Q, ball x leb ⊆ ball q μ) ∧
      ∀ a ∈ euclideanInside, ∀ (Ω : Set E), IsOpen Ω → range e ⊆ Ω →
        ∀ ε α β : ℝ, 0 < ε → 0 < α → 0 < β →
        ∃ (t : Stage {a} univ) (V O : ↥(Q : Set E) → Set E) (p : ↥(Q : Set E) → S2),
          euclideanTile \ interior t.carrier ⊆ thickening ε (range e) ∧
          (∀ q : ↥(Q : Set E), IsOpen (V q) ∧ q.val ∈ V q ∧ O q ∈ 𝓑 ∧
            (O q).Nonempty ∧ O q ⊆ V q ∩ euclideanInside ∧ Disjoint (V q) t.carrier ∧
            ∀ y ∈ V q, dist y (t.chart (p q).val) < α ∧ dist (t.chart.symm y) (p q).val < β) ∧
          ∃ (u : Stage {a} univ) (_b : ActualPaidBlock Ω (euclideanInside \ {a}) t u
              (2*(diam euclideanTile+1)) (2*(diam (t.chart.symm '' euclideanTile)+1))),
            t.carrier ⊂ u.carrier ∧ ∀ q, (O q ∩ u.carrier).Nonempty := by
  classical
  obtain ⟨Q,leb,hleb,hQ,mesh,select⟩ := finite_outer_certificate h𝓑 hμ
  refine ⟨Q,leb,hleb,hQ,mesh,?_⟩
  intro a ha Ω hΩ heΩ ε α β hε hα hβ
  obtain ⟨_,t,_,_,_,_,_,_,outer,_,cells⟩ := select a ha ε α β hε hα hβ
  have assign (q : ↥(Q : Set E)) := cells q.val q.property
  choose p V O data using assign
  refine ⟨t,V,O,p,outer,data,?_⟩
  let tasks := (Finset.univ : Finset ↥(Q : Set E)).image O
  have good (A : Set E) (hA : A ∈ tasks) : (A ∩ euclideanInside).Nonempty := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨z,hz⟩ := (data q).2.2.2.1
    exact ⟨z,hz,((data q).2.2.2.2.1 hz).2⟩
  obtain ⟨u,b,inc,served⟩ := original_serves_arbitrary_finite_batch t hΩ heΩ tasks good
  exact ⟨u,b,inc,fun q => served (O q) (Finset.mem_image_of_mem O (Finset.mem_univ q))⟩

end RauzyN4.BingOriginalOuterMeshBatch

