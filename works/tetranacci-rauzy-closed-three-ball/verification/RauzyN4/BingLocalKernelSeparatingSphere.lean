import RauzyN4.BingLocalSideNeighborhoodKernel
import RauzyN4.BingSidePLSphereApproximation

/-!
Independent local candidate, 2026-11-18. NOT NATIVE VERIFIED.
Written only in shared Linux scratch; no Mac mutation or compilation.

This theorem produces an actual finite PL sphere separating the original
sphere from a fixed compact connected protected side set.  A single S has
the local ambient-nullity property at every original sphere point.  The
small spatial radius is chosen before the protected set and the arbitrarily
thin outer neighborhood.  No candidate separator is supplied as input.

The nullhomotopy lies in the selected side, in W minus K, and in a controlled
spatial ball.  It is not asserted to lie on S, or in a subsequently selected
compression domain.  Turning this output into terminal local surface
control requires the separate domain-compatibility argument.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingLocalKernelSeparatingSphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- An actual common separator with ambient local nullity at a radius
chosen before the protected set and outer neighborhood. -/
theorem exists_uniform_local_kernel_separating_PL_sphere
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (d : ℝ) (hde : d ≤ epsilon), 0 < d ∧
      ∀ (K : Set Space3), IsCompact K → IsConnected K →
        K ⊆ connectedComponentIn (range e)ᶜ a →
        ∀ (W : Set Space3), IsOpen W → range e ⊆ W →
          ∃ (P : Geometry.SimplicialComplex ℝ Space3) (hPfin : P.faces.Finite)
            (hPW : P.space ⊆ connectedComponentIn (range e)ᶜ a ∩ (W \ K)),
            letI := hPfin.to_subtype
            IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
            IsOrientable 2 P ∧ IsTwoSided P.space ∧ IsPLSphere 2 P.space ∧
            Separates P.space (range e) K ∧
            ∀ p ∈ range e, ∀ gamma : C(loopCircle, ↥(P.space ∩ ball p d)),
              ((⟨Set.inclusion (fun _ hx =>
                    ⟨hPW hx.1, ball_subset_ball hde hx.2⟩),
                  continuous_inclusion _⟩ :
                C(↥(P.space ∩ ball p d),
                  ↥(connectedComponentIn (range e)ᶜ a ∩ (W \ K) ∩ ball p epsilon))).comp
                gamma).Nullhomotopic := by
  obtain ⟨d, hde, hd, hkernel⟩ :=
    BingLocalSideNeighborhoodKernel.exists_uniform_local_side_neighborhood_kernel
      e he a ha hfill hepsilon
  refine ⟨d, hde, hd, ?_⟩
  intro K hK hKc hKU W hWo hEW
  let U := connectedComponentIn (range e)ᶜ a
  let W₀ : Set Space3 := W \ K
  have hW₀o : IsOpen W₀ := hWo.sdiff hK.isClosed
  have hEW₀ : range e ⊆ W₀ := by
    intro x hx
    refine ⟨hEW hx, ?_⟩
    intro hxK
    exact connectedComponentIn_subset (range e)ᶜ a (hKU hxK) hx
  obtain ⟨V, hVW₀, hVo, hEV, hloops⟩ := hkernel W₀ hW₀o hEW₀
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPV, hsep, hPsphere⟩ :=
    BingSidePLSphereApproximation.exists_side_separating_PL_sphere_from_compact_set
      e he a ha hfill hK hKc hKU hVo hEV
  letI := hPfin.to_subtype
  have hPW : P.space ⊆ U ∩ W₀ := fun _ hx => ⟨(hPV hx).1, hVW₀ (hPV hx).2⟩
  refine ⟨P, hPfin, hPW, hP, hPc, hPo, hPt, hPsphere, hsep, ?_⟩
  intro p hp gamma
  let j : C(↥(P.space ∩ ball p d), ↥(U ∩ V ∩ ball p d)) :=
    ⟨Set.inclusion (fun _ hx => ⟨hPV hx.1, hx.2⟩), continuous_inclusion _⟩
  have hn := hloops p hp (j.comp gamma)
  exact hn

end RauzyN4.BingLocalKernelSeparatingSphere
