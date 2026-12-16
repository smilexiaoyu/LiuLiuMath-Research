import RauzyN4.BingDetectedBoundaryLoopDisk
import DifferentialGeometry.Topology.PiecewiseLinear.Exhaustion
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
import Mathlib.Topology.Constructions

/-!
A loop in the boundary of an actual finite three-manifold, null in its
intersection with an ambient open set, has an actual proper PL disk in
that same open set. A finite neighborhood of the actual nullhomotopy is
constructed, its boundary is identified locally with the old boundary,
and the original punctured boundary detects the output circle throughout.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOpenBoundaryLoopDisk

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

private theorem boundaryComplex_space_decEq
    (d d' : DecidableEq (EuclideanSpace ℝ (Fin 3)))
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) :
    (@boundaryComplex (EuclideanSpace ℝ (Fin 3)) _ _ d 3 L).space =
      (@boundaryComplex (EuclideanSpace ℝ (Fin 3)) _ _ d' 3 L).space := by
  cases Subsingleton.elim d d'
  rfl

/-- The finite compact neighborhood, its boundary trace and the proper
embedded disk are all produced internally. Essentiality is retained in
the entire original boundary intersection with U, not only in a smaller
boundary patch of the constructed neighborhood. -/
theorem exists_proper_pl_disk_in_open_boundary
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (gamma : C(AddCircle (1 : ℝ), ↥((boundaryComplex 3 K).space ∩ U)))
    (hnull : ((⟨fun z => ⟨(z : EuclideanSpace ℝ (Fin 3)),
        boundaryComplex_space_subset 3 K z.property.1, z.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩ :
        C(↥((boundaryComplex 3 K).space ∩ U), ↥(K.space ∩ U))).comp gamma).Nullhomotopic)
    (hessential : ¬ gamma.Nullhomotopic) :
    ∃ (Delta : Set (EuclideanSpace ℝ (Fin 3)))
      (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Delta ∧ Delta ⊆ K.space ∩ U ∧
      Delta ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
      IsPLSphere 1 (r '' stdSimplexBoundary 2) ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ (boundaryComplex 3 K).space ∩ U,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(↥(r '' stdSimplexBoundary 2), ↥((boundaryComplex 3 K).space ∩ U))).Nullhomotopic := by
  classical
  let V : Set (EuclideanSpace ℝ (Fin 3)) := (boundaryComplex 3 K).space ∩ U
  obtain ⟨point, ⟨H⟩⟩ := hnull
  let C : Set (EuclideanSpace ℝ (Fin 3)) :=
    range fun z : unitInterval × AddCircle (1 : ℝ) => (H z : EuclideanSpace ℝ (Fin 3))
  have hC : IsCompact C := isCompact_range (continuous_subtype_val.comp H.continuous)
  have hCK : C ⊆ K.space := by
    rintro _ ⟨z, rfl⟩
    exact (H z).property.1
  have hCU : C ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact (H z).property.2
  have hgammaC (theta : AddCircle (1 : ℝ)) :
      (gamma theta : EuclideanSpace ℝ (Fin 3)) ∈ C := by
    refine ⟨(0, theta), ?_⟩
    exact congrArg (fun z : ↥(K.space ∩ U) => (z : EuclideanSpace ℝ (Fin 3)))
      (H.apply_zero theta)
  have hpointC : (point : EuclideanSpace ℝ (Fin 3)) ∈ C := by
    refine ⟨(1, 0), ?_⟩
    exact congrArg (fun z : ↥(K.space ∩ U) => (z : EuclideanSpace ℝ (Fin 3)))
      (H.apply_one 0)
  obtain ⟨K', N, hK', hK'fin, hNfaces, hN, hNU, hNnhds⟩ :=
    hK.exists_isSubdivision_neighborhood hC hCK hU hCU
  letI : Finite K'.faces := hK'fin.to_subtype
  letI : Finite N.faces := (hK'fin.subset hNfaces).to_subtype
  have hNK : N.space ⊆ K.space :=
    hK'.space_eq ▸ space_mono_of_faces_subset hNfaces
  have hCN : C ⊆ N.space :=
    fun x hx => mem_of_mem_nhdsWithin (hCK hx) (hNnhds x hx)
  have horN : IsOrientable 3 N := IsOrientable.of_le K' N hNfaces
    (hK.of_isSubdivision hK') hN (hor.subdivision hK hK')
  have hBK :
      (@boundaryComplex (EuclideanSpace ℝ (Fin 3)) _ _
        (Classical.decEq (EuclideanSpace ℝ (Fin 3))) 3 K).space =
      (boundaryComplex 3 K).space :=
    boundaryComplex_space_decEq _ _ K
  have hBN :
      (@boundaryComplex (EuclideanSpace ℝ (Fin 3)) _ _
        (Classical.decEq (EuclideanSpace ℝ (Fin 3))) 3 N).space =
      (boundaryComplex 3 N).space :=
    boundaryComplex_space_decEq _ _ N
  have hfrontK : frontier K.space = (boundaryComplex 3 K).space :=
    (frontier_space_eq_boundaryComplex_space hK).trans hBK
  have hfrontN : frontier N.space = (boundaryComplex 3 N).space :=
    (frontier_space_eq_boundaryComplex_space hN).trans hBN
  have hOldBoundary : N.space ∩ (boundaryComplex 3 K).space ⊆
      (boundaryComplex 3 N).space := by
    intro x hx
    have hxFK : x ∈ frontier K.space := hfrontK.symm.subset hx.2
    apply hfrontN.subset
    exact (mem_frontier_iff_notMem_interior hx.1).mpr
      (fun hi => hxFK.2 (interior_mono hNK hi))
  choose O hOo hxO hON using fun x : ↥C => mem_nhdsWithin.mp (hNnhds x x.property)
  let Oall : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ x : ↥C, O x
  have hOall : IsOpen Oall := isOpen_iUnion hOo
  have hCOall : C ⊆ Oall := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
  have hOallN : Oall ∩ K.space ⊆ N.space := by
    rintro x ⟨hx, hxK⟩
    obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    exact hON z ⟨hz, hxK⟩
  have hlocal : N.space ∩ Oall = K.space ∩ Oall := by
    apply Subset.antisymm
    · exact inter_subset_inter_left Oall hNK
    · rintro x ⟨hxK, hxO⟩
      exact ⟨hOallN ⟨hxO, hxK⟩, hxO⟩
  have hboundaryLocal : (boundaryComplex 3 N).space ∩ Oall =
      (boundaryComplex 3 K).space ∩ Oall := by
    rw [← hfrontN, ← hfrontK]
    calc
      frontier N.space ∩ Oall = frontier (N.space ∩ Oall) ∩ Oall :=
        (frontier_inter_open_inter hOall).symm
      _ = frontier (K.space ∩ Oall) ∩ Oall := by rw [hlocal]
      _ = frontier K.space ∩ Oall := frontier_inter_open_inter hOall
  let W : Set (EuclideanSpace ℝ (Fin 3)) := (boundaryComplex 3 N).space ∩ V
  have hgammaW (theta : AddCircle (1 : ℝ)) :
      (gamma theta : EuclideanSpace ℝ (Fin 3)) ∈ W :=
    ⟨hOldBoundary ⟨hCN (hgammaC theta), (gamma theta).property.1⟩, (gamma theta).property⟩
  let gammaW : C(AddCircle (1 : ℝ), ↥W) :=
    ⟨fun theta => ⟨(gamma theta : EuclideanSpace ℝ (Fin 3)), hgammaW theta⟩,
      (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
  have hWboundary : W ⊆ (boundaryComplex 3 N).space := inter_subset_left
  have hWnhds : W ∈ 𝓝ˢ[(boundaryComplex 3 N).space]
      (range fun theta : AddCircle (1 : ℝ) => (gammaW theta : EuclideanSpace ℝ (Fin 3))) := by
    refine mem_nhdsSetWithin.mpr ⟨Oall ∩ U, hOall.inter hU, ?_, ?_⟩
    · rintro _ ⟨theta, rfl⟩
      exact ⟨hCOall (hgammaC theta), (gamma theta).property.2⟩
    · rintro x ⟨⟨hxO, hxU⟩, hxB⟩
      exact ⟨hxB, (hboundaryLocal.subset ⟨hxB, hxO⟩).1, hxU⟩
  have hnullN : ((⟨Set.inclusion (hWboundary.trans (boundaryComplex_space_subset 3 N)),
      continuous_inclusion _⟩ : C(↥W, ↥N.space)).comp gammaW).Nullhomotopic := by
    refine ⟨⟨(point : EuclideanSpace ℝ (Fin 3)), hCN hpointC⟩, ⟨{
      toFun := fun z => ⟨(H z : EuclideanSpace ℝ (Fin 3)), hCN ⟨z, rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩⟩
    · intro theta
      apply Subtype.ext
      exact congrArg (fun z : ↥(K.space ∩ U) => (z : EuclideanSpace ℝ (Fin 3)))
        (H.apply_zero theta)
    · intro theta
      apply Subtype.ext
      exact congrArg (fun z : ↥(K.space ∩ U) => (z : EuclideanSpace ℝ (Fin 3)))
        (H.apply_one theta)
  let q : C(↥W, ↥V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  have hqgamma : q.comp gammaW = gamma := by
    apply ContinuousMap.ext
    intro theta
    rfl
  have hdetected : ¬ (q.comp gammaW).Nullhomotopic := by
    rw [hqgamma]
    exact hessential
  have hWboundaryC : W ⊆
      (@boundaryComplex (EuclideanSpace ℝ (Fin 3)) _ _
        (Classical.decEq (EuclideanSpace ℝ (Fin 3))) 3 N).space :=
    hWboundary.trans hBN.symm.subset
  have hWnhdsC : W ∈ 𝓝ˢ[
      (@boundaryComplex (EuclideanSpace ℝ (Fin 3)) _ _
        (Classical.decEq (EuclideanSpace ℝ (Fin 3))) 3 N).space]
      (range fun theta : AddCircle (1 : ℝ) => (gammaW theta : EuclideanSpace ℝ (Fin 3))) := by
    rw [hBN]
    exact hWnhds
  obtain ⟨Delta, r, hr, hDeltaN, htraceNC, hcircle, hboundaryW, hcircleDetected⟩ :=
    BingDetectedBoundaryLoopDisk.exists_proper_pl_disk_detected_in_target
      N hN horN hWboundaryC gammaW hWnhdsC hnullN q hdetected
  have htraceN : Delta ∩ (boundaryComplex 3 N).space = r '' stdSimplexBoundary 2 := by
    rw [hBN] at htraceNC
    exact htraceNC
  have hboundaryV : r '' stdSimplexBoundary 2 ⊆ V :=
    hboundaryW.trans inter_subset_right
  have htraceK : Delta ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxB⟩
      exact htraceN.subset ⟨hxD, hOldBoundary ⟨hDeltaN hxD, hxB⟩⟩
    · intro x hx
      exact ⟨(htraceN.symm.subset hx).1, (hboundaryV hx).1⟩
  refine ⟨Delta, r, hr, fun x hx => ⟨hNK (hDeltaN hx), hNU (hDeltaN hx)⟩,
    htraceK, hcircle, hboundaryV, ?_⟩
  have heq : q.comp (⟨Set.inclusion hboundaryW, continuous_inclusion hboundaryW⟩ :
      C(↥(r '' stdSimplexBoundary 2), ↥W)) =
      (⟨Set.inclusion hboundaryV, continuous_inclusion hboundaryV⟩ :
        C(↥(r '' stdSimplexBoundary 2), ↥V)) := by
    apply ContinuousMap.ext
    intro z
    rfl
  rwa [heq] at hcircleDetected

end RauzyN4.BingOpenBoundaryLoopDisk
