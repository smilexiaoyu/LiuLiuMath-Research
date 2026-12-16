import RauzyN4.BingFixedCapSphereCompression
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior
import DifferentialGeometry.Topology.Connected.BoundaryReplacement

/-!
Independent continuation research, outside the adopted 65-module scope.
An actual auxiliary path whose old sphere trace lies in the protected cap
pays preservation of separation under the actual fixed-cap compression.
The replacement region is constructed from the two actual components of
the sphere made from the deleted old disk and the compressing disk.
No separation conclusion, replacement region or side-choice certificate
is supplied. Current export probing and native replay remain pending.
-/

open Set Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingFixedCapSeparation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/- Complete actual proof from SurfaceCappingSeparation, whose standalone
object is absent. Its SurfaceComplement and BoundaryReplacement imports
have actual objects; the proof below is retained, not assumed. -/
private theorem separates_boundary_replacement
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hconn : IsConnected S.space) {C N H T : Set E} (hsep : Separates S.space H T)
    (hC : IsClosed C) (hN : closure (interior N) = N)
    (hNconn : IsPreconnected (interior N)) (htrace : S.space ∩ N ⊆ frontier N)
    (hout : S.space \ N = C \ N) (hfront : frontier N ⊆ S.space ∪ C)
    (hHN : H ⊆ Nᶜ) (hTN : T ⊆ Nᶜ) : Separates C H T := by
  have hHC : H ⊆ Cᶜ := fun x hx hxC =>
    hsep.left_subset_compl hx (hout.symm.subset ⟨hxC, hHN hx⟩).1
  have hTC : T ⊆ Cᶜ := fun x hx hxC =>
    hsep.right_subset_compl hx (hout.symm.subset ⟨hxC, hTN hx⟩).1
  by_cases hHne : H.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hHne]
    exact separates_empty_left hC hTC
  by_cases hTne : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hTne]
    exact (separates_empty_left hC hHC).symm
  obtain ⟨a, ha, b, hb, _, hcomp, _, hcl, _, _⟩ :=
    hS.exists_connectedComponentIn_pair_compl S hdim hconn
  have hside {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
      (hUV : U ∪ V = S.spaceᶜ) (hVne : V.Nonempty) : S.space ⊆ closure V := by
    obtain ⟨v, hv⟩ := hVne
    have hvS : v ∈ S.spaceᶜ := hUV.subset (Or.inr hv)
    have finish {c : E} (hc : c ∈ S.spaceᶜ)
        (hvcomp : v ∈ connectedComponentIn S.spaceᶜ c)
        (hScl : S.space ⊆ closure (connectedComponentIn S.spaceᶜ c)) :
        S.space ⊆ closure V := by
      apply hScl.trans (closure_mono ?_)
      have hpre := (isConnected_connectedComponentIn_iff.mpr hc).isPreconnected
      exact hpre.subset_left_of_subset_union hV hU hd.symm
          (fun x hx => by
            simpa only [union_comm] using hUV.symm.subset (connectedComponentIn_subset _ _ hx))
          ⟨v, hvcomp, hv⟩
    rcases hcomp.symm.subset hvS with hvA | hvB
    · exact finish ha hvA (hcl.symm.subset.trans inter_subset_left)
    · exact finish hb hvB (hcl.symm.subset.trans inter_subset_right)
  have hlocal : ∀ x ∈ S.space, ∀ W ∈ 𝓝 x, ∃ O ∈ 𝓝 x, O ⊆ W ∧
      ∃ A B : Set E, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = O \ S.space := by
    intro x hx W hW
    obtain ⟨O, hO, hOW, A, B, hA, hB, hAB, _, _⟩ :=
      hS.exists_connected_neighborhood_pair_sdiff S hdim hx hW
    exact ⟨O, hO, hOW, A, B, hA.isPreconnected, hB.isPreconnected, hAB⟩
  have hNclosed : IsClosed N := hN ▸ isClosed_closure
  have finish {U V H T : Set E} (hU : IsOpen U) (hV : IsOpen V)
      (hd : Disjoint U V) (hUV : U ∪ V = S.spaceᶜ)
      (hHU : H ⊆ U) (hTV : T ⊆ V) (hTne : T.Nonempty)
      (hNU : interior N ⊆ U) (hHN : H ⊆ Nᶜ)
      (hHC : H ⊆ Cᶜ) (hTC : T ⊆ Cᶜ) : Separates C H T := by
    have hfrontW : frontier (U \ N) ⊆ C :=
      frontier_sdiff_subset_of_local_separation hU hV hd hUV
        (inter_subset_left.trans (hside hU hV hd hUV (hTne.mono hTV))) hN hNU hC
        (hout.subset.trans sdiff_subset) hfront (fun x hx => hlocal x hx.1)
    have hH : H ⊆ interior (U \ N) := by
      rw [(hU.sdiff hNclosed).interior_eq]
      exact fun x hx => ⟨hHU hx, hHN hx⟩
    have hT : T ⊆ interior (U \ N)ᶜ := hTV.trans
      (interior_maximal (fun _ hxV hxU => disjoint_left.mp hd hxU.1 hxV) hV)
    exact (separates_frontier hH hT).mono hC hfrontW hHC hTC
  obtain ⟨U, V, hU, hV, hd, hUV, hHU, hTV⟩ := hsep
  have hNsub : interior N ⊆ U ∪ V := by
    intro x hx
    apply hUV.symm.subset
    intro hxS
    exact (htrace ⟨hxS, interior_subset hx⟩).2 hx
  rcases hNconn.subset_or_subset hU hV hd hNsub with hNU | hNV
  · exact finish hU hV hd hUV hHU hTV hTne hNU hHN hHC hTC
  · exact (finish hV hU hd.symm (by rwa [union_comm]) hTV hHU hHne hNV hTN hTC hHC).symm

private theorem sphere_of_two_disks {P Q : Set E}
    {p q : (Fin 3 → ℝ) → E} (hp : IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) P)
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hPQ : P ∩ Q = p '' stdSimplexBoundary 2)
    (hpq : q '' stdSimplexBoundary 2 = p '' stdSimplexBoundary 2) :
    IsPLSphere 2 (P ∪ Q) := by
  classical
  have hP : IsPLBall 2 P := ⟨p, hp⟩
  have hQ : IsPLBall 2 Q := ⟨q, hq⟩
  obtain ⟨KP, hKPfin, hKPspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨KQ, hKQfin, hKQspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite KP.faces := hKPfin.to_subtype
  let _ : Finite KQ.faces := hKQfin.to_subtype
  have h₁ : p '' stdSimplexBoundary 2 = (boundaryComplex 2 KP).space := by
    simpa only [simplexBoundary_stdVertices_space] using
      (boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (n := 1) KP
        (hKPspace.symm ▸ hp)).symm
  have h₂ : q '' stdSimplexBoundary 2 = (boundaryComplex 2 KQ).space := by
    simpa only [simplexBoundary_stdVertices_space] using
      (boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (n := 1) KQ
        (hKQspace.symm ▸ hq)).symm
  have h := isPLSphere_union_of_isPLBall KP KQ (hKPspace.symm ▸ hP) (hKQspace.symm ▸ hQ)
    (by rw [hKPspace, hKQspace, hPQ, h₁]) (by rw [hKPspace, hKQspace, hPQ, ← hpq, h₂])
  rwa [hKPspace, hKQspace] at h


end Generic

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem sphere_open_sides {T : Set E3} (hT : IsPLSphere 2 T) :
    ∃ A B : Set E3, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = Tᶜ ∧
      closure A ∩ closure B = T ∧ frontier A = T ∧ frontier B = T := by
  classical
  obtain ⟨K, hKfin, hKT⟩ := hT.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hKsphere : IsPLSphere 2 K.space := hKT.symm ▸ hT
  have hKm := hKsphere.isCombinatorialManifold
  obtain ⟨a, ha, b, hb, hd, hcover, _, hcl, hfa, hfb⟩ :=
    hKm.exists_connectedComponentIn_pair_compl K (by simp) hKsphere.isConnected
  refine ⟨connectedComponentIn K.spaceᶜ a, connectedComponentIn K.spaceᶜ b,
    (isPolyhedron_space K).isClosed.isOpen_compl.connectedComponentIn,
    (isPolyhedron_space K).isClosed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr ha,
    isConnected_connectedComponentIn_iff.mpr hb, hd, ?_, ?_, ?_, ?_⟩
  · simpa only [hKT] using hcover
  · simpa only [hKT] using hcl
  · simpa only [hKT] using hfa
  · simpa only [hKT] using hfb

private theorem closure_side_eq_compl {A B T : Set E3}
    (hB : IsOpen B) (hd : Disjoint A B) (hcover : A ∪ B = Tᶜ)
    (hTA : T ⊆ closure A) : closure A = Bᶜ := by
  apply Subset.antisymm
  · exact closure_minimal (disjoint_left.mp hd) hB.isClosed_compl
  · intro x hx
    by_cases hxT : x ∈ T
    · exact hTA hxT
    · rcases hcover.symm.subset hxT with hxA | hxB
      · exact subset_closure hxA
      · exact (hx hxB).elim

private theorem separates_disk_replacement_of_path
    {S D Q J F : Set E3} {a b : E3}
    (hS : IsPLSphere 2 S) (hnew : IsPLSphere 2 (Q ∪ F))
    (hT : IsPLSphere 2 (D ∪ F))
    {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hqJ : q '' stdSimplexBoundary 2 = J)
    (hcover : D ∪ Q = S) (hDQ : D ∩ Q = J)
    (hFS : F ∩ S = J)
    (hsep : Separates S {a} {b})
    (beta : Path a b) (hbeta : Disjoint (range beta) (D ∪ F)) :
    Separates (Q ∪ F) {a} {b} := by
  classical
  have hDS : D ⊆ S := subset_union_left.trans hcover.subset
  have hQS : Q ⊆ S := subset_union_right.trans hcover.subset
  have hJD : J ⊆ D := hDQ.symm.subset.trans inter_subset_left
  have hQI : IsConnected (Q \ J) := by
    simpa only [hqJ] using hq.isConnected_sdiff_image_stdSimplexBoundary
  have hQT : Q \ J ⊆ (D ∪ F)ᶜ := by
    rintro x ⟨hxQ, hxJ⟩ (hxD | hxF)
    · exact hxJ (hDQ.subset ⟨hxD, hxQ⟩)
    · exact hxJ (hFS.subset ⟨hxF, hQS hxQ⟩)
  have hbetaT : range beta ⊆ (D ∪ F)ᶜ := disjoint_left.mp hbeta
  have hbetaConn : IsPreconnected (range beta) :=
    (isConnected_range beta.continuous).isPreconnected
  obtain ⟨A, B, hA, hB, hAc, hBc, hd, hAB, hcl, hfa, hfb⟩ := sphere_open_sides hT
  have finish {A B : Set E3} (hA : IsOpen A) (hB : IsOpen B)
      (hAc : IsConnected A) (hBc : IsConnected B) (hd : Disjoint A B)
      (hAB : A ∪ B = (D ∪ F)ᶜ)
      (hfa : frontier A = D ∪ F) (hfb : frontier B = D ∪ F)
      (hQA : Q \ J ⊆ A) : Separates (Q ∪ F) {a} {b} := by
    have hAT : A ⊆ (D ∪ F)ᶜ := subset_union_left.trans hAB.subset
    have hBT : B ⊆ (D ∪ F)ᶜ := subset_union_right.trans hAB.subset
    have hBS : B ⊆ Sᶜ := by
      intro x hxB hxS
      rcases hcover.symm.subset hxS with hxD | hxQ
      · exact hBT hxB (Or.inl hxD)
      · by_cases hxJ : x ∈ J
        · exact hBT hxB (Or.inl (hJD hxJ))
        · exact disjoint_left.mp hd (hQA ⟨hxQ, hxJ⟩) hxB
    have hbetaA : range beta ⊆ A := by
      rcases hbetaConn.subset_or_subset hA hB hd (hbetaT.trans hAB.symm.subset) with h | h
      · exact h
      · have haB : a ∈ B := h ⟨0, beta.source⟩
        have hbB : b ∈ B := h ⟨1, beta.target⟩
        have hcomp : B ⊆ connectedComponentIn Sᶜ a :=
          hBc.isPreconnected.subset_connectedComponentIn haB hBS
        exact (hsep.not_mem_connectedComponentIn (by simp) (by simp) (hcomp hbB)).elim
    have hTA : D ∪ F ⊆ closure A := hfa.symm.subset.trans frontier_subset_closure
    have hTB : D ∪ F ⊆ closure B := hfb.symm.subset.trans frontier_subset_closure
    have hclA : closure A = Bᶜ := closure_side_eq_compl hB hd hAB hTA
    have hclB : closure B = Aᶜ :=
      closure_side_eq_compl hA hd.symm ((union_comm B A).trans hAB) hTB
    let N := closure B
    have hNint : interior N = B := by
      change interior (closure B) = B
      rw [hclB, interior_compl, hclA, compl_compl]
    have hNreg : closure (interior N) = N := by rw [hNint]
    have hNconn : IsPreconnected (interior N) := hNint.symm ▸ hBc.isPreconnected
    have hNfront : frontier N = D ∪ F := by
      calc
        frontier N = closure B \ B := by
          rw [frontier, show closure N = N from isClosed_closure.closure_eq, hNint]
        _ = frontier B := by rw [frontier, hB.interior_eq]
        _ = D ∪ F := hfb
    have hDN : D ⊆ N := subset_union_left.trans hTB
    have hFN : F ⊆ N := subset_union_right.trans hTB
    have htrace : S ∩ N ⊆ frontier N := by
      rintro x ⟨hxS, hxN⟩
      rw [hNfront]
      rcases hcover.symm.subset hxS with hxD | hxQ
      · exact Or.inl hxD
      · by_cases hxJ : x ∈ J
        · exact Or.inl (hJD hxJ)
        · have hxnotA : x ∉ A := hclB.subset hxN
          exact (hxnotA (hQA ⟨hxQ, hxJ⟩)).elim
    have hout : S \ N = (Q ∪ F) \ N := by
      ext x
      constructor
      · rintro ⟨hxS, hxN⟩
        rcases hcover.symm.subset hxS with hxD | hxQ
        · exact (hxN (hDN hxD)).elim
        · exact ⟨Or.inl hxQ, hxN⟩
      · rintro ⟨hxQ | hxF, hxN⟩
        · exact ⟨hQS hxQ, hxN⟩
        · exact (hxN (hFN hxF)).elim
    have hfront : frontier N ⊆ S ∪ (Q ∪ F) := by
      rw [hNfront]
      rintro x (hxD | hxF)
      · exact Or.inl (hDS hxD)
      · exact Or.inr (Or.inr hxF)
    have hbetaN : range beta ⊆ Nᶜ := by
      intro x hx hxN
      have hxnotA : x ∉ A := hclB.subset hxN
      exact hxnotA (hbetaA hx)
    obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
    letI : Finite K.faces := hKfin.to_subtype
    have hKsphere : IsPLSphere 2 K.space := hKS.symm ▸ hS
    apply separates_boundary_replacement K hKsphere.isCombinatorialManifold (by simp)
      hKsphere.isConnected (by simpa only [hKS] using hsep)
      hnew.isPolyhedron.isClosed hNreg hNconn
      (by simpa only [hKS] using htrace) (by simpa only [hKS] using hout)
      (by simpa only [hKS] using hfront)
    · intro x hx
      have hxa : x = a := mem_singleton_iff.mp hx
      subst x
      exact hbetaN ⟨0, beta.source⟩
    · intro x hx
      have hxb : x = b := mem_singleton_iff.mp hx
      subst x
      exact hbetaN ⟨1, beta.target⟩
  rcases hQI.isPreconnected.subset_or_subset hA hB hd (hQT.trans hAB.symm.subset) with hQA | hQB
  · exact finish hA hB hAc hBc hd hAB hfa hfb hQA
  · exact finish hB hA hBc hAc hd.symm ((union_comm B A).trans hAB) hfb hfa hQB

/-- The actual fixed-cap compression retains the separation of the two
marked points when a single supplied path joins them, meets the old sphere
only in the protected cap, and avoids the actual compressing disk. All
finite-piece conclusions and the full new trace of that same path are kept. -/
theorem exists_separating_fixed_cap_compression_strictly_fewer_pieces
    {ι : Type*} (indices : Finset ι) (C : ι → Set E3)
    {S cap J F : Set E3} (hS : IsPLSphere 2 S)
    (hcap : IsPreconnected cap) (hcapS : cap ⊆ S)
    (hCS : ∀ i ∈ indices, C i ⊆ S)
    (hC : ∀ i ∈ indices, IsPreconnected (C i))
    (hJ : IsPLSphere 1 J)
    (hJL : J ⊆ S \ (cap ∪ ⋃ i ∈ indices, C i))
    {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) F)
    (hFmeet : F ∩ S = J) (hFboundary : r '' stdSimplexBoundary 2 = J)
    (hessential : ¬ (⟨Set.inclusion hJL, continuous_inclusion hJL⟩ :
      C(↥J, ↥(S \ (cap ∪ ⋃ i ∈ indices, C i)))).Nullhomotopic)
    {a b : E3} (hsep : Separates S {a} {b})
    (beta : Path a b) (hbetaCap : range beta ∩ S ⊆ cap)
    (hbetaF : Disjoint (range beta) F) :
    ∃ (D Q : Set E3) (d q : (Fin 3 → ℝ) → E3) (kept : Finset ι),
      IsPLHomeomorphOn d (stdSimplex ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧
      d '' stdSimplexBoundary 2 = J ∧ q '' stdSimplexBoundary 2 = J ∧
      D ∪ Q = S ∧ D ∩ Q = J ∧ Disjoint cap D ∧ cap ⊆ Q ∧
      IsPLSphere 2 (Q ∪ F) ∧ (Q ∪ F) ∩ S = Q ∧
      cap ⊆ Q ∪ F ∧ Q ∪ F ⊆ S ∪ F ∧
      kept ⊆ indices ∧ kept.card < indices.card ∧
      (∀ i ∈ indices, i ∈ kept ↔ C i ⊆ Q) ∧
      (∀ i ∈ indices, i ∉ kept →
        C i ⊆ D \ J ∧ Disjoint (C i) (Q ∪ F)) ∧
      (Q ∪ F) ∩ (⋃ i ∈ indices, C i) = (⋃ i ∈ kept, C i) ∧
      Separates (Q ∪ F) {a} {b} ∧ range beta ∩ (Q ∪ F) ⊆ cap := by
  classical
  obtain ⟨D, Q, d, q, kept, hd, hq, hdJ, hqJ, hcover, hinter, hcapD, hcapQ,
    hnew, hnewOld, hcapNew, hnewSub, hkept, hcard, hkeptiff, hremoved, hnewC⟩ :=
    BingFixedCapSphereCompression.exists_fixed_cap_compression_strictly_fewer_pieces
      indices C hS hcap hcapS hCS hC hJ hJL hr hFmeet hFboundary hessential
  have hDS : D ⊆ S := subset_union_left.trans hcover.subset
  have hQS : Q ⊆ S := subset_union_right.trans hcover.subset
  have hDF : D ∩ F = J := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxF⟩
      exact hFmeet.subset ⟨hxF, hDS hxD⟩
    · intro x hxJ
      exact ⟨(hinter.symm.subset hxJ).1, (hFmeet.symm.subset hxJ).1⟩
  have hT : IsPLSphere 2 (D ∪ F) :=
    sphere_of_two_disks hd hr (hDF.trans hdJ.symm) (hFboundary.trans hdJ.symm)
  have hbeta : Disjoint (range beta) (D ∪ F) := by
    apply disjoint_left.mpr
    rintro x hxb (hxD | hxF)
    · exact disjoint_left.mp hcapD (hbetaCap ⟨hxb, hDS hxD⟩) hxD
    · exact disjoint_left.mp hbetaF hxb hxF
  have hnewSep : Separates (Q ∪ F) {a} {b} :=
    separates_disk_replacement_of_path hS hnew hT hq hqJ hcover hinter hFmeet hsep beta hbeta
  refine ⟨D, Q, d, q, kept, hd, hq, hdJ, hqJ, hcover, hinter, hcapD, hcapQ,
    hnew, hnewOld, hcapNew, hnewSub, hkept, hcard, hkeptiff, hremoved, hnewC, hnewSep, ?_⟩
  rintro x ⟨hxb, hxQ | hxF⟩
  · exact hbetaCap ⟨hxb, hQS hxQ⟩
  · exact (disjoint_left.mp hbetaF hxb hxF).elim

end RauzyN4.BingFixedCapSeparation
