import RauzyN4.CapturedCollarHelpers
import RauzyN4.PushoutBoundaryNormalGeneration

/-! A capturing side of an actual collared closed cover forces normal
generation on the other side.  The collar gives the genuine open cover,
and the zero section and retraction transport its van Kampen square.
No boundary injectivity is assumed. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open RauzyN4.TerminalCollarPrimitives
namespace RauzyN4.CollaredBoundaryNormalGeneration
open TerminalCollaredCover CapturedCollarHelpers InjectiveOpenCoverGluing
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
universe u

private theorem mapOfEq_three_comp
    {A B C D : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    (f : C(A, B)) (g : C(B, C)) (r : C(C, D)) (k : C(A, D))
    (hk : r.comp (g.comp f) = k) (a : A) (q : FundamentalGroup A a) :
    FundamentalGroup.mapOfEq r (DFunLike.congr_fun hk a)
      (FundamentalGroup.map g (f a) (FundamentalGroup.map f a q)) =
        FundamentalGroup.map k a q := by
  subst k
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map q f) g) r =
    Path.Homotopic.Quotient.map q (r.comp (g.comp f))
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]

theorem right_hom_eq_one_of_left_captures
    {X S : Type u} [TopologicalSpace X] [TopologicalSpace S] {e : S → X}
    (c : ThreeManifold.TwoSidedCollar e) {P Q : Set X}
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    [PathConnectedSpace S] (hPconn : IsPathConnected P) (hQconn : IsPathConnected Q)
    (hcaptures : ∀ b : P, Function.Surjective (FundamentalGroup.map (subsetToAmbient P) b))
    (s : S) {G : Type u} [Group G]
    (φ : FundamentalGroup Q
      (domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right) s) →* G)
    (hφ : φ.comp (FundamentalGroup.map
      (domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right)) s) = 1) :
    φ = 1 := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdrQ, hUV, hUVinter⟩ :=
    exists_open_cover_of_closed_cover c hcover hmeet hPcl hQcl
  let U := domainNeighborhood d P
  let V := domainNeighborhood d.reverse Q
  have hU : IsOpen U := isOpen_domainNeighborhood d P
  have hV : IsOpen V := isOpen_domainNeighborhood d.reverse Q
  let j : d.range ≃ₜ ↑(U ∩ V) := (Homeomorph.setCongr hUVinter).symm
  let z : C(S, ↑(U ∩ V)) :=
    (⟨j, j.continuous⟩ : C(d.range, ↑(U ∩ V))).comp (zeroSection d)
  have hz (x : S) : (z x).val = e x := zeroSection_coe d x
  let ep : ↑(U ∩ V) ≃ₕ S := j.symm.toHomotopyEquiv.trans (rangeHomotopyEquiv d)
  have hzinv : Function.LeftInverse ep z := by
    intro x
    change (rangeHomotopyEquiv d) (j.symm (j ((zeroSection d) x))) = x
    rw [j.symm_apply_apply, rangeHomotopyEquiv_zeroSection d]
  let fP := domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_left)
  let fQ := domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right)
  let jP := domainInclusion d hP hPf.subset
  let jQ := domainInclusion d.reverse hQ hQf.subset
  let r := domainRetraction d.reverse hdrQ
  have hQcomp : r.comp ((interToRight U V).comp z) = fQ := by
    apply ContinuousMap.ext
    intro x
    have hfix := domainRetraction_leftInverse d.reverse hQ hQf.subset hdrQ (fQ x)
    exact (congrArg r (Subtype.ext (hz x))).trans hfix
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (neighborhood_pathConnected d hP hPf.subset
      (hmeet.symm.subset.trans inter_subset_left) hPconn)
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (neighborhood_pathConnected d.reverse hQ hQf.subset
      (hmeet.symm.subset.trans inter_subset_right) hQconn)
  letI : PathConnectedSpace (↑(U ∩ V)) := by
    have hh : IsPathConnected d.range := isPathConnected_range d.isOpenEmbedding_toFun.continuous
    exact isPathConnected_iff_pathConnectedSpace.mp (hUVinter.symm ▸ hh)
  have hbaseP : interToLeft U V (z s) = jP (fP s) := Subtype.ext (hz s)
  have hbaseQ : interToRight U V (z s) = jQ (fQ s) := Subtype.ext (hz s)
  have hsurjU : Function.Surjective
      (FundamentalGroup.map (subsetToAmbient U) (interToLeft U V (z s))) := by
    rw [hbaseP]
    intro g
    obtain ⟨w, hw⟩ := hcaptures (fP s) g
    refine ⟨FundamentalGroup.map jP (fP s) w, ?_⟩
    have ht : FundamentalGroup.map (subsetToAmbient U) (jP (fP s))
        (FundamentalGroup.map jP (fP s) w) =
          FundamentalGroup.map (subsetToAmbient P) (fP s) w := by
      induction w using Path.Homotopic.Quotient.ind with
      | mk a => rfl
    exact ht.trans hw
  have hzsurj :=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse ep z hzinv s).2
  have hb : r (interToRight U V (z s)) = fQ s := DFunLike.congr_fun hQcomp s
  let ρ := FundamentalGroup.mapOfEq r hb
  let ψ := φ.comp ρ
  have hkill : ψ.comp (FundamentalGroup.map (interToRight U V) (z s)) = 1 := by
    apply MonoidHom.ext
    intro q
    obtain ⟨a, rfl⟩ := hzsurj q
    change φ (ρ (FundamentalGroup.map (interToRight U V) (z s)
      (FundamentalGroup.map z s a))) = 1
    have ht : ρ (FundamentalGroup.map (interToRight U V) (z s)
        (FundamentalGroup.map z s a)) = FundamentalGroup.map fQ s a :=
      mapOfEq_three_comp z (interToRight U V) r fQ hQcomp s a
    exact (congrArg φ ht).trans (DFunLike.congr_fun hφ a)
  have hψ : ψ = 1 := by
    apply PushoutBoundaryNormalGeneration.open_cover_hom_eq_one
      U V hU hV hUV (z s).val (z s).property
    · rw [leftToAmbient_hom_eq_map]
      exact hsurjU
    · rw [interToRight_hom_eq_map]
      exact hkill
  have hr : Function.Surjective (FundamentalGroup.map r (interToRight U V (z s))) := by
    rw [hbaseQ]
    exact retraction_map_surjective jQ r
      (domainRetraction_leftInverse d.reverse hQ hQf.subset hdrQ) (fQ s)
  have hρ : Function.Surjective ρ := (surjective_mapOfEq_iff r _ _ hb).2 hr
  apply MonoidHom.ext
  intro q
  obtain ⟨w, rfl⟩ := hρ q
  exact DFunLike.congr_fun hψ w

theorem right_boundary_normally_generates_of_left_captures
    {X S : Type u} [TopologicalSpace X] [TopologicalSpace S] {e : S → X}
    (c : ThreeManifold.TwoSidedCollar e) {P Q : Set X}
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    [PathConnectedSpace S] (hPconn : IsPathConnected P) (hQconn : IsPathConnected Q)
    (hcaptures : ∀ b : P, Function.Surjective (FundamentalGroup.map (subsetToAmbient P) b))
    (s : S) :
    Subgroup.normalClosure (Set.range (FundamentalGroup.map
      (domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right)) s)) = ⊤ := by
  let f := FundamentalGroup.map
    (domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right)) s
  let N := Subgroup.normalClosure (Set.range f)
  let q := QuotientGroup.mk' N
  have hqf : q.comp f = 1 := by
    apply MonoidHom.ext
    intro a
    exact (QuotientGroup.eq_one_iff (f a)).2 (Subgroup.subset_normalClosure ⟨a, rfl⟩)
  have hq : q = 1 := right_hom_eq_one_of_left_captures c hcover hmeet hPcl hQcl
    hPconn hQconn hcaptures s q hqf
  apply le_antisymm le_top
  intro a _
  apply (QuotientGroup.eq_one_iff a).1
  change q a = 1
  rw [hq]
  rfl

end RauzyN4.CollaredBoundaryNormalGeneration
