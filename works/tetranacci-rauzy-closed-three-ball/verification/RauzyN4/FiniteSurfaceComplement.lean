import RauzyN4.PinnedLoopCompatible

/-!
Actual finite PL complements of subsurfaces with an actual finite
one-dimensional manifold as boundary trace.  The complementary
complex, its boundary and both literal interfaces are constructed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.FiniteSurfaceComplement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- An actual subarc which meets an endpoint of an actual arc leaves
one actual arc as its closed complement, unless it fills the arc. -/
private theorem arc_complement_of_meets_boundary
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {B : Set E} (hL : IsPLBall 1 L.space) (hB : IsPLBall 1 B)
    (hBL : B ⊆ L.space) (hnot : ¬ L.space ⊆ B)
    (hmeet : (B ∩ (boundaryComplex 1 L).space).Nonempty) :
    IsPLBall 1 (closure (L.space \ B)) := by
  obtain ⟨γ, hγ, hends⟩ :=
    IsPLHomeomorphOn.exists_parametrization_Icc_boundaryComplex hL L
      hL.isPolyhedron.isPLHomeomorphOn_id
  let δ := Function.invFunOn γ (Icc (0 : ℝ) 1)
  have hδcont : ContinuousOn δ B :=
    hγ.symm.isPiecewiseAffineOn.continuousOn.mono hBL
  have hc : IsCompact (δ '' B) := hB.isPolyhedron.isCompact.image_of_continuousOn hδcont
  have hn : IsConnected (δ '' B) := hB.isConnected.image δ hδcont
  obtain ⟨a, b, habset⟩ : ∃ a b : ℝ, δ '' B = Icc a b :=
    ⟨_, _, eq_Icc_of_connected_compact hn hc⟩
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hn.nonempty
    exact (habset.subset ht).1.trans (habset.subset ht).2
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    rw [← habset]
    exact (image_mono hBL).trans hγ.symm.image_eq.subset
  have ha : 0 ≤ a := (hsub ⟨le_rfl, hab⟩).1
  have hb : b ≤ 1 := (hsub ⟨hab, le_rfl⟩).2
  have hback : γ '' Icc a b = B := by
    rw [← habset, image_image]
    have hfix : EqOn (γ ∘ δ) id B := fun x hx => hγ.bijOn.invOn_invFunOn.2 (hBL hx)
    exact hfix.image_eq.trans (image_id _)
  have hdiff : γ '' (Icc (0 : ℝ) 1 \ Icc a b) = L.space \ B := by
    rw [hγ.bijOn.injOn.image_sdiff_subset hsub, hγ.image_eq, hback]
  have hproper : ¬ (a = 0 ∧ b = 1) := by
    rintro ⟨rfl, rfl⟩
    exact hnot (hγ.image_eq.symm.trans hback).subset
  have hendpoint : a = 0 ∨ b = 1 := by
    obtain ⟨x, hxB, hxBd⟩ := hmeet
    have hδx : δ x ∈ Icc a b := habset.subset ⟨x, hxB, rfl⟩
    have hδI := hsub hδx
    have hfx : γ (δ x) = x := hγ.bijOn.invOn_invFunOn.2 (hBL hxB)
    have hxend : δ x = 0 ∨ δ x = 1 := by
      apply (hends (δ x) hδI).mp
      simpa only [id_eq, hfx, boundaryComplex_eq_canonical] using hxBd
    rcases hxend with h0 | h1
    · exact Or.inl (le_antisymm (by linarith [hδx.1]) ha)
    · exact Or.inr (le_antisymm hb (by linarith [hδx.2]))
  rcases hendpoint with h0 | h1
  · subst a
    have hb1 : b < 1 := by
      by_contra! h
      exact hproper ⟨rfl, le_antisymm hb h⟩
    have hi : Icc (0 : ℝ) 1 \ Icc 0 b = Ioc b 1 := by
      ext t
      simp only [mem_sdiff, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨ht, htb⟩
        exact ⟨lt_of_not_ge (fun h => htb ⟨ht.1, h⟩), ht.2⟩
      · intro ht
        exact ⟨⟨hab.trans ht.1.le, ht.2⟩, fun h => ht.1.not_ge h.2⟩
    have hI : Icc b 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hab le_rfl
    have hcl : closure (L.space \ B) = γ '' Icc b 1 := by
      rw [← hdiff, hi, ← hγ.image_closure isCompact_Icc (Ioc_subset_Icc_self.trans hI),
        closure_Ioc hb1.ne]
    rw [hcl]
    exact (isPLBall_Icc hb1).of_isPLHomeomorphOn
      (hγ.restrict (isPLBall_Icc hb1).isPolyhedron hI)
  · subst b
    have ha0 : 0 < a := by
      by_contra! h
      exact hproper ⟨le_antisymm h ha, rfl⟩
    have hi : Icc (0 : ℝ) 1 \ Icc a 1 = Ico 0 a := by
      ext t
      simp only [mem_sdiff, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨ht, hta⟩
        exact ⟨ht.1, lt_of_not_ge (fun h => hta ⟨h, ht.2⟩)⟩
      · intro ht
        exact ⟨⟨ht.1, ht.2.le.trans hab⟩, fun h => ht.2.not_ge h.1⟩
    have hI : Icc 0 a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hab
    have hcl : closure (L.space \ B) = γ '' Icc 0 a := by
      rw [← hdiff, hi, ← hγ.image_closure isCompact_Icc (Ico_subset_Icc_self.trans hI),
        closure_Ico ha0.ne]
    rw [hcl]
    exact (isPLBall_Icc ha0).of_isPLHomeomorphOn
      (hγ.restrict (isPLBall_Icc ha0).isPolyhedron hI)

/-- The two-dimensional complement theorem.  Its boundary vertex
case is proved from the actual one-dimensional link and the actual
trace link, rather than the three-dimensional complement theorem. -/
private theorem surface_subcomplex_complement
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hA : IsCombinatorialManifoldWithBoundary 2 A) (hAK : A.faces ⊆ K.faces)
    (hD : IsCombinatorialManifoldWithBoundary 1 (restrict A (boundaryComplex 2 K).space)) :
    IsCombinatorialManifoldWithBoundary 2 (subcomplexGeneratedBy K A.facesᶜ) := by
  letI : Finite A.faces := ((Set.toFinite K.faces).subset hAK).to_subtype
  intro v hv
  have hvK := subcomplexGeneratedBy_faces_subset K A.facesᶜ hv
  by_cases hvA : {v} ∈ A.faces
  · let L := SimplicialComplex.geometricLink K {v}
    let B := SimplicialComplex.geometricLink A {v}
    have hBL : B.faces ⊆ L.faces := fun _ ht => ⟨ht.1, ht.2.1, hAK ht.2.2⟩
    have hsub : B.space ⊆ L.space := space_mono_of_faces_subset hBL
    have hnot : ¬ L.space ⊆ B.space :=
      not_geometricLink_space_subset_of_mem_subcomplexGeneratedBy_compl K A hAK hvA hv
    rw [geometricLink_subcomplexGeneratedBy_compl_space K A hAK v]
    change IsPLSphere 1 (closure (L.space \ B.space)) ∨
      IsPLBall 1 (closure (L.space \ B.space))
    rcases hA v hvA with hBsphere | hB
    · rcases hK v hvK with hLsphere | hLball
      · exact (hnot (eq_of_subset_of_isPLSphere hBsphere hLsphere hsub).symm.subset).elim
      · exact (hBsphere.not_subset_of_isPLBall hLball hsub).elim
    · right
      rcases hK v hvK with hLsphere | hLball
      · exact hLsphere.isPLBall_closure_sdiff_one hB hsub
      · have hvbd : {v} ∈ (boundaryComplex 2 K).faces := by
          apply (hK.mem_boundaryComplex_faces_iff K).mpr
          exact ⟨hvK, by simp, by simpa only [Finset.card_singleton] using hLball⟩
        have hvD : {v} ∈ (restrict A (boundaryComplex 2 K).space).faces :=
          (mem_restrict_faces_iff_of_faces_subset K A (boundaryComplex 2 K) hAK
            (boundaryComplex_faces_subset 2 K)).mpr ⟨hvA, hvbd⟩
        have hmeet : (SimplicialComplex.geometricLink
            (restrict A (boundaryComplex 2 K).space) {v}).space =
              B.space ∩ (boundaryComplex 1 L).space := by
          rw [geometricLink_restrict_space_of_faces_subset K A (boundaryComplex 2 K) hAK
            (boundaryComplex_faces_subset 2 K), geometricLink_boundaryComplex]
          exact restrict_space_eq_inter_of_faces_subset L B (boundaryComplex 1 L) hBL
            (boundaryComplex_faces_subset 1 L)
        have htrace := hD v hvD
        rw [hmeet] at htrace
        have hne : (B.space ∩ (boundaryComplex 1 L).space).Nonempty := by
          rcases htrace with hs | hb
          · exact hs.nonempty
          · exact hb.nonempty
        exact arc_complement_of_meets_boundary L hLball hB hsub hnot hne
  · rw [geometricLink_subcomplexGeneratedBy_compl_of_notMem K A hvA]
    exact hK v hvK

private theorem closed_curve_boundary_empty
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces] (hB : IsCombinatorialManifold 1 B) :
    (boundaryComplex 1 B).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s, hs, _⟩ := (boundaryComplex 1 B).mem_space_iff.mp hx
  have hfaces : (boundaryComplex 1 B).faces = ∅ := by
    simpa only [boundaryComplex_eq_canonical] using hB.boundaryComplex_faces_eq_empty B
  rw [hfaces] at hs
  exact hs

/-- The two actual interfaces of a finite manifold complement.
Their equalities follow from the intrinsic boundary formula, not
from an assumed collar or transversality chart. -/
theorem actual_interfaces
    (N W R Q : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite W.faces] [Finite R.faces] [Finite Q.faces]
    (hN : IsCombinatorialManifoldWithBoundary 2 N)
    (hW : IsCombinatorialManifoldWithBoundary 2 W)
    (hR : IsCombinatorialManifoldWithBoundary 2 R)
    (hQ : IsCombinatorialManifoldWithBoundary 1 Q)
    (hWN : W.space ⊆ N.space) (hRsp : R.space = closure (N.space \ W.space))
    (htrace : W.space ∩ (boundaryComplex 2 N).space = Q.space) :
    W.space ∩ R.space =
      closure ((boundaryComplex 2 W).space \ (boundaryComplex 2 N).space) ∧
    R.space ∩ (boundaryComplex 2 N).space =
      closure ((boundaryComplex 2 N).space \ Q.space) := by
  let B := boundaryComplex 2 W
  let D := boundaryComplex 2 N
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 W).to_subtype
  letI : Finite D.faces := (boundaryComplex_faces_finite 2 N).to_subtype
  have hB : IsCombinatorialManifold 1 B := isCombinatorialManifold_boundaryComplex W hW
  have hD : IsCombinatorialManifold 1 D := isCombinatorialManifold_boundaryComplex N hN
  have hBW : B.space ⊆ W.space := boundaryComplex_space_subset 2 W
  have hDN : D.space ⊆ N.space := boundaryComplex_space_subset 2 N
  have hQW : Q.space ⊆ W.space := fun _ hx => (htrace.symm.subset hx).1
  have hQD : Q.space ⊆ D.space := fun _ hx => (htrace.symm.subset hx).2
  have hQB : Q.space ⊆ B.space := fun _ hx =>
    inter_boundaryComplex_space_subset_of_subset N W hN hW hWN ⟨hQW hx, hQD hx⟩
  have hQbdB : Disjoint Q.space (boundaryComplex 1 B).space := by
    rw [closed_curve_boundary_empty B hB]
    exact disjoint_empty _
  have hQbdD : Disjoint Q.space (boundaryComplex 1 D).space := by
    rw [closed_curve_boundary_empty D hD]
    exact disjoint_empty _
  have hQBfront : Q.space ∩ closure (B.space \ Q.space) = (boundaryComplex 1 Q).space :=
    inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary B Q
      hB.isCombinatorialManifoldWithBoundary hQ hQB hQbdB
  have hQDfront : Q.space ∩ closure (D.space \ Q.space) = (boundaryComplex 1 Q).space :=
    inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary D Q
      hD.isCombinatorialManifoldWithBoundary hQ hQD hQbdD
  have hdiffB : B.space \ Q.space = B.space \ D.space := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxQ⟩
      exact ⟨hxB, fun hxD => hxQ (htrace.subset ⟨hBW hxB, hxD⟩)⟩
    · rintro x ⟨hxB, hxD⟩
      exact ⟨hxB, fun hxQ => hxD (hQD hxQ)⟩
  have hdiffD : D.space \ W.space = D.space \ Q.space := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxW⟩
      exact ⟨hxD, fun hxQ => hxW (hQW hxQ)⟩
    · rintro x ⟨hxD, hxQ⟩
      exact ⟨hxD, fun hxW => hxQ (htrace.subset ⟨hxW, hxD⟩)⟩
  have hRN : R.space ⊆ N.space := by
    rw [hRsp]
    exact closure_minimal sdiff_subset (isPolyhedron_space N).isClosed
  have hRboundary : (boundaryComplex 2 R).space =
      closure (D.space \ Q.space) ∪ closure (B.space \ Q.space) := by
    have h := boundaryComplex_space_of_closure_sdiff N W R hN hW hWN hR hRsp
    change (boundaryComplex 2 R).space = closure (D.space \ W.space) ∪
      closure (B.space \ D.space) at h
    rwa [hdiffD, ← hdiffB] at h
  have hseamB : W.space ∩ R.space ⊆ B.space := by
    rw [hRsp]
    exact inter_closure_sdiff_subset_boundaryComplex N W hN hW hWN
  have hnew : W.space ∩ R.space = closure (B.space \ Q.space) := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxR⟩
      have hxB := hseamB ⟨hxW, hxR⟩
      by_cases hxD : x ∈ D.space
      · have hxQ := htrace.subset ⟨hxW, hxD⟩
        have hxRbd := inter_boundaryComplex_space_subset_of_subset N R hN hR hRN ⟨hxR, hxD⟩
        rcases hRboundary.subset hxRbd with hOld | hNew
        · exact (hQBfront.symm.subset (hQDfront.subset ⟨hxQ, hOld⟩)).2
        · exact hNew
      · exact subset_closure ⟨hxB, fun hxQ => hxD (hQD hxQ)⟩
    · apply closure_minimal _ ((isPolyhedron_space W).isClosed.inter (isPolyhedron_space R).isClosed)
      rintro x ⟨hxB, hxQ⟩
      have hxW := hBW hxB
      have hxD : x ∉ D.space := fun hxD => hxQ (htrace.subset ⟨hxW, hxD⟩)
      refine ⟨hxW, ?_⟩
      by_contra hxR
      have hxnot : x ∉ closure (N.space \ W.space) := by rwa [← hRsp]
      have hnhds : W.space ∈ 𝓝[N.space] x := by
        have hO := isClosed_closure.isOpen_compl.mem_nhds hxnot
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyN hyO
        by_contra hyW
        exact hyO (subset_closure ⟨hyN, hyW⟩)
      exact hxD ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N W hN hW hWN hxW hnhds).mp hxB)
  constructor
  · simpa only [hdiffB] using hnew
  · change R.space ∩ D.space = closure (D.space \ Q.space)
    apply Subset.antisymm
    · rintro x ⟨hxR, hxD⟩
      by_cases hxW : x ∈ W.space
      · have hxQ := htrace.subset ⟨hxW, hxD⟩
        have hxNew := hnew.subset ⟨hxW, hxR⟩
        exact (hQDfront.symm.subset (hQBfront.subset ⟨hxQ, hxNew⟩)).2
      · exact subset_closure (hdiffD.subset ⟨hxD, hxW⟩)
    · apply closure_minimal _ ((isPolyhedron_space R).isClosed.inter (isPolyhedron_space D).isClosed)
      rintro x ⟨hxD, hxQ⟩
      refine ⟨?_, hxD⟩
      rw [hRsp]
      exact subset_closure ⟨hDN hxD, fun hxW => hxQ (htrace.subset ⟨hxW, hxD⟩)⟩

/-- Manufacture the actual finite complementary surface by
a compatible subdivision.  The input one-dimensional complex `Q` is precisely the
actual trace of the removed region on the original boundary. -/
theorem exists_actual_complement
    (N W Q : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite W.faces] [Finite Q.faces]
    (hN : IsCombinatorialManifoldWithBoundary 2 N)
    (hW : IsCombinatorialManifoldWithBoundary 2 W)
    (hQ : IsCombinatorialManifoldWithBoundary 1 Q)
    (hWN : W.space ⊆ N.space)
    (htrace : W.space ∩ (boundaryComplex 2 N).space = Q.space) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 R ∧
      R.space = closure (N.space \ W.space) ∧ R.space ⊆ N.space ∧
      W.space ∪ R.space = N.space ∧
      W.space ∩ R.space =
        closure ((boundaryComplex 2 W).space \ (boundaryComplex 2 N).space) ∧
      R.space ∩ (boundaryComplex 2 N).space =
        closure ((boundaryComplex 2 N).space \ Q.space) ∧
      (boundaryComplex 2 R).space =
        closure ((boundaryComplex 2 N).space \ W.space) ∪
          closure ((boundaryComplex 2 W).space \ (boundaryComplex 2 N).space) := by
  obtain ⟨T, hTN, hTfin, hATspace⟩ :=
    exists_isSubdivision_restrict_space N (isPolyhedron_space W) hWN
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T W.space
  let Q' := restrict A (boundaryComplex 2 T).space
  let R := subcomplexGeneratedBy T A.facesᶜ
  letI : Finite A.faces := (restrict_faces_finite T W.space).to_subtype
  letI : Finite Q'.faces := (restrict_faces_finite A (boundaryComplex 2 T).space).to_subtype
  letI : Finite R.faces := (subcomplexGeneratedBy_faces_finite T A.facesᶜ).to_subtype
  have hAspace : A.space = W.space := hATspace
  have hT : IsCombinatorialManifoldWithBoundary 2 T := hN.of_isSubdivision hTN
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T W.space
  have hAid : IsPLHomeomorphOn (id : E → E) W.space A.space := by
    rw [hAspace]
    exact (isPolyhedron_space W).isPLHomeomorphOn_id
  have hA : IsCombinatorialManifoldWithBoundary 2 A := hW.of_isPLHomeomorphOn hAid
  have hQ'space : Q'.space = Q.space := by
    change (restrict A (boundaryComplex 2 T).space).space = Q.space
    rw [restrict_space_eq_inter_of_faces_subset T A (boundaryComplex 2 T) hAT
      (boundaryComplex_faces_subset 2 T), hAspace,
      boundaryComplex_space_of_isSubdivision N T hN hTN]
    exact htrace
  have hQid : IsPLHomeomorphOn (id : E → E) Q.space Q'.space := by
    rw [hQ'space]
    exact (isPolyhedron_space Q).isPLHomeomorphOn_id
  have hQ' : IsCombinatorialManifoldWithBoundary 1 Q' := hQ.of_isPLHomeomorphOn hQid
  have hR : IsCombinatorialManifoldWithBoundary 2 R :=
    surface_subcomplex_complement T A hT hA hAT hQ'
  have hRsp : R.space = closure (N.space \ W.space) := by
    rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T A Subset.rfl hAT,
      hTN.space_eq, hAspace]
  have hRN : R.space ⊆ N.space := by
    rw [hRsp]
    exact closure_minimal sdiff_subset (isPolyhedron_space N).isClosed
  have hcover : W.space ∪ R.space = N.space := by
    apply Subset.antisymm (union_subset hWN hRN)
    intro x hx
    by_cases hxW : x ∈ W.space
    · exact Or.inl hxW
    · exact Or.inr (hRsp.symm.subset (subset_closure ⟨hx, hxW⟩))
  obtain ⟨hseam, hOld⟩ := actual_interfaces N W R Q hN hW hR hQ hWN hRsp htrace
  exact ⟨R, Set.toFinite R.faces, hR, hRsp, hRN, hcover, hseam, hOld,
    boundaryComplex_space_of_closure_sdiff N W R hN hW hWN hR hRsp⟩

end RauzyN4.FiniteSurfaceComplement
