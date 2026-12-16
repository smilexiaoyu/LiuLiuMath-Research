import RauzyN4.FiniteMarkedBoundaryLinks
import RauzyN4.SeparatingDiskCrosscut

/-!
The actual endpoint link of a proper disk in a finite three-manifold
split by a proper surface.  Both marked rim arcs, both actual sides,
the disk, and the seam are refined together.  Their link identities,
the opposite-side endpoint values, and a new once-crossing link arc
are produced internally from these original carriers.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualDiskEndpointLinks

open FiniteMarkedBoundaryLinks

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

private theorem link_mono
    {K L : Geometry.SimplicialComplex ℝ E} (hKL : K.faces ⊆ L.faces) (x : E) :
    (SimplicialComplex.geometricLink K {x}).space ⊆
      (SimplicialComplex.geometricLink L {x}).space :=
  space_mono_of_faces_subset (fun _ hs => ⟨hs.1, hs.2.1, hKL hs.2.2⟩)

private theorem interval_parameter_with_ends
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall 1 K.space) {a b : E} (hab : a ≠ b)
    (hbd : (boundaryComplex 1 K).space = {a, b}) :
    ∃ η : ℝ → E, IsPLHomeomorphOn η (Icc (0 : ℝ) 1) K.space ∧ η 0 = a ∧ η 1 = b := by
  obtain ⟨η, hη⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hK
  have hends : {η 0, η 1} = ({a, b} : Set E) :=
    (boundaryComplex_space_of_parametrized_Icc K zero_lt_one hη).symm.trans hbd
  have hηne : η 0 ≠ η 1 := by
    intro h
    have hh := hη.bijOn.injOn (by norm_num) (by norm_num) h
    norm_num at hh
  rcases hends.subset (Or.inl rfl) with h0 | h0
  · have h1 : η 1 = b := by
      rcases hends.subset (Or.inr rfl) with h1 | h1
      · exact (hηne (h0.trans h1.symm)).elim
      · exact h1
    exact ⟨η, hη, h0, h1⟩
  · have h1 : η 1 = a := by
      rcases hends.subset (Or.inr rfl) with h1 | h1
      · exact h1
      · exact (hηne (h0.trans h1.symm)).elim
    refine ⟨fun t => η (1 - t), isPLHomeomorphOn_comp_one_sub hη, ?_, ?_⟩
    · simpa only [sub_zero] using h1
    · simpa only [sub_self] using (show η 0 = b from h0)

private theorem parameter_midpoint_not_vertices
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) K.space) :
    ∃ η' : ℝ → E, IsPLHomeomorphOn η' (Icc (0 : ℝ) 1) K.space ∧
      η' 0 = η 0 ∧ η' 1 = η 1 ∧ η' (1 / 2) ∉ K.vertices := by
  let invη := Function.invFunOn η (Icc (0 : ℝ) 1)
  obtain ⟨t, ht, havoid⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    ((SimplicialComplex.finite_vertices K).image invη)
  obtain ⟨τ, hτ, hτ0, hτ1, hτhalf⟩ :=
    exists_isPLHomeomorphOn_Icc_fixing_endpoints
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) ht
  refine ⟨η ∘ τ, hτ.trans hη, congrArg η hτ0, congrArg η hτ1, ?_⟩
  intro hvertex
  change η (τ (1 / 2)) ∈ K.vertices at hvertex
  rw [hτhalf] at hvertex
  exact havoid ⟨η t, hvertex, hη.bijOn.invOn_invFunOn.1 (Ioo_subset_Icc_self ht)⟩

structure Data (K F : Geometry.SimplicialComplex ℝ E) (Q : Set E) (x : E) (U : Set E) where
  refined : Geometry.SimplicialComplex ℝ E
  finite_refined : refined.faces.Finite
  subdivision : IsSubdivision refined K
  vertex : {x} ∈ refined.faces
  star_subset : closedStar refined x ⊆ U
  link : Geometry.SimplicialComplex ℝ E
  finite_link : link.faces.Finite
  link_eq : link = SimplicialComplex.geometricLink refined {x}
  cone : IsConeBase x link
  diskParameter : (Fin 3 → ℝ) → E
  disk_parameter : IsPLHomeomorphOn diskParameter (stdSimplex ℝ (Fin 3)) link.space
  oldArc : Set E
  oldParameter : ℝ → E
  old_parameter : IsPLHomeomorphOn oldParameter (Icc (0 : ℝ) 1) oldArc
  old_subset : oldArc ⊆ link.space
  old_boundary : oldArc ∩ (diskParameter '' stdSimplexBoundary 2) =
    {oldParameter 0, oldParameter 1}
  seamArc : Set E
  seam_subset : seamArc ⊆ link.space
  seamComplex : Geometry.SimplicialComplex ℝ E
  finite_seamComplex : seamComplex.faces.Finite
  seam_subcomplex : seamComplex.faces ⊆ link.faces
  seam_space : seamComplex.space = seamArc
  seam_ball : IsPLBall 1 seamComplex.space
  leftComplex : Geometry.SimplicialComplex ℝ E
  rightComplex : Geometry.SimplicialComplex ℝ E
  finite_leftComplex : leftComplex.faces.Finite
  finite_rightComplex : rightComplex.faces.Finite
  left_subcomplex : leftComplex.faces ⊆ link.faces
  right_subcomplex : rightComplex.faces ⊆ link.faces
  side_cover : link.space = leftComplex.space ∪ rightComplex.space
  side_meet : leftComplex.space ∩ rightComplex.space = seamArc
  newArc : Set E
  newParameter : ℝ → E
  new_parameter : IsPLHomeomorphOn newParameter (Icc (0 : ℝ) 1) newArc
  new_subset : newArc ⊆ link.space
  new_boundary : newArc ∩ (diskParameter '' stdSimplexBoundary 2) =
    {newParameter 0, newParameter 1}
  new_zero : newParameter 0 = oldParameter 0
  new_one : newParameter 1 = oldParameter 1
  crossing : E
  crossing_mem : crossing ∈ link.space
  crossing_not_boundary : crossing ∉ diskParameter '' stdSimplexBoundary 2
  crossing_not_vertex : crossing ∉ seamComplex.vertices
  new_midpoint : newParameter (1 / 2) = crossing
  left_endpoint : newParameter 0 ∈ leftComplex.space \ seamArc
  right_endpoint : newParameter 1 ∈ rightComplex.space \ seamArc
  crossing_eq : newArc ∩ seamArc = {crossing}
  disk_germ : ∀ᶠ z in 𝓝 x, z ∈ coneSet x oldArc ↔ z ∈ Q
  seam_germ : ∀ᶠ z in 𝓝 x, z ∈ coneSet x seamArc ↔ z ∈ F.space

/-- Every condition refers to the original disk, original split
carriers, and its two actual marked boundary arcs.  In particular,
no transverse link, small support, or new crosscut is an input. -/
theorem exists_actual_endpoint_links
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    {X Y : Set E} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    (hcover : K.space = X ∪ Y) (hmeet : X ∩ Y = F.space)
    {Q : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) A)
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) B)
    (hrim : r '' stdSimplexBoundary 2 = A ∪ B)
    (hAX : A ⊆ X) (hBY : B ⊆ Y)
    {x y : E} (hxy : x ≠ y)
    (hα0 : α 0 = x) (hα1 : α 1 = y) (hβ0 : β 0 = x) (hβ1 : β 1 = y)
    (hAF : A ∩ F.space = {x, y}) (hBF : B ∩ F.space = {x, y})
    (hxFbd : x ∈ (boundaryComplex 2 F).space)
    (hFproper : ∀ᶠ z in 𝓝 x,
      (z ∈ F.space ∧ z ∈ (boundaryComplex 3 K).space) ↔
        z ∈ (boundaryComplex 2 F).space)
    {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    Nonempty (Data K F Q x U) := by
  have hXK : X ⊆ K.space := fun _ hz => hcover.symm.subset (Or.inl hz)
  have hYK : Y ⊆ K.space := fun _ hz => hcover.symm.subset (Or.inr hz)
  have hFK : F.space ⊆ K.space := hmeet.symm.subset.trans (inter_subset_left.trans hXK)
  have hQpoly : IsPolyhedron Q := (show IsPLBall 2 Q from ⟨r, hr⟩).isPolyhedron
  have hApoly : IsPolyhedron A :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hα).isPolyhedron
  have hBpoly : IsPolyhedron B :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hβ).isPolyhedron
  have hxA : x ∈ A := hα0 ▸ hα.bijOn.mapsTo (by norm_num)
  have hxB : x ∈ B := hβ0 ▸ hβ.bijOn.mapsTo (by norm_num)
  have hxRim : x ∈ r '' stdSimplexBoundary 2 := hrim.symm.subset (Or.inl hxA)
  have hxQ : x ∈ Q := (hQproper.symm.subset hxRim).1
  have hxKbd : x ∈ (boundaryComplex 3 K).space := (hQproper.symm.subset hxRim).2
  have hxF : x ∈ F.space := boundaryComplex_space_subset 2 F hxFbd
  let marks : Fin 6 → Set E := ![F.space, Q, X, Y, A, B]
  have hpoly : ∀ i, IsPolyhedron (marks i) := by
    intro i
    fin_cases i
    · exact isPolyhedron_space F
    · exact hQpoly
    · exact hX
    · exact hY
    · exact hApoly
    · exact hBpoly
  have hsub : ∀ i, marks i ⊆ K.space := by
    intro i
    fin_cases i
    · exact hFK
    · exact hQK
    · exact hXK
    · exact hYK
    · exact hAX.trans hXK
    · exact hBY.trans hYK
  obtain ⟨R, hR, hRfin, hxR, hstar, hmarks⟩ := exists_actual_marked_star marks K
    hpoly hsub (hQK hxQ) (hU.inter isClosed_singleton.isOpen_compl) ⟨hxU, hxy⟩
  letI : Finite R.faces := hRfin.to_subtype
  let Fs := restrict R F.space
  let Qs := restrict R Q
  let Xs := restrict R X
  let Ys := restrict R Y
  let As := restrict R A
  let Bs := restrict R B
  letI : Finite Fs.faces := (restrict_faces_finite R F.space).to_subtype
  letI : Finite Qs.faces := (restrict_faces_finite R Q).to_subtype
  letI : Finite Xs.faces := (restrict_faces_finite R X).to_subtype
  letI : Finite Ys.faces := (restrict_faces_finite R Y).to_subtype
  letI : Finite As.faces := (restrict_faces_finite R A).to_subtype
  letI : Finite Bs.faces := (restrict_faces_finite R B).to_subtype
  have hsF : Fs.space = F.space := hmarks 0
  have hsQ : Qs.space = Q := hmarks 1
  have hsX : Xs.space = X := hmarks 2
  have hsY : Ys.space = Y := hmarks 3
  have hsA : As.space = A := hmarks 4
  have hsB : Bs.space = B := hmarks 5
  have hFR : Fs.faces ⊆ R.faces := restrict_faces_subset R F.space
  have hQR : Qs.faces ⊆ R.faces := restrict_faces_subset R Q
  have hXR : Xs.faces ⊆ R.faces := restrict_faces_subset R X
  have hYR : Ys.faces ⊆ R.faces := restrict_faces_subset R Y
  have hAR : As.faces ⊆ R.faces := restrict_faces_subset R A
  have hBR : Bs.faces ⊆ R.faces := restrict_faces_subset R B
  have hFid : IsPLHomeomorphOn (id : E → E) F.space Fs.space := by
    rw [hsF]
    exact (isPolyhedron_space F).isPLHomeomorphOn_id
  have hFm : IsCombinatorialManifoldWithBoundary 2 Fs := hF.of_isPLHomeomorphOn hFid
  have hrQs : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Qs.space := hsQ.symm ▸ hr
  have hQm : IsCombinatorialManifoldWithBoundary 2 Qs :=
    (show IsPLBall 2 Qs.space from ⟨r, hrQs⟩).isCombinatorialManifoldWithBoundary
  have hαAs : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) As.space := hsA.symm ▸ hα
  have hβBs : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) Bs.space := hsB.symm ▸ hβ
  have hAm : IsCombinatorialManifoldWithBoundary 1 As :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hαAs).isCombinatorialManifoldWithBoundary
  have hBm : IsCombinatorialManifoldWithBoundary 1 Bs :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hβBs).isCombinatorialManifoldWithBoundary
  have hRm : IsCombinatorialManifoldWithBoundary 3 R := hK.of_isSubdivision hR
  have hBdR : (boundaryComplex 3 R).space = (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isSubdivision K R hK hR
  have hBdF : (boundaryComplex 2 Fs).space = (boundaryComplex 2 F).space := by
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn F Fs hF hFid
  have hBdQ : (boundaryComplex 2 Qs).space = r '' stdSimplexBoundary 2 :=
    (hrQs.image_stdSimplexBoundary_eq_boundaryComplex Qs rfl).symm
  have hBdA : (boundaryComplex 1 As).space = {x, y} := by
    rw [boundaryComplex_space_of_parametrized_Icc As zero_lt_one hαAs, hα0, hα1]
  have hBdB : (boundaryComplex 1 Bs).space = {x, y} := by
    rw [boundaryComplex_space_of_parametrized_Icc Bs zero_lt_one hβBs, hβ0, hβ1]
  have hxFs : {x} ∈ Fs.faces := ⟨hxR, by simpa using hxF⟩
  have hxQs : {x} ∈ Qs.faces := ⟨hxR, by simpa using hxQ⟩
  have hxAs : {x} ∈ As.faces := ⟨hxR, by simpa using hxA⟩
  have hxBs : {x} ∈ Bs.faces := ⟨hxR, by simpa using hxB⟩
  have hxBdR : {x} ∈ (boundaryComplex 3 R).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 R) hxR
      (mem_openSimplex_singleton x) (hBdR.symm ▸ hxKbd)
  have hxBdF : {x} ∈ (boundaryComplex 2 Fs).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 2 Fs) hxFs
      (mem_openSimplex_singleton x) (hBdF.symm ▸ hxFbd)
  have hxBdQ : {x} ∈ (boundaryComplex 2 Qs).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 2 Qs) hxQs
      (mem_openSimplex_singleton x) (hBdQ.symm ▸ hxRim)
  have hxBdA : {x} ∈ (boundaryComplex 1 As).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 1 As) hxAs
      (mem_openSimplex_singleton x) (hBdA.symm ▸ Or.inl rfl)
  have hxBdB : {x} ∈ (boundaryComplex 1 Bs).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 1 Bs) hxBs
      (mem_openSimplex_singleton x) (hBdB.symm ▸ Or.inl rfl)
  let L := SimplicialComplex.geometricLink R {x}
  let LF := SimplicialComplex.geometricLink Fs {x}
  let LQ := SimplicialComplex.geometricLink Qs {x}
  let LX := SimplicialComplex.geometricLink Xs {x}
  let LY := SimplicialComplex.geometricLink Ys {x}
  let LA := SimplicialComplex.geometricLink As {x}
  let LB := SimplicialComplex.geometricLink Bs {x}
  have hLfin : L.faces.Finite := hRfin.subset (SimplicialComplex.geometricLink_le R {x})
  letI : Finite L.faces := hLfin.to_subtype
  letI : Finite LF.faces := ((Set.toFinite Fs.faces).subset
    (SimplicialComplex.geometricLink_le Fs {x})).to_subtype
  letI : Finite LQ.faces := ((Set.toFinite Qs.faces).subset
    (SimplicialComplex.geometricLink_le Qs {x})).to_subtype
  letI : Finite LX.faces := ((Set.toFinite Xs.faces).subset
    (SimplicialComplex.geometricLink_le Xs {x})).to_subtype
  letI : Finite LY.faces := ((Set.toFinite Ys.faces).subset
    (SimplicialComplex.geometricLink_le Ys {x})).to_subtype
  have hLball : IsPLBall 2 L.space := by
    simpa only [Finset.card_singleton, Nat.reduceSub] using
      ((hRm.mem_boundaryComplex_faces_iff R).mp hxBdR).2.2
  have hLFball : IsPLBall 1 LF.space := by
    simpa only [Finset.card_singleton, Nat.reduceSub] using
      ((hFm.mem_boundaryComplex_faces_iff Fs).mp hxBdF).2.2
  have hLQball : IsPLBall 1 LQ.space := by
    simpa only [Finset.card_singleton, Nat.reduceSub] using
      ((hQm.mem_boundaryComplex_faces_iff Qs).mp hxBdQ).2.2
  have hLAball : IsPLBall 0 LA.space := by
    simpa only [Finset.card_singleton, Nat.reduceSub] using
      ((hAm.mem_boundaryComplex_faces_iff As).mp hxBdA).2.2
  have hLBball : IsPLBall 0 LB.space := by
    simpa only [Finset.card_singleton, Nat.reduceSub] using
      ((hBm.mem_boundaryComplex_faces_iff Bs).mp hxBdB).2.2
  obtain ⟨a, ha⟩ := isPLBall_zero_iff.mp hLAball
  obtain ⟨b, hb⟩ := isPLBall_zero_iff.mp hLBball
  have haLA : a ∈ LA.space := ha.symm.subset rfl
  have hbLB : b ∈ LB.space := hb.symm.subset rfl
  have hLFL : LF.space ⊆ L.space := link_mono hFR x
  have hLQL : LQ.space ⊆ L.space := link_mono hQR x
  have hLXL : LX.space ⊆ L.space := link_mono hXR x
  have hLYL : LY.space ⊆ L.space := link_mono hYR x
  have hLstar : L.space ⊆ closedStar R x := by
    rw [closedStar_eq_coneComplex_space R hxR]
    exact space_subset_coneComplex_space (isConeBase_geometricLink R)
  have haL : a ∈ L.space := link_mono hAR x haLA
  have hbL : b ∈ L.space := link_mono hBR x hbLB
  have haX : a ∈ LX.space := link_mono
    (show As.faces ⊆ Xs.faces from fun _ hs => ⟨hs.1, hs.2.trans hAX⟩) x haLA
  have hbY : b ∈ LY.space := link_mono
    (show Bs.faces ⊆ Ys.faces from fun _ hs => ⟨hs.1, hs.2.trans hBY⟩) x hbLB
  have haF : a ∉ LF.space := by
    intro haF
    have haA := hsA.subset ((space_mono_of_faces_subset
      (SimplicialComplex.geometricLink_le As {x})) haLA)
    have haF' := hsF.subset ((space_mono_of_faces_subset
      (SimplicialComplex.geometricLink_le Fs {x})) haF)
    rcases hAF.subset ⟨haA, haF'⟩ with hax | hay
    · exact notMem_geometricLink_space As (hax ▸ haLA)
    · exact (hstar (hLstar haL)).2 hay
  have hbF : b ∉ LF.space := by
    intro hbF
    have hbB := hsB.subset ((space_mono_of_faces_subset
      (SimplicialComplex.geometricLink_le Bs {x})) hbLB)
    have hbF' := hsF.subset ((space_mono_of_faces_subset
      (SimplicialComplex.geometricLink_le Fs {x})) hbF)
    rcases hBF.subset ⟨hbB, hbF'⟩ with hbx | hby
    · exact notMem_geometricLink_space Bs (hbx ▸ hbLB)
    · exact (hstar (hLstar hbL)).2 hby
  have hLFinter : LF.space = LX.space ∩ LY.space := by
    apply link_space_inter_of_eventually R Xs Ys Fs hXR hYR hFR
    filter_upwards [] with z
    rw [hsF, hsX, hsY, ← hmeet]
    rfl
  have hLunion : L.space = LX.space ∪ LY.space := by
    apply link_space_union_of_eventually R Xs Ys R hXR hYR Subset.rfl
    filter_upwards [] with z
    rw [hR.space_eq, hsX, hsY, hcover]
    rfl
  have hab : a ≠ b := by
    intro heq
    exact haF (hLFinter.symm.subset ⟨haX, heq.symm ▸ hbY⟩)
  have hLFproper : LF.space ∩ (boundaryComplex 2 L).space =
      (boundaryComplex 1 LF).space := by
    rw [← geometricLink_boundaryComplex (n := 2) R x,
      ← geometricLink_boundaryComplex (n := 1) Fs x]
    apply Eq.symm
    apply link_space_inter_of_eventually R Fs (boundaryComplex 3 R)
      (boundaryComplex 2 Fs) hFR (boundaryComplex_faces_subset 3 R)
      ((boundaryComplex_faces_subset 2 Fs).trans hFR)
    rw [hsF, hBdR, hBdF]
    exact hFproper.mono fun _ h => h.symm
  have hLQproper : LQ.space ∩ (boundaryComplex 2 L).space =
      (boundaryComplex 1 LQ).space := by
    rw [← geometricLink_boundaryComplex (n := 2) R x,
      ← geometricLink_boundaryComplex (n := 1) Qs x]
    apply Eq.symm
    apply link_space_inter_of_eventually R Qs (boundaryComplex 3 R)
      (boundaryComplex 2 Qs) hQR (boundaryComplex_faces_subset 3 R)
      ((boundaryComplex_faces_subset 2 Qs).trans hQR)
    filter_upwards [] with z
    rw [hsQ, hBdR, hBdQ, ← hQproper]
    rfl
  have hLQbd : (boundaryComplex 1 LQ).space = {a, b} := by
    rw [← geometricLink_boundaryComplex (n := 1) Qs x]
    have h := link_space_union_of_eventually R As Bs (boundaryComplex 2 Qs)
      hAR hBR ((boundaryComplex_faces_subset 2 Qs).trans hQR) (x := x) (by
        filter_upwards [] with z
        rw [hBdQ, hrim, hsA, hsB]
        rfl)
    rw [h, ha, hb, singleton_union]
  obtain ⟨rL, hrL⟩ := hLball
  obtain ⟨ηF₀, hηF₀⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hLFball
  obtain ⟨ηF, hηF, -, -, hηFvertex⟩ := parameter_midpoint_not_vertices LF hηF₀
  obtain ⟨ηQ, hηQ, hηQ0, hηQ1⟩ := interval_parameter_with_ends LQ hLQball hab hLQbd
  have hrLBd : rL '' stdSimplexBoundary 2 = (boundaryComplex 2 L).space :=
    hrL.image_stdSimplexBoundary_eq_boundaryComplex L rfl
  have hηFBd : LF.space ∩ (rL '' stdSimplexBoundary 2) = {ηF 0, ηF 1} := by
    rw [hrLBd, hLFproper, boundaryComplex_space_of_parametrized_Icc LF zero_lt_one hηF]
  have hηQBd : LQ.space ∩ (rL '' stdSimplexBoundary 2) = {ηQ 0, ηQ 1} := by
    rw [hrLBd, hLQproper, hLQbd, hηQ0, hηQ1]
  have haBd : a ∈ rL '' stdSimplexBoundary 2 := by
    rw [hrLBd]
    exact (hLQproper.symm.subset (hLQbd.symm.subset (Or.inl rfl))).2
  have hbBd : b ∈ rL '' stdSimplexBoundary 2 := by
    rw [hrLBd]
    exact (hLQproper.symm.subset (hLQbd.symm.subset (Or.inr rfl))).2
  obtain ⟨Anew, ηnew, c, hηnew, hAnewL, hnew0, hnew1, hnewmid, hnewBd, hnewF,
    hcL, hcBd, hcmid⟩ :=
    SeparatingDiskCrosscut.exists_transverse_crosscut_of_actual_closed_separation_with_midpoint
      hrL hηF hLFL hηFBd (isPolyhedron_space LX).isClosed (isPolyhedron_space LY).isClosed
      hLunion.subset (by rw [← hLFinter, inter_eq_right.mpr hLFL])
      haBd hbBd haX haF hbY hbF
  have hQcone : ∀ᶠ z in 𝓝 x, z ∈ coneSet x LQ.space ↔ z ∈ Q := by
    have h := cone_link_germ Qs hxQs
    rwa [hsQ] at h
  have hFcone : ∀ᶠ z in 𝓝 x, z ∈ coneSet x LF.space ↔ z ∈ F.space := by
    have h := cone_link_germ Fs hxFs
    rwa [hsF] at h
  refine ⟨{
    refined := R
    finite_refined := hRfin
    subdivision := hR
    vertex := hxR
    star_subset := fun z hz => (hstar hz).1
    link := L
    finite_link := hLfin
    link_eq := rfl
    cone := isConeBase_geometricLink R
    diskParameter := rL
    disk_parameter := hrL
    oldArc := LQ.space
    oldParameter := ηQ
    old_parameter := hηQ
    old_subset := hLQL
    old_boundary := hηQBd
    seamArc := LF.space
    seam_subset := hLFL
    seamComplex := LF
    finite_seamComplex := Set.toFinite LF.faces
    seam_subcomplex := fun _ hs => ⟨hs.1, hs.2.1, hFR hs.2.2⟩
    seam_space := rfl
    seam_ball := hLFball
    leftComplex := LX
    rightComplex := LY
    finite_leftComplex := Set.toFinite LX.faces
    finite_rightComplex := Set.toFinite LY.faces
    left_subcomplex := fun _ hs => ⟨hs.1, hs.2.1, hXR hs.2.2⟩
    right_subcomplex := fun _ hs => ⟨hs.1, hs.2.1, hYR hs.2.2⟩
    side_cover := hLunion
    side_meet := hLFinter.symm
    newArc := Anew
    newParameter := ηnew
    new_parameter := hηnew
    new_subset := hAnewL
    new_boundary := ?_
    new_zero := hnew0.trans hηQ0.symm
    new_one := hnew1.trans hηQ1.symm
    crossing := c
    crossing_mem := hcL
    crossing_not_boundary := hcBd
    crossing_not_vertex := hcmid.symm ▸ hηFvertex
    new_midpoint := hnewmid
    left_endpoint := hnew0.symm ▸ ⟨haX, haF⟩
    right_endpoint := hnew1.symm ▸ ⟨hbY, hbF⟩
    crossing_eq := hnewF
    disk_germ := hQcone
    seam_germ := hFcone }⟩
  rw [hnew0, hnew1]
  exact hnewBd

end RauzyN4.ActualDiskEndpointLinks
