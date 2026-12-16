import RauzyN4.WalledArcPartialDoubleRim
import RauzyN4.WalledArcDiskMarking
import RauzyN4.DiskCrosscutSides

/-!
A circle-free disk in the actual partial double gives the actual
marked spanning disk in the original walled manifold.  The side disk
is produced by the proper-crosscut theorem, its boundary and properness
are computed in the actual first copy, and the whole original boundary
arc returns under the literal inverse of the first inclusion.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism RauzyN4.WalledArcPartialDouble

namespace RauzyN4.WalledArcDiskFromClean

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq DoubleSpace := Classical.decEq _
local notation "I" => Icc (0 : ℝ) 1

private theorem image_inter_of_injOn
    {E F : Type*} {f : E → F} {U S T : Set E}
    (hf : InjOn f U) (hS : S ⊆ U) (hT : T ⊆ U) :
    f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    exact ⟨x, ⟨hx, hf (hT hy) (hS hx) hyx ▸ hy⟩, rfl⟩

theorem of_actual_clean_disk
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (R : WalledArcPartialDouble.Data D B)
    {Q : Set DoubleSpace} {r : (Fin 3 → ℝ) → DoubleSpace}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQN : Q ⊆ R.double.complex.space)
    (hproper : Q ∩ (boundaryComplex 3 R.double.complex).space =
      r '' stdSimplexBoundary 2)
    (hrim : r '' stdSimplexBoundary 2 = R.firstArc ∪ R.secondArc)
    {Γ : Set DoubleSpace} {δ : ℝ → DoubleSpace}
    (hδ : IsPLHomeomorphOn δ I Γ)
    (hδ0 : δ 0 = R.endpoint0) (hδ1 : δ 1 = R.endpoint1)
    (hintersection : Q ∩ R.double.seam.space = Γ) :
    Nonempty (WalledArcDiskMarking.Data D B) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite R.carrier.faces := R.finite_carrier.to_subtype
  letI : Finite R.early.faces := R.finite_early.to_subtype
  letI : Finite R.double.complex.faces := R.double.complex_finite.to_subtype
  letI : Finite R.double.positive.faces := R.double.positive_finite.to_subtype
  letI : Finite R.double.negative.faces := R.double.negative_finite.to_subtype
  letI : Finite R.double.seam.faces := R.double.seam_finite.to_subtype
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hΓQ : Γ ⊆ Q := hintersection.symm.subset.trans inter_subset_left
  have hΓS : Γ ⊆ R.double.seam.space := hintersection.symm.subset.trans inter_subset_right
  have hΓ0 : R.endpoint0 ∈ Γ := hδ0 ▸ hδ.bijOn.mapsTo h0
  have hΓ1 : R.endpoint1 ∈ Γ := hδ1 ▸ hδ.bijOn.mapsTo h1
  have hfirstQ : R.firstArc ⊆ Q := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hrim.symm.subset (Or.inl hx)
    exact hr.bijOn.mapsTo ht.1
  have hsecondQ : R.secondArc ⊆ Q := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hrim.symm.subset (Or.inr hx)
    exact hr.bijOn.mapsTo ht.1
  have hΓrim : Γ ∩ (r '' stdSimplexBoundary 2) = {δ 0, δ 1} := by
    rw [hδ0, hδ1, hrim]
    apply Subset.antisymm
    · rintro x ⟨hxΓ, hx | hx⟩
      · exact R.first_seam.subset ⟨hx, hΓS hxΓ⟩
      · exact R.second_seam.subset ⟨hx, hΓS hxΓ⟩
    · rintro x (rfl | rfl)
      · exact ⟨hΓ0, Or.inl (R.first_zero ▸ R.first_embedding.bijOn.mapsTo h0)⟩
      · exact ⟨hΓ1, Or.inl (R.first_one ▸ R.first_embedding.bijOn.mapsTo h1)⟩
  have hΓBd : Γ ∩ (boundaryComplex 2 R.double.seam).space =
      {R.endpoint0, R.endpoint1} := by
    apply Subset.antisymm
    · intro x hx
      have hxBd := (R.seam_proper.symm.subset hx.2).2
      have hxrim : x ∈ r '' stdSimplexBoundary 2 := hproper.subset ⟨hΓQ hx.1, hxBd⟩
      have hh := hΓrim.subset ⟨hx.1, hxrim⟩
      simpa only [hδ0, hδ1] using hh
    · rintro x (rfl | rfl)
      · exact ⟨hΓ0, R.endpoint0_boundary⟩
      · exact ⟨hΓ1, R.endpoint1_boundary⟩
  have hcover : Q ⊆ R.double.positive.space ∪ R.double.negative.space :=
    hQN.trans R.double.union_eq.subset
  have hmeet : Q ∩ (R.double.positive.space ∩ R.double.negative.space) = Γ := by
    rw [R.double.inter_eq]
    exact hintersection
  have hfirst_ne : (Q ∩ (R.double.positive.space \ R.double.negative.space)).Nonempty := by
    have ht : (1 / 2 : ℝ) ∈ I := by norm_num
    have hx := R.first_embedding.bijOn.mapsTo ht
    refine ⟨R.firstParameter (1 / 2), hfirstQ hx, R.first_side hx, ?_⟩
    intro hy
    have hs := R.double.inter_eq.subset ⟨R.first_side hx, hy⟩
    rcases R.first_seam.subset ⟨hx, hs⟩ with hh | hh
    · have he := R.first_embedding.bijOn.injOn ht h0 (hh.trans R.first_zero.symm)
      norm_num at he
    · have he := R.first_embedding.bijOn.injOn ht h1 (hh.trans R.first_one.symm)
      norm_num at he
  have hsecond_ne : (Q ∩ (R.double.negative.space \ R.double.positive.space)).Nonempty := by
    have ht : (1 / 2 : ℝ) ∈ I := by norm_num
    have hx := R.second_embedding.bijOn.mapsTo ht
    refine ⟨R.secondParameter (1 / 2), hsecondQ hx, R.second_side hx, ?_⟩
    intro hy
    have hs := R.double.inter_eq.subset ⟨hy, R.second_side hx⟩
    rcases R.second_seam.subset ⟨hx, hs⟩ with hh | hh
    · have he := R.second_embedding.bijOn.injOn ht h0 (hh.trans R.second_zero.symm)
      norm_num at he
    · have he := R.second_embedding.bijOn.injOn ht h1 (hh.trans R.second_one.symm)
      norm_num at he
  obtain ⟨s, hs, hsB⟩ := DiskCrosscutSides.exists_first_disk hr hδ hΓQ hΓrim
    (isPolyhedron_space R.double.positive).isClosed
    (isPolyhedron_space R.double.negative).isClosed hcover hmeet hfirst_ne hsecond_ne
  let Q₁ := Q ∩ R.double.positive.space
  have hQ₁ball : IsPLBall 2 Q₁ := ⟨s, hs⟩
  have hΓX : Γ ⊆ R.double.positive.space :=
    hΓS.trans (R.double.inter_eq.symm.subset.trans inter_subset_left)
  have hΓpoly : IsPolyhedron Γ :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ).isPolyhedron
  have hsB' : s '' stdSimplexBoundary 2 = Γ ∪ R.firstArc := by
    rw [hsB, hrim]
    apply Subset.antisymm
    · rintro x (⟨hxQX, hx | hx⟩ | hxΓ)
      · exact Or.inr hx
      · have hxS := R.double.inter_eq.subset ⟨hxQX.2, R.second_side hx⟩
        exact Or.inl (hintersection.subset ⟨hxQX.1, hxS⟩)
      · exact Or.inl hxΓ
    · rintro x (hxΓ | hx)
      · exact Or.inr hxΓ
      · exact Or.inl ⟨⟨hfirstQ hx, R.first_side hx⟩, Or.inl hx⟩
  have hcarrierBd : (boundaryComplex 3 R.carrier).space =
      (boundaryComplex 3 D.carrier).space :=
    boundaryComplex_space_of_isSubdivision D.carrier R.carrier D.manifold R.carrier_subdivision
  have hearlyBd : (boundaryComplex 2 R.early).space =
      (boundaryComplex 2 D.early).space :=
    boundaryComplex_space_of_isSubdivision D.early R.early D.early_manifold R.early_subdivision
  have hseamBd : (boundaryComplex 2 R.double.seam).space =
      R.double.first '' (boundaryComplex 2 R.early).space :=
    boundaryComplex_space_of_isPLHomeomorphOn R.early R.double.seam
      (D.early_manifold.of_isSubdivision R.early_subdivision) R.double.seam_pl
  have hSBpositive : R.double.seam.space ⊆ (boundaryComplex 3 R.double.positive).space := by
    rw [R.double.seam_first, R.double.first_boundary]
    exact image_mono (space_mono_of_faces_subset R.boundary_subcomplex)
  have hfirstBd : R.firstArc ⊆ (boundaryComplex 3 R.double.positive).space := by
    change R.double.first '' (B.parameter '' I) ⊆ (boundaryComplex 3 R.double.positive).space
    rw [R.double.first_boundary, hcarrierBd]
    exact image_mono B.boundary
  have hsproper : Q₁ ∩ (boundaryComplex 3 R.double.positive).space = Γ ∪ R.firstArc := by
    apply Subset.antisymm
    · rintro z ⟨hzQX, hzB⟩
      obtain ⟨a, haB, haz⟩ := R.double.first_boundary.subset hzB
      by_cases haE : a ∈ R.early.space
      · exact Or.inl (hintersection.subset ⟨hzQX.1,
          R.double.seam_first.symm.subset ⟨a, haE, haz⟩⟩)
      · have hzNbd : z ∈ (boundaryComplex 3 R.double.complex).space :=
          R.double.boundary_eq.symm.subset (Or.inl ⟨a, subset_closure ⟨haB, haE⟩, haz⟩)
        rcases hrim.subset (hproper.subset ⟨hzQX.1, hzNbd⟩) with hzfirst | hzsecond
        · exact Or.inr hzfirst
        · exact Or.inl (hintersection.subset ⟨hzQX.1,
            R.double.inter_eq.subset ⟨hzQX.2, R.second_side hzsecond⟩⟩)
    · rintro z (hzΓ | hzfirst)
      · exact ⟨⟨hΓQ hzΓ, hΓX hzΓ⟩, hSBpositive (hΓS hzΓ)⟩
      · exact ⟨⟨hfirstQ hzfirst, R.first_side hzfirst⟩, hfirstBd hzfirst⟩
  let f : DoubleSpace → E3 := Function.invFunOn R.double.first R.carrier.space
  have hf : IsPLHomeomorphOn f R.double.positive.space R.carrier.space := R.double.first_pl.symm
  have hffirst (a : E3) (ha : a ∈ R.carrier.space) : f (R.double.first a) = a :=
    R.double.first_pl.bijOn.invOn_invFunOn.1 ha
  have hfirstf (z : DoubleSpace) (hz : z ∈ R.double.positive.space) : R.double.first (f z) = z :=
    R.double.first_pl.bijOn.invOn_invFunOn.2 hz
  let α : ℝ → E3 := f ∘ δ
  have hαimage : α '' I = f '' Γ := by
    change (f ∘ δ) '' I = f '' Γ
    rw [image_comp, hδ.image_eq]
  have hα : IsPLHomeomorphOn α I (α '' I) := by
    rw [hαimage]
    exact hδ.trans (hf.restrict hΓpoly hΓX)
  have hαE : α '' I ⊆ D.early.space := by
    rw [hαimage]
    rintro a ⟨z, hz, rfl⟩
    obtain ⟨b, hb, hbz⟩ := R.double.seam_first.subset (hΓS hz)
    rw [← hbz, hffirst b (R.double.seam_source_subset hb)]
    exact R.early_subdivision.space_eq.subset hb
  have hα0 : α 0 = B.a := by
    change f (δ 0) = B.a
    rw [hδ0]
    exact hffirst B.a (R.double.seam_source_subset R.original_a_early)
  have hα1 : α 1 = B.b := by
    change f (δ 1) = B.b
    rw [hδ1]
    exact hffirst B.b (R.double.seam_source_subset R.original_b_early)
  have hαBd : α '' I ∩ (boundaryComplex 2 D.early).space = {B.a, B.b} := by
    apply Subset.antisymm
    · rintro a ⟨haα, haBd⟩
      obtain ⟨z, hzΓ, hza⟩ := hαimage.subset haα
      have hzBd : z ∈ (boundaryComplex 2 R.double.seam).space := by
        rw [hseamBd]
        refine ⟨a, hearlyBd.symm.subset haBd, ?_⟩
        rw [← hza]
        exact hfirstf z (hΓX hzΓ)
      rcases hΓBd.subset ⟨hzΓ, hzBd⟩ with hz0 | hz1
      · left
        rw [← hza, hz0]
        exact hffirst B.a (R.double.seam_source_subset R.original_a_early)
      · right
        rw [← hza, hz1]
        exact hffirst B.b (R.double.seam_source_subset R.original_b_early)
    · rintro a (rfl | rfl)
      · exact ⟨⟨0, h0, hα0⟩, B.a_boundary⟩
      · exact ⟨⟨1, h1, hα1⟩, B.b_boundary⟩
  have hbackArc : f '' R.firstArc = B.parameter '' I := by
    change f '' (R.double.first '' (B.parameter '' I)) = _
    rw [image_image]
    change (f ∘ R.double.first) '' (B.parameter '' I) = B.parameter '' I
    have heq : EqOn (f ∘ R.double.first) id (B.parameter '' I) :=
      fun a ha => hffirst a (R.original_arc_subset ha)
    rw [heq.image_eq, image_id]
  let T := f '' Q₁
  let t : (Fin 3 → ℝ) → E3 := f ∘ s
  have ht : IsPLHomeomorphOn t (stdSimplex ℝ (Fin 3)) T :=
    hs.trans (hf.restrict hQ₁ball.isPolyhedron inter_subset_right)
  have hTD : T ⊆ D.carrier.space := by
    rintro a ⟨z, hz, rfl⟩
    exact R.carrier_subdivision.space_eq.subset (hf.bijOn.mapsTo hz.2)
  have htBd : t '' stdSimplexBoundary 2 = α '' I ∪ B.parameter '' I := by
    change (f ∘ s) '' stdSimplexBoundary 2 = _
    rw [image_comp, hsB', image_union, hbackArc, ← hαimage]
  have hfBd : (boundaryComplex 3 R.carrier).space =
      f '' (boundaryComplex 3 R.double.positive).space :=
    boundaryComplex_space_of_isPLHomeomorphOn R.double.positive R.carrier
      R.double.positive_manifold hf
  have hTproper : T ∩ (boundaryComplex 3 D.carrier).space =
      α '' I ∪ B.parameter '' I := by
    change (f '' Q₁) ∩ (boundaryComplex 3 D.carrier).space = _
    rw [← hcarrierBd, hfBd,
      ← image_inter_of_injOn hf.bijOn.injOn inter_subset_right
        (boundaryComplex_space_subset 3 R.double.positive),
      hsproper, image_union, hbackArc, ← hαimage]
  exact WalledArcDiskMarking.of_actual_disk D B ht hTD hα hαE hαBd hα0 hα1 htBd hTproper

end RauzyN4.WalledArcDiskFromClean
