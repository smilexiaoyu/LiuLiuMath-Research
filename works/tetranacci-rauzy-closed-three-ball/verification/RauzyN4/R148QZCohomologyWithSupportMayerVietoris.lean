import RauzyN4.R148QZRelativeMayerVietorisUnion

/-! Actual Q/Z Mayer–Vietoris with closed support.

The connecting map is the accepted actual relative connecting morphism,
transported only across the two De Morgan equalities.  Its three exactness
statements and naturality are proved from that actual relative sequence.
The biproduct-element proofs follow the fixed vendor's corresponding
integral support proof, with the actual End(Q/Z)-module cohomology objects.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
namespace RauzyN4.R148QZCohomologyWithSupportMayerVietoris
open R148QZRelativeCohomology R148QZRelativeMayerVietoris
open R148QZRelativeMayerVietorisUnion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev relativeCochains (A : Set X) := qzRelativeCochains (TopCat.of X) A
abbrev relativeCohomology (n : ℕ) (A : Set X) := qzRelativeCohomology (TopCat.of X) A n
abbrev relativeCochainMap (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) :=
  qzRelativeCochainMap (TopCat.ofHom f) hf
abbrev relativeMap (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) :=
  (qzRelativeCohomologyMap (TopCat.ofHom f) hf n).hom
abbrev relativeConnecting (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :=
  (qzRelativeMayerVietorisConnecting n A B hA hB).hom

private theorem relativeConnecting_natural (n : ℕ) (f : C(X, Y))
    {A B : Set X} {C D : Set Y}
    (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C) (hD : IsOpen D)
    (hfA : MapsTo f A C) (hfB : MapsTo f B D) :
    (relativeMap (n + 1) f (hfA.union_union hfB)).comp (relativeConnecting n C D hC hD) =
      (relativeConnecting n A B hA hB).comp (relativeMap n f (hfA.inter_inter hfB)) := by
  exact congrArg ModuleCat.Hom.hom
    (qzRelativeMayerVietorisConnecting_natural n (TopCat.ofHom f) hA hB hC hD hfA hfB)

private theorem relative_exact_inter (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom
      (relativeConnecting n A B hA hB) :=
  qzRelativeCohomology_mayerVietoris_exact_inter n A B hA hB

private theorem relative_exact_union (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact (relativeConnecting n A B hA hB)
      (HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) (n + 1)).hom :=
  qzRelativeCohomology_mayerVietoris_exact_union n A B hA hB

private theorem relative_exact_biprod (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact (HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom
      (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom :=
  qzRelativeCohomology_mayerVietoris_exact_biprod n A B hA hB

/-- Actual relative connecting morphism, with literal closed-support endpoints. -/
def closedSupportConnecting (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) :
    relativeCohomology n (K ∪ L)ᶜ →ₗ[Scalars] relativeCohomology (n + 1) (K ∩ L)ᶜ :=
  (eqToHom (congrArg (relativeCohomology (n + 1)) (compl_inter K L).symm)).hom.comp
    ((relativeConnecting n Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl).comp
      (eqToHom (congrArg (relativeCohomology n) (compl_union K L))).hom)

private theorem homology_biprod_decomposition (n : ℕ)
    (A B : CochainComplex (ModuleCat.{0} Scalars) ℕ) (x : (A ⊞ B).homology n) :
    (HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom
        ((HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom x) +
      (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom
        ((HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom x) = x := by
  have h := congrArg (fun f : A ⊞ B ⟶ A ⊞ B =>
    (HomologicalComplex.homologyMap f n).hom x) (biprod.total (X := A) (Y := B))
  simpa only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_add, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

private theorem homology_interSum_inl (n : ℕ) (A B : Set X)
    (a : relativeCohomology n A) :
    (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom
      ((HomologicalComplex.homologyMap
        (biprod.inl : relativeCochains A ⟶
          relativeCochains A ⊞ relativeCochains B) n).hom a) =
      relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a := by
  have h := congrArg (fun f : relativeCochains A ⟶ relativeCochains (A ∩ B) =>
    (HomologicalComplex.homologyMap f n).hom a)
    (biprod.inl_desc
      (relativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left))
      (relativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right)))
  rw [HomologicalComplex.homologyMap_comp] at h
  exact h

private theorem homology_interSum_inr (n : ℕ) (A B : Set X)
    (b : relativeCohomology n B) :
    (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom
      ((HomologicalComplex.homologyMap
        (biprod.inr : relativeCochains B ⟶
          relativeCochains A ⊞ relativeCochains B) n).hom b) =
      relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b := by
  have h := congrArg (fun f : relativeCochains B ⟶ relativeCochains (A ∩ B) =>
    (HomologicalComplex.homologyMap f n).hom b)
    (biprod.inr_desc
      (relativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left))
      (relativeCochainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right)))
  rw [HomologicalComplex.homologyMap_comp] at h
  exact h

private theorem relativeInterSum_homology_image_iff (n : ℕ) (A B : Set X)
    (x : relativeCohomology n (A ∩ B)) :
    (∃ y : (relativeCochains A ⊞ relativeCochains B).homology n,
      (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom y = x) ↔
    ∃ a : relativeCohomology n A, ∃ b : relativeCohomology n B,
      relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a +
        relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b = x := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(HomologicalComplex.homologyMap
      (biprod.fst : relativeCochains A ⊞ relativeCochains B ⟶ _) n).hom y,
      (HomologicalComplex.homologyMap
      (biprod.snd : relativeCochains A ⊞ relativeCochains B ⟶ _) n).hom y, ?_⟩
    erw [← homology_interSum_inl n A B, ← homology_interSum_inr n A B, ← map_add,
      homology_biprod_decomposition]
  · rintro ⟨a, b, hab⟩
    refine ⟨(HomologicalComplex.homologyMap
      (biprod.inl : relativeCochains A ⟶ relativeCochains A ⊞
        relativeCochains B) n).hom a +
      (HomologicalComplex.homologyMap
      (biprod.inr : relativeCochains B ⟶ relativeCochains A ⊞
        relativeCochains B) n).hom b, ?_⟩
    rw [map_add, homology_interSum_inl, homology_interSum_inr]
    exact hab

private theorem homology_unionDifference_fst (n : ℕ) (A B : Set X)
    (x : relativeCohomology n (A ∪ B)) :
    (HomologicalComplex.homologyMap
      (biprod.fst : relativeCochains A ⊞ relativeCochains B ⟶
        relativeCochains A) n).hom
      ((HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom x) =
    relativeMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx) x := by
  have h := congrArg (fun f : relativeCochains (A ∪ B) ⟶ relativeCochains A =>
    (HomologicalComplex.homologyMap f n).hom x)
    (biprod.lift_fst
      (relativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx))
      (-(relativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx))))
  rw [HomologicalComplex.homologyMap_comp] at h
  exact h

private theorem homology_unionDifference_snd (n : ℕ) (A B : Set X)
    (x : relativeCohomology n (A ∪ B)) :
    (HomologicalComplex.homologyMap
      (biprod.snd : relativeCochains A ⊞ relativeCochains B ⟶
        relativeCochains B) n).hom
      ((HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom x) =
    -relativeMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx) x := by
  have h := congrArg (fun f : relativeCochains (A ∪ B) ⟶ relativeCochains B =>
    (HomologicalComplex.homologyMap f n).hom x)
    (biprod.lift_snd
      (relativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx))
      (-(relativeCochainMap (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx))))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_neg] at h
  exact h

private theorem relativeUnionDifference_homology_eq_zero_iff (n : ℕ) (A B : Set X)
    (x : relativeCohomology n (A ∪ B)) :
    (HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom x = 0 ↔
      relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx) x = 0 ∧
      relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx) x = 0 := by
  constructor
  · intro hx
    have hA := homology_unionDifference_fst n A B x
    have hB := homology_unionDifference_snd n A B x
    rw [hx, map_zero] at hA hB
    exact ⟨hA.symm, neg_eq_zero.mp hB.symm⟩
  · rintro ⟨hA, hB⟩
    have h := homology_biprod_decomposition n (relativeCochains A)
      (relativeCochains B)
      ((HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom x)
    erw [homology_unionDifference_fst, homology_unionDifference_snd, hA, hB,
      neg_zero, map_zero, map_zero, add_zero] at h
    exact h.symm


private theorem homology_biprod_fst_add (n : ℕ)
    (A B : CochainComplex (ModuleCat.{0} Scalars) ℕ) (a : A.homology n) (b : B.homology n) :
    (HomologicalComplex.homologyMap (biprod.fst : A ⊞ B ⟶ A) n).hom
      ((HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom a +
        (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom b) = a := by
  have ha := congrArg (fun f : A ⟶ A => (HomologicalComplex.homologyMap f n).hom a)
    (biprod.inl_fst (X := A) (Y := B))
  have hb := congrArg (fun f : B ⟶ A => (HomologicalComplex.homologyMap f n).hom b)
    (biprod.inr_fst (X := A) (Y := B))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at ha
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at hb
  rw [map_add]
  exact (congrArg₂ (fun x y : A.homology n => x + y) ha hb).trans (add_zero a)

private theorem homology_biprod_snd_add (n : ℕ)
    (A B : CochainComplex (ModuleCat.{0} Scalars) ℕ) (a : A.homology n) (b : B.homology n) :
    (HomologicalComplex.homologyMap (biprod.snd : A ⊞ B ⟶ B) n).hom
      ((HomologicalComplex.homologyMap (biprod.inl : A ⟶ A ⊞ B) n).hom a +
        (HomologicalComplex.homologyMap (biprod.inr : B ⟶ A ⊞ B) n).hom b) = b := by
  have ha := congrArg (fun f : A ⟶ B => (HomologicalComplex.homologyMap f n).hom a)
    (biprod.inl_snd (X := A) (Y := B))
  have hb := congrArg (fun f : B ⟶ B => (HomologicalComplex.homologyMap f n).hom b)
    (biprod.inr_snd (X := A) (Y := B))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at ha
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hb
  rw [map_add]
  exact (congrArg₂ (fun x y : B.homology n => x + y) ha hb).trans (zero_add b)

private theorem relative_middle_exact_elementwise (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B)
    (a : relativeCohomology n A) (b : relativeCohomology n B) :
    relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a +
      relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b = 0 ↔
    ∃ γ : relativeCohomology n (A ∪ B),
      relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) A (A ∪ B) from fun _ hx => Or.inl hx) γ = a ∧
      -relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) B (A ∪ B) from fun _ hx => Or.inr hx) γ = b := by
  let y := (HomologicalComplex.homologyMap
    (biprod.inl : relativeCochains A ⟶ relativeCochains A ⊞
      relativeCochains B) n).hom a +
    (HomologicalComplex.homologyMap
    (biprod.inr : relativeCochains B ⟶ relativeCochains A ⊞
      relativeCochains B) n).hom b
  have hy : (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom y =
      relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) A from fun _ hx => hx.1) a +
        relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (A ∩ B) B from fun _ hx => hx.2) b := by
    dsimp only [y]
    rw [map_add, homology_interSum_inl, homology_interSum_inr]
  have hF := homology_biprod_fst_add n (relativeCochains A)
    (relativeCochains B) a b
  have hS := homology_biprod_snd_add n (relativeCochains A)
    (relativeCochains B) a b
  erw [← hy, (relative_exact_biprod n A B hA hB) y]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_, ?_⟩
    · have h := homology_unionDifference_fst n A B γ
      rw [hγ] at h
      exact h.symm.trans hF
    · have h := homology_unionDifference_snd n A B γ
      rw [hγ] at h
      exact h.symm.trans hS
  · rintro ⟨γ, hγA, hγB⟩
    refine ⟨γ, ?_⟩
    have h := homology_biprod_decomposition n (relativeCochains A)
      (relativeCochains B)
      ((HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom γ)
    erw [homology_unionDifference_fst, homology_unionDifference_snd, hγA, hγB] at h
    exact h.symm


private theorem exact_transport_middle_right
    {M N N' P P' : ModuleCat.{0} Scalars} (eN : N' = N) (eP : P = P')
    (f : M →ₗ[Scalars] N) (g : N →ₗ[Scalars] P) (h : Function.Exact f g) :
    Function.Exact ((eqToHom eN.symm).hom.comp f)
      ((eqToHom eP).hom.comp (g.comp (eqToHom eN).hom)) := by
  subst N'
  subst P'
  exact h

private theorem exact_transport_left_middle
    {M M' N N' P : ModuleCat.{0} Scalars} (eM : M' = M) (eN : N = N')
    (f : M →ₗ[Scalars] N) (g : N →ₗ[Scalars] P) (h : Function.Exact f g) :
    Function.Exact ((eqToHom eN).hom.comp (f.comp (eqToHom eM).hom))
      (g.comp (eqToHom eN.symm).hom) := by
  subst M'
  subst N'
  exact h

variable {X : Type} [TopologicalSpace X]

private def supportSum (n : ℕ) (K L : Set X) :
    (relativeCochains Kᶜ ⊞ relativeCochains Lᶜ).homology n →ₗ[Scalars]
      relativeCohomology n (K ∪ L)ᶜ :=
  (eqToHom (congrArg (relativeCohomology n) (compl_union K L).symm)).hom.comp
    (HomologicalComplex.homologyMap (qzRelativeCochainInterSum Kᶜ Lᶜ) n).hom

private def supportDifference (n : ℕ) (K L : Set X) :
    relativeCohomology n (K ∩ L)ᶜ →ₗ[Scalars]
      (relativeCochains Kᶜ ⊞ relativeCochains Lᶜ).homology n :=
  (HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference Kᶜ Lᶜ) n).hom.comp
    (eqToHom (congrArg (relativeCohomology n) (compl_inter K L))).hom

private theorem support_exact_union (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) :
    Function.Exact (supportSum n K L)
      (closedSupportConnecting n K L hK hL) :=
  exact_transport_middle_right
    (congrArg (relativeCohomology n) (compl_union K L))
    (congrArg (relativeCohomology (n + 1)) (compl_inter K L).symm)
    _ _ (relative_exact_inter n Kᶜ Lᶜ
      hK.isOpen_compl hL.isOpen_compl)

private theorem support_exact_inter (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) :
    Function.Exact (closedSupportConnecting n K L hK hL)
      (supportDifference (n + 1) K L) :=
  exact_transport_left_middle
    (congrArg (relativeCohomology n) (compl_union K L))
    (congrArg (relativeCohomology (n + 1)) (compl_inter K L).symm)
    _ _ (relative_exact_union n Kᶜ Lᶜ
      hK.isOpen_compl hL.isOpen_compl)


variable {X : Type} [TopologicalSpace X]

private theorem relative_sum_image_cast (n : ℕ) (A B C : Set X)
    (e : C = A ∩ B) (hA : MapsTo (ContinuousMap.id X) C A)
    (hB : MapsTo (ContinuousMap.id X) C B) (x : relativeCohomology n C) :
    (∃ y : (relativeCochains A ⊞ relativeCochains B).homology n,
      (eqToHom (congrArg (relativeCohomology n) e.symm)).hom
        ((HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom y) = x) ↔
    ∃ a : relativeCohomology n A, ∃ b : relativeCohomology n B,
      relativeMap n (ContinuousMap.id X) hA a +
        relativeMap n (ContinuousMap.id X) hB b = x := by
  subst C
  exact relativeInterSum_homology_image_iff n A B x

theorem closedSupport_exact_union
    (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (x : relativeCohomology n (K ∪ L)ᶜ) :
    closedSupportConnecting n K L hK hL x = 0 ↔
      ∃ a : relativeCohomology n Kᶜ, ∃ b : relativeCohomology n Lᶜ,
        relativeMap n (ContinuousMap.id X)
            (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Kᶜ from
              compl_subset_compl.mpr subset_union_left) a +
          relativeMap n (ContinuousMap.id X)
            (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Lᶜ from
              compl_subset_compl.mpr subset_union_right) b = x := by
  rw [support_exact_union n K L hK hL x]
  exact relative_sum_image_cast n Kᶜ Lᶜ (K ∪ L)ᶜ (compl_union K L) _ _ x


variable {X : Type} [TopologicalSpace X]

private theorem relative_difference_kernel_cast (n : ℕ) (A B C : Set X)
    (e : C = A ∪ B) (hA : MapsTo (ContinuousMap.id X) A C)
    (hB : MapsTo (ContinuousMap.id X) B C) (x : relativeCohomology n C) :
    (HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom
      ((eqToHom (congrArg (relativeCohomology n) e)).hom x) = 0 ↔
      relativeMap n (ContinuousMap.id X) hA x = 0 ∧
        relativeMap n (ContinuousMap.id X) hB x = 0 := by
  subst C
  exact relativeUnionDifference_homology_eq_zero_iff n A B x

theorem closedSupport_exact_inter
    (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (x : relativeCohomology (n + 1) (K ∩ L)ᶜ) :
    (relativeMap (n + 1) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) Kᶜ (K ∩ L)ᶜ from
          compl_subset_compl.mpr inter_subset_left) x = 0 ∧
      relativeMap (n + 1) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) Lᶜ (K ∩ L)ᶜ from
          compl_subset_compl.mpr inter_subset_right) x = 0) ↔
      ∃ y : relativeCohomology n (K ∪ L)ᶜ,
        closedSupportConnecting n K L hK hL y = x := by
  rw [← relative_difference_kernel_cast (n + 1) Kᶜ Lᶜ (K ∩ L)ᶜ (compl_inter K L)]
  exact support_exact_inter n K L hK hL x

variable {X : Type} [TopologicalSpace X]

theorem closedSupport_middle_exact
    (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (a : relativeCohomology n Kᶜ) (b : relativeCohomology n Lᶜ) :
    relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Kᶜ from
          compl_subset_compl.mpr subset_union_left) a +
      relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (K ∪ L)ᶜ Lᶜ from
          compl_subset_compl.mpr subset_union_right) b = 0 ↔
    ∃ γ : relativeCohomology n (K ∩ L)ᶜ,
      relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) Kᶜ (K ∩ L)ᶜ from
            compl_subset_compl.mpr inter_subset_left) γ = a ∧
      -relativeMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) Lᶜ (K ∩ L)ᶜ from
            compl_subset_compl.mpr inter_subset_right) γ = b := by
  have aux (C D : Set X) (eC : C = Kᶜ ∩ Lᶜ) (eD : D = Kᶜ ∪ Lᶜ)
      (hCK : MapsTo (ContinuousMap.id X) C Kᶜ)
      (hCL : MapsTo (ContinuousMap.id X) C Lᶜ)
      (hKD : MapsTo (ContinuousMap.id X) Kᶜ D)
      (hLD : MapsTo (ContinuousMap.id X) Lᶜ D) :
      relativeMap n (ContinuousMap.id X) hCK a +
        relativeMap n (ContinuousMap.id X) hCL b = 0 ↔
      ∃ γ : relativeCohomology n D,
        relativeMap n (ContinuousMap.id X) hKD γ = a ∧
          -relativeMap n (ContinuousMap.id X) hLD γ = b := by
    subst C
    subst D
    exact relative_middle_exact_elementwise n Kᶜ Lᶜ
      hK.isOpen_compl hL.isOpen_compl a b
  exact aux (K ∪ L)ᶜ (K ∩ L)ᶜ (compl_union K L) (compl_inter K L) _ _ _ _


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem relative_cohomology_map_eqToHom
    {Y : Type} [TopologicalSpace Y] (n : ℕ) (f : ContinuousMap X Y)
    {A A' : Set X} {B B' : Set Y} (eA : A = A') (eB : B = B')
    (hf : MapsTo f A B) (hf' : MapsTo f A' B') :
    (eqToHom (congrArg (relativeCohomology n) eA)).hom.comp
        (relativeMap n f hf) =
      (relativeMap n f hf').comp
        (eqToHom (congrArg (relativeCohomology n) eB)).hom := by
  subst A'
  subst B'
  ext α
  rfl

theorem closedSupportConnecting_map (n : ℕ)
    (f : ContinuousMap X Y) (K L : Set X) (P Q : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (hP : IsClosed P) (hQ : IsClosed Q)
    (hfK : MapsTo f Kᶜ Pᶜ) (hfL : MapsTo f Lᶜ Qᶜ) :
    (relativeMap (n + 1) f
      (show MapsTo f (K ∩ L)ᶜ (P ∩ Q)ᶜ from by
        simpa only [compl_inter] using hfK.union_union hfL)).comp
      (closedSupportConnecting n P Q hP hQ) =
      (closedSupportConnecting n K L hK hL).comp
        (relativeMap n f
          (show MapsTo f (K ∪ L)ᶜ (P ∪ Q)ᶜ from by
            simpa only [compl_union] using hfK.inter_inter hfL)) := by
  have h := relativeConnecting_natural n f
    hK.isOpen_compl hL.isOpen_compl hP.isOpen_compl hQ.isOpen_compl hfK hfL
  have hOut := relative_cohomology_map_eqToHom (n + 1) f
    (compl_inter K L).symm (compl_inter P Q).symm
    (hfK.union_union hfL)
    (show MapsTo f (K ∩ L)ᶜ (P ∩ Q)ᶜ from by
      simpa only [compl_inter] using hfK.union_union hfL)
  have hIn := relative_cohomology_map_eqToHom n f
    (compl_union K L) (compl_union P Q)
    (show MapsTo f (K ∪ L)ᶜ (P ∪ Q)ᶜ from by
      simpa only [compl_union] using hfK.inter_inter hfL)
    (hfK.inter_inter hfL)
  unfold closedSupportConnecting
  ext α
  simp only [LinearMap.comp_apply]
  exact (LinearMap.congr_fun hOut _).symm.trans
    ((congrArg _ (LinearMap.congr_fun h _)).trans
      (congrArg _ (congrArg
        (relativeConnecting n Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl)
        (LinearMap.congr_fun hIn α).symm)))

variable {X : Type} [TopologicalSpace X]

theorem closedSupportConnecting_natural
    (n : ℕ) (K L K' L' : Set X)
    (hK : IsClosed K) (hL : IsClosed L) (hK' : IsClosed K') (hL' : IsClosed L')
    (hKK' : K ⊆ K') (hLL' : L ⊆ L') :
    (relativeMap (n + 1) (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) (K' ∩ L')ᶜ (K ∩ L)ᶜ from
        fun _ hx => compl_subset_compl.mpr (inter_subset_inter hKK' hLL') hx)).comp
      (closedSupportConnecting n K L hK hL) =
      (closedSupportConnecting n K' L' hK' hL').comp
      (relativeMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (K' ∪ L')ᶜ (K ∪ L)ᶜ from
          fun _ hx => compl_subset_compl.mpr (union_subset_union hKK' hLL') hx)) := by
  exact closedSupportConnecting_map n (ContinuousMap.id X)
    K' L' K L hK' hL' hK hL
    (show MapsTo (ContinuousMap.id X) K'ᶜ Kᶜ from fun _ hx => compl_subset_compl.mpr hKK' hx)
    (show MapsTo (ContinuousMap.id X) L'ᶜ Lᶜ from fun _ hx => compl_subset_compl.mpr hLL' hx)



end RauzyN4.R148QZCohomologyWithSupportMayerVietoris
