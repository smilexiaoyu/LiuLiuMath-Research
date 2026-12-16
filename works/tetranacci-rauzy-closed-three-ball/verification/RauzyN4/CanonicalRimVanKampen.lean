/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors

Selected general pushout and path-connectivity proofs from the fixed local
CellAttachmentKernel source. Only namespace/import scope is adapted here;
no embedded-cell, three-manifold or original Rauzy conclusion is imported.
-/
import DifferentialGeometry.Topology.VanKampen.Based
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic

open CategoryTheory Set
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.RimVanKampen
universe u
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
theorem ker_eq_normalClosure_range_of_isPushout_of_subsingleton
    {A G T P : Type u} [Group A] [Group G] [Group T] [Group P]
    (f : A →* G) (g : A →* T) (i : G →* P) (j : T →* P)
    (h : IsPushout (GrpCat.ofHom f) (GrpCat.ofHom g)
      (GrpCat.ofHom i) (GrpCat.ofHom j)) [Subsingleton T] :
    MonoidHom.ker i = Subgroup.normalClosure (Set.range f) := by
  let N : Subgroup G := Subgroup.normalClosure (Set.range f)
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let k : T →* G ⧸ N := 1
  have hcompat : (GrpCat.ofHom f) ≫ (GrpCat.ofHom q) =
      (GrpCat.ofHom g) ≫ (GrpCat.ofHom k) := by
    apply GrpCat.ext
    intro x
    change q (f x) = k (g x)
    rw [show k (g x) = 1 by rfl]
    exact (QuotientGroup.eq_one_iff (f x)).2
      (Subgroup.subset_normalClosure ⟨x, rfl⟩)
  let d : GrpCat.of P ⟶ GrpCat.of (G ⧸ N) :=
    h.desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat
  apply le_antisymm
  · intro x hx
    have hix : i x = 1 := MonoidHom.mem_ker.mp hx
    have hdi := congrArg (fun m : G →* G ⧸ N => m x)
      (congrArg GrpCat.Hom.hom
        (h.inl_desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat))
    change d.hom (i x) = q x at hdi
    rw [hix, map_one] at hdi
    exact (QuotientGroup.eq_one_iff x).1 hdi.symm
  · apply Subgroup.normalClosure_le_normal
    rintro x ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    have hw := congrArg (fun m : A →* P => m a)
      (congrArg GrpCat.Hom.hom h.w)
    change i (f a) = j (g a) at hw
    rw [hw, Subsingleton.elim (g a) 1, map_one]

theorem surjective_of_isPushout_of_subsingleton
    {A G T P : Type u} [Group A] [Group G] [Group T] [Group P]
    (f : A →* G) (g : A →* T) (i : G →* P) (j : T →* P)
    (h : IsPushout (GrpCat.ofHom f) (GrpCat.ofHom g)
      (GrpCat.ofHom i) (GrpCat.ofHom j)) [Subsingleton T] :
    Function.Surjective i := by
  let N : Subgroup G := Subgroup.normalClosure (Set.range f)
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let k : T →* G ⧸ N := 1
  have hNker : N ≤ MonoidHom.ker i := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    have hw := congrArg (fun m : A →* P => m a)
      (congrArg GrpCat.Hom.hom h.w)
    change i (f a) = j (g a) at hw
    rw [hw, Subsingleton.elim (g a) 1, map_one]
  let e : G ⧸ N →* P := QuotientGroup.lift N i hNker
  have hcompat : (GrpCat.ofHom f) ≫ (GrpCat.ofHom q) =
      (GrpCat.ofHom g) ≫ (GrpCat.ofHom k) := by
    apply GrpCat.ext
    intro x
    change q (f x) = k (g x)
    rw [show k (g x) = 1 by rfl]
    exact (QuotientGroup.eq_one_iff (f x)).2
      (Subgroup.subset_normalClosure ⟨x, rfl⟩)
  let d : GrpCat.of P ⟶ GrpCat.of (G ⧸ N) :=
    h.desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat
  have hed : d ≫ GrpCat.ofHom e = 𝟙 (GrpCat.of P) := by
    apply h.hom_ext
    · apply GrpCat.ext
      intro x
      have hinl := congrArg (fun m : G →* G ⧸ N => m x)
        (congrArg GrpCat.Hom.hom
          (h.inl_desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat))
      change d.hom (i x) = q x at hinl
      change e (d.hom (i x)) = i x
      rw [hinl]
      rfl
    · apply GrpCat.ext
      intro x
      have hinr := congrArg (fun m : T →* G ⧸ N => m x)
        (congrArg GrpCat.Hom.hom
          (h.inr_desc (GrpCat.ofHom q) (GrpCat.ofHom k) hcompat))
      change d.hom (j x) = k x at hinr
      change e (d.hom (j x)) = j x
      rw [hinr, Subsingleton.elim x 1, map_one, map_one]
      exact (map_one j).symm
  intro p
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N (d.hom p)
  refine ⟨x, ?_⟩
  have hp := congrArg (fun m : P →* P => m p)
    (congrArg GrpCat.Hom.hom hed)
  change e (d.hom p) = p at hp
  rw [← hx] at hp
  exact hp

theorem normalClosure_range_eq_normalClosure_singleton_of_zpowers
    {A G : Type*} [Group A] [Group G] (f : A →* G) (z : A)
    (hz : ∀ a : A, a ∈ Subgroup.zpowers z) :
    Subgroup.normalClosure (Set.range f) =
      Subgroup.normalClosure ({f z} : Set G) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, rfl⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz a)
    rw [map_zpow]
    exact Subgroup.zpow_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton (f z))) m
  · apply Subgroup.normalClosure_mono
    rintro _ rfl
    exact ⟨z, rfl⟩


theorem ker_fundamentalGroupLeftToAmbient_eq_normalClosure_range
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] :
    MonoidHom.ker (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom =
      Subgroup.normalClosure
        (Set.range (fundamentalGroupInterToLeft U V x₀ hx₀).hom) := by
  exact ker_eq_normalClosure_range_of_isPushout_of_subsingleton
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom
    (fundamentalGroupInterToRight U V x₀ hx₀).hom
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom
    (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀)

theorem surjective_fundamentalGroupLeftToAmbient
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] :
    Function.Surjective (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom := by
  exact surjective_of_isPushout_of_subsingleton
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom
    (fundamentalGroupInterToRight U V x₀ hx₀).hom
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom
    (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀)

theorem ker_fundamentalGroupLeftToAmbient_eq_normalClosure_singleton
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (z : FundamentalGroup (↑(U ∩ V)) (overlapBasepoint U V x₀ hx₀))
    (hz : ∀ a, a ∈ Subgroup.zpowers z) :
    MonoidHom.ker (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom =
      Subgroup.normalClosure
        ({(fundamentalGroupInterToLeft U V x₀ hx₀).hom z} :
          Set (FundamentalGroup U (leftBasepoint U x₀ hx₀.1))) := by
  rw [ker_fundamentalGroupLeftToAmbient_eq_normalClosure_range
    U V hU hV hcover x₀ hx₀]
  exact normalClosure_range_eq_normalClosure_singleton_of_zpowers
    (fundamentalGroupInterToLeft U V x₀ hx₀).hom z hz

theorem pathConnectedSpace_of_homotopyEquiv
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] (e : A ≃ₕ B) : PathConnectedSpace B := by
  constructor
  · exact ⟨e (Classical.choice (inferInstance : Nonempty A))⟩
  · intro y₀ y₁
    obtain ⟨H⟩ := e.right_inv
    have h₀ : Joined y₀ (e (e.symm y₀)) := ⟨(H.evalAt y₀).symm⟩
    have hmid : Joined (e (e.symm y₀)) (e (e.symm y₁)) :=
      (PathConnectedSpace.joined (e.symm y₀) (e.symm y₁)).map e.continuous
    have h₁ : Joined (e (e.symm y₁)) y₁ := ⟨H.evalAt y₁⟩
    exact h₀.trans (hmid.trans h₁)


end RauzyN4.RimVanKampen
