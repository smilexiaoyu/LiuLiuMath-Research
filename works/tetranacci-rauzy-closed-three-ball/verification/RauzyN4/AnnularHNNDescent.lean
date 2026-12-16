import Mathlib.GroupTheory.HNNExtension

/-!
The group-theoretic part of cutting along a nonseparating essential
annulus.  Actual HNN normal forms show that a subgroup containing both
associated subgroups cannot acquire a new base-group element by using
the stable letter.  Consequently, a bijective induced HNN map which
identifies the two edge groups has a bijective base-group map.

No surjectivity of the cut-piece map is supplied as an assumption.
-/

noncomputable section
open Set Classical

namespace RauzyN4.AnnularHNNDescent

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {G K : Type*} [Group G] [Group K]
  {A B : Subgroup G} (φ : A ≃* B)

private def Supported {d : HNNExtension.NormalWord.TransversalPair G A B}
    (S : Subgroup G) (w : HNNExtension.NormalWord d) : Prop :=
  w.head ∈ S ∧ ∀ u g, (u, g) ∈ w.toList → g ∈ S

private theorem toSubgroup_le (S : Subgroup G) (hA : A ≤ S) (hB : B ≤ S)
    (u : ℤˣ) : HNNExtension.toSubgroup A B u ≤ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact hA
  · exact hB

variable {d : HNNExtension.NormalWord.TransversalPair G A B}

private theorem group_smul_supported (S : Subgroup G) (g : G)
    (w : HNNExtension.NormalWord d) (hg : g ∈ S) (hw : Supported S w) :
    Supported S (g • w) :=
  ⟨S.mul_mem hg hw.1, hw.2⟩

private theorem group_smul_supported_iff (S : Subgroup G) (g : G)
    (w : HNNExtension.NormalWord d) (hg : g ∈ S) :
    Supported S (g • w) ↔ Supported S w := by
  constructor
  · intro h
    simpa only [inv_smul_smul] using
      group_smul_supported S g⁻¹ (g • w) (S.inv_mem hg) h
  · exact group_smul_supported S g w hg

private theorem cons_supported (S : Subgroup G) (g : G) (u : ℤˣ)
    (w : HNNExtension.NormalWord d) (h₁ : w.head ∈ d.set u)
    (h₂ : ∀ u' ∈ Option.map Prod.fst w.toList.head?,
      w.head ∈ HNNExtension.toSubgroup A B u → u = u')
    (hg : g ∈ S) (hw : Supported S w) :
    Supported S (HNNExtension.NormalWord.cons g u w h₁ h₂) := by
  refine ⟨hg, ?_⟩
  intro v a ha
  change (v, a) ∈ (u, w.head) :: w.toList at ha
  rcases List.mem_cons.mp ha with h | h
  · have heq := congrArg Prod.snd h
    change a = w.head at heq
    rw [heq]
    exact hw.1
  · exact hw.2 v a h

private theorem tail_supported_of_cons (S : Subgroup G) (g : G) (u : ℤˣ)
    (w : HNNExtension.NormalWord d) (h₁ : w.head ∈ d.set u)
    (h₂ : ∀ u' ∈ Option.map Prod.fst w.toList.head?,
      w.head ∈ HNNExtension.toSubgroup A B u → u = u')
    (hw : Supported S (HNNExtension.NormalWord.cons g u w h₁ h₂)) :
    Supported S w := by
  refine ⟨hw.2 u w.head List.mem_cons_self, ?_⟩
  intro v a ha
  exact hw.2 v a (List.mem_cons_of_mem _ ha)

private theorem unitsSMulWithCancel_supported (S : Subgroup G)
    (hA : A ≤ S) (hB : B ≤ S) (u : ℤˣ)
    (w : HNNExtension.NormalWord d)
    (hc : HNNExtension.NormalWord.Cancels u w) (hw : Supported S w) :
    Supported S (HNNExtension.NormalWord.unitsSMulWithCancel φ u w hc) := by
  cases w using HNNExtension.NormalWord.consRecOn with
  | ofGroup g =>
      simp [HNNExtension.NormalWord.Cancels,
        HNNExtension.NormalWord.ofGroup] at hc
  | cons g v w h₁ h₂ _ =>
      change Supported S
        ((HNNExtension.toSubgroupEquiv φ u ⟨g, hc.1⟩ : G) • w)
      exact group_smul_supported S _ w
        (toSubgroup_le S hA hB (-u)
          (HNNExtension.toSubgroupEquiv φ u ⟨g, hc.1⟩).property)
        (tail_supported_of_cons S g v w h₁ h₂ hw)

private theorem unitsSMul_supported (S : Subgroup G)
    (hA : A ≤ S) (hB : B ≤ S) (u : ℤˣ)
    (w : HNNExtension.NormalWord d) (hw : Supported S w) :
    Supported S (HNNExtension.NormalWord.unitsSMul φ u w) := by
  classical
  by_cases hc : HNNExtension.NormalWord.Cancels u w
  · rw [HNNExtension.NormalWord.unitsSMul, dif_pos hc]
    exact unitsSMulWithCancel_supported φ S hA hB u w hc hw
  · have hbase : (((d.compl u).equiv w.head).1 : G) ∈ S :=
      toSubgroup_le S hA hB u ((d.compl u).equiv w.head).1.property
    have hrep : (((d.compl u).equiv w.head).2 : G) ∈ S := by
      rw [Subgroup.IsComplement.equiv_snd_eq_inv_mul]
      exact S.mul_mem (S.inv_mem hbase) hw.1
    have himage :
        ((HNNExtension.NormalWord.unitsSMulGroup φ d u w.head).1 : G) ∈ S :=
      toSubgroup_le S hA hB (-u)
        (HNNExtension.NormalWord.unitsSMulGroup φ d u w.head).1.property
    have hrep' :
        ((HNNExtension.NormalWord.unitsSMulGroup φ d u w.head).2 : G) ∈ S := by
      rw [HNNExtension.NormalWord.unitsSMulGroup_snd]
      exact hrep
    rw [HNNExtension.NormalWord.unitsSMul, dif_neg hc]
    apply cons_supported S _ _ _ _ _ himage
    exact group_smul_supported S _ w (S.mul_mem hrep' (S.inv_mem hw.1)) hw

private theorem unitsSMul_supported_iff (S : Subgroup G)
    (hA : A ≤ S) (hB : B ≤ S) (u : ℤˣ)
    (w : HNNExtension.NormalWord d) :
    Supported S (HNNExtension.NormalWord.unitsSMul φ u w) ↔ Supported S w := by
  constructor
  · intro h
    have ht := unitsSMul_supported φ S hA hB (-u)
      (HNNExtension.NormalWord.unitsSMul φ u w) h
    rwa [HNNExtension.NormalWord.unitsSMul_neg] at ht
  · exact unitsSMul_supported φ S hA hB u w

variable {C D : Subgroup K} (ψ : C ≃* D)

/-- The actual map of HNN extensions with the same stable letter. -/
def inducedMap (f : K →* G)
    (hrel : ∀ c : C,
      (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (f c) =
        HNNExtension.of (f (ψ c)) * HNNExtension.t) :
    HNNExtension K C D ψ →* HNNExtension G A B φ :=
  HNNExtension.lift (HNNExtension.of.comp f) HNNExtension.t hrel

@[simp] theorem inducedMap_of (f : K →* G)
    (hrel : ∀ c : C,
      (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (f c) =
        HNNExtension.of (f (ψ c)) * HNNExtension.t) (g : K) :
    inducedMap φ ψ f hrel (HNNExtension.of g) = HNNExtension.of (f g) := by
  simp [inducedMap]

@[simp] theorem inducedMap_t (f : K →* G)
    (hrel : ∀ c : C,
      (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (f c) =
        HNNExtension.of (f (ψ c)) * HNNExtension.t) :
    inducedMap φ ψ f hrel HNNExtension.t = HNNExtension.t := by
  simp [inducedMap]

/-- All normal forms produced by this actual HNN map have their
base-group letters in the image of the actual base-group map. -/
private theorem inducedMap_smul_supported_iff (f : K →* G)
    (hrel : ∀ c : C,
      (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (f c) =
        HNNExtension.of (f (ψ c)) * HNNExtension.t)
    (hA : A ≤ f.range) (hB : B ≤ f.range)
    (x : HNNExtension K C D ψ) (w : HNNExtension.NormalWord d) :
    Supported f.range (inducedMap φ ψ f hrel x • w) ↔ Supported f.range w := by
  induction x using HNNExtension.induction_on generalizing w with
  | of g =>
      rw [inducedMap_of, HNNExtension.NormalWord.of_smul_eq_smul]
      exact group_smul_supported_iff f.range (f g) w ⟨g, rfl⟩
  | t =>
      rw [inducedMap_t, HNNExtension.NormalWord.t_smul_eq_unitsSMul]
      exact unitsSMul_supported_iff φ f.range hA hB 1 w
  | mul x y hx hy =>
      rw [map_mul, mul_smul, hx, hy]
  | inv x hx =>
      rw [map_inv]
      simpa only [smul_inv_smul] using
        (hx ((inducedMap φ ψ f hrel x)⁻¹ • w)).symm

/-- Surjectivity of the whole actual HNN map forces surjectivity of
the cut-piece map.  The two target edge subgroups are already carried
by that map; no other target base element is assumed carried. -/
theorem surjective_base_of_surjective_inducedMap (f : K →* G)
    (hrel : ∀ c : C,
      (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (f c) =
        HNNExtension.of (f (ψ c)) * HNNExtension.t)
    (hA : A ≤ f.range) (hB : B ≤ f.range)
    (hsurj : Function.Surjective (inducedMap φ ψ f hrel)) :
    Function.Surjective f := by
  obtain ⟨d⟩ := HNNExtension.NormalWord.TransversalPair.nonempty G A B
  let w : HNNExtension.NormalWord d := HNNExtension.NormalWord.empty
  have hw : Supported f.range w := by
    exact ⟨f.range.one_mem, by simp [w, HNNExtension.NormalWord.empty]⟩
  intro g
  obtain ⟨x, hx⟩ := hsurj (HNNExtension.of g)
  have hs := (inducedMap_smul_supported_iff φ ψ f hrel hA hB x w).mpr hw
  rw [hx, HNNExtension.NormalWord.of_smul_eq_smul] at hs
  have hg := hs.1
  change g * 1 ∈ f.range at hg
  rw [mul_one] at hg
  exact MonoidHom.mem_range.mp hg

theorem bijective_base_of_bijective_inducedMap (f : K →* G)
    (hrel : ∀ c : C,
      (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (f c) =
        HNNExtension.of (f (ψ c)) * HNNExtension.t)
    (hA : A ≤ f.range) (hB : B ≤ f.range)
    (hbij : Function.Bijective (inducedMap φ ψ f hrel)) :
    Function.Bijective f := by
  refine ⟨?_, surjective_base_of_surjective_inducedMap φ ψ f hrel hA hB hbij.2⟩
  intro a b hab
  apply HNNExtension.of_injective (φ := ψ)
  apply hbij.1
  rw [inducedMap_of, inducedMap_of, hab]

/-- The two actual edge identifications produce the HNN relation. -/
theorem relation_of_edge_equivalences (f : K →* G)
    (α : C ≃* A) (β : D ≃* B)
    (hα : ∀ c : C, f c = (α c : G))
    (hβ : ∀ d : D, f d = (β d : G))
    (hcomm : ∀ c : C, φ (α c) = β (ψ c)) (c : C) :
    (HNNExtension.t : HNNExtension G A B φ) * HNNExtension.of (f c) =
      HNNExtension.of (f (ψ c)) * HNNExtension.t := by
  rw [hα, HNNExtension.t_mul_of, hβ, hcomm]

/-- With the same two edge groups, bijectivity of the actual whole
HNN map implies bijectivity of the actual cut-piece map.  Both edge
range conditions are proved internally from the edge identifications. -/
theorem bijective_base_of_edge_equivalences (f : K →* G)
    (α : C ≃* A) (β : D ≃* B)
    (hα : ∀ c : C, f c = (α c : G))
    (hβ : ∀ d : D, f d = (β d : G))
    (hcomm : ∀ c : C, φ (α c) = β (ψ c))
    (hbij : Function.Bijective
      (inducedMap φ ψ f (relation_of_edge_equivalences φ ψ f α β hα hβ hcomm))) :
    Function.Bijective f := by
  apply bijective_base_of_bijective_inducedMap φ ψ f _ _ _ hbij
  · intro a ha
    refine ⟨(α.symm ⟨a, ha⟩ : K), ?_⟩
    rw [hα, α.apply_symm_apply]
  · intro b hb
    refine ⟨(β.symm ⟨b, hb⟩ : K), ?_⟩
    rw [hβ, β.apply_symm_apply]

end RauzyN4.AnnularHNNDescent
