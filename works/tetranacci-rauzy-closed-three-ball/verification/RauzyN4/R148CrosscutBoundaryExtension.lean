import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
Extend an already supplied boundary homeomorphism across one whole actual
embedded crosscut.  The entire old boundary map is retained literally, and
every actual parameter value of the two crosscuts is matched.

The pasting is along a compact closed cover.  Its sum-to-union map is an
actual quotient map; the full fibre equivalence is proved from the two
endpoint intersections.  No whole Cell/disk homeomorphism is supplied or
concluded.
-/
noncomputable section
open Set Topology
namespace RauzyN4.R148CrosscutBoundaryExtension
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

universe u v
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The literal sum-to-union map is the pasting quotient for two closed
compact pieces, including their entire common intersection. -/
def unionCollapse (A K : Set X) : C(A ⊕ K,↥(A ∪ K)) where
  toFun := Sum.elim (Set.inclusion subset_union_left) (Set.inclusion subset_union_right)
  continuous_toFun := (continuous_inclusion subset_union_left).sumElim
    (continuous_inclusion subset_union_right)

theorem unionCollapse_surjective (A K : Set X) :
    Function.Surjective (unionCollapse A K) := by
  rintro ⟨x,hx⟩
  rcases hx with hx | hx
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩

section CompactGluing
variable [T2Space X] [T2Space Y]

/-- Actual compact-union pasting of two supplied homeomorphisms.  The cross
piece equality is required in BOTH directions, so the entire pasted map is
injective as well as well-defined.  The crosscut theorem below proves this
condition from its geometric data; it is not a caller certificate there. -/
theorem glue_compact_union_homeomorph
    (A K : Set X) (B L : Set Y) (hA : IsCompact A) (hK : IsCompact K)
    (e : A ≃ₜ B) (f : K ≃ₜ L)
    (hcross : ∀ (x : A) (y : K),
      (x : X) = (y : X) ↔ (e x : Y) = (f y : Y)) :
    ∃ H : ↥(A ∪ K) ≃ₜ ↥(B ∪ L),
      (∀ x : A, H (Set.inclusion subset_union_left x) =
        Set.inclusion subset_union_left (e x)) ∧
      (∀ y : K, H (Set.inclusion subset_union_right y) =
        Set.inclusion subset_union_right (f y)) := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace ↥(A ∪ K) := isCompact_iff_compactSpace.mp (hA.union hK)
  let q : C(A ⊕ K,↥(A ∪ K)) := unionCollapse A K
  let g : C(A ⊕ K,↥(B ∪ L)) := (unionCollapse B L).comp
    (e.sumCongr f : C(A ⊕ K,B ⊕ L))
  have hqsurj : Function.Surjective q := unionCollapse_surjective A K
  have hfibre (x y : A ⊕ K) : q x = q y ↔ g x = g y := by
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        constructor
        · intro hxy
          have he : x = y := Subtype.ext
            (congrArg (fun z : ↥(A ∪ K) => (z : X)) hxy)
          exact congrArg (fun z : A => g (Sum.inl z)) he
        · intro hxy
          have he : e x = e y := Subtype.ext
            (congrArg (fun z : ↥(B ∪ L) => (z : Y)) hxy)
          exact congrArg (fun z : A => q (Sum.inl z)) (e.injective he)
      | inr y =>
        constructor
        · intro hxy
          exact Subtype.ext ((hcross x y).mp (congrArg Subtype.val hxy))
        · intro hxy
          exact Subtype.ext ((hcross x y).mpr (congrArg Subtype.val hxy))
    | inr x =>
      cases y with
      | inl y =>
        constructor
        · intro hxy
          exact Subtype.ext
            (((hcross y x).mp (congrArg Subtype.val hxy).symm).symm)
        · intro hxy
          exact Subtype.ext
            (((hcross y x).mpr (congrArg Subtype.val hxy).symm).symm)
      | inr y =>
        constructor
        · intro hxy
          have he : x = y := Subtype.ext
            (congrArg (fun z : ↥(A ∪ K) => (z : X)) hxy)
          exact congrArg (fun z : K => g (Sum.inr z)) he
        · intro hxy
          have he : f x = f y := Subtype.ext
            (congrArg (fun z : ↥(B ∪ L) => (z : Y)) hxy)
          exact congrArg (fun z : K => q (Sum.inr z)) (f.injective he)
  have hq : IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous hqsurj
  have hfactor : Function.FactorsThrough g q := by
    intro x y hxy
    exact (hfibre x y).mp hxy
  let F : C(↥(A ∪ K),↥(B ∪ L)) := hq.lift g hfactor
  have hFq (x : A ⊕ K) : F (q x) = g x := by
    have he : F.comp q = g := hq.lift_comp g hfactor
    exact congrArg (fun k : C(A ⊕ K,↥(B ∪ L)) => k x) he
  have hFinj : Function.Injective F := by
    intro x y hxy
    obtain ⟨s,rfl⟩ := hqsurj x
    obtain ⟨t,rfl⟩ := hqsurj y
    apply (hfibre s t).mpr
    rw [← hFq s,← hFq t]
    exact hxy
  have hgsurj : Function.Surjective g :=
    (unionCollapse_surjective B L).comp (e.sumCongr f).surjective
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := hgsurj y
    exact ⟨q x,(hFq x).trans hx⟩
  let E : ↥(A ∪ K) ≃ ↥(B ∪ L) := Equiv.ofBijective F ⟨hFinj,hFsurj⟩
  have hE : Continuous E := F.continuous
  let H : ↥(A ∪ K) ≃ₜ ↥(B ∪ L) := hE.homeoOfEquivCompactToT2
  refine ⟨H,?_,?_⟩
  · intro x
    exact hFq (Sum.inl x)
  · intro y
    exact hFq (Sum.inr y)

end CompactGluing

/-- The actual two-endpoint intersections force agreement and intersection
preservation at EVERY crosscut parameter.  This includes both directions
needed for injectivity of the pasted whole-skeleton map. -/
theorem boundary_parameter_eq_iff
    (A : Set X) (B : Set Y) (e : A ≃ₜ B)
    (a b : X) (a' b' : Y) (ha : a ∈ A) (hb : b ∈ A)
    (ha' : a' ∈ B) (hb' : b' ∈ B)
    (hea : (e ⟨a,ha⟩ : Y) = a') (heb : (e ⟨b,hb⟩ : Y) = b')
    (η : Path a b) (η' : Path a' b')
    (hη : IsClosedEmbedding η) (hη' : IsClosedEmbedding η')
    (hmeet : range η ∩ A = {a,b}) (hmeet' : range η' ∩ B = {a',b'})
    (x : A) (t : unitInterval) :
    (x : X) = η t ↔ (e x : Y) = η' t := by
  constructor
  · intro he
    have htA : η t ∈ A := he ▸ x.property
    rcases hmeet.subset ⟨mem_range_self t,htA⟩ with hta | htb
    · have ht0 : t = 0 := hη.injective (hta.trans η.source.symm)
      have hx : x = ⟨a,ha⟩ := Subtype.ext (he.trans hta)
      rw [hx,hea,ht0,η'.source]
    · have ht1 : t = 1 := hη.injective (htb.trans η.target.symm)
      have hx : x = ⟨b,hb⟩ := Subtype.ext (he.trans htb)
      rw [hx,heb,ht1,η'.target]
  · intro he
    have htB : η' t ∈ B := he ▸ (e x).property
    rcases hmeet'.subset ⟨mem_range_self t,htB⟩ with hta | htb
    · have ht0 : t = 0 := hη'.injective (hta.trans η'.source.symm)
      have hx : x = ⟨a,ha⟩ := e.injective (Subtype.ext ((he.trans hta).trans hea.symm))
      rw [hx,ht0,η.source]
    · have ht1 : t = 1 := hη'.injective (htb.trans η'.target.symm)
      have hx : x = ⟨b,hb⟩ := e.injective (Subtype.ext ((he.trans htb).trans heb.symm))
      rw [hx,ht1,η.target]

section CrosscutExtension
variable [T2Space X] [T2Space Y]

/-- Extend the WHOLE given boundary homeomorphism across the WHOLE actual
crosscut, matching η t with η' t for EVERY t.  Compact source boundary and
Hausdorff spaces suffice; the target boundary is already homeomorphic to it.
There is no supplied whole-domain or whole-cell homeomorphism. -/
theorem exists_crosscut_boundary_extension
    (A : Set X) (B : Set Y) (hA : IsCompact A) (_hB : IsCompact B)
    (e : A ≃ₜ B) (a b : X) (a' b' : Y)
    (ha : a ∈ A) (hb : b ∈ A) (ha' : a' ∈ B) (hb' : b' ∈ B)
    (hea : (e ⟨a,ha⟩ : Y) = a') (heb : (e ⟨b,hb⟩ : Y) = b')
    (η : Path a b) (η' : Path a' b')
    (hη : IsClosedEmbedding η) (hη' : IsClosedEmbedding η')
    (hmeet : range η ∩ A = {a,b}) (hmeet' : range η' ∩ B = {a',b'}) :
    ∃ H : ↥(A ∪ range η) ≃ₜ ↥(B ∪ range η'),
      (∀ x : A, H (Set.inclusion subset_union_left x) =
        Set.inclusion subset_union_left (e x)) ∧
      (∀ t : unitInterval,
        H ⟨η t,Or.inr (mem_range_self t)⟩ =
          ⟨η' t,Or.inr (mem_range_self t)⟩) := by
  let φ : range η ≃ₜ range η' :=
    hη.isEmbedding.toHomeomorph.symm.trans hη'.isEmbedding.toHomeomorph
  have hφ (t : unitInterval) :
      (φ ⟨η t,mem_range_self t⟩ : Y) = η' t := by
    change (hη'.isEmbedding.toHomeomorph
      (hη.isEmbedding.toHomeomorph.symm ⟨η t,mem_range_self t⟩) : Y) = η' t
    rw [hη.isEmbedding.toHomeomorph_symm_apply]
    rfl
  have hcross (x : A) (y : range η) :
      (x : X) = (y : X) ↔ (e x : Y) = (φ y : Y) := by
    rcases y with ⟨_,⟨t,rfl⟩⟩
    rw [hφ t]
    exact boundary_parameter_eq_iff A B e a b a' b' ha hb ha' hb' hea heb
      η η' hη hη' hmeet hmeet' x t
  obtain ⟨H,hHA,hHK⟩ := glue_compact_union_homeomorph A (range η) B (range η')
    hA (isCompact_range η.continuous) e φ hcross
  refine ⟨H,hHA,?_⟩
  intro t
  have he := hHK ⟨η t,mem_range_self t⟩
  apply Subtype.ext
  exact (congrArg Subtype.val he).trans (hφ t)

end CrosscutExtension
end RauzyN4.R148CrosscutBoundaryExtension
