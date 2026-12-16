import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import RauzyN4.IntrinsicInfinityCertified

section ReglueUnit0

noncomputable section
open Set Function Topology
namespace RauzyN4.CompactSeam
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
theorem isClosed_range_of_continuous_of_compactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    IsClosed (range f) := by
  simpa [Set.image_univ] using (isCompact_univ (X := X)).image hf |>.isClosed

theorem isClosed_class_of_isClosed_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {r : Setoid X} (hr : IsClosed {p : X × X | r p.1 p.2}) (a : X) :
    IsClosed {y : X | r a y} := by
  have hset : {y : X | r a y}
      = Prod.snd '' ({p : X × X | r p.1 p.2} ∩ ({a} ×ˢ univ)) := by
    ext y
    constructor
    · intro hy
      exact ⟨(a, y), ⟨hy, ⟨rfl, trivial⟩⟩, rfl⟩
    · rintro ⟨⟨c, b⟩, ⟨hrc, hca, -⟩, hb⟩
      change r c b at hrc
      have hca' : c = a := hca
      have hb' : b = y := hb
      rw [hca', hb'] at hrc
      exact hrc
  rw [hset]
  exact ((hr.inter (isClosed_singleton.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

theorem isClosedMap_quotient_mk_of_isClosed_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {r : Setoid X} (hr : IsClosed {p : X × X | r p.1 p.2}) :
    IsClosedMap (Quotient.mk' : X → Quotient r) := by
  intro C hC
  rw [← (isQuotientMap_quotient_mk' (s := r)).isCoinducing.isClosed_preimage]
  have hset : (Quotient.mk' : X → Quotient r) ⁻¹'
        ((Quotient.mk' : X → Quotient r) '' C)
      = Prod.snd '' ({p : X × X | r p.1 p.2} ∩ C ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨c, hc, hcx⟩
      exact ⟨(c, x), ⟨(Quotient.eq' (s₁ := r)).mp hcx, hc, trivial⟩, rfl⟩
    · rintro ⟨⟨c, y⟩, ⟨hrc, hc, -⟩, hy⟩
      change r c y at hrc
      have hy' : y = x := hy
      rw [hy'] at hrc
      exact ⟨c, hc, Quotient.sound' hrc⟩
  rw [hset]
  exact ((hr.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

theorem isOpen_quotient_mk_image_of_saturated {X : Type*} [TopologicalSpace X] {r : Setoid X}
    {W : Set X} (hW : ∀ x y, r x y → (x ∈ W ↔ y ∈ W)) (ho : IsOpen W) :
    IsOpen ((Quotient.mk' : X → Quotient r) '' W) := by
  rw [← (isQuotientMap_quotient_mk' (s := r)).isCoinducing.isOpen_preimage]
  have hpre : (Quotient.mk' : X → Quotient r) ⁻¹'
      ((Quotient.mk' : X → Quotient r) '' W) = W := by
    ext x
    constructor
    · rintro ⟨w, hw, hwx⟩
      exact (hW w x ((Quotient.eq' (s₁ := r)).mp hwx)).mp hw
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hpre]
  exact ho

theorem t2Space_quotient_of_isClosed_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {r : Setoid X} (hr : IsClosed {p : X × X | r p.1 p.2}) :
    T2Space (Quotient r) := by
  have hclosed : IsClosedMap (Quotient.mk' : X → Quotient r) :=
    isClosedMap_quotient_mk_of_isClosed_rel hr
  rw [t2Space_iff]
  intro q₁ q₂ hne
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  have hc₁ : IsClosed {y : X | r x₁ y} := isClosed_class_of_isClosed_rel hr x₁
  have hc₂ : IsClosed {y : X | r x₂ y} := isClosed_class_of_isClosed_rel hr x₂
  have hdj : Disjoint {y : X | r x₁ y} {y : X | r x₂ y} := by
    rw [Set.disjoint_left]
    intro y hy hz
    exact hne (Quotient.sound' (r.trans hy (r.symm hz)))
  obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hdjU⟩ := normal_separation hc₁ hc₂ hdj
  have hW₁ : IsOpen {z : X | ∀ y : X, r z y → y ∈ U₁} := by
    have hcl : IsClosed ((Quotient.mk' : X → Quotient r) '' U₁ᶜ) :=
      hclosed U₁ᶜ hU₁.isClosed_compl
    have hpre : (Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₁ᶜ)
        = {z : X | ∃ y : X, y ∉ U₁ ∧ r z y} := by
      ext z
      constructor
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, r.symm ((Quotient.eq' (s₁ := r)).mp hzy)⟩
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, Quotient.sound' (r.symm hzy)⟩
    have hset : {z : X | ∀ y : X, r z y → y ∈ U₁}
        = ((Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₁ᶜ))ᶜ := by
      ext z
      rw [hpre]
      change (∀ y : X, r z y → y ∈ U₁) ↔ ¬ (∃ y : X, y ∉ U₁ ∧ r z y)
      exact ⟨fun h hc => by obtain ⟨y, hy, hry⟩ := hc; exact hy (h y hry),
        fun h y hry => by by_contra hy; exact h ⟨y, hy, hry⟩⟩
    rw [hset]
    exact hcl.isOpen_compl.preimage continuous_quotient_mk'
  have hW₂ : IsOpen {z : X | ∀ y : X, r z y → y ∈ U₂} := by
    have hcl : IsClosed ((Quotient.mk' : X → Quotient r) '' U₂ᶜ) :=
      hclosed U₂ᶜ hU₂.isClosed_compl
    have hpre : (Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₂ᶜ)
        = {z : X | ∃ y : X, y ∉ U₂ ∧ r z y} := by
      ext z
      constructor
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, r.symm ((Quotient.eq' (s₁ := r)).mp hzy)⟩
      · rintro ⟨y, hy, hzy⟩
        exact ⟨y, hy, Quotient.sound' (r.symm hzy)⟩
    have hset : {z : X | ∀ y : X, r z y → y ∈ U₂}
        = ((Quotient.mk' : X → Quotient r) ⁻¹' ((Quotient.mk' : X → Quotient r) '' U₂ᶜ))ᶜ := by
      ext z
      rw [hpre]
      change (∀ y : X, r z y → y ∈ U₂) ↔ ¬ (∃ y : X, y ∉ U₂ ∧ r z y)
      exact ⟨fun h hc => by obtain ⟨y, hy, hry⟩ := hc; exact hy (h y hry),
        fun h y hry => by by_contra hy; exact h ⟨y, hy, hry⟩⟩
    rw [hset]
    exact hcl.isOpen_compl.preimage continuous_quotient_mk'
  have hsat₁ : ∀ x y, r x y →
      (x ∈ {z : X | ∀ w : X, r z w → w ∈ U₁} ↔
        y ∈ {z : X | ∀ w : X, r z w → w ∈ U₁}) := by
    intro x y hxy
    exact ⟨fun h w hw => h w (r.trans hxy hw), fun h w hw => h w (r.trans (r.symm hxy) hw)⟩
  have hsat₂ : ∀ x y, r x y →
      (x ∈ {z : X | ∀ w : X, r z w → w ∈ U₂} ↔
        y ∈ {z : X | ∀ w : X, r z w → w ∈ U₂}) := by
    intro x y hxy
    exact ⟨fun h w hw => h w (r.trans hxy hw), fun h w hw => h w (r.trans (r.symm hxy) hw)⟩
  have hdjW : Disjoint {z : X | ∀ y : X, r z y → y ∈ U₁}
      {z : X | ∀ y : X, r z y → y ∈ U₂} := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hdjU.le_bot ⟨hz₁ z (r.refl z), hz₂ z (r.refl z)⟩
  refine ⟨_, _, isOpen_quotient_mk_image_of_saturated hsat₁ hW₁,
    isOpen_quotient_mk_image_of_saturated hsat₂ hW₂, ⟨x₁, fun y hy => hs₁ hy, rfl⟩,
    ⟨x₂, fun y hy => hs₂ hy, rfl⟩, ?_⟩
  rw [Set.disjoint_left] at hdjW ⊢
  rintro q ⟨z, hz₁, rfl⟩ ⟨z', hz₂, hzq⟩
  have hz'z : r z' z := (Quotient.eq' (s₁ := r)).mp hzq
  exact hdjW hz₁ (fun y hy => hz₂ y (r.trans hz'z hy))


variable {S A B : Type*} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]

structure Data (S A B : Type*) [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B] where
  left : C(S,A)
  right : C(S,B)
  left_injective : Injective left
  right_injective : Injective right

namespace Data
variable (d : Data S A B)

def rel : A ⊕ B → A ⊕ B → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => ∃ s, d.left s = x ∧ d.right s = y
  | .inr x, .inl y => ∃ s, d.left s = y ∧ d.right s = x

theorem rel_equivalence : Equivalence d.rel := by
  refine ⟨?_,?_,?_⟩
  · intro x; cases x <;> rfl
  · intro x y h; cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z
    · exact hxy.trans hyz
    · rcases hyz with ⟨s,hs,ht⟩; exact ⟨s,hs.trans hxy.symm,ht⟩
    · rcases hxy with ⟨s,hs,ht⟩; rcases hyz with ⟨t,hu,hv⟩
      have he := d.right_injective (ht.trans hv.symm)
      exact hs.symm.trans (he ▸ hu)
    · rcases hxy with ⟨s,hs,ht⟩; exact ⟨s,hs,ht.trans hyz⟩
    · rcases hxy with ⟨s,hs,ht⟩; exact ⟨s,hs.trans hyz,ht⟩
    · rcases hxy with ⟨s,hs,ht⟩; rcases hyz with ⟨t,hu,hv⟩
      have he := d.left_injective (hs.trans hu.symm)
      exact ht.symm.trans (he ▸ hv)
    · rcases hyz with ⟨s,hs,ht⟩; exact ⟨s,hs,ht.trans hxy.symm⟩
    · exact hxy.trans hyz

def setoid : Setoid (A ⊕ B) := ⟨d.rel,d.rel_equivalence⟩
abbrev Space := Quotient d.setoid

def leftMap (x : A) : d.Space := Quotient.mk d.setoid (.inl x)
def rightMap (x : B) : d.Space := Quotient.mk d.setoid (.inr x)

theorem left_inj : Injective d.leftMap := by
  intro x y h
  exact Quotient.exact h

theorem right_inj : Injective d.rightMap := by
  intro x y h
  exact Quotient.exact h

theorem left_eq_right (x : A) (y : B) :
    d.leftMap x = d.rightMap y ↔ ∃ s, d.left s = x ∧ d.right s = y := Quotient.eq'

theorem seam_eq (s : S) : d.leftMap (d.left s) = d.rightMap (d.right s) :=
  Quotient.sound ⟨s,rfl,rfl⟩

theorem left_continuous : Continuous d.leftMap := continuous_quotient_mk'.comp continuous_inl
 theorem right_continuous : Continuous d.rightMap := continuous_quotient_mk'.comp continuous_inr

theorem cover (q : d.Space) : (∃ a, d.leftMap a = q) ∨ (∃ b, d.rightMap b = q) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  cases z with
  | inl a => exact Or.inl ⟨a,rfl⟩
  | inr b => exact Or.inr ⟨b,rfl⟩

theorem relation_closed [CompactSpace S] [T2Space A] [T2Space B] :
    IsClosed {z : (A ⊕ B) × (A ⊕ B) | d.rel z.1 z.2} := by
  let f : S → (A ⊕ B) × (A ⊕ B) := fun s => (.inl (d.left s),.inr (d.right s))
  let g : S → (A ⊕ B) × (A ⊕ B) := fun s => (.inr (d.right s),.inl (d.left s))
  have hfc : Continuous f := (continuous_inl.comp d.left.continuous).prodMk
    (continuous_inr.comp d.right.continuous)
  have hgc : Continuous g := (continuous_inr.comp d.right.continuous).prodMk
    (continuous_inl.comp d.left.continuous)
  have he : {z : (A ⊕ B) × (A ⊕ B) | d.rel z.1 z.2} =
      diagonal (A ⊕ B) ∪ Set.range f ∪ Set.range g := by
    ext z
    rcases z with ⟨x,y⟩
    cases x <;> cases y <;> simp only [rel,Set.mem_setOf_eq,Set.mem_union,Set.mem_diagonal_iff,
      Set.mem_range,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,f,g,
      false_and,and_false,exists_false,false_or,or_false] <;> tauto
  rw [he]
  exact (isClosed_diagonal.union (isClosed_range_of_continuous_of_compactSpace hfc)).union
    (isClosed_range_of_continuous_of_compactSpace hgc)

instance space_compact [CompactSpace A] [CompactSpace B] : CompactSpace d.Space := inferInstance
instance space_t2 [CompactSpace S] [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] :
    T2Space d.Space := t2Space_quotient_of_isClosed_rel d.relation_closed

theorem left_closedEmbedding [CompactSpace S] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] : IsClosedEmbedding d.leftMap :=
  d.left_continuous.isClosedEmbedding d.left_inj

theorem right_closedEmbedding [CompactSpace S] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] : IsClosedEmbedding d.rightMap :=
  d.right_continuous.isClosedEmbedding d.right_inj

theorem isOpen_iff (U : Set d.Space) :
    IsOpen U ↔ IsOpen (d.leftMap ⁻¹' U) ∧ IsOpen (d.rightMap ⁻¹' U) := by
  rw [← (isQuotientMap_quotient_mk' (s := d.setoid)).isCoinducing.isOpen_preimage,isOpen_sum_iff]
  rfl

theorem left_image_open_away (U : Set A) (hU : IsOpen U) (hd : Disjoint U (Set.range d.left)) :
    IsOpen (d.leftMap '' U) := by
  rw [d.isOpen_iff,Set.preimage_image_eq _ d.left_inj]
  refine ⟨hU,?_⟩
  have he : d.rightMap ⁻¹' (d.leftMap '' U) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro b ⟨a,ha,he⟩
    obtain ⟨s,hs,_⟩ := (d.left_eq_right a b).mp he
    exact Set.disjoint_left.mp hd ha ⟨s,hs⟩
  rw [he]; exact isOpen_empty

theorem right_image_open_away (U : Set B) (hU : IsOpen U) (hd : Disjoint U (Set.range d.right)) :
    IsOpen (d.rightMap '' U) := by
  rw [d.isOpen_iff,Set.preimage_image_eq _ d.right_inj]
  refine ⟨?_,hU⟩
  have he : d.leftMap ⁻¹' (d.rightMap '' U) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨b,hb,he⟩
    obtain ⟨s,_,hs⟩ := (d.left_eq_right a b).mp he.symm
    exact Set.disjoint_left.mp hd hb ⟨s,hs⟩
  rw [he]; exact isOpen_empty

end Data
end RauzyN4.CompactSeam
end
end ReglueUnit0

section ReglueUnit1

/-! Actual compact Hausdorff completions and their finite closed-cover pushout.
The seam is compact, but the original closed pieces need not be compact.
All point identifications and the original open dense embedding are constructed. -/
noncomputable section
open Set Function Topology
namespace RauzyN4.CompletionGluing
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
universe u

structure Completion (X : Type u) [TopologicalSpace X] where
  Carrier : Type u
  topology : TopologicalSpace Carrier
  compact : CompactSpace Carrier
  hausdorff : T2Space Carrier
  inclusion : @ContinuousMap X Carrier _ topology
  open_embedding : @IsOpenEmbedding X Carrier _ topology inclusion
  dense : @Dense Carrier topology (Set.range inclusion)

attribute [instance] Completion.topology Completion.compact Completion.hausdorff

namespace Completion
variable {X : Type u} [TopologicalSpace X]

def core (c : Completion X) : Set c.Carrier := Set.range c.inclusion

/-- Transport the literal input space, preserving the actual embedding. -/
def along {Y : Type u} [TopologicalSpace Y] (c : Completion X) (e : Y ≃ₜ X) : Completion Y where
  Carrier := c.Carrier
  topology := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  inclusion := c.inclusion.comp ⟨e,e.continuous⟩
  open_embedding := c.open_embedding.comp e.isOpenEmbedding
  dense := by
    change Dense (Set.range (c.inclusion ∘ e))
    rw [Set.range_comp, e.surjective.range_eq,Set.image_univ]
    exact c.dense

end Completion

section ClosedCover
variable {X : Type u} [TopologicalSpace X]
    (L R : Set X) (hL : IsClosed L) (hR : IsClosed R) (hcover : L ∪ R = Set.univ)
    (hS : IsCompact (L ∩ R)) (cL : Completion ↥L) (cR : Completion ↥R)

abbrev Seam := ↥(L ∩ R)

include hS in
theorem seamCompact : CompactSpace (Seam L R) := isCompact_iff_compactSpace.mp hS

def seamData : CompactSeam.Data (Seam L R) cL.Carrier cR.Carrier where
  left := ⟨fun s => cL.inclusion ⟨s.val,s.property.1⟩,
    cL.inclusion.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  right := ⟨fun s => cR.inclusion ⟨s.val,s.property.2⟩,
    cR.inclusion.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  left_injective := by
    intro s t h
    exact Subtype.ext (congrArg (fun z : ↥L => z.val) (cL.open_embedding.injective h))
  right_injective := by
    intro s t h
    exact Subtype.ext (congrArg (fun z : ↥R => z.val) (cR.open_embedding.injective h))

abbrev Glued := (seamData L R cL cR).Space

include hcover in
private theorem right_of_not_left (x : X) (hx : x ∉ L) : x ∈ R := by
  have hh : x ∈ L ∪ R := hcover.symm.subset (Set.mem_univ x)
  exact hh.resolve_left hx

open Classical in
def root (x : X) : Glued L R cL cR :=
  if hx : x ∈ L then (seamData L R cL cR).leftMap (cL.inclusion ⟨x,hx⟩)
  else (seamData L R cL cR).rightMap (cR.inclusion ⟨x,right_of_not_left L R hcover x hx⟩)

theorem root_left (x : X) (hx : x ∈ L) :
    root L R hcover cL cR x = (seamData L R cL cR).leftMap (cL.inclusion ⟨x,hx⟩) := by
  simp only [root,dif_pos hx]

theorem root_right (x : X) (hx : x ∈ R) :
    root L R hcover cL cR x = (seamData L R cL cR).rightMap (cR.inclusion ⟨x,hx⟩) := by
  by_cases hl : x ∈ L
  · rw [root_left L R hcover cL cR x hl]
    exact (seamData L R cL cR).seam_eq ⟨x,hl,hx⟩
  · simp only [root,dif_neg hl]

theorem root_injective : Injective (root L R hcover cL cR) := by
  intro x y hxy
  by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
  · rw [root_left L R hcover cL cR x hx,root_left L R hcover cL cR y hy] at hxy
    exact congrArg (fun z : ↥L => z.val) (cL.open_embedding.injective ((seamData L R cL cR).left_inj hxy))
  · have hyR := right_of_not_left L R hcover y hy
    rw [root_left L R hcover cL cR x hx,root_right L R hcover cL cR y hyR] at hxy
    obtain ⟨s,hs,ht⟩ := ((seamData L R cL cR).left_eq_right _ _).mp hxy
    exact (congrArg (fun z : ↥L => z.val) (cL.open_embedding.injective hs)).symm.trans
      (congrArg (fun z : ↥R => z.val) (cR.open_embedding.injective ht))
  · have hxR := right_of_not_left L R hcover x hx
    rw [root_right L R hcover cL cR x hxR,root_left L R hcover cL cR y hy] at hxy
    obtain ⟨s,hs,ht⟩ := ((seamData L R cL cR).left_eq_right _ _).mp hxy.symm
    exact (congrArg (fun z : ↥R => z.val) (cR.open_embedding.injective ht)).symm.trans
      (congrArg (fun z : ↥L => z.val) (cL.open_embedding.injective hs))
  · have hxR := right_of_not_left L R hcover x hx
    have hyR := right_of_not_left L R hcover y hy
    rw [root_right L R hcover cL cR x hxR,root_right L R hcover cL cR y hyR] at hxy
    exact congrArg (fun z : ↥R => z.val) (cR.open_embedding.injective ((seamData L R cL cR).right_inj hxy))

theorem left_preimage_root_image (V : Set X) :
    (seamData L R cL cR).leftMap ⁻¹' (root L R hcover cL cR '' V) =
      cL.inclusion '' (Subtype.val ⁻¹' V : Set ↥L) := by
  ext a
  constructor
  · rintro ⟨x,hx,hxa⟩
    by_cases hxL : x ∈ L
    · rw [root_left L R hcover cL cR x hxL] at hxa
      exact ⟨⟨x,hxL⟩,hx,(seamData L R cL cR).left_inj hxa⟩
    · have hxR := right_of_not_left L R hcover x hxL
      rw [root_right L R hcover cL cR x hxR] at hxa
      obtain ⟨s,hs,ht⟩ := ((seamData L R cL cR).left_eq_right a _).mp hxa.symm
      have he : s.val = x := congrArg (fun z : ↥R => z.val) (cR.open_embedding.injective ht)
      exact False.elim (hxL (he ▸ s.property.1))
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,root_left L R hcover cL cR x.val x.property⟩

theorem right_preimage_root_image (V : Set X) :
    (seamData L R cL cR).rightMap ⁻¹' (root L R hcover cL cR '' V) =
      cR.inclusion '' (Subtype.val ⁻¹' V : Set ↥R) := by
  ext b
  constructor
  · rintro ⟨x,hx,hxb⟩
    by_cases hxR : x ∈ R
    · rw [root_right L R hcover cL cR x hxR] at hxb
      exact ⟨⟨x,hxR⟩,hx,(seamData L R cL cR).right_inj hxb⟩
    · have hxL : x ∈ L := (hcover.symm.subset (Set.mem_univ x)).resolve_right hxR
      rw [root_left L R hcover cL cR x hxL] at hxb
      obtain ⟨s,hs,ht⟩ := ((seamData L R cL cR).left_eq_right _ b).mp hxb
      have he : s.val = x := congrArg (fun z : ↥L => z.val) (cL.open_embedding.injective hs)
      exact False.elim (hxR (he ▸ s.property.2))
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,root_right L R hcover cL cR x.val x.property⟩

theorem root_isOpenMap : IsOpenMap (root L R hcover cL cR) := by
  intro V hV
  rw [(seamData L R cL cR).isOpen_iff,left_preimage_root_image,right_preimage_root_image]
  exact ⟨cL.open_embedding.isOpenMap _ (hV.preimage continuous_subtype_val),
    cR.open_embedding.isOpenMap _ (hV.preimage continuous_subtype_val)⟩

include hL hR in
theorem root_continuous : Continuous (root L R hcover cL cR) := by
  apply continuous_iff_isClosed.mpr
  intro F hF
  let a : C(↥L,Glued L R cL cR) :=
    ⟨fun x => (seamData L R cL cR).leftMap (cL.inclusion x),
      (seamData L R cL cR).left_continuous.comp cL.inclusion.continuous⟩
  let b : C(↥R,Glued L R cL cR) :=
    ⟨fun x => (seamData L R cL cR).rightMap (cR.inclusion x),
      (seamData L R cL cR).right_continuous.comp cR.inclusion.continuous⟩
  have he : (root L R hcover cL cR) ⁻¹' F =
      Subtype.val '' (a ⁻¹' F) ∪ Subtype.val '' (b ⁻¹' F) := by
    ext x
    constructor
    · intro hx
      by_cases hxL : x ∈ L
      · left
        refine ⟨⟨x,hxL⟩,?_,rfl⟩
        change root L R hcover cL cR x ∈ F at hx
        rw [root_left L R hcover cL cR x hxL] at hx
        exact hx
      · have hxR := right_of_not_left L R hcover x hxL
        right
        refine ⟨⟨x,hxR⟩,?_,rfl⟩
        change root L R hcover cL cR x ∈ F at hx
        rw [root_right L R hcover cL cR x hxR] at hx
        exact hx
    · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
      · change root L R hcover cL cR z.val ∈ F
        rw [root_left L R hcover cL cR z.val z.property]; exact hz
      · change root L R hcover cL cR z.val ∈ F
        rw [root_right L R hcover cL cR z.val z.property]; exact hz
  rw [he]
  exact (hL.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage a.continuous)).union
    (hR.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage b.continuous))

include hL hR in
theorem root_openEmbedding : IsOpenEmbedding (root L R hcover cL cR) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (root_continuous L R hL hR hcover cL cR) (root_injective L R hcover cL cR)
    (root_isOpenMap L R hcover cL cR)

theorem root_dense : DenseRange (root L R hcover cL cR) := by
  intro q
  rcases (seamData L R cL cR).cover q with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · have hcl : IsClosed ((seamData L R cL cR).leftMap ⁻¹'
        closure (Set.range (root L R hcover cL cR))) :=
      isClosed_closure.preimage (seamData L R cL cR).left_continuous
    have hsub : Set.range cL.inclusion ⊆ (seamData L R cL cR).leftMap ⁻¹'
        closure (Set.range (root L R hcover cL cR)) := by
      rintro z ⟨x,rfl⟩
      exact subset_closure ⟨x.val,root_left L R hcover cL cR x.val x.property⟩
    exact closure_minimal hsub hcl (cL.dense a)
  · have hcl : IsClosed ((seamData L R cL cR).rightMap ⁻¹'
        closure (Set.range (root L R hcover cL cR))) :=
      isClosed_closure.preimage (seamData L R cL cR).right_continuous
    have hsub : Set.range cR.inclusion ⊆ (seamData L R cL cR).rightMap ⁻¹'
        closure (Set.range (root L R hcover cL cR)) := by
      rintro z ⟨x,rfl⟩
      exact subset_closure ⟨x.val,root_right L R hcover cL cR x.val x.property⟩
    exact closure_minimal hsub hcl (cR.dense b)

/-- Constructed compactification, with a literal open dense original inclusion. -/
def closedCoverCompletion : Completion X where
  Carrier := Glued L R cL cR
  topology := inferInstance
  compact := inferInstance
  hausdorff := by letI := seamCompact L R hS; infer_instance
  inclusion := ⟨root L R hcover cL cR,root_continuous L R hL hR hcover cL cR⟩
  open_embedding := root_openEmbedding L R hL hR hcover cL cR
  dense := root_dense L R hcover cL cR

end ClosedCover
end RauzyN4.CompletionGluing
end
end ReglueUnit1

section ReglueUnit2

/-! Delete only an open set contained in a compact subset of the ORIGINAL
open manifold. No added boundary point is removed or silently identified. -/
noncomputable section
open Set Function Topology
namespace RauzyN4.CompletionDeletion
open CompletionGluing
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
universe u
variable {X : Type u} [TopologicalSpace X]
    (c : Completion X) (T B : Set X) (hT : IsOpen T) (hB : IsCompact B) (hTB : T ⊆ B)

abbrev Retained := ↥((c.inclusion '' T)ᶜ)

def retainedMap (x : ↥(Tᶜ)) : Retained c T :=
  ⟨c.inclusion x.val,by
    rintro ⟨y,hy,he⟩
    exact x.property (c.open_embedding.injective he ▸ hy)⟩

theorem retained_range : Set.range (retainedMap c T) =
    (Subtype.val ⁻¹' c.core : Set (Retained c T)) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x.val,rfl⟩
  · rintro ⟨x,hx⟩
    have hxT : x ∉ T := fun ht => z.property ⟨x,ht,hx⟩
    exact ⟨⟨x,hxT⟩,Subtype.ext hx⟩

theorem retained_embedding : IsOpenEmbedding (retainedMap c T) := by
  refine ⟨?_,?_⟩
  · apply (Topology.IsEmbedding.subtypeVal :
        IsEmbedding (Subtype.val : Retained c T → c.Carrier)).of_comp_iff.mp
    exact c.open_embedding.isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : ↥(Tᶜ) → X))
  · rw [retained_range]
    exact c.open_embedding.isOpen_range.preimage continuous_subtype_val

include hB hTB in
theorem retained_dense : DenseRange (retainedMap c T) := by
  intro z
  apply mem_closure_iff.mpr
  intro V hV hzV
  by_cases hzCore : z.val ∈ c.core
  · obtain ⟨x,hx⟩ := (retained_range c T).symm.subset hzCore
    exact ⟨z,hzV,x,hx⟩
  · obtain ⟨W,hW,hWV⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hV
    have hzW : z.val ∈ W := hWV.symm.subset hzV
    have hzB : z.val ∉ c.inclusion '' B := by
      rintro ⟨x,hx,hxz⟩
      exact hzCore ⟨x,hxz⟩
    obtain ⟨y,hy,⟨x,hxy⟩⟩ := mem_closure_iff.mp (c.dense z.val)
      (W ∩ (c.inclusion '' B)ᶜ)
      (hW.inter (hB.image c.inclusion.continuous).isClosed.isOpen_compl) ⟨hzW,hzB⟩
    have hxT : x ∉ T := fun ht => hy.2 ⟨x,hTB ht,hxy⟩
    let xx : ↥(Tᶜ) := ⟨x,hxT⟩
    refine ⟨retainedMap c T xx,?_,⟨xx,rfl⟩⟩
    apply hWV.subset
    change c.inclusion x ∈ W
    simpa only [hxy] using hy.1

def deleteCompletion : Completion ↥(Tᶜ) where
  Carrier := Retained c T
  topology := inferInstance
  compact := isCompact_iff_compactSpace.mp (c.open_embedding.isOpenMap T hT).isClosed_compl.isCompact
  hausdorff := inferInstance
  inclusion := ⟨retainedMap c T,(retained_embedding c T).continuous⟩
  open_embedding := retained_embedding c T
  dense := retained_dense c T B hB hTB

end RauzyN4.CompletionDeletion
end
end ReglueUnit2

section ReglueUnit3

/-! Explicit half-space chart semantics on added boundary points. These
charts, not compactness alone, make a manifold boundary completion. -/
noncomputable section
open Set Function Topology
namespace RauzyN4.CompletionBoundaryCharts
open CompletionGluing CompletionDeletion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
universe u

/-- Distinguished interior agrees pointwise with the half-space interior. -/
def ModelAt {Z H : Type u} [TopologicalSpace Z] [TopologicalSpace H]
    (I : Set Z) (J : Set H) (z : Z) : Prop :=
  ∃ e : OpenPartialHomeomorph Z H, z ∈ e.source ∧
    ∀ w ∈ e.source, w ∈ I ↔ e w ∈ J

def BoundaryCharts {X H : Type u} [TopologicalSpace X] [TopologicalSpace H]
    (J : Set H) (c : Completion X) : Prop :=
  ∀ z : c.Carrier, z ∉ c.core → ModelAt c.core J z

theorem modelAt_restrict {Z H : Type u} [TopologicalSpace Z] [TopologicalSpace H]
    (I : Set Z) (J : Set H) (W : Set Z) (hW : IsOpen W)
    (z : ↥W) (hz : ModelAt I J z.val) :
    ModelAt (Subtype.val ⁻¹' I : Set ↥W) J z := by
  obtain ⟨e,he,hi⟩ := hz
  let V : TopologicalSpace.Opens Z := ⟨W,hW⟩
  refine ⟨e.subtypeRestr (s := V) ⟨z⟩,?_,?_⟩
  · simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using he
  · intro w hw
    have hw' : w.val ∈ e.source := by
      simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hw
    change w.val ∈ I ↔ (e.subtypeRestr (s := V) ⟨z⟩) w ∈ J
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    exact hi w.val hw' 

theorem modelAt_push {Z Y H : Type u} [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace H] [Nonempty H]
    (I : Set Z) (K : Set Y) (J : Set H) (f : Z → Y) (hf : IsOpenEmbedding f)
    (hI : ∀ z, z ∈ I ↔ f z ∈ K) (z : Z) (hz : ModelAt I J z) :
    ModelAt K J (f z) := by
  obtain ⟨e,he,hi⟩ := hz
  refine ⟨e.lift_openEmbedding hf,⟨z,he,rfl⟩,?_⟩
  rintro y ⟨x,hx,rfl⟩
  rw [e.lift_openEmbedding_apply]
  exact (hI x).symm.trans (hi x hx)

theorem boundaryCharts_along {X Y H : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace H] (J : Set H) (c : Completion X) (e : Y ≃ₜ X)
    (h : BoundaryCharts J c) : BoundaryCharts J (c.along e) := by
  have he : (c.along e).core = c.core := by
    change Set.range (c.inclusion ∘ e) = Set.range c.inclusion
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
  change ∀ z, z ∉ (c.along e).core → ModelAt (c.along e).core J z
  rw [he]
  exact h

/-- Away from the compact material, the deleted completion has exactly the
original boundary charts. The seam itself will use the original root chart. -/
theorem boundaryCharts_delete {X H : Type u} [TopologicalSpace X] [TopologicalSpace H]
    [Nonempty H] (J : Set H) (c : Completion X)
    (T B : Set X) (hT : IsOpen T) (hB : IsCompact B) (hTB : T ⊆ B)
    (h : BoundaryCharts J c) : BoundaryCharts J (deleteCompletion c T B hT hB hTB) := by
  intro z hz
  have hzCore : z.val ∉ c.core := by
    intro hc
    exact hz ((retained_range c T).symm.subset hc)
  let W : Set c.Carrier := (c.inclusion '' B)ᶜ
  have hW : IsOpen W := (hB.image c.inclusion.continuous).isClosed.isOpen_compl
  have hzW : z.val ∈ W := by
    rintro ⟨x,hx,he⟩; exact hzCore ⟨x,he⟩
  have hWK : W ⊆ (c.inclusion '' T)ᶜ := by
    intro y hy ht; exact hy (Set.image_mono hTB ht)
  let f : ↥W → Retained c T := fun y => ⟨y.val,hWK y.property⟩
  have hf : IsOpenEmbedding f := Topology.IsOpenEmbedding.inclusion hWK
    (hW.preimage continuous_subtype_val)
  have hI (y : ↥W) : y.val ∈ c.core ↔ f y ∈ (deleteCompletion c T B hT hB hTB).core := by
    exact Iff.symm (Set.ext_iff.mp (retained_range c T) (f y))
  have hm := modelAt_restrict c.core J W hW ⟨z.val,hzW⟩ (h z.val hzCore)
  exact modelAt_push _ _ J f hf hI ⟨z.val,hzW⟩ hm


/-- The old boundary points have neighborhoods disjoint from the compact seam.
There the quotient map is an actual open embedding, so no collar gluing is
assumed. At seam points, the already constructed root open embedding supplies
its ORIGINAL interior manifold chart instead. -/
theorem boundaryCharts_closedCover {X H : Type u} [TopologicalSpace X] [TopologicalSpace H]
    [Nonempty H] (J : Set H) (L R : Set X) (hL : IsClosed L) (hR : IsClosed R)
    (hcover : L ∪ R = Set.univ) (hS : IsCompact (L ∩ R))
    (cL : Completion ↥L) (cR : Completion ↥R)
    (bL : BoundaryCharts J cL) (bR : BoundaryCharts J cR) :
    BoundaryCharts J (closedCoverCompletion L R hL hR hcover hS cL cR) := by
  letI : CompactSpace (Seam L R) := seamCompact L R hS
  let d := seamData L R cL cR
  let froot := root L R hcover cL cR
  intro z hz
  change z ∉ Set.range froot at hz
  change ModelAt (Set.range froot) J z
  rcases d.cover z with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · have ha : a ∉ cL.core := by
      rintro ⟨x,hx⟩
      apply hz
      exact ⟨x.val,(root_left L R hcover cL cR x.val x.property).trans (congrArg d.leftMap hx)⟩
    let W : Set cL.Carrier := (Set.range d.left)ᶜ
    have hW : IsOpen W := by
      simpa only [Set.image_univ] using (isCompact_univ.image d.left.continuous).isClosed.isOpen_compl
    have haW : a ∈ W := by
      rintro ⟨s,hs⟩
      exact ha ⟨⟨s.val,s.property.1⟩,hs⟩
    let f : ↥W → d.Space := fun w => d.leftMap w.val
    have hf : IsOpenEmbedding f := by
      refine ⟨d.left_closedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal,?_⟩
      have he : Set.range f = d.leftMap '' W := by
        ext y
        exact ⟨fun ⟨w,hw⟩ => ⟨w.val,w.property,hw⟩,fun ⟨w,hw,he⟩ => ⟨⟨w,hw⟩,he⟩⟩
      rw [he]
      exact d.left_image_open_away W hW disjoint_compl_left
    have hI (w : ↥W) : w.val ∈ cL.core ↔ f w ∈ Set.range froot := by
      have he := left_preimage_root_image L R hcover cL cR Set.univ
      simp only [Set.image_univ,Set.preimage_univ] at he
      exact Iff.symm (Set.ext_iff.mp he w.val)
    exact modelAt_push _ _ J f hf hI ⟨a,haW⟩
      (modelAt_restrict cL.core J W hW ⟨a,haW⟩ (bL a ha))
  · have hb : b ∉ cR.core := by
      rintro ⟨x,hx⟩
      apply hz
      exact ⟨x.val,(root_right L R hcover cL cR x.val x.property).trans (congrArg d.rightMap hx)⟩
    let W : Set cR.Carrier := (Set.range d.right)ᶜ
    have hW : IsOpen W := by
      simpa only [Set.image_univ] using (isCompact_univ.image d.right.continuous).isClosed.isOpen_compl
    have hbW : b ∈ W := by
      rintro ⟨s,hs⟩
      exact hb ⟨⟨s.val,s.property.2⟩,hs⟩
    let f : ↥W → d.Space := fun w => d.rightMap w.val
    have hf : IsOpenEmbedding f := by
      refine ⟨d.right_closedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal,?_⟩
      have he : Set.range f = d.rightMap '' W := by
        ext y
        exact ⟨fun ⟨w,hw⟩ => ⟨w.val,w.property,hw⟩,fun ⟨w,hw,he⟩ => ⟨⟨w,hw⟩,he⟩⟩
      rw [he]
      exact d.right_image_open_away W hW disjoint_compl_left
    have hI (w : ↥W) : w.val ∈ cR.core ↔ f w ∈ Set.range froot := by
      have he := right_preimage_root_image L R hcover cL cR Set.univ
      simp only [Set.image_univ,Set.preimage_univ] at he
      exact Iff.symm (Set.ext_iff.mp he w.val)
    exact modelAt_push _ _ J f hf hI ⟨b,hbW⟩
      (modelAt_restrict cR.core J W hW ⟨b,hbW⟩ (bR b hb))

/-- Half-space model fixed for the original three-dimensional task. -/
def halfInterior : Set (EuclideanHalfSpace 3) := {x | 0 < x.val 0}

def HasBoundaryCompletion (X : Type) [TopologicalSpace X] : Prop :=
  ∃ c : Completion X, BoundaryCharts halfInterior c

end RauzyN4.CompletionBoundaryCharts
end
end ReglueUnit3

section ReglueUnit4

/-! Delete the ACTUAL opposite caps and glue along the ACTUAL original seam.
The only completion inputs are completions of the two children. Quotient,
Hausdorffness, compactness, root identification and all added-boundary charts
are constructed by the proved machinery, not asked for as premises. -/
noncomputable section
open Set Function Topology
namespace RauzyN4.ActualCapCompletion
open CompletionGluing CompletionDeletion CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private theorem compact_in_subtype {Y : Type} [TopologicalSpace Y]
    (O K : Set Y) (hK : IsCompact K) (hKO : K ⊆ O) :
    IsCompact (Subtype.val ⁻¹' K : Set ↥O) := by
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    (fun y hy => ⟨⟨y,hKO hy⟩,rfl⟩)

/-- General compact ambient version. Sphere/PL hypotheses are unnecessary
for this reconstruction step once the children are genuine completions. -/
theorem reglue_cap_completions {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (O D : Set Y) (hD : IsClosed D) (hFr : frontier D ⊆ O)
    (hLeft : HasBoundaryCompletion ↥(O ∪ D))
    (hRight : HasBoundaryCompletion ↥(O ∪ Dᶜ)) : HasBoundaryCompletion ↥O := by
  obtain ⟨cL,bL⟩ := hLeft
  obtain ⟨cR,bR⟩ := hRight
  let XL := ↥(O ∪ D)
  let XR := ↥(O ∪ Dᶜ)
  let TL : Set XL := Subtype.val ⁻¹' interior D
  let TR : Set XR := Subtype.val ⁻¹' Dᶜ
  let BL : Set XL := Subtype.val ⁻¹' D
  let BR : Set XR := Subtype.val ⁻¹' closure Dᶜ
  have hTL : IsOpen TL := isOpen_interior.preimage continuous_subtype_val
  have hTR : IsOpen TR := hD.isOpen_compl.preimage continuous_subtype_val
  have hBL : IsCompact BL := compact_in_subtype (O ∪ D) D hD.isCompact Set.subset_union_right
  have hBR : IsCompact BR := by
    apply compact_in_subtype (O ∪ Dᶜ) (closure Dᶜ) isClosed_closure.isCompact
    intro y hy
    by_cases hyD : y ∈ D
    · left
      apply hFr
      rw [hD.frontier_eq]
      exact ⟨hyD,by simpa only [closure_compl,Set.mem_compl_iff] using hy⟩
    · exact Or.inr hyD
  have hTBL : TL ⊆ BL := fun x hx =>
    (show x.val ∈ D from interior_subset (show x.val ∈ interior D from hx))
  have hTBR : TR ⊆ BR := fun x hx => subset_closure hx
  let dL := deleteCompletion cL TL BL hTL hBL hTBL
  let dR := deleteCompletion cR TR BR hTR hBR hTBR
  have bdL : BoundaryCharts halfInterior dL := boundaryCharts_delete halfInterior cL TL BL hTL hBL hTBL bL
  have bdR : BoundaryCharts halfInterior dR := boundaryCharts_delete halfInterior cR TR BR hTR hBR hTBR bR
  let L : Set ↥O := Subtype.val ⁻¹' (interior D)ᶜ
  let R : Set ↥O := Subtype.val ⁻¹' D
  have hL : IsClosed L := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  have hR : IsClosed R := hD.preimage continuous_subtype_val
  have hcover : L ∪ R = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ D
    · exact Or.inr hx
    · exact Or.inl (fun hi => hx (interior_subset hi))
  have heS : L ∩ R = (Subtype.val ⁻¹' frontier D : Set ↥O) := by
    ext x
    change (x.val ∉ interior D ∧ x.val ∈ D) ↔ x.val ∈ frontier D
    rw [hD.frontier_eq]
    exact and_comm
  have hS : IsCompact (L ∩ R) := by
    rw [heS]
    exact compact_in_subtype O (frontier D) isClosed_frontier.isCompact hFr
  let eL : ↥L ≃ₜ ↥(TLᶜ) := {
    toFun := fun x => ⟨⟨x.val.val,Or.inl x.val.property⟩,x.property⟩
    invFun := fun y => ⟨⟨y.val.val,by
      rcases y.val.property with ho | hd
      · exact ho
      · apply hFr
        rw [hD.frontier_eq]
        exact ⟨hd,y.property⟩⟩,y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by continuity
    continuous_invFun := by continuity }
  let eR : ↥R ≃ₜ ↥(TRᶜ) := {
    toFun := fun x => ⟨⟨x.val.val,Or.inl x.val.property⟩,not_not.mpr x.property⟩
    invFun := fun y => ⟨⟨y.val.val,y.val.property.resolve_right y.property⟩,not_not.mp y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by continuity
    continuous_invFun := by continuity }
  let aL := dL.along eL
  let aR := dR.along eR
  refine ⟨closedCoverCompletion L R hL hR hcover hS aL aR,?_⟩
  exact boundaryCharts_closedCover halfInterior L R hL hR hcover hS aL aR
    (boundaryCharts_along halfInterior dL eL bdL) (boundaryCharts_along halfInterior dR eR bdR)

end RauzyN4.ActualCapCompletion
end
end ReglueUnit4

section ReglueUnit5

/-! Upgrade the constructed boundary-chart completion to the standard mathlib
ChartedSpace / C^0 IsManifold interface. Its manifold interior is exactly the
literal image of the original boundaryless 3-manifold. -/
noncomputable section
open Set Function Topology
open scoped Manifold
namespace RauzyN4.GenuineCompletion
open CompletionGluing CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev H3 := EuclideanHalfSpace 3

def positive : Set E3 := {v | 0 < v 0}

theorem positive_open : IsOpen positive := by
  apply isOpen_lt continuous_const
  exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0

private def positiveToHalf (v : ↥positive) : H3 := ⟨v.val,v.property.le⟩

private theorem positiveToHalf_openEmbedding : IsOpenEmbedding positiveToHalf := by
  refine ⟨?_,?_⟩
  · apply (Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : H3 → E3)).of_comp_iff.mp
    exact Topology.IsEmbedding.subtypeVal
  · have he : Set.range positiveToHalf = halfInterior := by
      ext y
      constructor
      · rintro ⟨v,rfl⟩; exact v.property
      · intro hy; exact ⟨⟨y.val,hy⟩,rfl⟩
    rw [he]
    exact positive_open.preimage continuous_subtype_val

/-- Every ordinary Euclidean point has a half-space chart lying wholly in
the strict interior of that model; no topological boundary is introduced. -/
theorem euclidean_interior_chart (v : E3) : ModelAt (Set.univ : Set E3) halfInterior v := by
  let v1 : E3 := EuclideanSpace.single 0 1
  have hv1 : v1 ∈ positive := by simp [v1,positive]
  letI : Nonempty ↥positive := ⟨⟨v1,hv1⟩⟩
  let k : ↥positive → E3 := Subtype.val
  have hk : IsOpenEmbedding k := positive_open.isOpenEmbedding_subtypeVal
  let a := hk.toOpenPartialHomeomorph k
  let b := positiveToHalf_openEmbedding.toOpenPartialHomeomorph positiveToHalf
  let e := a.symm.trans b
  have hes : e.source = positive := by
    simp only [e,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,a,b,Set.preimage_univ,
      Set.inter_univ,k,Subtype.range_coe]
  have het : e.target = halfInterior := by
    simp only [e,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,a,b,Set.preimage_univ,
      Set.inter_univ]
    ext y
    constructor
    · rintro ⟨z,rfl⟩; exact z.property
    · intro hy; exact ⟨⟨y.val,hy⟩,rfl⟩
  let t : E3 ≃ₜ E3 := Homeomorph.addRight (v1-v)
  have htv : t v = v1 := by change v+(v1-v)=v1; abel
  let q := t.toOpenPartialHomeomorph.trans e
  have hvq : v ∈ q.source := by
    change v ∈ Set.univ ∩ t ⁻¹' e.source
    refine ⟨Set.mem_univ _,?_⟩
    change t v ∈ e.source
    rw [hes,htv]
    exact hv1
  refine ⟨q,hvq,?_⟩
  intro w hw
  have hew : t w ∈ e.source := hw.2
  constructor
  · intro _
    exact het ▸ e.map_source hew
  · intro _; exact Set.mem_univ _

/-- The original manifold's charts cover the quotient seam, because the root
is an open embedding, independently of the chosen child completions. -/
theorem boundaryless_source_model {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (x : X) : ModelAt (Set.univ : Set X) halfInterior x := by
  let e := chartAt E3 x
  obtain ⟨h,hh,hi⟩ := euclidean_interior_chart (e x)
  let q := e.trans h
  refine ⟨q,⟨mem_chart_source E3 x,hh⟩,?_⟩
  intro y hy
  exact hi (e y) hy.2

theorem all_completion_charts {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) :
    ∀ z : c.Carrier, ModelAt c.core halfInterior z := by
  intro z
  by_cases hz : z ∈ c.core
  · obtain ⟨x,rfl⟩ := hz
    have hm := boundaryless_source_model x
    exact modelAt_push Set.univ c.core halfInterior c.inclusion c.open_embedding
      (fun y => ⟨fun _ => ⟨y,rfl⟩,fun _ => Set.mem_univ _⟩) x hm
  · exact bc z hz

/-- A standard atlas is chosen from the verified local charts. -/
def completedAtlas {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) : ChartedSpace H3 c.Carrier where
  atlas := Set.range (fun z => (all_completion_charts c bc z).choose)
  chartAt z := (all_completion_charts c bc z).choose
  mem_chart_source z := (all_completion_charts c bc z).choose_spec.1
  chart_mem_atlas z := ⟨z,rfl⟩

theorem completedAtlas_core_iff {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) :
    letI := completedAtlas c bc
    ∀ z : c.Carrier, z ∈ c.core ↔ chartAt H3 z z ∈ halfInterior := by
  intro z
  exact (all_completion_charts c bc z).choose_spec.2 z
    (all_completion_charts c bc z).choose_spec.1

theorem completedAtlas_secondCountable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) :
    SecondCountableTopology c.Carrier := by
  letI := completedAtlas c bc
  letI : SecondCountableTopology H3 :=
    inferInstanceAs (SecondCountableTopology ↥{x : E3 | 0 ≤ x 0})
  exact ChartedSpace.secondCountable_of_sigmaCompact H3 c.Carrier

/-- Literal equality with mathlib's model-with-corners manifold interior. -/
theorem completed_manifold_interior {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) :
    letI := completedAtlas c bc
    (𝓡∂ 3).interior c.Carrier = c.core := by
  letI := completedAtlas c bc
  ext z
  rw [completedAtlas_core_iff c bc]
  change (extChartAt (𝓡∂ 3) z z ∈ interior (Set.range (𝓡∂ 3))) ↔ _
  change (chartAt H3 z z).val ∈ interior (Set.range (Subtype.val : H3 → E3)) ↔ _
  rw [range_euclideanHalfSpace,interior_halfSpace]
  rfl

/-- The original input is HOMEOMORPHIC to the entire manifold interior,
not merely an arbitrary dense open subset of a compact Hausdorff space. -/
def interiorHomeomorph {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) :
    letI := completedAtlas c bc
    X ≃ₜ ↥((𝓡∂ 3).interior c.Carrier) :=
  c.open_embedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (completed_manifold_interior c bc).symm)

/-- Standard boundaryless atlas on an actual open subspace, paid explicitly. -/
def openSubsetAtlas {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (U : Set X) (hU : IsOpen U) : ChartedSpace E3 ↥U where
  atlas := Set.range (fun x : ↥U => (chartAt E3 x.val).subtypeRestr
    (s := ⟨U,hU⟩) ⟨x⟩)
  chartAt x := (chartAt E3 x.val).subtypeRestr (s := ⟨U,hU⟩) ⟨x⟩
  mem_chart_source x := by
    simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using mem_chart_source E3 x.val
  chart_mem_atlas x := ⟨x,rfl⟩

end RauzyN4.GenuineCompletion
end
end ReglueUnit5

section ReglueUnit6

/-! The finite cap tree now has a REAL reverse operation: compact Hausdorff
manifold boundary completions of its actual leaves are uncapped and glued
into a completion of its original root. Tucker's terminal existence theorem
remains an explicit, named unproved input, not an axiom or an accepted theorem. -/
noncomputable section
open Set Function Topology
open scoped Classical Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.CapTreeCompletion
open CompletionGluing CompletionBoundaryCharts ActualCapCompletion GenuineCompletion
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- No gluing mechanism, collar matching or root homeomorphism is a premise.
Only the leaf completions themselves remain as input. -/
theorem capTree_reglue {O : Set SphereThree} (t : CapTree O)
    (hleaves : ∀ U ∈ t.leaves, HasBoundaryCompletion ↥U) : HasBoundaryCompletion ↥O := by
  induction t with
  | leaf U hU hn =>
    exact hleaves U (by simp [CapTree.leaves])
  | @node U hU c l r hl hr =>
    have hL : HasBoundaryCompletion ↥c.left := hl
      (fun V hV => hleaves V (List.mem_append.mpr (Or.inl hV)))
    have hR : HasBoundaryCompletion ↥c.right := hr
      (fun V hV => hleaves V (List.mem_append.mpr (Or.inr hV)))
    let D := chartMap c.pole '' c.ball
    have hD : IsClosed D := (c.compact_ball.image (chartMap c.pole).continuous).isClosed
    have hFr : frontier D ⊆ U := chart_cap_frontier U c.pole c.pole_outside
      c.ball c.compact_ball c.frontier_in_domain
    exact reglue_cap_completions U D hD hFr hL hR

/-- This is the next UNSOLVED completion existence obligation, not a theorem.
It requests a literal compact carrier, actual boundary charts, and root map. -/
def TerminalCompletion : Prop :=
  ∀ O : Set SphereThree, ControlledDomain O → Oᶜ.Nonempty →
    ChartwiseSphereFilling O → HasBoundaryCompletion ↥O

def ControlledCompletion : Prop :=
  ∀ O : Set SphereThree, ControlledDomain O → Oᶜ.Nonempty → HasBoundaryCompletion ↥O

/-- The reducible-to-terminal reduction is now complete, including the reverse
compactification construction. No claim that either side is proved outright. -/
theorem controlledCompletion_iff_terminalCompletion : ControlledCompletion ↔ TerminalCompletion := by
  constructor
  · intro h O hO hp _
    exact h O hO hp
  · intro h O hO hp
    obtain ⟨t⟩ := exists_finite_cap_tree O hO
    apply capTree_reglue t
    intro U hU
    have hv := t.leaf_domains U hU
    exact h U hv.1 (t.leaf_proper hp U hU) hv.2

open GlobalPairEmbedding GlobalSafeRemainder

/-- Original n4 components consume ONLY the one remaining existence obligation.
No repeated source geometry, chart transport or regluing theorem is a premise. -/
theorem actual_component_boundaryCompletion (hTerminal : TerminalCompletion)
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    HasBoundaryCompletion ↥(pathComponentIn (interior (carrier A)) x) := by
  let U := pathComponentIn (interior (carrier A)) x
  have hO := actual_component_controlled q A hA x hx
  have hp : (planeToSphere '' U)ᶜ.Nonempty := by
    refine ⟨infinity,?_⟩
    rintro ⟨y,hy,he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨c,hc⟩ := (controlledCompletion_iff_terminalCompletion.mpr hTerminal) (planeToSphere '' U) hO hp
  let e := planeToSphere_isOpenEmbedding.isEmbedding.homeomorphImage U
  exact ⟨c.along e,boundaryCharts_along halfInterior c e hc⟩


/-- The root atlas is discharged internally. The target is the STANDARD
mathlib manifold interior, with an actual compact Hausdorff carrier and a
homeomorphism whose forward map is the constructed root inclusion. -/
theorem actual_component_manifoldCompletion (hTerminal : TerminalCompletion)
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∃ c : Completion ↥(pathComponentIn (interior (carrier A)) x),
      ∃ charted : ChartedSpace H3 c.Carrier,
        letI := charted
        SecondCountableTopology c.Carrier ∧ IsManifold (𝓡∂ 3) 0 c.Carrier ∧
          (𝓡∂ 3).interior c.Carrier = c.core ∧
          ∃ e : ↥(pathComponentIn (interior (carrier A)) x) ≃ₜ ↥((𝓡∂ 3).interior c.Carrier),
            ∀ y, (e y).val = c.inclusion y := by
  letI : ChartedSpace E3 stablePlane := planeEuclideanHomeomorph.symm.chartedSpace
  letI : ChartedSpace E3 ↥(pathComponentIn (interior (carrier A)) x) :=
    openSubsetAtlas _ (GlobalFiniteComponents.global_open_component_isOpen A x)
  obtain ⟨c,bc⟩ := actual_component_boundaryCompletion hTerminal q A hA x hx
  refine ⟨c,completedAtlas c bc,?_⟩
  letI := completedAtlas c bc
  exact ⟨completedAtlas_secondCountable c bc,inferInstance,completed_manifold_interior c bc,
    interiorHomeomorph c bc,fun _ => rfl⟩

end RauzyN4.CapTreeCompletion
end
end ReglueUnit6

section ExactCompletionConsumers
open Set Topology
open scoped Manifold
open RauzyN4 CompletionGluing CompletionBoundaryCharts ActualCapCompletion GenuineCompletion
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition CapTreeCompletion
open GlobalPairEmbedding GlobalSafeRemainder
open DifferentialGeometry.Topology
set_option autoImplicit false
example (O D : Set SphereThree) (hD : IsClosed D) (hFr : frontier D ⊆ O)
    (hL : HasBoundaryCompletion ↥(O ∪ D)) (hR : HasBoundaryCompletion ↥(O ∪ Dᶜ)) :
    HasBoundaryCompletion ↥O := reglue_cap_completions O D hD hFr hL hR

example {O : Set SphereThree} (t : CapTree O)
    (hL : ∀ U ∈ t.leaves, HasBoundaryCompletion ↥U) : HasBoundaryCompletion ↥O :=
  capTree_reglue t hL

example (hTerminal : TerminalCompletion)
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∃ c : Completion ↥(pathComponentIn (interior (carrier A)) x),
      ∃ charted : ChartedSpace H3 c.Carrier,
        letI := charted
        SecondCountableTopology c.Carrier ∧ IsManifold (𝓡∂ 3) 0 c.Carrier ∧
          (𝓡∂ 3).interior c.Carrier = c.core ∧
          ∃ e : ↥(pathComponentIn (interior (carrier A)) x) ≃ₜ ↥((𝓡∂ 3).interior c.Carrier),
            ∀ y, (e y).val = c.inclusion y :=
  actual_component_manifoldCompletion hTerminal q A hA x hx
end ExactCompletionConsumers

set_option Elab.async false
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [`RauzyN4.CompactSeam.t2Space_quotient_of_isClosed_rel,
    `RauzyN4.CompactSeam.Data.rel_equivalence,
    `RauzyN4.CompactSeam.Data.relation_closed,
    `RauzyN4.CompactSeam.Data.left_closedEmbedding,
    `RauzyN4.CompactSeam.Data.right_closedEmbedding,
    `RauzyN4.CompletionGluing.root_injective,
    `RauzyN4.CompletionGluing.root_continuous,
    `RauzyN4.CompletionGluing.root_openEmbedding,
    `RauzyN4.CompletionGluing.root_dense,
    `RauzyN4.CompletionDeletion.retained_embedding,
    `RauzyN4.CompletionDeletion.retained_dense,
    `RauzyN4.CompletionBoundaryCharts.modelAt_restrict,
    `RauzyN4.CompletionBoundaryCharts.modelAt_push,
    `RauzyN4.CompletionBoundaryCharts.boundaryCharts_along,
    `RauzyN4.CompletionBoundaryCharts.boundaryCharts_delete,
    `RauzyN4.CompletionBoundaryCharts.boundaryCharts_closedCover,
    `RauzyN4.ActualCapCompletion.reglue_cap_completions,
    `RauzyN4.GenuineCompletion.euclidean_interior_chart,
    `RauzyN4.GenuineCompletion.boundaryless_source_model,
    `RauzyN4.GenuineCompletion.all_completion_charts,
    `RauzyN4.GenuineCompletion.completedAtlas_core_iff,
    `RauzyN4.GenuineCompletion.completedAtlas_secondCountable,
    `RauzyN4.GenuineCompletion.completed_manifold_interior,
    `RauzyN4.CapTreeCompletion.capTree_reglue,
    `RauzyN4.CapTreeCompletion.controlledCompletion_iff_terminalCompletion,
    `RauzyN4.CapTreeCompletion.actual_component_boundaryCompletion,
    `RauzyN4.CapTreeCompletion.actual_component_manifoldCompletion]
  let env ← getEnv
  for target in targets do
    let some ci := env.find? target | throwError "MISSING_COMPLETION_TARGET {target}"
    unless ci.isTheorem do throwError "COMPLETION_TARGET_NOT_THEOREM {target}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_COMPLETION_TARGET {target}"
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_COMPLETION_AXIOM {target}: {ax}"
    logInfo m!"COMPLETION_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"COMPLETION_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let prefixes : List String := ["RauzyN4.CompactSeam.","RauzyN4.CompletionGluing.",
    "RauzyN4.CompletionDeletion.","RauzyN4.CompletionBoundaryCharts.",
    "RauzyN4.ActualCapCompletion.","RauzyN4.GenuineCompletion.","RauzyN4.CapTreeCompletion."]
  let env ← getEnv
  let mut count : Nat := 0
  for (name,info) in Lean.SMap.foldStage2 (fun acc n i => (n,i)::acc)
      ([] : List (Name × ConstantInfo)) env.constants do
    if prefixes.any (fun p => p.isPrefixOf name.toString) then
      if info.isUnsafe || info.isPartial then throwError "UNSAFE_PARTIAL_COMPLETION_MATH {name}"
      count := count + 1
  logInfo m!"COMPLETION_CURRENT_DECLARATIONS {count}"
  logInfo "COMPLETION_UNSAFE_PARTIAL_MATH 0"
