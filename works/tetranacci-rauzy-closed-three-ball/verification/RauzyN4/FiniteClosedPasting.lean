import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.ContinuousMap.Basic

/-! Continuous pasting on finite closed covers, preserving exact values.
The two-set form keeps both original subtype maps instead of arbitrary
ambient extensions, and works for arbitrary target topological spaces. -/
noncomputable section
open Set Topology
namespace RauzyN4.ClosedPasting
universe u v w
variable {Y : Type u} [TopologicalSpace Y] {Z : Type v} [TopologicalSpace Z]
variable {I : Type w} [Finite I]

variable (D : I → Set Y) (hD : ∀ i,IsClosed (D i)) (hc : (⋃ i,D i)=univ)
variable (f : ∀ i,C(D i,Z))
variable (ha : ∀ i j y (hi : y∈D i) (hj : y∈D j),f i ⟨y,hi⟩=f j ⟨y,hj⟩)

def paste : C(Y,Z) where
  toFun := Set.liftCover D (fun i => f i) ha hc
  continuous_toFun := by
    apply (locallyFinite_of_finite D).continuous hc hD
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (D i).domRestrict (Set.liftCover D (fun i => f i) ha hc)=f i := by
      funext y
      exact Set.liftCover_coe y
    rw [he]
    exact (f i).continuous

theorem paste_on (i : I) (y : D i) : paste D hD hc f ha y.val=f i y := by
  change Set.liftCover D (fun i => f i) ha hc y.val=f i y
  exact Set.liftCover_coe y

section Union
variable (A B : Set Y) (hA : IsClosed A) (hB : IsClosed B) (f : C(A,Z)) (g : C(B,Z))
variable (hfg : ∀ y (hy : y∈A) (hy' : y∈B),f ⟨y,hy⟩=g ⟨y,hy'⟩)

def unionPieces : Bool → Set ↥(A∪B)
  | false => Subtype.val ⁻¹' A
  | true => Subtype.val ⁻¹' B

def unionMaps : ∀ b : Bool,C(unionPieces A B b,Z)
  | false => f.comp ⟨fun x => ⟨x.val.val,x.property⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  | true => g.comp ⟨fun x => ⟨x.val.val,x.property⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

include hfg in
theorem union_agree : ∀ i j (y : ↥(A∪B)) (hi : y∈unionPieces A B i) (hj : y∈unionPieces A B j),
    unionMaps A B f g i ⟨y,hi⟩=unionMaps A B f g j ⟨y,hj⟩ := by
  intro i j y hi hj
  cases i <;> cases j
  · rfl
  · exact hfg y.val hi hj
  · exact (hfg y.val hj hi).symm
  · rfl

include hA hB in
theorem union_closed : ∀ b : Bool,IsClosed (unionPieces A B b) := by
  intro b;cases b
  · exact hA.preimage continuous_subtype_val
  · exact hB.preimage continuous_subtype_val

theorem union_covers : (⋃ b : Bool,unionPieces A B b)=univ := by
  apply eq_univ_iff_forall.mpr
  intro y
  rcases y.property with hy|hy
  · exact mem_iUnion.mpr ⟨false,hy⟩
  · exact mem_iUnion.mpr ⟨true,hy⟩

def union : C(↥(A∪B),Z) := paste (unionPieces A B) (union_closed A B hA hB)
  (union_covers A B) (unionMaps A B f g) (union_agree A B f g hfg)

theorem union_left (y : A) : union A B hA hB f g hfg ⟨y.val,Or.inl y.property⟩=f y :=
  paste_on (unionPieces A B) (union_closed A B hA hB) (union_covers A B)
    (unionMaps A B f g) (union_agree A B f g hfg) false ⟨⟨y.val,Or.inl y.property⟩,y.property⟩

theorem union_right (y : B) : union A B hA hB f g hfg ⟨y.val,Or.inr y.property⟩=g y :=
  paste_on (unionPieces A B) (union_closed A B hA hB) (union_covers A B)
    (unionMaps A B f g) (union_agree A B f g hfg) true ⟨⟨y.val,Or.inr y.property⟩,y.property⟩

end Union
end RauzyN4.ClosedPasting
