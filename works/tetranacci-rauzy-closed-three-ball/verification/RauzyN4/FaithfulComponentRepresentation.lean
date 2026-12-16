import RauzyN4.FaithfulFundamentalGroupoid
import DifferentialGeometry.Topology.VanKampen.Representative
import Mathlib.GroupTheory.CoprodI

/-! A faithful one-object representation of a possibly disconnected
fundamental groupoid.  Its group is the free product of the actual vertex
groups at one chosen point per actual path component.
-/

noncomputable section
open CategoryTheory Set
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.FaithfulComponentRepresentation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

universe u

variable (X : Type u) [TopologicalSpace X]

def representativeObjects : Set (FundamentalGroupoid X) :=
  Set.range (fun c : ZerothHomotopy X => FundamentalGroupoid.mk (Quotient.out c))

def componentChoice : RepresentativeChoice (FundamentalGroupoid X) (representativeObjects X) where
  obj x := FundamentalGroupoid.mk (Quotient.out (ZerothHomotopy.mk x.as))
  obj_mem x := ⟨ZerothHomotopy.mk x.as, rfl⟩
  hom x := Path.Homotopic.Quotient.mk
    (show Joined (Quotient.out (ZerothHomotopy.mk x.as)) x.as from
      Quotient.exact (Quotient.out_eq (ZerothHomotopy.mk x.as))).somePath

abbrev Skeleton := (CategoryTheory.Subgroupoid.full (representativeObjects X)).objs

theorem skeleton_eq_of_hom (x y : Skeleton X) (p : x ⟶ y) : x = y := by
  apply Subtype.ext
  have hx := (CategoryTheory.Subgroupoid.mem_full_objs_iff (representativeObjects X)).mp x.2
  have hy := (CategoryTheory.Subgroupoid.mem_full_objs_iff (representativeObjects X)).mp y.2
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hp : ZerothHomotopy.mk x.1.as = ZerothHomotopy.mk y.1.as :=
    ZerothHomotopy.sound p.1.out
  rw [← ha, ← hb] at hp
  change Quotient.mk _ (Quotient.out a) = Quotient.mk _ (Quotient.out b) at hp
  rw [Quotient.out_eq, Quotient.out_eq] at hp
  exact ha.symm.trans ((congrArg (fun c : ZerothHomotopy X =>
    FundamentalGroupoid.mk (Quotient.out c)) hp).trans hb)

def VertexGroup (x : Skeleton X) := End x

instance vertexGroup (x : Skeleton X) : Group (VertexGroup X x) :=
  inferInstanceAs (Group (End x))

abbrev RepresentationGroup := Monoid.CoprodI (VertexGroup X)

def skeletonRepresentation : Skeleton X ⥤ SingleObj (RepresentationGroup X) where
  obj _ := SingleObj.star _
  map {x y} p := Monoid.CoprodI.of (M := VertexGroup X) (i := x)
    (p ≫ eqToHom (skeleton_eq_of_hom X x y p).symm)
  map_id x := by
    change Monoid.CoprodI.of (M := VertexGroup X) (i := x) ((𝟙 x) ≫ eqToHom _) = 1
    simp only [eqToHom_refl, Category.comp_id]
    change Monoid.CoprodI.of (M := VertexGroup X) (i := x) (1 : VertexGroup X x) = 1
    exact map_one _
  map_comp {x y z} p q := by
    have hxy := skeleton_eq_of_hom X x y p
    subst y
    have hxz := skeleton_eq_of_hom X x z q
    subst z
    change Monoid.CoprodI.of (M := VertexGroup X) (i := x) ((p ≫ q) ≫ eqToHom _) =
      Monoid.CoprodI.of (M := VertexGroup X) (i := x) (q ≫ eqToHom _) *
        Monoid.CoprodI.of (M := VertexGroup X) (i := x) (p ≫ eqToHom _)
    simp only [eqToHom_refl, Category.comp_id]
    exact map_mul (Monoid.CoprodI.of (M := VertexGroup X) (i := x))
      (show VertexGroup X x from q) (show VertexGroup X x from p)

theorem skeletonRepresentation_faithful : (skeletonRepresentation X).Faithful := by
  constructor
  intro x y p q hpq
  have hxy := skeleton_eq_of_hom X x y p
  subst y
  apply Monoid.CoprodI.of_injective (M := VertexGroup X) x
  simpa only [skeletonRepresentation, eqToHom_refl, Category.comp_id] using hpq

theorem componentRetraction_faithful : (representativeRetraction (componentChoice X)).Faithful := by
  constructor
  intro x y p q hpq
  have h := congrArg Subtype.val hpq
  change (componentChoice X).normalizedHom x ≫ p ≫
      inv ((componentChoice X).normalizedHom y) =
    (componentChoice X).normalizedHom x ≫ q ≫
      inv ((componentChoice X).normalizedHom y) at h
  have hc := congrArg (fun a => inv ((componentChoice X).normalizedHom x) ≫
    a ≫ (componentChoice X).normalizedHom y) h
  simpa [Category.assoc] using hc

def representation : FundamentalGroupoid X ⥤ SingleObj (RepresentationGroup X) :=
  representativeRetraction (componentChoice X) ⋙ skeletonRepresentation X

theorem representation_faithful : (representation X).Faithful := by
  letI : (representativeRetraction (componentChoice X)).Faithful := componentRetraction_faithful X
  letI : (skeletonRepresentation X).Faithful := skeletonRepresentation_faithful X
  exact inferInstanceAs (representativeRetraction (componentChoice X) ⋙
    skeletonRepresentation X).Faithful

theorem representation_end_injective (x : FundamentalGroupoid X) :
    Function.Injective ((representation X).mapEnd x) := by
  letI : (representation X).Faithful := representation_faithful X
  exact (representation X).map_injective

end RauzyN4.FaithfulComponentRepresentation
