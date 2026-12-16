import RauzyN4.AnnularTwoComponentUniqueness
import RauzyN4.AnnularVanKampen

/-!
An actual integral character of a cover with two intersection
components.  It kills both piece groups and sends the actual stable
loop to one in the additive integers.

A source admitting a connected-overlap open cover whose two pieces
deform into the actual cut-side target piece cannot surject on the
whole target fundamental group.  Thus the separating early-cut case
can be excluded by actual collar deformations and the original
fundamental-group surjectivity, without assuming the early circle is
nonseparating.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover
namespace IntegralExponent

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe u v

abbrev Z := Multiplicative ℤ

def generator : Z := Multiplicative.ofAdd 1

theorem generator_ne_one : generator ≠ 1 := by
  intro h
  have hz := congrArg Multiplicative.toAdd h
  change (1 : ℤ) = 0 at hz
  norm_num at hz

variable {X : Type u} [TopologicalSpace X] (D : Data X)
  (pU : Path (D.pointU false) (D.pointU true))
  (pV : Path (D.pointV false) (D.pointV true))

private theorem trivial_edge_relation (i : Bool)
    (g : FundamentalGroup (D.component i) (D.point i)) :
    (1 : FundamentalGroup D.U (D.pointU false) →* Z) (D.leftEdgeMap pU i g) =
      stableWeight generator i *
        (1 : FundamentalGroup D.V (D.pointV false) →* Z) (D.rightEdgeMap pV i g) *
        (stableWeight generator i)⁻¹ := by
  simp

/-- Actual full-groupoid van Kampen produces the integral character. -/
def character : FundamentalGroup X (D.point false : X) →* Z :=
  D.extensionHom pU pV 1 1 generator (trivial_edge_relation D pU pV)

def characterFunctor : FundamentalGroupoid X ⥤ SingleObj Z :=
  (D.localData pU pV 1 1 generator (trivial_edge_relation D pU pV)).extension
    D.openU D.openV D.cover

@[simp] theorem character_left (g : FundamentalGroup D.U (D.pointU false)) :
    character D pU pV (D.ambientLeftMap g) = 1 :=
  D.extensionHom_left pU pV 1 1 generator (trivial_edge_relation D pU pV) g

@[simp] theorem character_right (g : FundamentalGroup D.V (D.pointV false)) :
    character D pU pV (D.ambientRightMap g) = 1 :=
  D.extensionHom_right pU pV 1 1 generator (trivial_edge_relation D pU pV) g

@[simp] theorem character_stable :
    character D pU pV (D.stableClass pU pV) = generator :=
  D.extensionHom_stable pU pV 1 1 generator (trivial_edge_relation D pU pV)

/-- The actual local functor kills loops at every point of the left
piece, with no choice of a common local basepoint required. -/
theorem characterFunctor_left_loop (x : D.U) (q : FundamentalGroup D.U x) :
    (characterFunctor D pU pV).map
      ((FundamentalGroupoid.map (subsetToAmbient D.U)).map q) = (1 : Z) := by
  let F := D.localData pU pV 1 1 generator (trivial_edge_relation D pU pV)
  have h := eq_of_heq (Functor.hcongr_hom
    (F.extension_comp_left D.openU D.openV D.cover) q)
  change (characterFunctor D pU pV).map
    ((FundamentalGroupoid.map (subsetToAmbient D.U)).map q) = (1 : Z) at h
  exact h

theorem characterFunctor_right_loop (x : D.V) (q : FundamentalGroup D.V x) :
    (characterFunctor D pU pV).map
      ((FundamentalGroupoid.map (subsetToAmbient D.V)).map q) = (1 : Z) := by
  let F := D.localData pU pV 1 1 generator (trivial_edge_relation D pU pV)
  have h := eq_of_heq (Functor.hcongr_hom
    (F.extension_comp_right D.openU D.openV D.cover) q)
  change (characterFunctor D pU pV).map
      ((FundamentalGroupoid.map (subsetToAmbient D.V)).map q) =
    D.rightWeight generator (FundamentalGroupoid.mk x) * 1 *
      (D.rightWeight generator (FundamentalGroupoid.mk x))⁻¹ at h
  simpa only [mul_one, mul_inv_cancel] using h

/-- Every conjugate of a left-piece loop has zero integral exponent. -/
theorem character_conjugated_left (x : D.U) (q : FundamentalGroup D.U x)
    (r : FundamentalGroupoid.mk (D.point false : X) ⟶
      FundamentalGroupoid.mk (x : X)) :
    character D pU pV (r ≫ (FundamentalGroupoid.map (subsetToAmbient D.U)).map q ≫
      Groupoid.inv r) = 1 := by
  change (characterFunctor D pU pV).map
    (r ≫ (FundamentalGroupoid.map (subsetToAmbient D.U)).map q ≫ Groupoid.inv r) = _
  simp only [Functor.map_comp, characterFunctor_left_loop,
    Groupoid.inv_eq_inv, Functor.map_inv]
  exact (show
    (characterFunctor D pU pV).map r ≫
      𝟙 _ ≫ CategoryTheory.inv ((characterFunctor D pU pV).map r) = 𝟙 _ from by simp)

theorem character_conjugated_right (x : D.V) (q : FundamentalGroup D.V x)
    (r : FundamentalGroupoid.mk (D.point false : X) ⟶
      FundamentalGroupoid.mk (x : X)) :
    character D pU pV (r ≫ (FundamentalGroupoid.map (subsetToAmbient D.V)).map q ≫
      Groupoid.inv r) = 1 := by
  change (characterFunctor D pU pV).map
    (r ≫ (FundamentalGroupoid.map (subsetToAmbient D.V)).map q ≫ Groupoid.inv r) = _
  simp only [Functor.map_comp, characterFunctor_right_loop,
    Groupoid.inv_eq_inv, Functor.map_inv]
  exact (show
    (characterFunctor D pU pV).map r ≫
      𝟙 _ ≫ CategoryTheory.inv ((characterFunctor D pU pV).map r) = 𝟙 _ from by simp)

section Homotopy

variable {S : Type v} [TopologicalSpace S]

def homotopyTrack {f g : C(S, X)} (H : f.Homotopy g) (x : S) :
    FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (g x) :=
  Path.Homotopic.Quotient.mk (H.evalAt x)

/-- The actual endpoint track gives the full conjugacy formula for
mapped loops; no basepoint-fixed homotopy is assumed. -/
theorem mapped_loop_homotopy_conjugacy {f g : C(S, X)} (H : f.Homotopy g)
    (x : S) (q : FundamentalGroup S x) :
    (FundamentalGroupoid.map f).map q =
      homotopyTrack H x ≫ (FundamentalGroupoid.map g).map q ≫
        Groupoid.inv (homotopyTrack H x) := by
  have hnatural : (FundamentalGroupoid.map f).map q ≫ homotopyTrack H x =
      homotopyTrack H x ≫ (FundamentalGroupoid.map g).map q := by
    induction q using Path.Homotopic.Quotient.ind with
    | mk p =>
        exact Quotient.sound (Path.Homotopic.map_trans_evalAt H p)
  calc
    (FundamentalGroupoid.map f).map q =
        ((FundamentalGroupoid.map f).map q ≫ homotopyTrack H x) ≫
          Groupoid.inv (homotopyTrack H x) := by simp
    _ = (homotopyTrack H x ≫ (FundamentalGroupoid.map g).map q) ≫
        Groupoid.inv (homotopyTrack H x) := by rw [hnatural]
    _ = _ := Category.assoc _ _ _

/-- Actual deformations into the cut-side piece suffice to kill the
character on an entire source piece. -/
theorem character_map_homotopy_into_left {f g : C(S, X)} (H : f.Homotopy g)
    (hg : MapsTo g univ D.U) (x : S) (q : FundamentalGroup S x)
    (r : FundamentalGroupoid.mk (D.point false : X) ⟶ FundamentalGroupoid.mk (f x)) :
    character D pU pV (r ≫ (FundamentalGroupoid.map f).map q ≫ Groupoid.inv r) = 1 := by
  let gU : C(S, D.U) :=
    ⟨fun x => ⟨g x, hg (mem_univ x)⟩, g.continuous.subtype_mk _⟩
  have hcomp : (FundamentalGroupoid.map (subsetToAmbient D.U)).map
      ((FundamentalGroupoid.map gU).map q) = (FundamentalGroupoid.map g).map q := by
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map q gU)
      (subsetToAmbient D.U) = Path.Homotopic.Quotient.map q g
    rw [← Path.Homotopic.Quotient.map_comp]
    rfl
  have hzero := character_conjugated_left D pU pV (gU x)
    ((FundamentalGroupoid.map gU).map q) (r ≫ homotopyTrack H x)
  rw [hcomp] at hzero
  rw [mapped_loop_homotopy_conjugacy H x q]
  simpa [Category.assoc] using hzero

end Homotopy

section ConnectedCover

variable {S : Type u} [TopologicalSpace S]
  (U V : Set S) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
  (x₀ : S) (hx₀ : x₀ ∈ U ∩ V)
  [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace ↥(U ∩ V)]

include hU hV hcover in
/-- Actual connected-overlap van Kampen shows that a character which
kills both actual piece groups kills the whole source group. -/
theorem eq_one_of_connected_cover
    {G : Type v} [Group G] (h : FundamentalGroup S x₀ →* G)
    (hpieces : ∀ (i : Bool)
      (g : AnnularVanKampen.fundamentalGroupFactor U V x₀ hx₀ i),
      h (AnnularVanKampen.fundamentalGroupFactorToAmbient U V x₀ hx₀ i g) = 1) :
    ∀ g, h g = 1 := by
  let e := AnnularVanKampen.fundamentalGroupEquivAmalgamatedProduct
    U V hU hV hcover x₀ hx₀
  have hcomp : h.comp e.toMonoidHom = 1 := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    apply MonoidHom.ext
    intro g
    change h ((Monoid.PushoutI.lift
      (AnnularVanKampen.fundamentalGroupFactorToAmbient U V x₀ hx₀)
      ((fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom.comp
        (fundamentalGroupInterToLeft U V x₀ hx₀).hom)
      (AnnularVanKampen.fundamentalGroupFactorToAmbient_compatible U V x₀ hx₀))
        (Monoid.PushoutI.of i g)) = 1
    rw [Monoid.PushoutI.lift_of]
    exact hpieces i g
  intro g
  obtain ⟨a, rfl⟩ := e.surjective g
  exact DFunLike.congr_fun hcomp a

private theorem mapOfEq_rfl {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (x : A) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro p
  exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map f x (f x) rfl p)

include pU pV hU hV hcover hx₀ in
/-- A separating source cover whose two pieces actually deform into
the target cut-side piece cannot carry a surjection on fundamental
groups.  The target stable loop has integral exponent one, while all
source loops have exponent zero by actual connected-overlap van Kampen. -/
theorem not_surjective_of_connected_cover_deforms_into_left
    (f : C(S, X))
    (gU : C(U, X)) (HU : (f.comp (subsetToAmbient U)).Homotopy gU)
    (hgU : MapsTo gU univ D.U)
    (gV : C(V, X)) (HV : (f.comp (subsetToAmbient V)).Homotopy gV)
    (hgV : MapsTo gV univ D.U) :
    ¬ Function.Surjective (FundamentalGroup.map f x₀) := by
  intro hsurj
  let r := D.globalConnector pU pV (FundamentalGroupoid.mk (f x₀))
  let h : FundamentalGroup S x₀ →* Z :=
    (character D pU pV).comp
      ((conjugationHom r).comp (FundamentalGroup.map f x₀))
  have hzero : ∀ q, h q = 1 := by
    apply eq_one_of_connected_cover U V hU hV hcover x₀ hx₀ h
    intro i q
    cases i with
    | false =>
        change h ((fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom q) = 1
        simp only [fundamentalGroupLeftToAmbient, GrpCat.hom_ofHom, mapOfEq_rfl]
        change character D pU pV
          (r ≫ Path.Homotopic.Quotient.map
            (Path.Homotopic.Quotient.map q (subsetToAmbient U)) f ≫ Groupoid.inv r) = 1
        rw [← Path.Homotopic.Quotient.map_comp]
        exact character_map_homotopy_into_left D pU pV HU hgU
          (leftBasepoint U x₀ hx₀.1) q r
    | true =>
        change h ((fundamentalGroupRightToAmbient V x₀ hx₀.2).hom q) = 1
        simp only [fundamentalGroupRightToAmbient, GrpCat.hom_ofHom, mapOfEq_rfl]
        change character D pU pV
          (r ≫ Path.Homotopic.Quotient.map
            (Path.Homotopic.Quotient.map q (subsetToAmbient V)) f ≫ Groupoid.inv r) = 1
        rw [← Path.Homotopic.Quotient.map_comp]
        exact character_map_homotopy_into_left D pU pV HV hgV
          (rightBasepoint V x₀ hx₀.2) q r
  let s : FundamentalGroup X (f x₀) :=
    Groupoid.inv r ≫ D.stableClass pU pV ≫ r
  obtain ⟨q, hq⟩ := hsurj s
  have hvalue : h q = generator := by
    change character D pU pV
      (r ≫ FundamentalGroup.map f x₀ q ≫ Groupoid.inv r) = generator
    rw [hq]
    simpa [s, Category.assoc] using character_stable D pU pV
  exact generator_ne_one (hvalue.symm.trans (hzero q))

end ConnectedCover
end IntegralExponent
end RauzyN4.AnnularTwoComponentCover
