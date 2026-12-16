import RauzyN4.R148ClosedNDRMayerVietoris
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import DifferentialGeometry.Topology.VanKampen.Based
import DifferentialGeometry.Topology.VanKampen.RetractPushout
import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
import Mathlib.Tactic

/-!
UNVERIFIED author candidate: genuine based fundamental-group pushout for
the original two-closed-set cover, from the accepted CK double cylinder.

Only standard one-sided ClosedNDRData is used.  The four comparison maps
are the actual CK projections; their forward fundamental-group maps are
literally mapOfEq of those projections.  Their four commuting triangles
transport the genuine open-cover Van Kampen square to the original closed
inclusion square.  No invariant NDR tube, collar, HEP or caller pushout is
an input.  Road connectivity of both complete sides and the intersection
is stated explicitly, rather than inferred from NDR data alone.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped ContinuousMap

universe u

namespace RauzyN4.R148ClosedNDRFundamentalGroupPushout

open R148ClosedNDRMayerVietoris
open DifferentialGeometry.Topology.VanKampen

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

section BasedMaps

variable {X Y Z W : Type u}
  [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- The actual based map, with the specified endpoint equality. -/
def basedMap {x : X} {y : Y} (f : C(X, Y)) (h : f x = y) :
    GrpCat.of (FundamentalGroup X x) ⟶ GrpCat.of (FundamentalGroup Y y) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq f h)

/-- Composition includes the genuine equality-of-basepoint casts. -/
theorem basedMap_comp {x : X} {y : Y} {z : Z}
    (f : C(X, Y)) (g : C(Y, Z)) (hf : f x = y) (hg : g y = z) :
    basedMap f hf ≫ basedMap g hg =
      basedMap (g.comp f) ((congrArg g hf).trans hg) := by
  subst y
  subst z
  apply GrpCat.ext
  intro p
  change (FundamentalGroup.mapOfEq g rfl) ((FundamentalGroup.mapOfEq f rfl) p) =
    (FundamentalGroup.mapOfEq (g.comp f) rfl) p
  simp only [FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.map_comp]

/-- Equality of actual continuous maps gives equality of their based maps;
the endpoint proofs are propositionally irrelevant. -/
theorem basedMap_congr {x : X} {y : Y}
    (f g : C(X, Y)) (hf : f x = y) (hg : g x = y) (hfg : f = g) :
    basedMap f hf = basedMap g hg := by
  subst g
  rfl

/-- An actual continuous-map square induces the same based group square. -/
theorem basedMap_square {w : W} {x : X} {y : Y} {z : Z}
    (f : C(W, X)) (g : C(W, Y)) (i : C(X, Z)) (j : C(Y, Z))
    (hf : f w = x) (hg : g w = y) (hi : i x = z) (hj : j y = z)
    (hcomm : i.comp f = j.comp g) :
    basedMap f hf ≫ basedMap i hi = basedMap g hg ≫ basedMap j hj := by
  rw [basedMap_comp, basedMap_comp]
  exact basedMap_congr _ _ _ _ hcomm

/-- Road connectivity is transported by actual homotopy-equivalence paths.
The proof uses no surjectivity of either underlying homotopy map. -/
theorem pathConnectedSpace_of_homotopyEquiv (e : X ≃ₕ Y)
    [PathConnectedSpace Y] : PathConnectedSpace X := by
  classical
  let H := Classical.choice e.left_inv
  refine ⟨?_, ?_⟩
  · exact ⟨e.symm (Classical.choice (PathConnectedSpace.nonempty (X := Y)))⟩
  · intro x y
    exact ⟨((H.evalAt x).symm.trans
      ((PathConnectedSpace.somePath (e x) (e y)).map e.symm.continuous)).trans
        (H.evalAt y)⟩

end BasedMaps

section CylinderComparisons

variable {X : Type u} [TopologicalSpace X]

/-- The actual midpoint in the full cylinder over the chosen seam point.
Its height is the midpoint used by CK's overlap insertion. -/
def cylinderBasepoint (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    DoubleCylinder A B :=
  (overlapInsert A B ⟨s, hs⟩).val

theorem cylinderBasepoint_mem (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    cylinderBasepoint A B s hs ∈ leftOpen A B ∩ rightOpen A B :=
  (overlapInsert A B ⟨s, hs⟩).property

@[simp] theorem overlapProjection_basepoint
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    overlapProjection A B
        (overlapBasepoint (leftOpen A B) (rightOpen A B)
          (cylinderBasepoint A B s hs) (cylinderBasepoint_mem A B s hs)) =
      overlapBasepoint A B s hs := rfl

@[simp] theorem leftProjection_basepoint
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    leftOpenProjection A B
        (leftBasepoint (leftOpen A B) (cylinderBasepoint A B s hs)
          (cylinderBasepoint_mem A B s hs).1) =
      leftBasepoint A s hs.1 := rfl

@[simp] theorem rightProjection_basepoint
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    rightOpenProjection A B
        (rightBasepoint (rightOpen A B) (cylinderBasepoint A B s hs)
          (cylinderBasepoint_mem A B s hs).2) =
      rightBasepoint B s hs.2 := rfl

@[simp] theorem cylinderProjection_basepoint
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    cylinderProjection A B (cylinderBasepoint A B s hs) = s := rfl

/-- The entire overlap's projection, at the SAME actual seam basepoint. -/
def overlapFundamentalGroupIso (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    GrpCat.of (FundamentalGroup ↥(leftOpen A B ∩ rightOpen A B)
      (overlapBasepoint (leftOpen A B) (rightOpen A B)
        (cylinderBasepoint A B s hs) (cylinderBasepoint_mem A B s hs))) ≅
    GrpCat.of (FundamentalGroup ↥(A ∩ B) (overlapBasepoint A B s hs)) :=
  (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
    (overlapHomotopyEquiv A B) _ _ (overlapProjection_basepoint A B s hs)).toGrpIso

/-- The left height-open set projects to the complete original closed side. -/
def leftFundamentalGroupIso (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    GrpCat.of (FundamentalGroup ↥(leftOpen A B)
      (leftBasepoint (leftOpen A B) (cylinderBasepoint A B s hs)
        (cylinderBasepoint_mem A B s hs).1)) ≅
    GrpCat.of (FundamentalGroup ↥A (leftBasepoint A s hs.1)) :=
  (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
    (leftOpenHomotopyEquiv A B) _ _ (leftProjection_basepoint A B s hs)).toGrpIso

/-- The right height-open set projects to the complete original closed side. -/
def rightFundamentalGroupIso (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    GrpCat.of (FundamentalGroup ↥(rightOpen A B)
      (rightBasepoint (rightOpen A B) (cylinderBasepoint A B s hs)
        (cylinderBasepoint_mem A B s hs).2)) ≅
    GrpCat.of (FundamentalGroup ↥B (rightBasepoint B s hs.2)) :=
  (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
    (rightOpenHomotopyEquiv A B) _ _ (rightProjection_basepoint A B s hs)).toGrpIso

/-- The full cylinder projects to the literal original union space. -/
def ambientFundamentalGroupIso (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B) :
    GrpCat.of (FundamentalGroup (DoubleCylinder A B) (cylinderBasepoint A B s hs)) ≅
    GrpCat.of (FundamentalGroup X s) :=
  (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
    (d.cylinderHomotopyEquiv hA hB (Set.eq_univ_iff_forall.mp hcover)) _ _
    (cylinderProjection_basepoint A B s hs)).toGrpIso

/-- These four forward isomorphisms are the original projection-induced
maps.  In particular, no unspecified conjugate group isomorphism is used. -/
@[simp] theorem overlapFundamentalGroupIso_hom
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    (overlapFundamentalGroupIso A B s hs).hom =
      basedMap (overlapProjection A B) (overlapProjection_basepoint A B s hs) := rfl

@[simp] theorem leftFundamentalGroupIso_hom
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    (leftFundamentalGroupIso A B s hs).hom =
      basedMap (leftOpenProjection A B) (leftProjection_basepoint A B s hs) := rfl

@[simp] theorem rightFundamentalGroupIso_hom
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    (rightFundamentalGroupIso A B s hs).hom =
      basedMap (rightOpenProjection A B) (rightProjection_basepoint A B s hs) := rfl

@[simp] theorem ambientFundamentalGroupIso_hom
    (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B) :
    (ambientFundamentalGroupIso A B d hA hB hcover s hs).hom =
      basedMap (cylinderProjection A B) (cylinderProjection_basepoint A B s hs) := rfl

theorem leftIntersectionFundamentalGroup_triangle
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    fundamentalGroupInterToLeft (leftOpen A B) (rightOpen A B)
        (cylinderBasepoint A B s hs) (cylinderBasepoint_mem A B s hs) ≫
        (leftFundamentalGroupIso A B s hs).hom =
      (overlapFundamentalGroupIso A B s hs).hom ≫
        fundamentalGroupInterToLeft A B s hs := by
  rw [leftFundamentalGroupIso_hom, overlapFundamentalGroupIso_hom]
  change basedMap (interToLeft (leftOpen A B) (rightOpen A B)) _ ≫
      basedMap (leftOpenProjection A B) _ =
    basedMap (overlapProjection A B) _ ≫ basedMap (interToLeft A B) _
  apply basedMap_square
  ext z
  rfl

theorem rightIntersectionFundamentalGroup_triangle
    (A B : Set X) (s : X) (hs : s ∈ A ∩ B) :
    fundamentalGroupInterToRight (leftOpen A B) (rightOpen A B)
        (cylinderBasepoint A B s hs) (cylinderBasepoint_mem A B s hs) ≫
        (rightFundamentalGroupIso A B s hs).hom =
      (overlapFundamentalGroupIso A B s hs).hom ≫
        fundamentalGroupInterToRight A B s hs := by
  rw [rightFundamentalGroupIso_hom, overlapFundamentalGroupIso_hom]
  change basedMap (interToRight (leftOpen A B) (rightOpen A B)) _ ≫
      basedMap (rightOpenProjection A B) _ =
    basedMap (overlapProjection A B) _ ≫ basedMap (interToRight A B) _
  apply basedMap_square
  ext z
  rfl

theorem leftAmbientFundamentalGroup_triangle
    (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B) :
    fundamentalGroupLeftToAmbient (leftOpen A B) (cylinderBasepoint A B s hs)
        (cylinderBasepoint_mem A B s hs).1 ≫
        (ambientFundamentalGroupIso A B d hA hB hcover s hs).hom =
      (leftFundamentalGroupIso A B s hs).hom ≫
        fundamentalGroupLeftToAmbient A s hs.1 := by
  rw [ambientFundamentalGroupIso_hom, leftFundamentalGroupIso_hom]
  change basedMap (subsetToAmbient (leftOpen A B)) _ ≫
      basedMap (cylinderProjection A B) _ =
    basedMap (leftOpenProjection A B) _ ≫ basedMap (subsetToAmbient A) _
  apply basedMap_square
  ext z
  rfl

theorem rightAmbientFundamentalGroup_triangle
    (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B) :
    fundamentalGroupRightToAmbient (rightOpen A B) (cylinderBasepoint A B s hs)
        (cylinderBasepoint_mem A B s hs).2 ≫
        (ambientFundamentalGroupIso A B d hA hB hcover s hs).hom =
      (rightFundamentalGroupIso A B s hs).hom ≫
        fundamentalGroupRightToAmbient B s hs.2 := by
  rw [ambientFundamentalGroupIso_hom, rightFundamentalGroupIso_hom]
  change basedMap (subsetToAmbient (rightOpen A B)) _ ≫
      basedMap (cylinderProjection A B) _ =
    basedMap (rightOpenProjection A B) _ ≫ basedMap (subsetToAmbient B) _
  apply basedMap_square
  ext z
  rfl

/-- Genuine Van Kampen for the ORIGINAL closed inclusions.  The caller
supplies standard one-sided NDR, closedness and actual road connectivity;
the entire double cylinder and its open-cover pushout are constructed here. -/
theorem closed_ndr_fundamentalGroup_isPushout
    (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B)
    [PathConnectedSpace ↥A] [PathConnectedSpace ↥B]
    [PathConnectedSpace ↥(A ∩ B)] :
    basedGroupSquareIsPushoutStatement A B s hs := by
  letI : PathConnectedSpace ↥(leftOpen A B) :=
    pathConnectedSpace_of_homotopyEquiv (leftOpenHomotopyEquiv A B)
  letI : PathConnectedSpace ↥(rightOpen A B) :=
    pathConnectedSpace_of_homotopyEquiv (rightOpenHomotopyEquiv A B)
  letI : PathConnectedSpace ↥(leftOpen A B ∩ rightOpen A B) :=
    pathConnectedSpace_of_homotopyEquiv (overlapHomotopyEquiv A B)
  have hbigcover : leftOpen A B ∪ rightOpen A B = univ := by
    apply Set.eq_univ_iff_forall.mpr
    exact open_cover A B
  have hbig := fundamentalGroup_isPushout (leftOpen A B) (rightOpen A B)
    (leftOpen_isOpen A B) (rightOpen_isOpen A B) hbigcover
    (cylinderBasepoint A B s hs) (cylinderBasepoint_mem A B s hs)
  exact hbig.of_iso
    (overlapFundamentalGroupIso A B s hs)
    (leftFundamentalGroupIso A B s hs)
    (rightFundamentalGroupIso A B s hs)
    (ambientFundamentalGroupIso A B d hA hB hcover s hs)
    (leftIntersectionFundamentalGroup_triangle A B s hs)
    (rightIntersectionFundamentalGroup_triangle A B s hs)
    (leftAmbientFundamentalGroup_triangle A B d hA hB hcover s hs)
    (rightAmbientFundamentalGroup_triangle A B d hA hB hcover s hs)

end CylinderComparisons

section GroupPushout

variable {G₀ G₁ G₂ G₃ : GrpCat.{u}}
  {f : G₀ ⟶ G₁} {g : G₀ ⟶ G₂} {l : G₁ ⟶ G₃} {r : G₂ ⟶ G₃}

/-- The pushout's actual left inclusion is split injective when its seam
group is trivial.  This uses desc(identity, constant-one), not group rank. -/
theorem groupPushout_left_injective (h : IsPushout f g l r)
    [Subsingleton G₀] : Function.Injective l := by
  have hcompat : f ≫ (𝟙 G₁) = g ≫ (1 : G₂ ⟶ G₁) := by
    apply GrpCat.ext
    intro s
    change f.hom s = 1
    rw [show s = 1 from Subsingleton.elim s 1]
    exact f.hom.map_one
  let d : G₃ ⟶ G₁ := h.desc (𝟙 G₁) (1 : G₂ ⟶ G₁) hcompat
  have hd : l ≫ d = 𝟙 G₁ := h.inl_desc _ _ _
  have hleft : Function.LeftInverse d l := by
    intro a
    have he := congrArg (fun k : G₁ ⟶ G₁ => k a) hd
    exact he
  exact hleft.injective

theorem groupPushout_right_injective (h : IsPushout f g l r)
    [Subsingleton G₀] : Function.Injective r :=
  groupPushout_left_injective h.flip

/-- Both factors of the ACTUAL pushout are trivial if seam and union
groups are trivial.  Their original inclusion maps are the injections. -/
theorem groupPushout_side_subsingleton (h : IsPushout f g l r)
    [Subsingleton G₀] [Subsingleton G₃] : Subsingleton G₁ ∧ Subsingleton G₂ := by
  have hl := groupPushout_left_injective h
  have hr := groupPushout_right_injective h
  exact ⟨⟨fun a b => hl (Subsingleton.elim _ _)⟩,
    ⟨fun a b => hr (Subsingleton.elim _ _)⟩⟩

end GroupPushout

section Consequences

variable {X : Type u} [TopologicalSpace X]

/-- Injectivity of each ORIGINAL closed-side inclusion on based loops.
No simply-connectedness of either side is a hypothesis. -/
theorem closed_ndr_side_fundamentalGroup_injective
    (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B)
    [PathConnectedSpace ↥A] [PathConnectedSpace ↥B]
    [PathConnectedSpace ↥(A ∩ B)]
    [Subsingleton (FundamentalGroup ↥(A ∩ B) (overlapBasepoint A B s hs))] :
    Function.Injective (fundamentalGroupLeftToAmbient A s hs.1) ∧
      Function.Injective (fundamentalGroupRightToAmbient B s hs.2) := by
  have h := closed_ndr_fundamentalGroup_isPushout A B d hA hB hcover s hs
  exact ⟨groupPushout_left_injective h, groupPushout_right_injective h⟩

/-- Genuine triviality of BOTH entire closed-side fundamental groups.
The minimal group hypotheses are explicit and refer to actual based groups. -/
theorem closed_ndr_side_fundamentalGroup_subsingleton
    (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B)
    [PathConnectedSpace ↥A] [PathConnectedSpace ↥B]
    [PathConnectedSpace ↥(A ∩ B)]
    [Subsingleton (FundamentalGroup ↥(A ∩ B) (overlapBasepoint A B s hs))]
    [Subsingleton (FundamentalGroup X s)] :
    Subsingleton (FundamentalGroup ↥A (leftBasepoint A s hs.1)) ∧
      Subsingleton (FundamentalGroup ↥B (rightBasepoint B s hs.2)) :=
  groupPushout_side_subsingleton
    (closed_ndr_fundamentalGroup_isPushout A B d hA hB hcover s hs)

/-- If the full seam and the ambient union are simply connected, BOTH
complete closed sides are simply connected.  Road connectivity of the
complete sides is REQUIRED and is not silently replaced by connectivity. -/
theorem closed_ndr_sides_simplyConnected
    (A B : Set X) (d : ClosedNDRData A B)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (s : X) (hs : s ∈ A ∩ B)
    [PathConnectedSpace ↥A] [PathConnectedSpace ↥B]
    [SimplyConnectedSpace ↥(A ∩ B)] [SimplyConnectedSpace X] :
    SimplyConnectedSpace ↥A ∧ SimplyConnectedSpace ↥B := by
  rcases closed_ndr_side_fundamentalGroup_subsingleton A B d hA hB hcover s hs with
    ⟨hleft, hright⟩
  exact ⟨(simplyConnectedSpace_iff_fundamentalGroup_subsingleton
      ↥A (leftBasepoint A s hs.1)).mpr hleft,
    (simplyConnectedSpace_iff_fundamentalGroup_subsingleton
      ↥B (rightBasepoint B s hs.2)).mpr hright⟩

end Consequences

end RauzyN4.R148ClosedNDRFundamentalGroupPushout
