import RauzyN4.AnnularTwoComponentUniqueness
import RauzyN4.AnnularHNNDescent

/-!
The actual HNN description of a space covered by two path-connected
open sets whose intersection has two path-connected components.

The edge homomorphisms on the left are assumed injective, and those on
the right are assumed bijective.  The associated subgroups, their
identification, both directions of the HNN equivalence, and their two
inverse identities are constructed from the actual cover and bridge
paths.  In particular, an HNN presentation of the whole space is not
an input.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover
namespace TopologicalHNN

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe u

variable {X : Type u} [TopologicalSpace X] (D : Data X)
  (pU : Path (D.pointU false) (D.pointU true))
  (pV : Path (D.pointV false) (D.pointV true))
  (hL : ∀ i, Function.Injective (D.leftEdgeMap pU i))
  (hR : ∀ i, Function.Bijective (D.rightEdgeMap pV i))

/-- The actual left edge group identified with its actual image. -/
def leftRangeEquiv (i : Bool) :
    FundamentalGroup (D.component i) (D.point i) ≃*
      (D.leftEdgeMap pU i).range :=
  MonoidHom.ofInjective (hL i)

/-- The actual right component inclusion, with its actual inverse. -/
def rightEquiv (i : Bool) :
    FundamentalGroup (D.component i) (D.point i) ≃*
      FundamentalGroup D.V (D.pointV false) :=
  MulEquiv.ofBijective (D.rightEdgeMap pV i) (hR i)

@[simp] theorem leftRangeEquiv_coe (i : Bool)
    (g : FundamentalGroup (D.component i) (D.point i)) :
    (leftRangeEquiv D pU hL i g : FundamentalGroup D.U (D.pointU false)) =
      D.leftEdgeMap pU i g := rfl

@[simp] theorem rightEquiv_apply (i : Bool)
    (g : FundamentalGroup (D.component i) (D.point i)) :
    rightEquiv D pV hR i g = D.rightEdgeMap pV i g := rfl

@[simp] theorem leftEdgeMap_leftRangeEquiv_symm (i : Bool)
    (a : (D.leftEdgeMap pU i).range) :
    D.leftEdgeMap pU i ((leftRangeEquiv D pU hL i).symm a) = a :=
  MonoidHom.apply_ofInjective_symm (hL i) a

/-- Transport across the actual right-hand piece identifies the two
actual edge subgroups in the left-hand piece. -/
def associatedEquiv :
    (D.leftEdgeMap pU false).range ≃* (D.leftEdgeMap pU true).range :=
  (leftRangeEquiv D pU hL false).symm.trans
    ((rightEquiv D pV hR false).trans
      ((rightEquiv D pV hR true).symm.trans (leftRangeEquiv D pU hL true)))

abbrev Model := HNNExtension
  (FundamentalGroup D.U (D.pointU false))
  (D.leftEdgeMap pU false).range (D.leftEdgeMap pU true).range
  (associatedEquiv D pU pV hL hR)

/-- The right-hand group enters through its actual first edge inverse. -/
def rightEmbedding : FundamentalGroup D.V (D.pointV false) →*
    Model D pU pV hL hR :=
  HNNExtension.of.comp ((D.leftEdgeMap pU false).comp
    (rightEquiv D pV hR false).symm.toMonoidHom)

@[simp] theorem rightEmbedding_edge_zero
    (g : FundamentalGroup (D.component false) (D.point false)) :
    rightEmbedding D pU pV hL hR (D.rightEdgeMap pV false g) =
      HNNExtension.of (D.leftEdgeMap pU false g) := by
  change HNNExtension.of (D.leftEdgeMap pU false
    ((rightEquiv D pV hR false).symm (rightEquiv D pV hR false g))) = _
  rw [MulEquiv.symm_apply_apply]

/-- The two local group relations are paid inside the constructed HNN
extension, using its defining relation only on the second component. -/
theorem model_edge_relation (i : Bool)
    (g : FundamentalGroup (D.component i) (D.point i)) :
    (HNNExtension.of (D.leftEdgeMap pU i g) : Model D pU pV hL hR) =
      stableWeight HNNExtension.t i *
        rightEmbedding D pU pV hL hR (D.rightEdgeMap pV i g) *
        (stableWeight HNNExtension.t i)⁻¹ := by
  cases i with
  | false =>
      simp only [stableWeight, one_mul, inv_one, mul_one,
        rightEmbedding_edge_zero]
  | true =>
      let a : (D.leftEdgeMap pU false).range :=
        leftRangeEquiv D pU hL false
          ((rightEquiv D pV hR false).symm (rightEquiv D pV hR true g))
      have ha : (associatedEquiv D pU pV hL hR a :
          FundamentalGroup D.U (D.pointU false)) = D.leftEdgeMap pU true g := by
        change D.leftEdgeMap pU true
          ((rightEquiv D pV hR true).symm
            (rightEquiv D pV hR false
              ((leftRangeEquiv D pU hL false).symm
                (leftRangeEquiv D pU hL false
                  ((rightEquiv D pV hR false).symm (rightEquiv D pV hR true g)))))) =
          D.leftEdgeMap pU true g
        rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply,
          MulEquiv.symm_apply_apply]
      have h := HNNExtension.equiv_eq_conj (φ := associatedEquiv D pU pV hL hR) a
      rw [ha] at h
      exact h

/-- The full-groupoid van Kampen construction supplies the inverse
homomorphism on the actual whole fundamental group. -/
def fromAmbient : FundamentalGroup X (D.point false : X) →*
    Model D pU pV hL hR :=
  D.extensionHom pU pV HNNExtension.of (rightEmbedding D pU pV hL hR)
    HNNExtension.t (model_edge_relation D pU pV hL hR)

@[simp] theorem fromAmbient_left (g : FundamentalGroup D.U (D.pointU false)) :
    fromAmbient D pU pV hL hR (D.ambientLeftMap g) = HNNExtension.of g :=
  D.extensionHom_left pU pV HNNExtension.of (rightEmbedding D pU pV hL hR)
    HNNExtension.t (model_edge_relation D pU pV hL hR) g

@[simp] theorem fromAmbient_right (g : FundamentalGroup D.V (D.pointV false)) :
    fromAmbient D pU pV hL hR (D.ambientRightMap g) =
      rightEmbedding D pU pV hL hR g :=
  D.extensionHom_right pU pV HNNExtension.of (rightEmbedding D pU pV hL hR)
    HNNExtension.t (model_edge_relation D pU pV hL hR) g

@[simp] theorem fromAmbient_stable :
    fromAmbient D pU pV hL hR (D.stableClass pU pV) = HNNExtension.t :=
  D.extensionHom_stable pU pV HNNExtension.of (rightEmbedding D pU pV hL hR)
    HNNExtension.t (model_edge_relation D pU pV hL hR)

/-- The actual ambient loops satisfy the HNN relation, as a consequence
of the actual two overlap component relations. -/
theorem ambient_hnn_relation (a : (D.leftEdgeMap pU false).range) :
    D.stableClass pU pV * D.ambientLeftMap a =
      D.ambientLeftMap (associatedEquiv D pU pV hL hR a) *
        D.stableClass pU pV := by
  let g := (leftRangeEquiv D pU hL false).symm a
  let d := (rightEquiv D pV hR true).symm (rightEquiv D pV hR false g)
  have hg : D.leftEdgeMap pU false g = a :=
    leftEdgeMap_leftRangeEquiv_symm D pU hL false a
  have hd : D.rightEdgeMap pV true d = D.rightEdgeMap pV false g :=
    (rightEquiv D pV hR true).apply_symm_apply (rightEquiv D pV hR false g)
  have hφ : (associatedEquiv D pU pV hL hR a :
      FundamentalGroup D.U (D.pointU false)) = D.leftEdgeMap pU true d := rfl
  have hzero := D.ambient_edge_relation pU pV false g
  simp only [stableWeight, one_mul, inv_one, mul_one, hg] at hzero
  have hone := D.ambient_edge_relation pU pV true d
  simp only [stableWeight, hd] at hone
  rw [hφ, hone, ← hzero]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- The HNN generators map to their actual loops in the actual space. -/
def toAmbient : Model D pU pV hL hR →*
    FundamentalGroup X (D.point false : X) :=
  HNNExtension.lift D.ambientLeftMap (D.stableClass pU pV)
    (ambient_hnn_relation D pU pV hL hR)

@[simp] theorem toAmbient_of (g : FundamentalGroup D.U (D.pointU false)) :
    toAmbient D pU pV hL hR (HNNExtension.of g) = D.ambientLeftMap g := by
  simp only [toAmbient, HNNExtension.lift_of]

@[simp] theorem toAmbient_t :
    toAmbient D pU pV hL hR HNNExtension.t = D.stableClass pU pV := by
  simp only [toAmbient, HNNExtension.lift_t]

@[simp] theorem toAmbient_rightEmbedding (g : FundamentalGroup D.V (D.pointV false)) :
    toAmbient D pU pV hL hR (rightEmbedding D pU pV hL hR g) =
      D.ambientRightMap g := by
  change toAmbient D pU pV hL hR
    (HNNExtension.of (D.leftEdgeMap pU false ((rightEquiv D pV hR false).symm g))) = _
  rw [toAmbient_of]
  have h := D.ambient_edge_relation pU pV false ((rightEquiv D pV hR false).symm g)
  simp only [stableWeight, one_mul, inv_one, mul_one] at h
  have he : D.rightEdgeMap pV false ((rightEquiv D pV hR false).symm g) = g :=
    (rightEquiv D pV hR false).apply_symm_apply g
  exact h.trans (congrArg D.ambientRightMap he)

/-- The HNN-to-space map followed by the actual van Kampen map is
identity on both the base group and the stable generator. -/
theorem fromAmbient_comp_toAmbient :
    (fromAmbient D pU pV hL hR).comp (toAmbient D pU pV hL hR) =
      MonoidHom.id (Model D pU pV hL hR) := by
  apply HNNExtension.hom_ext
  · apply MonoidHom.ext
    intro g
    simp only [MonoidHom.comp_apply, toAmbient_of, fromAmbient_left,
      MonoidHom.id_apply]
  · simp only [MonoidHom.comp_apply, toAmbient_t, fromAmbient_stable,
      MonoidHom.id_apply]

/-- The reverse identity is proved by actual two-component van Kampen
uniqueness, rather than supplied as an abstract presentation property. -/
theorem toAmbient_comp_fromAmbient :
    (toAmbient D pU pV hL hR).comp (fromAmbient D pU pV hL hR) =
      MonoidHom.id (FundamentalGroup X (D.point false : X)) := by
  let k := (toAmbient D pU pV hL hR).comp (fromAmbient D pU pV hL hR)
  have hkU : k.comp D.ambientLeftMap = D.ambientLeftMap := by
    apply MonoidHom.ext
    intro g
    change toAmbient D pU pV hL hR
      (fromAmbient D pU pV hL hR (D.ambientLeftMap g)) = D.ambientLeftMap g
    rw [fromAmbient_left, toAmbient_of]
  have hkV : k.comp D.ambientRightMap = D.ambientRightMap := by
    apply MonoidHom.ext
    intro g
    change toAmbient D pU pV hL hR
      (fromAmbient D pU pV hL hR (D.ambientRightMap g)) = D.ambientRightMap g
    rw [fromAmbient_right, toAmbient_rightEmbedding]
  have hkt : k (D.stableClass pU pV) = D.stableClass pU pV := by
    change toAmbient D pU pV hL hR
      (fromAmbient D pU pV hL hR (D.stableClass pU pV)) = _
    rw [fromAmbient_stable, toAmbient_t]
  have hk := D.extensionHom_unique pU pV D.ambientLeftMap D.ambientRightMap
    (D.stableClass pU pV) (D.ambient_edge_relation pU pV) k hkU hkV hkt
  have hid := D.extensionHom_unique pU pV D.ambientLeftMap D.ambientRightMap
    (D.stableClass pU pV) (D.ambient_edge_relation pU pV)
    (MonoidHom.id (FundamentalGroup X (D.point false : X))) rfl rfl rfl
  exact hk.trans hid.symm

/-- The actual fundamental group of the whole covered space is the HNN
extension of the actual left-piece group along its actual two edge images. -/
def equivalence : Model D pU pV hL hR ≃*
    FundamentalGroup X (D.point false : X) :=
  MonoidHom.toMulEquiv (toAmbient D pU pV hL hR) (fromAmbient D pU pV hL hR)
    (fromAmbient_comp_toAmbient D pU pV hL hR)
    (toAmbient_comp_fromAmbient D pU pV hL hR)

@[simp] theorem equivalence_of (g : FundamentalGroup D.U (D.pointU false)) :
    equivalence D pU pV hL hR (HNNExtension.of g) = D.ambientLeftMap g :=
  toAmbient_of D pU pV hL hR g

@[simp] theorem equivalence_t :
    equivalence D pU pV hL hR HNNExtension.t = D.stableClass pU pV :=
  toAmbient_t D pU pV hL hR

@[simp] theorem equivalence_symm_left (g : FundamentalGroup D.U (D.pointU false)) :
    (equivalence D pU pV hL hR).symm (D.ambientLeftMap g) = HNNExtension.of g :=
  fromAmbient_left D pU pV hL hR g

@[simp] theorem equivalence_symm_stable :
    (equivalence D pU pV hL hR).symm (D.stableClass pU pV) = HNNExtension.t :=
  fromAmbient_stable D pU pV hL hR

end TopologicalHNN
end RauzyN4.AnnularTwoComponentCover
