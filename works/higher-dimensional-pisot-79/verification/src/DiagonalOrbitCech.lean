import ProductCechEquiv

/-!
# Standard Čech H¹ of a diagonal finite orbit quotient

Authors: Chunqing Liu, Chuyu Liu.

The theorem derives the diagonal-quotient computation from genuine
continuous-function norms, a proved connected-product splitting, and the
pre-existing open-cover Čech comparison theorem.
-/

set_option autoImplicit false
noncomputable section

open LiuLiuMath.CRC.Suspension Topology

namespace Pisot79.CechBridge

variable {G X Y Z : Type*} [Group G] [Fintype G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X]
  (q : OrbitQuotient G (X := X) (Y := Y))
  (d : OrbitQuotient G (X := X × X) (Y := Z))

theorem diagonal_productCombine (g : G) (u : H1 X × H1 X) :
    circleH1Pull (d.act g) (productCombine u) =
      productCombine (circleH1Pull (q.act g) u.1, circleH1Pull (q.act g) u.2) := by
  have hfst : (firstProjection : C(X × X, X)).comp (d.act g) =
      (q.act g).comp firstProjection := rfl
  have hsnd : (secondProjection : C(X × X, X)).comp (d.act g) =
      (q.act g).comp secondProjection := rfl
  simp [productCombine, hfst, hsnd]

variable [CompactSpace X] [PreconnectedSpace X] (x₀ : X)

theorem invariant_components (u : d.invariantClasses) (g : G) :
    (circleH1Pull (q.act g) (productSplit x₀ x₀ u.val).1,
      circleH1Pull (q.act g) (productSplit x₀ x₀ u.val).2) =
      productSplit x₀ x₀ u.val := by
  apply (circleH1ProductEquiv x₀ x₀).symm.injective
  change productCombine _ = productCombine _
  rw [← diagonal_productCombine q d, productCombine_split]
  exact u.property g

def invariantSplit : d.invariantClasses →ₗ[ℚ] q.invariantClasses × q.invariantClasses where
  toFun u :=
    (⟨(productSplit x₀ x₀ u.val).1,
      fun g => congrArg Prod.fst (invariant_components q d x₀ u g)⟩,
     ⟨(productSplit x₀ x₀ u.val).2,
      fun g => congrArg Prod.snd (invariant_components q d x₀ u g)⟩)
  map_add' u v := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
  map_smul' r u := by
    apply Prod.ext <;> apply Subtype.ext <;> simp

def invariantCombine : q.invariantClasses × q.invariantClasses →ₗ[ℚ] d.invariantClasses where
  toFun u := ⟨productCombine (u.1.val, u.2.val), by
    intro g
    rw [diagonal_productCombine q d]
    rw [u.1.property g, u.2.property g]⟩
  map_add' u v := by
    apply Subtype.ext
    change productCombine ((u.1.val, u.2.val) + (v.1.val, v.2.val)) =
      productCombine (u.1.val, u.2.val) + productCombine (v.1.val, v.2.val)
    exact map_add productCombine _ _
  map_smul' r u := by
    apply Subtype.ext
    change productCombine (r • (u.1.val, u.2.val)) =
      r • productCombine (u.1.val, u.2.val)
    exact map_smul productCombine _ _

theorem invariantSplit_combine (u : q.invariantClasses × q.invariantClasses) :
    invariantSplit q d x₀ (invariantCombine q d u) = u := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst (productSplit_combine x₀ x₀ (u.1.val, u.2.val))
  · exact congrArg Prod.snd (productSplit_combine x₀ x₀ (u.1.val, u.2.val))

theorem invariantCombine_split (u : d.invariantClasses) :
    invariantCombine q d (invariantSplit q d x₀ u) = u := by
  apply Subtype.ext
  exact productCombine_split x₀ x₀ u.val

def invariantProductEquiv :
    d.invariantClasses ≃ₗ[ℚ] q.invariantClasses × q.invariantClasses :=
  LinearEquiv.ofLinearMap (invariantSplit q d x₀) (invariantCombine q d)
    (LinearMap.ext (invariantSplit_combine q d x₀))
    (LinearMap.ext (invariantCombine_split q d x₀))

/-- The diagonal finite-group quotient has standard Čech H¹ equal to two
copies of the base quotient's standard Čech H¹. -/
def diagonalOrbitCechEquiv [CompactSpace Y] [T2Space Y]
    [CompactSpace Z] [T2Space Z] :
    Cech.H Z ≃ₗ[ℚ] Cech.H Y × Cech.H Y :=
  (cechEquivInvariants d).trans
    ((invariantProductEquiv q d x₀).trans
      ((cechEquivInvariants q).symm.prodCongr (cechEquivInvariants q).symm))

end Pisot79.CechBridge

#print axioms Pisot79.CechBridge.diagonalOrbitCechEquiv
