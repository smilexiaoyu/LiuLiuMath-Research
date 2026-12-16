import RauzyN4.R148QZRelativeCapChains
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
The actual relative cap pairing on homology, with Q/Z cochains and output.

Both representative-independence statements are proved from the frozen
relative chain-level signed boundary identity.  The left cohomology object
retains its original End(Q/Z)-module construction; only the pairing's scalar
linearity is stated over the integers.  No replacement cohomology theory or
duality hypothesis is introduced.
-/

noncomputable section
open CategoryTheory
open DifferentialGeometry.Topology
open RauzyN4.R148QZRelativeCohomology RauzyN4.R148QZRelativeCapChains

namespace RauzyN4.R148QZRelativeCapHomology

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X]

private local instance capIntegerComm (M : Type*) [AddCommGroup M] [h : Module ℤ M] :
    @SMulCommClass ℤ ℤ M h.toSMul h.toSMul :=
  @smulCommClass_self ℤ M inferInstance h.toMulAction

private local instance capIntegerLinearModule (M N : Type*)
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N] :
    Module ℤ (M →ₗ[ℤ] N) := LinearMap.module

private local instance relativeCycle_module (A : Set X) (n : ℕ) :
    Module ℤ (LinearMap.ker ((integralRelativeChains A).sc n).g.hom) :=
  (LinearMap.ker ((integralRelativeChains A).sc n).g.hom).module

private local instance qzCycle_module (n : ℕ) :
    Module ℤ (LinearMap.ker ((R148QZReducedH0.chains.obj (TopCat.of X)).sc n).g.hom) :=
  (LinearMap.ker ((R148QZReducedH0.chains.obj (TopCat.of X)).sc n).g.hom).module

/-- Preserve whichever integer actions the actual source and target store. -/
private def intLinearOfAddHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' z x := by
    simpa only [Int.cast_id, RingHom.id_apply] using! map_intCast_smul f ℤ ℤ z x

abbrev qzRelativeCocycles (A : Set X) (k : ℕ) :=
  LinearMap.ker ((qzRelativeCochains (TopCat.of X) A).sc k).g.hom

private def qzCocycleInclusion (A : Set X) (k : ℕ) :
    qzRelativeCocycles A k →ₗ[ℤ] (qzRelativeCochains (TopCat.of X) A).X k :=
  intLinearOfAddHom (LinearMap.ker
    ((qzRelativeCochains (TopCat.of X) A).sc k).g.hom).subtype.toAddMonoidHom

private theorem cap_cocycle_closed (A : Set X) (k : ℕ) (φ : qzRelativeCocycles A k) :
    (qzRelativeCochains (TopCat.of X) A).d k (k + 1) φ.val = 0 := by
  have h := φ.property
  change (qzRelativeCochains (TopCat.of X) A).d k
    ((ComplexShape.up ℕ).next k) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem relative_cap_cycle (A : Set X) (k m : ℕ)
    (φ : qzRelativeCocycles A k)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    qzRelativeCapProductToAbsolute A k m φ.val c.val ∈
      LinearMap.ker ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m).g.hom := by
  change (R148QZReducedH0.chains.obj (TopCat.of X)).d m ((ComplexShape.down ℕ).next m)
    (qzRelativeCapProductToAbsolute A k m φ.val c.val) = 0
  cases m with
  | zero =>
    rw [ChainComplex.next_nat_zero,
      (R148QZReducedH0.chains.obj (TopCat.of X)).shape 0 0 (by simp)]
    rfl
  | succ m =>
    rw [ChainComplex.next_nat_succ]
    apply qzRelativeCapProductToAbsolute_boundary_eq_zero A k m φ.val (cap_cocycle_closed A k φ)
    have hc := c.property
    change (integralRelativeChains A).d (k + m + 1)
      ((ComplexShape.down ℕ).next (k + m + 1)) c.val = 0 at hc
    rwa [ChainComplex.next_nat_succ] at hc

/-- The actual bilinear map of concrete cycles. -/
def qzRelativeCapToAbsoluteCycleMap (A : Set X) (k m : ℕ) :
    qzRelativeCocycles A k →ₗ[ℤ]
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom →ₗ[ℤ]
        LinearMap.ker ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m).g.hom := by
  let badd : (qzRelativeCochains (TopCat.of X) A).X k →+
      ((integralRelativeChains A).X (k + m) →ₗ[ℤ]
        (R148QZReducedH0.chains.obj (TopCat.of X)).X m) :=
    { toFun := fun φ => qzRelativeCapProductToAbsolute A k m φ
      map_zero' := (qzRelativeCapProductToAbsolute A k m).toAddMonoidHom.map_zero
      map_add' := (qzRelativeCapProductToAbsolute A k m).toAddMonoidHom.map_add }
  let β := intLinearOfAddHom badd
  exact (β.compl₁₂
    (qzCocycleInclusion A k)
    (LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom).subtype).codRestrict₂
      (LinearMap.ker ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m).g.hom).subtype
      Subtype.val_injective (fun φ c => ⟨⟨_, relative_cap_cycle A k m φ c⟩, rfl⟩)

theorem qzRelativeCapToAbsoluteCycleMap_apply (A : Set X) (k m : ℕ)
    (φ : qzRelativeCocycles A k)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    (qzRelativeCapToAbsoluteCycleMap A k m φ c).val =
      qzRelativeCapProductToAbsolute A k m φ.val c.val := by
  unfold qzRelativeCapToAbsoluteCycleMap
  exact LinearMap.codRestrict₂_apply (R := ℤ) _
    (LinearMap.ker ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m).g.hom).subtype _ _ φ c

private def relativeCapCycleClasses (A : Set X) (k m : ℕ) :
    qzRelativeCocycles A k →ₗ[ℤ]
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom →ₗ[ℤ]
        R148QZReducedH0.homology (TopCat.of X) m :=
  (qzRelativeCapToAbsoluteCycleMap A k m).compr₂ₛₗ
    (moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m))

private theorem chain_homology_class_eq_zero_iff
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : LinearMap.ker (K.sc n).g.hom) :
    moduleHomologyClass (K.sc n) c = 0 ↔ ∃ b : K.X (n + 1), K.d (n + 1) n b = c.val := by
  have h := moduleHomologyClass_eq_zero_iff (K.sc n) c
  change (_ ↔ ∃ b : K.X ((ComplexShape.down ℕ).prev n),
    K.d ((ComplexShape.down ℕ).prev n) n b = c.val) at h
  exact h.trans (congrArg (fun i => ∃ b : K.X i, K.d i n b = c.val)
    (ChainComplex.prev ℕ n)).to_iff

/-- The bounding chain for changing the integral cycle representative. -/
theorem qzRelativeCap_boundary_is_boundary (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (hφ : (qzRelativeCochains (TopCat.of X) A).d k (k + 1) φ = 0)
    (c : (integralRelativeChains A).X (k + m + 1)) :
    ∃ b : (R148QZReducedH0.chains.obj (TopCat.of X)).X (m + 1),
      (R148QZReducedH0.chains.obj (TopCat.of X)).d (m + 1) m b =
        qzRelativeCapProductToAbsolute A k m φ
          ((integralRelativeChains A).d (k + m + 1) (k + m) c) := by
  refine ⟨(-1 : ℤ) ^ k • qzRelativeCapProductToAbsolute A k (m + 1) φ c, ?_⟩
  rw [map_zsmul, qzRelativeCapProductToAbsolute_boundary, hφ, map_zero,
    LinearMap.zero_apply, zero_add]

/-- The bounding chain for changing the Q/Z cocycle representative. -/
theorem qzRelativeCap_coboundary_is_boundary (A : Set X) (k m : ℕ)
    (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (c : (integralRelativeChains A).X (k + m + 1))
    (hc : (integralRelativeChains A).d (k + m + 1) (k + m) c = 0) :
    ∃ b : (R148QZReducedH0.chains.obj (TopCat.of X)).X (m + 1),
      (R148QZReducedH0.chains.obj (TopCat.of X)).d (m + 1) m b =
        qzRelativeCapProductToAbsolute A (k + 1) m
          ((qzRelativeCochains (TopCat.of X) A).d k (k + 1) φ)
          (((integralRelativeChains A).XIsoOfEq
            (show k + m + 1 = (k + 1) + m by omega)).hom c) := by
  have h := qzRelativeCapProductToAbsolute_boundary A k m φ c
  rw [hc, map_zero] at h
  refine ⟨-((-1 : ℤ) ^ k • qzRelativeCapProductToAbsolute A k (m + 1) φ c), ?_⟩
  rw [map_neg, map_zsmul]
  exact (eq_neg_iff_add_eq_zero.mpr h.symm).symm

private theorem relativeCapCycleClasses_boundary_right (A : Set X) (k m : ℕ)
    (b : ((integralRelativeChains A).sc (k + m)).X₁) :
    (relativeCapCycleClasses A k m).flip
      (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b) = 0 := by
  ext φ
  change moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m)
    (qzRelativeCapToAbsoluteCycleMap A k m φ
      (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b)) = 0
  apply (chain_homology_class_eq_zero_iff (R148QZReducedH0.chains.obj (TopCat.of X)) m _).2
  rw [qzRelativeCapToAbsoluteCycleMap_apply]
  let b' := ((integralRelativeChains A).xPrevIso (i := k + m + 1) (j := k + m) rfl).hom b
  have hb : (integralRelativeChains A).d (k + m + 1) (k + m) b' =
      (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b).val := by
    change _ = (integralRelativeChains A).dTo (k + m) b
    rw [(integralRelativeChains A).dTo_eq (i := k + m + 1) rfl]
    rfl
  obtain ⟨a, ha⟩ := qzRelativeCap_boundary_is_boundary A k m φ.val
    (cap_cocycle_closed A k φ) b'
  exact ⟨a, ha.trans (congrArg (qzRelativeCapProductToAbsolute A k m φ.val) hb)⟩

private theorem relativeCapCycleClasses_boundary_left (A : Set X) (k m : ℕ)
    (ψ : ((qzRelativeCochains (TopCat.of X) A).sc k).X₁) :
    relativeCapCycleClasses A k m
      (((qzRelativeCochains (TopCat.of X) A).sc k).moduleCatToCycles ψ) = 0 := by
  cases k with
  | zero =>
    have hzero : ((qzRelativeCochains (TopCat.of X) A).sc 0).moduleCatToCycles ψ = 0 := by
      apply Subtype.ext
      change (qzRelativeCochains (TopCat.of X) A).dTo 0 ψ = 0
      rw [(qzRelativeCochains (TopCat.of X) A).dTo_eq_zero (by
        rw [CochainComplex.prev_nat_zero]
        simp)]
      rfl
    rw [hzero, map_zero]
  | succ k =>
    ext c
    change moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m)
      (qzRelativeCapToAbsoluteCycleMap A (k + 1) m
        (((qzRelativeCochains (TopCat.of X) A).sc (k + 1)).moduleCatToCycles ψ) c) = 0
    apply (chain_homology_class_eq_zero_iff (R148QZReducedH0.chains.obj (TopCat.of X)) m _).2
    rw [qzRelativeCapToAbsoluteCycleMap_apply]
    let ψ' := ((qzRelativeCochains (TopCat.of X) A).xPrevIso (i := k) (j := k + 1) rfl).hom ψ
    have hψ : (qzRelativeCochains (TopCat.of X) A).d k (k + 1) ψ' =
        (((qzRelativeCochains (TopCat.of X) A).sc (k + 1)).moduleCatToCycles ψ).val := by
      change (qzRelativeCochains (TopCat.of X) A).d k (k + 1) ψ' =
        (qzRelativeCochains (TopCat.of X) A).dTo (k + 1) ψ
      rw [(qzRelativeCochains (TopCat.of X) A).dTo_eq (i := k) rfl]
      rfl
    let h : k + m + 1 = (k + 1) + m := by omega
    let ι := (integralRelativeChains A).XIsoOfEq h
    let c' := ι.inv c.val
    have hn : (ComplexShape.down ℕ).next ((k + 1) + m) = k + m := by
      rw [← h, ChainComplex.next_nat_succ]
    have hc := c.property
    change (integralRelativeChains A).d ((k + 1) + m)
      ((ComplexShape.down ℕ).next ((k + 1) + m)) c.val = 0 at hc
    rw [hn] at hc
    have hc' : (integralRelativeChains A).d (k + m + 1) (k + m) c' = 0 := by
      have heq := congrArg (fun f : (integralRelativeChains A).X ((k + 1) + m) ⟶
        (integralRelativeChains A).X (k + m) => f c.val)
        ((integralRelativeChains A).XIsoOfEq_inv_comp_d h (k + m))
      exact heq.trans hc
    have hback : ι.hom c' = c.val := by
      change (ι.inv ≫ ι.hom) c.val = c.val
      rw [Iso.inv_hom_id]
      rfl
    obtain ⟨b, hb⟩ := qzRelativeCap_coboundary_is_boundary A k m ψ' c' hc'
    refine ⟨b, hb.trans ?_⟩
    change qzRelativeCapProductToAbsolute A (k + 1) m
      ((qzRelativeCochains (TopCat.of X) A).d k (k + 1) ψ') (ι.hom c') = _
    rw [hback, hψ]

/-- This is the actual End(Q/Z)-cohomology class map, viewed as integer-linear. -/
private def qzCohomologyClassInt (A : Set X) (k : ℕ) :
    qzRelativeCocycles A k →ₗ[ℤ] qzRelativeCohomology (TopCat.of X) A k :=
  intLinearOfAddHom (moduleHomologyClass
    ((qzRelativeCochains (TopCat.of X) A).sc k)).toAddMonoidHom

private theorem capClasses_left_kernel (A : Set X) (k m : ℕ) :
    LinearMap.ker (qzCohomologyClassInt A k) ≤ (relativeCapCycleClasses A k m).ker := by
  intro φ hφ
  obtain ⟨ψ, hψ⟩ := (moduleHomologyClass_eq_zero_iff
    ((qzRelativeCochains (TopCat.of X) A).sc k) φ).mp
      (show moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) φ = 0 from hφ)
  have heq : ((qzRelativeCochains (TopCat.of X) A).sc k).moduleCatToCycles ψ = φ :=
    Subtype.ext hψ
  rw [← heq]
  exact relativeCapCycleClasses_boundary_left A k m ψ

private theorem capClasses_right_kernel (A : Set X) (k m : ℕ) :
    LinearMap.ker (moduleHomologyClass ((integralRelativeChains A).sc (k + m))) ≤
      (relativeCapCycleClasses A k m).flip.ker := by
  intro c hc
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_zero_iff
    ((integralRelativeChains A).sc (k + m)) c).mp hc
  have heq : ((integralRelativeChains A).sc (k + m)).moduleCatToCycles b = c :=
    Subtype.ext hb
  rw [← heq]
  exact relativeCapCycleClasses_boundary_right A k m b

private local instance capQuotientModule (M : Type*) [AddCommGroup M]
    [Module ℤ M] (S : Submodule ℤ M) : Module ℤ (M ⧸ S) :=
  Submodule.Quotient.module S

/-- Descend through two actual surjective class maps.  Using their integer
kernels avoids replacing the End(Q/Z) cohomology quotient by a new object. -/
private def descendBilinear
    {L L' R R' P : Type*}
    [AddCommGroup L] [AddCommGroup L'] [AddCommGroup R] [AddCommGroup R'] [AddCommGroup P]
    [Module ℤ L] [Module ℤ L'] [Module ℤ R] [Module ℤ R'] [Module ℤ P]
    (p : L →ₗ[ℤ] L') (hp : Function.Surjective p)
    (q : R →ₗ[ℤ] R') (hq : Function.Surjective q)
    (β : L →ₗ[ℤ] R →ₗ[ℤ] P) (hL : p.ker ≤ β.ker) (hR : q.ker ≤ β.flip.ker) :
    L' →ₗ[ℤ] R' →ₗ[ℤ] P :=
  (((β.liftQ₂ p.ker q.ker hL hR).compl₂
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap).comp
      (p.quotKerEquivOfSurjective hp).symm.toLinearMap)

private theorem descendBilinear_apply
    {L L' R R' P : Type*}
    [AddCommGroup L] [AddCommGroup L'] [AddCommGroup R] [AddCommGroup R'] [AddCommGroup P]
    [Module ℤ L] [Module ℤ L'] [Module ℤ R] [Module ℤ R'] [Module ℤ P]
    (p : L →ₗ[ℤ] L') (hp : Function.Surjective p)
    (q : R →ₗ[ℤ] R') (hq : Function.Surjective q)
    (β : L →ₗ[ℤ] R →ₗ[ℤ] P) (hL : p.ker ≤ β.ker) (hR : q.ker ≤ β.flip.ker)
    (x : L) (y : R) :
    descendBilinear p hp q hq β hL hR (p x) (q y) = β x y :=
  congrArg₂ (fun a b => β.liftQ₂ p.ker q.ker hL hR a b)
    (LinearMap.quotKerEquivOfSurjective_symm_apply p hp x)
    (LinearMap.quotKerEquivOfSurjective_symm_apply q hq y)

/-- Actual relative Q/Z cohomology caps actual relative integer homology
to actual absolute Q/Z homology.  No Poincare bijectivity is claimed. -/
def qzRelativeCohomologyCapToAbsolute (A : Set X) (k m : ℕ) :
    qzRelativeCohomology (TopCat.of X) A k →ₗ[ℤ]
      integralRelativeHomology (k + m) A →ₗ[ℤ]
        R148QZReducedH0.homology (TopCat.of X) m :=
  descendBilinear (qzCohomologyClassInt A k)
    (moduleHomologyClass_surjective ((qzRelativeCochains (TopCat.of X) A).sc k))
    (moduleHomologyClass ((integralRelativeChains A).sc (k + m)))
    (moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + m)))
    (relativeCapCycleClasses A k m) (capClasses_left_kernel A k m) (capClasses_right_kernel A k m)

/-- The pairing evaluates to the class of the original cap of the two representatives. -/
theorem qzRelativeCohomologyCapToAbsolute_class (A : Set X) (k m : ℕ)
    (φ : qzRelativeCocycles A k)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    qzRelativeCohomologyCapToAbsolute A k m
        (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) φ)
        (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) c) =
      moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m)
        (qzRelativeCapToAbsoluteCycleMap A k m φ c) :=
  descendBilinear_apply (qzCohomologyClassInt A k)
    (moduleHomologyClass_surjective ((qzRelativeCochains (TopCat.of X) A).sc k))
    (moduleHomologyClass ((integralRelativeChains A).sc (k + m)))
    (moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + m)))
    (relativeCapCycleClasses A k m) (capClasses_left_kernel A k m) (capClasses_right_kernel A k m) φ c

/-- Explicit independence of both concrete representatives in the original
cohomology and homology objects. -/
theorem qzRelativeCapToAbsoluteCycleMap_class_congr (A : Set X) (k m : ℕ)
    (φ ψ : qzRelativeCocycles A k)
    (c d : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom)
    (hφ : moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) φ =
      moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) ψ)
    (hc : moduleHomologyClass ((integralRelativeChains A).sc (k + m)) c =
      moduleHomologyClass ((integralRelativeChains A).sc (k + m)) d) :
    moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m)
        (qzRelativeCapToAbsoluteCycleMap A k m φ c) =
      moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m)
        (qzRelativeCapToAbsoluteCycleMap A k m ψ d) := by
  rw [← qzRelativeCohomologyCapToAbsolute_class, ← qzRelativeCohomologyCapToAbsolute_class, hφ, hc]

variable {Y : Type} [TopologicalSpace Y]

/-- The homology pairing satisfies the original actual pair-map square. -/
theorem qzRelativeCohomologyCapToAbsolute_natural (k m : ℕ)
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (φ : qzRelativeCohomology (TopCat.of Y) B k) (c : integralRelativeHomology (k + m) A) :
    R148QZReducedH0.homologyMap (TopCat.ofHom f) m
        (qzRelativeCohomologyCapToAbsolute A k m
          (qzRelativeCohomologyMap (TopCat.ofHom f) hf k φ) c) =
      qzRelativeCohomologyCapToAbsolute B k m φ (integralRelativeHomologyMap (k + m) f hf c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective
    ((qzRelativeCochains (TopCat.of Y) B).sc k) φ
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + m)) c
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} Scalars) (ComplexShape.up ℕ) k).map
    (qzRelativeCochainMap (TopCat.ofHom f) hf)
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)
    (k + m)).map (integralRelativeChainMap f hf)
  let R := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) m).map
    (R148QZReducedH0.chains.map (TopCat.ofHom f))
  have hφ : qzRelativeCohomologyMap (TopCat.ofHom f) hf k
      (moduleHomologyClass ((qzRelativeCochains (TopCat.of Y) B).sc k) φ) =
      moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) (moduleCycleMap P φ) :=
    moduleHomologyClass_map P φ
  have hc : integralRelativeHomologyMap (k + m) f hf
      (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) c) =
      moduleHomologyClass ((integralRelativeChains B).sc (k + m)) (moduleCycleMap Q c) :=
    moduleHomologyClass_map Q c
  rw [hφ, hc]
  erw [qzRelativeCohomologyCapToAbsolute_class, qzRelativeCohomologyCapToAbsolute_class]
  have hout := moduleHomologyClass_map R
    (qzRelativeCapToAbsoluteCycleMap A k m (moduleCycleMap P φ) c)
  change R148QZReducedH0.homologyMap (TopCat.ofHom f) m _ = _ at hout
  erw [hout]
  congr 1
  apply Subtype.ext
  change (R148QZReducedH0.chains.map (TopCat.ofHom f)).f m
    (qzRelativeCapToAbsoluteCycleMap A k m (moduleCycleMap P φ) c).val = _
  rw [qzRelativeCapToAbsoluteCycleMap_apply, qzRelativeCapToAbsoluteCycleMap_apply]
  change (R148QZReducedH0.chains.map (TopCat.ofHom f)).f m
    (qzRelativeCapProductToAbsolute A k m ((qzRelativeCochainMap (TopCat.ofHom f) hf).f k φ.val) c.val) =
      qzRelativeCapProductToAbsolute B k m φ.val ((integralRelativeChainMap f hf).f (k + m) c.val)
  exact LinearMap.congr_fun (qzRelativeCapProductToAbsolute_natural k m f hf φ.val) c.val

/-- The previously established isomorphism of actual relative chain quotients
induces this isomorphism of their original homology objects. -/
def vendorIntegerRelativeHomologyIso (A : Set X) (n : ℕ) :
    integralRelativeHomology n A ≅ IntegerHomology.relativeHomology (TopCat.of X) A n :=
  HomologicalComplex.homologyMapIso (vendorIntegerRelativeChainsIso A) n

theorem vendorIntegerRelativeHomologyIso_natural (n : ℕ)
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    HomologicalComplex.homologyMap (integralRelativeChainMap f hf) n ≫
        (vendorIntegerRelativeHomologyIso B n).hom =
      (vendorIntegerRelativeHomologyIso A n).hom ≫
        IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hf n := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (vendorIntegerRelativeChainsIso_natural f hf)
  change HomologicalComplex.homologyMap (integralRelativeChainMap f hf) n ≫
      HomologicalComplex.homologyMap (vendorIntegerRelativeChainsIso B).hom n =
    HomologicalComplex.homologyMap (vendorIntegerRelativeChainsIso A).hom n ≫
      HomologicalComplex.homologyMap
        (IntegerHomology.relativeChainsMap (TopCat.ofHom f) hf) n
  simpa only [HomologicalComplex.homologyMap_comp] using h

theorem vendorIntegerRelativeHomologyIso_inv_natural (n : ℕ)
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    (vendorIntegerRelativeHomologyIso A n).inv ≫
        HomologicalComplex.homologyMap (integralRelativeChainMap f hf) n =
      IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hf n ≫
        (vendorIntegerRelativeHomologyIso B n).inv := by
  calc
    _ = (vendorIntegerRelativeHomologyIso A n).inv ≫
        (HomologicalComplex.homologyMap (integralRelativeChainMap f hf) n ≫
          (vendorIntegerRelativeHomologyIso B n).hom) ≫
            (vendorIntegerRelativeHomologyIso B n).inv := by simp
    _ = (vendorIntegerRelativeHomologyIso A n).inv ≫
        ((vendorIntegerRelativeHomologyIso A n).hom ≫
          IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hf n) ≫
            (vendorIntegerRelativeHomologyIso B n).inv := by
      rw [vendorIntegerRelativeHomologyIso_natural]
    _ = _ := by simp

/-- The public pairing with the accepted `IntegerHomology` orientation input.
Both other entries are the original relative Q/Z cohomology and absolute
Q/Z singular homology objects. -/
def qzActualRelativeCohomologyCapToAbsolute (A : Set X) (k m : ℕ) :
    qzRelativeCohomology (TopCat.of X) A k →ₗ[ℤ]
      IntegerHomology.relativeHomology (TopCat.of X) A (k + m) →ₗ[ℤ]
        R148QZReducedH0.homology (TopCat.of X) m :=
  (qzRelativeCohomologyCapToAbsolute A k m).compl₂
    (vendorIntegerRelativeHomologyIso A (k + m)).inv.hom

theorem qzActualRelativeCohomologyCapToAbsolute_apply (A : Set X) (k m : ℕ)
    (φ : qzRelativeCohomology (TopCat.of X) A k)
    (c : IntegerHomology.relativeHomology (TopCat.of X) A (k + m)) :
    qzActualRelativeCohomologyCapToAbsolute A k m φ c =
      qzRelativeCohomologyCapToAbsolute A k m φ
        ((vendorIntegerRelativeHomologyIso A (k + m)).inv c) := rfl

/-- Concrete evaluation on the actual integer cycle, transported by the
inverse of the already natural isomorphism of chain quotients. -/
theorem qzActualRelativeCohomologyCapToAbsolute_class (A : Set X) (k m : ℕ)
    (φ : qzRelativeCocycles A k)
    (c : LinearMap.ker
      ((IntegerHomology.relativeChains (TopCat.of X) A).sc (k + m)).g.hom) :
    qzActualRelativeCohomologyCapToAbsolute A k m
        (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) φ)
        (moduleHomologyClass
          ((IntegerHomology.relativeChains (TopCat.of X) A).sc (k + m)) c) =
      moduleHomologyClass ((R148QZReducedH0.chains.obj (TopCat.of X)).sc m)
        (qzRelativeCapToAbsoluteCycleMap A k m φ
          (moduleCycleMap
            ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
              (ComplexShape.down ℕ) (k + m)).map (vendorIntegerRelativeChainsIso A).inv) c)) := by
  rw [qzActualRelativeCohomologyCapToAbsolute_apply]
  have hc := moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) (k + m)).map (vendorIntegerRelativeChainsIso A).inv) c
  change (vendorIntegerRelativeHomologyIso A (k + m)).inv
    (moduleHomologyClass
      ((IntegerHomology.relativeChains (TopCat.of X) A).sc (k + m)) c) = _ at hc
  rw [hc, qzRelativeCohomologyCapToAbsolute_class]

/-- Naturality uses the original maps of all three accepted homology theories. -/
theorem qzActualRelativeCohomologyCapToAbsolute_natural (k m : ℕ)
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (φ : qzRelativeCohomology (TopCat.of Y) B k)
    (c : IntegerHomology.relativeHomology (TopCat.of X) A (k + m)) :
    R148QZReducedH0.homologyMap (TopCat.ofHom f) m
        (qzActualRelativeCohomologyCapToAbsolute A k m
          (qzRelativeCohomologyMap (TopCat.ofHom f) hf k φ) c) =
      qzActualRelativeCohomologyCapToAbsolute B k m φ
        (IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hf (k + m) c) := by
  rw [qzActualRelativeCohomologyCapToAbsolute_apply,
    qzActualRelativeCohomologyCapToAbsolute_apply,
    qzRelativeCohomologyCapToAbsolute_natural]
  apply congrArg (qzRelativeCohomologyCapToAbsolute B k m φ)
  exact congrArg (fun g : IntegerHomology.relativeHomology (TopCat.of X) A (k + m) ⟶
    integralRelativeHomology (k + m) B => g c)
    (vendorIntegerRelativeHomologyIso_inv_natural (k + m) f hf)

end RauzyN4.R148QZRelativeCapHomology
