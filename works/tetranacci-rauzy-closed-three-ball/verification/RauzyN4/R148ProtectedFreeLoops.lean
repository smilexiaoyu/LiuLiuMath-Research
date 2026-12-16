import RauzyN4.R148BoundaryUniformHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.BasedCircle
import DifferentialGeometry.Topology.PiecewiseLinear.FirstHomologyCarrying
import Mathlib.Topology.LocallyConstant.Basic

/-! Free closed interval paths, their literal quotient-circle maps, and
original integer classes. The basepoint may vary. Uniform homotopies on the
same punctured original open set protect the actual homology class. -/
noncomputable section
open Set Topology CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.R148ProtectedFreeLoops
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
abbrev I := unitInterval
variable {X : Type} [TopologicalSpace X]

abbrev ClosedLoop (X : Type) [TopologicalSpace X] := {f : C(I,X) // f 0 = f 1}

def asPath (f : ClosedLoop X) : Path (f.val 0) (f.val 0) where
  toFun := f.val
  continuous_toFun := f.val.continuous
  source' := rfl
  target' := f.property.symm

def toCircle (f : ClosedLoop X) : C(loopCircle,X) := pathToCircle (asPath f)

theorem toCircle_coe (f : ClosedLoop X) (t : I) : toCircle f (t.val : loopCircle) = f.val t :=
  pathToCircle_coe (asPath f) t

theorem continuous_toCircle : Continuous (toCircle (X := X)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (unitInterval_to_loopCircle_prod_quotient (ClosedLoop X)).continuous_iff.mpr
  have hc : Continuous (fun z : ClosedLoop X × I => z.1.val z.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  apply hc.congr
  intro z
  exact (toCircle_coe z.1 z.2).symm

/-- The fixed once-around quotient-circle path, not an arbitrary generator. -/
def circleLoop : Path (0 : loopCircle) 0 where
  toFun t := (t.val : loopCircle)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := rfl
  target' := AddCircle.coe_period (1 : ℝ)

def circleClass : integralSingularHomology 1 loopCircle := integralLoopHomologyClass circleLoop

def loopClass (f : ClosedLoop X) : integralSingularHomology 1 X :=
  integralSingularHomologyMap 1 (toCircle f) circleClass

theorem loopHomology_cast {a b : X} (p : Path a a) (h : b = a) :
    integralLoopHomologyClass (p.cast h h) = integralLoopHomologyClass p := by
  subst b
  rfl

theorem loopClass_eq_pathClass (f : ClosedLoop X) :
    loopClass f = integralLoopHomologyClass (asPath f) := by
  unfold loopClass circleClass
  rw [integralLoopHomologyClass_map]
  have h0 : f.val 0 = toCircle f 0 := (pathToCircle_zero (asPath f)).symm
  have hp : (circleLoop.map (toCircle f).continuous).cast h0 h0 = asPath f := by
    ext t
    exact toCircle_coe f t
  rw [← hp, loopHomology_cast]

def ofPath {a : X} (p : Path a a) : ClosedLoop X :=
  ⟨p.toContinuousMap,p.source.trans p.target.symm⟩

theorem loopClass_ofPath {a : X} (p : Path a a) :
    loopClass (ofPath p) = integralLoopHomologyClass p := by
  rw [loopClass_eq_pathClass]
  have he : asPath (ofPath p) = p.cast p.source p.source := by ext t; rfl
  rw [he]
  exact loopHomology_cast p p.source

section Maps
variable {Y : Type} [TopologicalSpace Y]

def map (j : C(X,Y)) (f : ClosedLoop X) : ClosedLoop Y :=
  ⟨j.comp f.val,congrArg j f.property⟩

theorem toCircle_map (j : C(X,Y)) (f : ClosedLoop X) :
    toCircle (map j f) = j.comp (toCircle f) := by
  ext z
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  rw [toCircle_coe,ContinuousMap.comp_apply,toCircle_coe]
  rfl

theorem continuous_map (j : C(X,Y)) : Continuous (map j) :=
  (j.continuous_postcomp.comp continuous_subtype_val).subtype_mk _

theorem loopClass_map (j : C(X,Y)) (f : ClosedLoop X) :
    loopClass (map j f) = integralSingularHomologyMap 1 j (loopClass f) := by
  rw [loopClass,toCircle_map,integralSingularHomologyMap_comp]
  rfl
end Maps

/-- Restriction of a compact carrier to a prescribed actual open target. -/
def carrierInclusion {K O : Set BoundarySpace} (hKO : K ⊆ O) : C(K,O) :=
  ⟨Set.inclusion hKO,continuous_inclusion hKO⟩

/-- Class measured in the original OPEN target, not in a nerve or in K itself. -/
def realizedClass {K O : Set BoundarySpace} (hKO : K ⊆ O) (f : ClosedLoop K) :
    integralSingularHomology 1 O := loopClass (map (carrierInclusion hKO) f)

theorem realizedClass_isLocallyConstant {K O : Set BoundarySpace}
    (hO : IsOpen O) (hKO : K ⊆ O) : IsLocallyConstant (realizedClass hKO) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro f
  let j := carrierInclusion hKO
  let g := toCircle (map j f)
  obtain ⟨A,hA,hg,hhom⟩ :=
    R148BoundaryUniformHomotopy.exists_map_neighborhood_homotopy O hO g
  let Bmap : ClosedLoop K → C(loopCircle,BoundarySpace) := fun l =>
    (⟨Subtype.val,continuous_subtype_val⟩ : C(O,BoundarySpace)).comp (toCircle (map j l))
  have hBmap : Continuous Bmap :=
    ContinuousMap.continuous_postcomp _ |>.comp (continuous_toCircle.comp (continuous_map j))
  refine ⟨Bmap ⁻¹' A,hA.preimage hBmap,hg,?_⟩
  intro l hl
  obtain ⟨hlO,hh⟩ := hhom (Bmap l) hl
  have he : (⟨fun t => ⟨Bmap l t,hlO t⟩,(Bmap l).continuous.subtype_mk _⟩ : C(loopCircle,O)) =
      toCircle (map j l) := by ext t; rfl
  rw [he] at hh
  exact (congrArg (fun v => v circleClass) (integralSingularHomologyMap_homotopic 1 hh)).symm

/-- Every fiber, including the nonzero locus, is closed in the genuine loop
mapping space. This closes the uniform-limit loss-of-winding loophole. -/
theorem realizedClass_nonzero_isClosed {K O : Set BoundarySpace}
    (hO : IsOpen O) (hKO : K ⊆ O) :
    IsClosed {f : ClosedLoop K | realizedClass hKO f ≠ 0} := by
  exact ((realizedClass_isLocallyConstant hO hKO).isClopen_fiber 0).isOpen.isClosed_compl

end RauzyN4.R148ProtectedFreeLoops
