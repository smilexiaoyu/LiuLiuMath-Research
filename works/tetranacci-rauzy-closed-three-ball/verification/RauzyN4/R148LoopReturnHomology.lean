import RauzyN4.R148LoopReturnOperations
import Mathlib.Topology.Subpath
import DifferentialGeometry.Topology.Homology.PathHomotopy

/-! Literal integral homology splitting for the two non-rescaled return
operations. At least one child retains a nonzero ORIGINAL realized class.
This is not inferred from equality of loop images or from an abstract graph. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148LoopReturnHomology
open R148ProtectedFreeLoops R148LoopReturnOperations
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {X : Type} [MetricSpace X]

abbrev ChainQuotient (X : Type) [TopologicalSpace X] :=
  (integralSingularChains X).X 1 ⧸ LinearMap.range ((integralSingularChains X).d 2 1).hom

def pathQ {a b : X} (p : Path a b) : ChainQuotient X :=
  Submodule.Quotient.mk (integralPathChain p)

theorem pathQ_cast {a b c d : X} (p : Path a b) (ha : c = a) (hb : d = b) :
    pathQ (p.cast ha hb) = pathQ p := by
  subst c; subst d; rfl

theorem pathQ_congr {a b c d : X} (p : Path a b) (q : Path c d)
    (h : ∀ t : I, p t = q t) : pathQ p = pathQ q := by
  have ha : a = c := p.source.symm.trans ((h 0).trans q.source)
  have hb : b = d := p.target.symm.trans ((h 1).trans q.target)
  subst c; subst d
  exact congrArg pathQ (Path.ext (funext h))

theorem pathQ_homotopic {a b : X} {p q : Path a b} (h : Path.Homotopic p q) :
    pathQ p = pathQ q :=
  (Submodule.Quotient.eq _).mpr (integralPathChain_sub_mem_range_of_homotopic h)

theorem pathQ_trans {a b c : X} (p : Path a b) (q : Path b c) :
    pathQ (p.trans q) = pathQ p + pathQ q := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨-integralSimplexChain 2 (pathConcatenationSimplex p q),?_⟩
  rw [map_neg,pathConcatenationSimplex_boundary]
  abel

theorem pathQ_refl (a : X) : pathQ (Path.refl a) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨integralSimplexChain 2 (pathConcatenationSimplex (Path.refl a) (Path.refl a)),?_⟩
  rw [pathConcatenationSimplex_boundary,Path.refl_trans_refl,sub_self,zero_add]

theorem subpath_split {a b : X} (p : Path a b) (s t u : I) :
    pathQ (p.subpath s u) = pathQ (p.subpath s t) + pathQ (p.subpath t u) :=
  (pathQ_homotopic ⟨Path.Homotopy.subpathTransSubpath p s t u⟩).symm.trans
    (pathQ_trans _ _)

theorem whole_split {a b : X} (p : Path a b) (s t : I) :
    pathQ p = pathQ (p.subpath 0 s) + pathQ (p.subpath s t) + pathQ (p.subpath t 1) := by
  have hp : pathQ p = pathQ (p.subpath 0 1) := by
    rw [Path.subpath_zero_one,pathQ_cast]
  rw [hp,subpath_split p 0 s 1,subpath_split p s t 1,add_assoc]

theorem subpathQ_congr (f g : ClosedLoop X) (a b : I) (hab : a ≤ b)
    (h : EqOn f.val g.val (Icc a b)) :
    pathQ ((asPath f).subpath a b) = pathQ ((asPath g).subpath a b) := by
  apply pathQ_congr
  intro t
  change f.val (Icc.convexComb a b t) = g.val (Icc.convexComb a b t)
  apply h
  have ht : Icc.convexComb a b t ∈ uIcc a b :=
    (Path.range_subpathAux a b).subset ⟨t,rfl⟩
  simpa only [uIcc_of_le hab] using ht

theorem subpathQ_constant (f : ClosedLoop X) (a b : I) (hab : a ≤ b)
    (x : X) (h : ∀ t ∈ Icc a b, f.val t = x) :
    pathQ ((asPath f).subpath a b) = 0 := by
  refine (pathQ_congr ((asPath f).subpath a b) (Path.refl x) ?_).trans (pathQ_refl x)
  intro t
  apply h
  have ht : Icc.convexComb a b t ∈ uIcc a b :=
    (Path.range_subpathAux a b).subset ⟨t,rfl⟩
  simpa only [uIcc_of_le hab] using ht

/-- The basepoint of keep is allowed to change; chain quotients correctly
compare the unbased cycles without any invented path-lifting assumption. -/
theorem return_chain_split (f : ClosedLoop X) (a b : I)
    (hab : a ≤ b) (he : f.val a = f.val b) :
    pathQ (asPath f) = pathQ (asPath (keep f a b hab he)) + pathQ (asPath (erase f a b hab he)) := by
  have hk0 := subpathQ_constant (keep f a b hab he) 0 a a.property.1 (f.val a)
    (fun t ht => keep_before f.val hab ht.2)
  have hk1 := subpathQ_constant (keep f a b hab he) b 1 b.property.2 (f.val b)
    (fun t ht => keep_after f.val ht.1)
  have hkm := subpathQ_congr (keep f a b hab he) f a b hab
    (fun t ht => keep_middle f.val ht)
  have hd0 := subpathQ_congr (erase f a b hab he) f 0 a a.property.1
    (fun t ht => erase_before f.val hab he ht.2)
  have hd1 := subpathQ_congr (erase f a b hab he) f b 1 b.property.2
    (fun t ht => erase_after f.val hab he ht.1)
  have hdm := subpathQ_constant (erase f a b hab he) a b hab (f.val a)
    (fun t ht => erase_middle f.val hab he ht)
  rw [whole_split (asPath f) a b,
    whole_split (asPath (keep f a b hab he)) a b,
    whole_split (asPath (erase f a b hab he)) a b,
    hk0,hk1,hkm,hd0,hd1,hdm]
  abel

theorem loopClass_eq_add_of_pathQ (f g h : ClosedLoop X)
    (he : pathQ (asPath f) = pathQ (asPath g) + pathQ (asPath h)) :
    loopClass f = loopClass g + loopClass h := by
  rw [loopClass_eq_pathClass,loopClass_eq_pathClass,loopClass_eq_pathClass]
  apply (integralSingularHomologyCycleEquiv 0 X).injective
  simp only [integralLoopHomologyClass,map_add,AddEquiv.apply_symm_apply]
  rw [← Submodule.Quotient.mk_add]
  apply (Submodule.Quotient.eq _).mpr
  change Submodule.Quotient.mk (integralPathChain (asPath f)) =
    Submodule.Quotient.mk (integralPathChain (asPath g)) +
    Submodule.Quotient.mk (integralPathChain (asPath h)) at he
  rw [← Submodule.Quotient.mk_add] at he
  obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp he
  exact ⟨b,Subtype.ext hb⟩

theorem loopClass_return_split (f : ClosedLoop X) (a b : I)
    (hab : a ≤ b) (he : f.val a = f.val b) :
    loopClass f = loopClass (keep f a b hab he) + loopClass (erase f a b hab he) :=
  loopClass_eq_add_of_pathQ f _ _ (return_chain_split f a b hab he)

theorem realizedClass_return_split {K O : Set BoundarySpace} (hKO : K ⊆ O)
    (f : ClosedLoop K) (a b : I) (hab : a ≤ b) (he : f.val a = f.val b) :
    realizedClass hKO f = realizedClass hKO (keep f a b hab he) +
      realizedClass hKO (erase f a b hab he) := by
  simp only [realizedClass,loopClass_map]
  rw [loopClass_return_split f a b hab he,map_add]

theorem protected_return_alternative {K O : Set BoundarySpace} (hKO : K ⊆ O)
    (f : ClosedLoop K) (hf : realizedClass hKO f ≠ 0)
    (a b : I) (hab : a ≤ b) (he : f.val a = f.val b) :
    realizedClass hKO (keep f a b hab he) ≠ 0 ∨
      realizedClass hKO (erase f a b hab he) ≠ 0 := by
  by_contra h
  push_neg at h
  exact hf ((realizedClass_return_split hKO f a b hab he).trans
    (by rw [h.1,h.2,add_zero]))

end RauzyN4.R148LoopReturnHomology
