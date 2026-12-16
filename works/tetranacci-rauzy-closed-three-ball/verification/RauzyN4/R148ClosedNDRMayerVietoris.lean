import DifferentialGeometry.Topology.Category.TopCat.ClosedCover
import DifferentialGeometry.Topology.Homology.MayerVietorisExactness
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.NatInt
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-! UNVERIFIED staging candidate.

The double mapping cylinder of an actual closed cover is realized as a
literal subspace of `X × I`: A at height zero, B at height one, and the
ENTIRE intersection at every height.  A standard one-sided NDR datum
constructs a genuine homotopy equivalence from this subspace to X.
The two height-defined open sets have genuine projection homotopy
equivalences to A and B; their whole intersection has one to A ∩ B.
All homology below is the original integral singular homology functor.
Geometry is universe polymorphic; homology exactness uses Type 0 spaces,
matching the pinned vendor MV theorem and all actual n4 spaces.
No collar, invariant NDR neighborhood, member acyclicity or disk chart
is an additional geometric input.
-/

noncomputable section
open Set Topology Function ContinuousMap CategoryTheory CategoryTheory.Limits
open scoped unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Homology

namespace RauzyN4.R148ClosedNDRMayerVietoris

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

universe u v
section Geometry
variable {X : Type u} [TopologicalSpace X]

section ClosedPasting
variable {Y : Type v} [TopologicalSpace Y] {A B : Set X}

/-- Genuine closed-cover pasting.  The only compatibility is equality on
the whole intersection, not on a chosen collection of points. -/
def closedCoverDesc (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (f : C(A,Y)) (g : C(B,Y))
    (hfg : ∀ s : ↥(A ∩ B),
      f ⟨s.val,s.property.1⟩ = g ⟨s.val,s.property.2⟩) : C(X,Y) := by
  classical
  let q : A ⊕ B → X := Sum.elim Subtype.val Subtype.val
  have hqcont : Continuous q := continuous_subtype_val.sumElim continuous_subtype_val
  have hqsurj : Surjective q := by
    intro x
    rcases hcover x with hx | hx
    · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  have hq : IsQuotientMap q :=
    (hA.isClosedMap_subtype_val.sumElim hB.isClosedMap_subtype_val).isQuotientMap
      hqcont hqsurj
  let F : X → Y := fun x => if hx : x ∈ A then f ⟨x,hx⟩
    else g ⟨x,(hcover x).resolve_left hx⟩
  have hf (a : A) : F a = f a := by simp only [F,dif_pos a.property]
  have hg (b : B) : F b = g b := by
    by_cases hb : b.val ∈ A
    · simpa only [F,dif_pos hb] using hfg ⟨b.val,hb,b.property⟩
    · simp only [F,dif_neg hb]
  refine ⟨F,hq.continuous_iff.mpr ?_⟩
  have he : F ∘ q = Sum.elim f g := by
    funext z
    cases z with
    | inl a => exact hf a
    | inr b => exact hg b
  rw [he]
  exact f.continuous.sumElim g.continuous

@[simp] theorem closedCoverDesc_left (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (f : C(A,Y)) (g : C(B,Y))
    (hfg : ∀ s : ↥(A ∩ B),
      f ⟨s.val,s.property.1⟩ = g ⟨s.val,s.property.2⟩) (a : A) :
    closedCoverDesc hA hB hcover f g hfg a = f a := by
  classical
  change (if hx : a.val ∈ A then f ⟨a.val,hx⟩ else _) = f a
  simp only [dif_pos a.property]

@[simp] theorem closedCoverDesc_right (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (f : C(A,Y)) (g : C(B,Y))
    (hfg : ∀ s : ↥(A ∩ B),
      f ⟨s.val,s.property.1⟩ = g ⟨s.val,s.property.2⟩) (b : B) :
    closedCoverDesc hA hB hcover f g hfg b = g b := by
  classical
  change (if hx : b.val ∈ A then f ⟨b.val,hx⟩ else _) = g b
  by_cases hb : b.val ∈ A
  · simpa only [dif_pos hb] using hfg ⟨b.val,hb,b.property⟩
  · simp only [dif_neg hb]

/-- Parameterwise closed pasting also pastes the ENTIRE continuous time
parameter; continuity does not follow merely from separate time slices. -/
def closedCoverParamDesc (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (f : C(I × A,Y)) (g : C(I × B,Y))
    (hfg : ∀ t : I, ∀ s : ↥(A ∩ B),
      f (t,⟨s.val,s.property.1⟩) = g (t,⟨s.val,s.property.2⟩)) : C(I × X,Y) :=
  closedCoverDesc (hA.preimage continuous_snd) (hB.preimage continuous_snd)
    (fun tx => hcover tx.2)
    { toFun := fun tx => f (tx.val.1,⟨tx.val.2,tx.property⟩)
      continuous_toFun := by fun_prop }
    { toFun := fun tx => g (tx.val.1,⟨tx.val.2,tx.property⟩)
      continuous_toFun := by fun_prop }
    (fun tx => hfg tx.val.1 ⟨tx.val.2,tx.property⟩)

@[simp] theorem closedCoverParamDesc_left (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (f : C(I × A,Y)) (g : C(I × B,Y))
    (hfg : ∀ t : I, ∀ s : ↥(A ∩ B),
      f (t,⟨s.val,s.property.1⟩) = g (t,⟨s.val,s.property.2⟩)) (t : I) (a : A) :
    closedCoverParamDesc hA hB hcover f g hfg (t,a.val) = f (t,a) := by
  exact closedCoverDesc_left _ _ _ _ _ _ ⟨(t,a.val),a.property⟩

@[simp] theorem closedCoverParamDesc_right (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (f : C(I × A,Y)) (g : C(I × B,Y))
    (hfg : ∀ t : I, ∀ s : ↥(A ∩ B),
      f (t,⟨s.val,s.property.1⟩) = g (t,⟨s.val,s.property.2⟩)) (t : I) (b : B) :
    closedCoverParamDesc hA hB hcover f g hfg (t,b.val) = g (t,b) := by
  exact closedCoverDesc_right _ _ _ _ _ _ ⟨(t,b.val),b.property⟩

end ClosedPasting

/-- Standard one-sided NDR data for the ACTUAL inclusion A ∩ B → A.
There is no invariance requirement on `{control < 1}`. -/
structure ClosedNDRData (A B : Set X) where
  control : C(A,I)
  deform : C(I × A,A)
  control_zero_iff : ∀ a, control a = 0 ↔ a.val ∈ B
  deform_zero : ∀ a, deform (0,a) = a
  deform_fixed : ∀ a, a.val ∈ B → ∀ t : I, deform (t,a) = a
  deform_one : ∀ a, (control a : ℝ) < 1 → (deform (1,a) : X) ∈ B

def cylinderCarrier (A B : Set X) : Set (X × I) :=
  {z | (z.1 ∈ A ∧ z.2 = 0) ∨ z.1 ∈ A ∩ B ∨ (z.1 ∈ B ∧ z.2 = 1)}

abbrev DoubleCylinder (A B : Set X) := ↥(cylinderCarrier A B)

theorem cylinderCarrier_closed {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (cylinderCarrier A B) :=
  ((hA.preimage continuous_fst).inter (isClosed_singleton.preimage continuous_snd)).union
    (((hA.inter hB).preimage continuous_fst).union
      ((hB.preimage continuous_fst).inter (isClosed_singleton.preimage continuous_snd)))

def cylinderProjection (A B : Set X) : C(DoubleCylinder A B,X) where
  toFun z := z.val.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

def cylinderHeight (A B : Set X) : C(DoubleCylinder A B,I) where
  toFun z := z.val.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val

def leftInsert (A B : Set X) : C(A,DoubleCylinder A B) where
  toFun a := ⟨(a.val,0),Or.inl ⟨a.property,rfl⟩⟩
  continuous_toFun := by fun_prop

def rightInsert (A B : Set X) : C(B,DoubleCylinder A B) where
  toFun b := ⟨(b.val,1),Or.inr (Or.inr ⟨b.property,rfl⟩)⟩
  continuous_toFun := by fun_prop

def middleInsert (A B : Set X) : C(↥(A ∩ B) × I,DoubleCylinder A B) where
  toFun st := ⟨(st.1.val,st.2),Or.inr (Or.inl st.1.property)⟩
  continuous_toFun := by fun_prop

namespace ClosedNDRData
variable {A B : Set X} (d : ClosedNDRData A B)

def theta : C(A,I) where
  toFun a := ⟨min 1 (2 * (1 - (d.control a : ℝ))),by
    refine ⟨le_min (by norm_num) ?_,min_le_left _ _⟩
    nlinarith [(d.control a).property.2]⟩
  continuous_toFun := by fun_prop

def rate : C(A,I) where
  toFun a := ⟨max 0 (1 - 2 * (d.control a : ℝ)),by
    refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
    nlinarith [(d.control a).property.1]⟩
  continuous_toFun := by fun_prop

def phase (_d : ClosedNDRData A B) : C(I,I) where
  toFun s := ⟨max 0 (2 * (s : ℝ) - 1),by
    refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
    nlinarith [s.property.2]⟩
  continuous_toFun := by fun_prop

def time : C(I × A,I) where
  toFun sa := ⟨min (2 * (sa.1 : ℝ)) (d.theta sa.2 : ℝ),by
    refine ⟨le_min ?_ (d.theta sa.2).property.1,
      (min_le_right _ _).trans (d.theta sa.2).property.2⟩
    nlinarith [sa.1.property.1]⟩
  continuous_toFun := by fun_prop

theorem theta_eq_one (a : A) (ha : (d.control a : ℝ) ≤ (1 : ℝ) / 2) :
    d.theta a = 1 := by
  apply Subtype.ext
  change min 1 (2 * (1 - (d.control a : ℝ))) = 1
  exact min_eq_left (by linarith)

theorem rate_eq_zero (a : A) (ha : (1 : ℝ) / 2 ≤ (d.control a : ℝ)) :
    d.rate a = 0 := by
  apply Subtype.ext
  change max 0 (1 - 2 * (d.control a : ℝ)) = 0
  exact max_eq_left (by linarith)

theorem rate_eq_one (a : A) (ha : a.val ∈ B) : d.rate a = 1 := by
  have hc : d.control a = 0 := (d.control_zero_iff a).mpr ha
  apply Subtype.ext
  change max 0 (1 - 2 * (d.control a : ℝ)) = 1
  rw [hc]
  norm_num

theorem phase_eq_zero (s : I) (hs : (s : ℝ) ≤ (1 : ℝ) / 2) :
    d.phase s = 0 := by
  apply Subtype.ext
  change max 0 (2 * (s : ℝ) - 1) = 0
  exact max_eq_left (by linarith)

@[simp] theorem phase_zero : d.phase 0 = 0 := by
  apply Subtype.ext
  norm_num [phase]

@[simp] theorem phase_one : d.phase 1 = 1 := by
  apply Subtype.ext
  norm_num [phase]

@[simp] theorem time_zero (a : A) : d.time (0,a) = 0 := by
  apply Subtype.ext
  change min (2 * (0 : ℝ)) (d.theta a : ℝ) = 0
  simpa only [mul_zero] using min_eq_left (d.theta a).property.1

@[simp] theorem time_one (a : A) : d.time (1,a) = d.theta a := by
  apply Subtype.ext
  change min (2 * (1 : ℝ)) (d.theta a : ℝ) = (d.theta a : ℝ)
  exact min_eq_right (by linarith [(d.theta a).property.2])

theorem time_eq_one (s : I) (a : A)
    (hs : (1 : ℝ) / 2 ≤ (s : ℝ)) (ha : (d.control a : ℝ) ≤ (1 : ℝ) / 2) :
    d.time (s,a) = 1 := by
  apply Subtype.ext
  change min (2 * (s : ℝ)) (d.theta a : ℝ) = 1
  rw [d.theta_eq_one a ha]
  change min (2 * (s : ℝ)) (1 : ℝ) = 1
  exact min_eq_right (by linarith)

def sectionLeft : C(A,DoubleCylinder A B) where
  toFun a := ⟨((d.deform (d.theta a,a) : X),d.rate a),by
    by_cases hc : (d.control a : ℝ) ≤ (1 : ℝ) / 2
    · apply Or.inr
      apply Or.inl
      refine ⟨(d.deform (d.theta a,a)).property,?_⟩
      rw [d.theta_eq_one a hc]
      exact d.deform_one a (by linarith)
    · exact Or.inl ⟨(d.deform (d.theta a,a)).property,
        d.rate_eq_zero a (le_of_lt (lt_of_not_ge hc))⟩⟩
  continuous_toFun := by fun_prop

theorem sectionLeft_seam (s : ↥(A ∩ B)) :
    d.sectionLeft ⟨s.val,s.property.1⟩ = rightInsert A B ⟨s.val,s.property.2⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val
      (d.deform_fixed ⟨s.val,s.property.1⟩ s.property.2 (d.theta ⟨s.val,s.property.1⟩))
  · exact d.rate_eq_one ⟨s.val,s.property.1⟩ s.property.2

variable (hA : IsClosed A) (hB : IsClosed B)
variable (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)

def cylinderSection : C(X,DoubleCylinder A B) :=
  closedCoverDesc hA hB hcover d.sectionLeft (rightInsert A B) d.sectionLeft_seam

@[simp] theorem section_left (a : A) :
    d.cylinderSection hA hB hcover a = d.sectionLeft a :=
  closedCoverDesc_left _ _ _ _ _ _ a

@[simp] theorem section_right (b : B) :
    d.cylinderSection hA hB hcover b = rightInsert A B b :=
  closedCoverDesc_right _ _ _ _ _ _ b

def wholeRate : C(X,I) :=
  closedCoverDesc hA hB hcover d.rate (.const B 1)
    (fun s => d.rate_eq_one ⟨s.val,s.property.1⟩ s.property.2)

@[simp] theorem wholeRate_left (a : A) : d.wholeRate hA hB hcover a = d.rate a :=
  closedCoverDesc_left _ _ _ _ _ _ a

@[simp] theorem wholeRate_right (b : B) : d.wholeRate hA hB hcover b = 1 :=
  closedCoverDesc_right _ _ _ _ _ _ b

def trace : C(I × X,X) :=
  closedCoverParamDesc hA hB hcover
    { toFun := fun sa => (d.deform (d.time sa,sa.2) : X)
      continuous_toFun := by fun_prop }
    { toFun := fun sb => sb.2.val
      continuous_toFun := by fun_prop }
    (fun s x => congrArg Subtype.val
      (d.deform_fixed ⟨x.val,x.property.1⟩ x.property.2
        (d.time (s,⟨x.val,x.property.1⟩))))

@[simp] theorem trace_left (s : I) (a : A) :
    d.trace hA hB hcover (s,a.val) = (d.deform (d.time (s,a),a) : X) :=
  closedCoverParamDesc_left _ _ _ _ _ _ s a

@[simp] theorem trace_right (s : I) (b : B) :
    d.trace hA hB hcover (s,b.val) = b.val :=
  closedCoverParamDesc_right _ _ _ _ _ _ s b

theorem trace_zero (x : X) : d.trace hA hB hcover (0,x) = x := by
  rcases hcover x with hx | hx
  · rw [d.trace_left hA hB hcover 0 ⟨x,hx⟩,d.time_zero,d.deform_zero]
  · exact d.trace_right hA hB hcover 0 ⟨x,hx⟩

theorem trace_one (x : X) :
    d.trace hA hB hcover (1,x) = cylinderProjection A B (d.cylinderSection hA hB hcover x) := by
  rcases hcover x with hx | hx
  · rw [d.trace_left hA hB hcover 1 ⟨x,hx⟩,
      d.section_left hA hB hcover ⟨x,hx⟩,d.time_one] <;> rfl
  · rw [d.trace_right hA hB hcover 1 ⟨x,hx⟩,
      d.section_right hA hB hcover ⟨x,hx⟩] <;> rfl

theorem section_height (x : X) :
    cylinderHeight A B (d.cylinderSection hA hB hcover x) = d.wholeRate hA hB hcover x := by
  rcases hcover x with hx | hx
  · rw [d.section_left hA hB hcover ⟨x,hx⟩,d.wholeRate_left hA hB hcover ⟨x,hx⟩] <;> rfl
  · rw [d.section_right hA hB hcover ⟨x,hx⟩,d.wholeRate_right hA hB hcover ⟨x,hx⟩] <;> rfl

def projectionSectionHomotopy :
    (ContinuousMap.id X).Homotopy ((cylinderProjection A B).comp (d.cylinderSection hA hB hcover)) where
  toFun := d.trace hA hB hcover
  continuous_toFun := (d.trace hA hB hcover).continuous
  map_zero_left := d.trace_zero hA hB hcover
  map_one_left := d.trace_one hA hB hcover

/-- One continuous formula replaces all four min/max pasting regions. -/
def liftHeight : C(I × (I × I),I) where
  toFun str := ⟨(str.2.1 : ℝ) + (1 - (str.2.1 : ℝ)) *
      (d.phase str.1 : ℝ) * (str.2.2 : ℝ),by
    have hs0 := (d.phase str.1).property.1
    have hs1 := (d.phase str.1).property.2
    have ht0 := str.2.1.property.1
    have ht1 := str.2.1.property.2
    have hr0 := str.2.2.property.1
    have hr1 := str.2.2.property.2
    have hp0 : 0 ≤ (d.phase str.1 : ℝ) * (str.2.2 : ℝ) := mul_nonneg hs0 hr0
    have hp1 : (d.phase str.1 : ℝ) * (str.2.2 : ℝ) ≤ 1 := by
      calc
        _ ≤ 1 * (str.2.2 : ℝ) := mul_le_mul_of_nonneg_right hs1 hr0
        _ ≤ 1 := by simpa only [one_mul] using hr1
    have hz0 := mul_nonneg (sub_nonneg.mpr ht1) hp0
    have hz1 := mul_le_mul_of_nonneg_left hp1 (sub_nonneg.mpr ht1)
    constructor <;> nlinarith⟩
  continuous_toFun := by fun_prop

theorem liftHeight_zero (t r : I) : d.liftHeight (0,(t,r)) = t := by
  apply Subtype.ext
  change (t : ℝ) + (1 - (t : ℝ)) * (d.phase 0 : ℝ) * (r : ℝ) = (t : ℝ)
  rw [d.phase_zero]
  norm_num

private theorem cylinder_homotopy_mem (s : I) (z : DoubleCylinder A B) :
    (d.trace hA hB hcover (s,z.val.1),
      d.liftHeight (s,(z.val.2,d.wholeRate hA hB hcover z.val.1))) ∈ cylinderCarrier A B := by
  rcases z.property with ⟨ha,ht⟩ | hs | ⟨hb,ht⟩
  · rw [d.trace_left hA hB hcover s ⟨z.val.1,ha⟩,
      d.wholeRate_left hA hB hcover ⟨z.val.1,ha⟩,ht]
    by_cases hu : (1 : ℝ) / 2 ≤ (d.control ⟨z.val.1,ha⟩ : ℝ)
    · apply Or.inl
      refine ⟨(d.deform (d.time (s,⟨z.val.1,ha⟩),⟨z.val.1,ha⟩)).property,?_⟩
      rw [d.rate_eq_zero _ hu]
      apply Subtype.ext
      change (0 : ℝ) + (1 - 0) * (d.phase s : ℝ) * 0 = 0
      ring
    · by_cases ht' : (s : ℝ) ≤ (1 : ℝ) / 2
      · apply Or.inl
        refine ⟨(d.deform (d.time (s,⟨z.val.1,ha⟩),⟨z.val.1,ha⟩)).property,?_⟩
        apply Subtype.ext
        change (0 : ℝ) + (1 - 0) * (d.phase s : ℝ) *
          (d.rate ⟨z.val.1,ha⟩ : ℝ) = 0
        rw [d.phase_eq_zero s ht']
        norm_num
      · apply Or.inr
        apply Or.inl
        refine ⟨(d.deform (d.time (s,⟨z.val.1,ha⟩),⟨z.val.1,ha⟩)).property,?_⟩
        rw [d.time_eq_one s ⟨z.val.1,ha⟩ (le_of_lt (lt_of_not_ge ht'))
          (le_of_lt (lt_of_not_ge hu))]
        exact d.deform_one _ (by linarith)
  · rw [d.trace_right hA hB hcover s ⟨z.val.1,hs.2⟩]
    exact Or.inr (Or.inl hs)
  · rw [d.trace_right hA hB hcover s ⟨z.val.1,hb⟩,ht]
    apply Or.inr
    apply Or.inr
    refine ⟨hb,?_⟩
    apply Subtype.ext
    change (1 : ℝ) + (1 - 1) * (d.phase s : ℝ) *
      (d.wholeRate hA hB hcover z.val.1 : ℝ) = 1
    ring

def sectionProjectionHomotopy :
    (ContinuousMap.id (DoubleCylinder A B)).Homotopy
      ((d.cylinderSection hA hB hcover).comp (cylinderProjection A B)) where
  toFun sz := ⟨(d.trace hA hB hcover (sz.1,sz.2.val.1),
    d.liftHeight (sz.1,(sz.2.val.2,d.wholeRate hA hB hcover sz.2.val.1))),
      d.cylinder_homotopy_mem hA hB hcover sz.1 sz.2⟩
  continuous_toFun := by fun_prop
  map_zero_left := by
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact d.trace_zero hA hB hcover z.val.1
    · exact d.liftHeight_zero z.val.2 (d.wholeRate hA hB hcover z.val.1)
  map_one_left := by
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact d.trace_one hA hB hcover z.val.1
    · change d.liftHeight (1,(z.val.2,d.wholeRate hA hB hcover z.val.1)) =
        cylinderHeight A B (d.cylinderSection hA hB hcover z.val.1)
      rw [d.section_height hA hB hcover]
      apply Subtype.ext
      change (z.val.2 : ℝ) + (1 - (z.val.2 : ℝ)) * (d.phase 1 : ℝ) *
        (d.wholeRate hA hB hcover z.val.1 : ℝ) = (d.wholeRate hA hB hcover z.val.1 : ℝ)
      rw [d.phase_one]
      rcases z.property with ⟨ha,ht⟩ | hs | ⟨hb,ht⟩
      · rw [ht]
        norm_num <;> ring
      · rw [d.wholeRate_right hA hB hcover ⟨z.val.1,hs.2⟩]
        norm_num <;> ring
      · rw [d.wholeRate_right hA hB hcover ⟨z.val.1,hb⟩]
        norm_num <;> ring

/-- The actual projection and the actual NDR section are homotopy inverse. -/
def cylinderHomotopyEquiv : DoubleCylinder A B ≃ₕ X where
  toFun := cylinderProjection A B
  invFun := d.cylinderSection hA hB hcover
  left_inv := ⟨(d.sectionProjectionHomotopy hA hB hcover).symm⟩
  right_inv := ⟨(d.projectionSectionHomotopy hA hB hcover).symm⟩

end ClosedNDRData

/-! The ACTUAL open cover of the whole cylinder. -/

def leftOpen (A B : Set X) : Set (DoubleCylinder A B) :=
  {z | (z.val.2 : ℝ) < (2 : ℝ) / 3}

def rightOpen (A B : Set X) : Set (DoubleCylinder A B) :=
  {z | (1 : ℝ) / 3 < (z.val.2 : ℝ)}

theorem leftOpen_isOpen (A B : Set X) : IsOpen (leftOpen A B) :=
  isOpen_lt (continuous_subtype_val.comp (cylinderHeight A B).continuous) continuous_const

theorem rightOpen_isOpen (A B : Set X) : IsOpen (rightOpen A B) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp (cylinderHeight A B).continuous)

theorem open_cover (A B : Set X) (z : DoubleCylinder A B) :
    z ∈ leftOpen A B ∨ z ∈ rightOpen A B := by
  by_cases hz : (z.val.2 : ℝ) < (2 : ℝ) / 3
  · exact Or.inl hz
  · apply Or.inr
    change (1 : ℝ) / 3 < (z.val.2 : ℝ)
    linarith [le_of_not_gt hz]

private theorem leftOpen_projection_mem (A B : Set X) (z : leftOpen A B) :
    z.val.val.1 ∈ A := by
  rcases z.val.property with ⟨ha,_⟩ | hs | ⟨_,ht⟩
  · exact ha
  · exact hs.1
  · have hh := z.property
    change (z.val.val.2 : ℝ) < (2 : ℝ) / 3 at hh
    rw [ht] at hh
    norm_num at hh

private theorem rightOpen_projection_mem (A B : Set X) (z : rightOpen A B) :
    z.val.val.1 ∈ B := by
  rcases z.val.property with ⟨_,ht⟩ | hs | ⟨hb,_⟩
  · have hh := z.property
    change (1 : ℝ) / 3 < (z.val.val.2 : ℝ) at hh
    rw [ht] at hh
    norm_num at hh
  · exact hs.2
  · exact hb

def leftOpenProjection (A B : Set X) : C(leftOpen A B,A) where
  toFun z := ⟨z.val.val.1,leftOpen_projection_mem A B z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst : Continuous (fun z : X × I => z.1)).comp
      ((continuous_subtype_val : Continuous (fun z : DoubleCylinder A B => z.val)).comp
        (continuous_subtype_val : Continuous (fun z : ↥(leftOpen A B) => z.val)))

def rightOpenProjection (A B : Set X) : C(rightOpen A B,B) where
  toFun z := ⟨z.val.val.1,rightOpen_projection_mem A B z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst : Continuous (fun z : X × I => z.1)).comp
      ((continuous_subtype_val : Continuous (fun z : DoubleCylinder A B => z.val)).comp
        (continuous_subtype_val : Continuous (fun z : ↥(rightOpen A B) => z.val)))

def leftOpenInsert (A B : Set X) : C(A,leftOpen A B) where
  toFun a := ⟨leftInsert A B a,by change (0 : ℝ) < (2 : ℝ) / 3; norm_num⟩
  continuous_toFun := by fun_prop

def rightOpenInsert (A B : Set X) : C(B,rightOpen A B) where
  toFun b := ⟨rightInsert A B b,by change (1 : ℝ) / 3 < 1; norm_num⟩
  continuous_toFun := by fun_prop

private def heightDown : C(I × I,I) where
  toFun st := ⟨(1 - (st.1 : ℝ)) * (st.2 : ℝ),by
    have h0 := mul_nonneg (sub_nonneg.mpr st.1.property.2) st.2.property.1
    have h1 := mul_le_mul_of_nonneg_right
      (show 1 - (st.1 : ℝ) ≤ 1 by linarith [st.1.property.1]) st.2.property.1
    constructor <;> nlinarith [st.2.property.2]⟩
  continuous_toFun := by fun_prop

private def heightUp : C(I × I,I) where
  toFun st := ⟨(st.2 : ℝ) + (st.1 : ℝ) * (1 - (st.2 : ℝ)),by
    have h0 := mul_nonneg st.1.property.1 (sub_nonneg.mpr st.2.property.2)
    have h1 := mul_le_mul_of_nonneg_right st.1.property.2
      (sub_nonneg.mpr st.2.property.2)
    constructor <;> nlinarith [st.2.property.1]⟩
  continuous_toFun := by fun_prop

private def half : I := ⟨(1 : ℝ) / 2,by norm_num⟩

private def heightCenter : C(I × I,I) where
  toFun st := ⟨(1 - (st.1 : ℝ)) * (st.2 : ℝ) + (st.1 : ℝ) * (half : ℝ),by
    have h := (convex_Icc (𝕜 := ℝ) 0 1) st.2.property half.property
      (sub_nonneg.mpr st.1.property.2) st.1.property.1
      (show (1 - (st.1 : ℝ)) + (st.1 : ℝ) = 1 by ring)
    simpa only [smul_eq_mul] using h⟩
  continuous_toFun := by fun_prop

private theorem down_mem (A B : Set X) (s : I) (z : leftOpen A B) :
    (z.val.val.1,heightDown (s,z.val.val.2)) ∈ cylinderCarrier A B := by
  rcases z.val.property with ⟨ha,ht⟩ | hs | ⟨hb,_⟩
  · apply Or.inl
    refine ⟨ha,?_⟩
    apply Subtype.ext
    change (1 - (s : ℝ)) * (z.val.val.2 : ℝ) = 0
    rw [ht]
    norm_num
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inl ⟨leftOpen_projection_mem A B z,hb⟩)

private theorem up_mem (A B : Set X) (s : I) (z : rightOpen A B) :
    (z.val.val.1,heightUp (s,z.val.val.2)) ∈ cylinderCarrier A B := by
  rcases z.val.property with ⟨ha,_⟩ | hs | ⟨hb,ht⟩
  · exact Or.inr (Or.inl ⟨ha,rightOpen_projection_mem A B z⟩)
  · exact Or.inr (Or.inl hs)
  · apply Or.inr
    apply Or.inr
    refine ⟨hb,?_⟩
    apply Subtype.ext
    change (z.val.val.2 : ℝ) + (s : ℝ) * (1 - (z.val.val.2 : ℝ)) = 1
    rw [ht]
    norm_num

def leftOpenHomotopy (A B : Set X) :
    (ContinuousMap.id (leftOpen A B)).Homotopy
      ((leftOpenInsert A B).comp (leftOpenProjection A B)) where
  toFun sz := ⟨⟨(sz.2.val.val.1,heightDown (sz.1,sz.2.val.val.2)),
      down_mem A B sz.1 sz.2⟩,by
    change (1 - (sz.1 : ℝ)) * (sz.2.val.val.2 : ℝ) < (2 : ℝ) / 3
    have h := mul_le_mul_of_nonneg_right
      (show 1 - (sz.1 : ℝ) ≤ 1 by linarith [sz.1.property.1]) sz.2.val.val.2.property.1
    have hz := sz.2.property
    change (sz.2.val.val.2 : ℝ) < (2 : ℝ) / 3 at hz
    nlinarith⟩
  continuous_toFun := by fun_prop
  map_zero_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (0 : ℝ)) * (z.val.val.2 : ℝ) = (z.val.val.2 : ℝ)
      ring
  map_one_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (1 : ℝ)) * (z.val.val.2 : ℝ) = 0
      ring

def rightOpenHomotopy (A B : Set X) :
    (ContinuousMap.id (rightOpen A B)).Homotopy
      ((rightOpenInsert A B).comp (rightOpenProjection A B)) where
  toFun sz := ⟨⟨(sz.2.val.val.1,heightUp (sz.1,sz.2.val.val.2)),
      up_mem A B sz.1 sz.2⟩,by
    change (1 : ℝ) / 3 < (sz.2.val.val.2 : ℝ) +
      (sz.1 : ℝ) * (1 - (sz.2.val.val.2 : ℝ))
    have h := mul_nonneg sz.1.property.1 (sub_nonneg.mpr sz.2.val.val.2.property.2)
    have hz := sz.2.property
    change (1 : ℝ) / 3 < (sz.2.val.val.2 : ℝ) at hz
    linarith⟩
  continuous_toFun := by fun_prop
  map_zero_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (z.val.val.2 : ℝ) + (0 : ℝ) * (1 - (z.val.val.2 : ℝ)) = (z.val.val.2 : ℝ)
      ring
  map_one_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (z.val.val.2 : ℝ) + (1 : ℝ) * (1 - (z.val.val.2 : ℝ)) = 1
      ring

def leftOpenHomotopyEquiv (A B : Set X) : leftOpen A B ≃ₕ A where
  toFun := leftOpenProjection A B
  invFun := leftOpenInsert A B
  left_inv := ⟨(leftOpenHomotopy A B).symm⟩
  right_inv := by
    have he : (leftOpenProjection A B).comp (leftOpenInsert A B) = .id A := by ext a; rfl
    rw [he]

def rightOpenHomotopyEquiv (A B : Set X) : rightOpen A B ≃ₕ B where
  toFun := rightOpenProjection A B
  invFun := rightOpenInsert A B
  left_inv := ⟨(rightOpenHomotopy A B).symm⟩
  right_inv := by
    have he : (rightOpenProjection A B).comp (rightOpenInsert A B) = .id B := by ext b; rfl
    rw [he]

def overlapProjection (A B : Set X) : C((leftOpen A B ∩ rightOpen A B : Set (DoubleCylinder A B)),
    ↥(A ∩ B)) where
  toFun z := ⟨z.val.val.1,
    leftOpen_projection_mem A B ⟨z.val,z.property.1⟩,
    rightOpen_projection_mem A B ⟨z.val,z.property.2⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst : Continuous (fun z : X × I => z.1)).comp
      ((continuous_subtype_val : Continuous (fun z : DoubleCylinder A B => z.val)).comp
        (continuous_subtype_val : Continuous (fun z :
          ↥(leftOpen A B ∩ rightOpen A B : Set (DoubleCylinder A B)) => z.val)))

def overlapInsert (A B : Set X) :
    C(↥(A ∩ B),(leftOpen A B ∩ rightOpen A B : Set (DoubleCylinder A B))) where
  toFun x := ⟨middleInsert A B (x,half),by
    change (half : ℝ) < (2 : ℝ) / 3 ∧ (1 : ℝ) / 3 < (half : ℝ)
    norm_num [half]⟩
  continuous_toFun := by fun_prop

def overlapHomotopy (A B : Set X) :
    (ContinuousMap.id ↥(leftOpen A B ∩ rightOpen A B : Set (DoubleCylinder A B))).Homotopy
      ((overlapInsert A B).comp (overlapProjection A B)) where
  toFun sz := ⟨⟨(sz.2.val.val.1,heightCenter (sz.1,sz.2.val.val.2)),
      Or.inr (Or.inl (overlapProjection A B sz.2).property)⟩,by
    have hz : (sz.2.val.val.2 : ℝ) ∈ Ioo ((1 : ℝ) / 3) ((2 : ℝ) / 3) :=
      ⟨sz.2.property.2,sz.2.property.1⟩
    have hh : (half : ℝ) ∈ Ioo ((1 : ℝ) / 3) ((2 : ℝ) / 3) := by norm_num [half]
    have h := (convex_Ioo (𝕜 := ℝ) ((1 : ℝ) / 3) ((2 : ℝ) / 3)) hz hh
      (sub_nonneg.mpr sz.1.property.2) sz.1.property.1
      (show (1 - (sz.1 : ℝ)) + (sz.1 : ℝ) = 1 by ring)
    change ((heightCenter (sz.1,sz.2.val.val.2) : I) : ℝ) < (2 : ℝ) / 3 ∧
      (1 : ℝ) / 3 < ((heightCenter (sz.1,sz.2.val.val.2) : I) : ℝ)
    simpa only [heightCenter,ContinuousMap.coe_mk,smul_eq_mul] using ⟨h.2,h.1⟩⟩
  continuous_toFun := by fun_prop
  map_zero_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (0 : ℝ)) * (z.val.val.2 : ℝ) + (0 : ℝ) * (half : ℝ) =
        (z.val.val.2 : ℝ)
      ring
  map_one_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (1 : ℝ)) * (z.val.val.2 : ℝ) + (1 : ℝ) * (half : ℝ) = (half : ℝ)
      ring

def overlapHomotopyEquiv (A B : Set X) :
    ↥(leftOpen A B ∩ rightOpen A B : Set (DoubleCylinder A B)) ≃ₕ ↥(A ∩ B) where
  toFun := overlapProjection A B
  invFun := overlapInsert A B
  left_inv := ⟨(overlapHomotopy A B).symm⟩
  right_inv := by
    have he : (overlapProjection A B).comp (overlapInsert A B) = .id ↥(A ∩ B) := by ext s; rfl
    rw [he]

/-! Every comparison is over the literal inclusion maps. -/

def inclusion (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩

def intersectionLeft (A B : Set X) : C(↥(A ∩ B),A) :=
  ⟨Set.inclusion inter_subset_left,continuous_inclusion _⟩

def intersectionRight (A B : Set X) : C(↥(A ∩ B),B) :=
  ⟨Set.inclusion inter_subset_right,continuous_inclusion _⟩

theorem left_projection_triangle (A B : Set X) :
    (inclusion A).comp (leftOpenProjection A B) =
      (cylinderProjection A B).comp (inclusion (leftOpen A B)) := by ext z; rfl

theorem right_projection_triangle (A B : Set X) :
    (inclusion B).comp (rightOpenProjection A B) =
      (cylinderProjection A B).comp (inclusion (rightOpen A B)) := by ext z; rfl

theorem left_intersection_triangle (A B : Set X) :
    (intersectionLeft A B).comp (overlapProjection A B) =
      (leftOpenProjection A B).comp (intersectionLeft (leftOpen A B) (rightOpen A B)) := by
  ext z
  rfl

theorem right_intersection_triangle (A B : Set X) :
    (intersectionRight A B).comp (overlapProjection A B) =
      (rightOpenProjection A B).comp (intersectionRight (leftOpen A B) (rightOpen A B)) := by
  ext z
  rfl

/-! Original integral singular homology and its LITERAL inclusion maps. -/

end Geometry

/- The pinned vendor MV theorem has coefficient ring `ℤ : Type 0` and
spaces in the same universe.  All actual n4 applications are Type 0.
The preceding geometry remains fully universe polymorphic. -/
section IntegralHomology
variable {X : Type} [TopologicalSpace X]

private def differenceAdd (n : ℕ) (A B : Set X) :
    integralSingularHomology n ↥(A ∩ B) →+
      (integralSingularHomology n ↥A × integralSingularHomology n ↥B) :=
  (integralSingularHomologyMap n (intersectionLeft A B)).toAddMonoidHom.prod
    (-(integralSingularHomologyMap n (intersectionRight A B)).toAddMonoidHom)

private def sumAdd (n : ℕ) (A B : Set X) :
    (integralSingularHomology n ↥A × integralSingularHomology n ↥B) →+
      integralSingularHomology n X :=
  (integralSingularHomologyMap n (inclusion A)).toAddMonoidHom.coprod
    (integralSingularHomologyMap n (inclusion B)).toAddMonoidHom

def closedDifference (n : ℕ) (A B : Set X) :
    integralSingularHomology n ↥(A ∩ B) →ₗ[ℤ]
      (integralSingularHomology n ↥A × integralSingularHomology n ↥B) where
  toFun := differenceAdd n A B
  map_add' := (differenceAdd n A B).map_add
  map_smul' c z := by simpa using map_intCast_smul (differenceAdd n A B) ℤ ℤ c z

def closedSum (n : ℕ) (A B : Set X) :
    (integralSingularHomology n ↥A × integralSingularHomology n ↥B) →ₗ[ℤ]
      integralSingularHomology n X where
  toFun := sumAdd n A B
  map_add' := (sumAdd n A B).map_add
  map_smul' c z := by simpa using map_intCast_smul (sumAdd n A B) ℤ ℤ c z

private theorem original_open_difference (n : ℕ) (A B : Set X) :
    (fun z : integralSingularHomology n ↥(A ∩ B) =>
      singularMayerVietorisDifferenceMap integralSingularCoefficients (TopCat.of X) A B n z) =
        (fun z => closedDifference n A B z) := rfl

private theorem original_open_sum (n : ℕ) (A B : Set X) :
    (fun p : integralSingularHomology n ↥A × integralSingularHomology n ↥B =>
      singularMayerVietorisSumMap integralSingularCoefficients (TopCat.of X) A B n p) =
        (fun p => closedSum n A B p) := rfl

theorem difference_naturality (n : ℕ) (A B : Set X)
    (w : integralSingularHomology n
      ↥(leftOpen A B ∩ rightOpen A B : Set (DoubleCylinder A B))) :
    (integralSingularHomologyMap n (leftOpenProjection A B)
        (closedDifference n (leftOpen A B) (rightOpen A B) w).1,
      integralSingularHomologyMap n (rightOpenProjection A B)
        (closedDifference n (leftOpen A B) (rightOpen A B) w).2) =
      closedDifference n A B (integralSingularHomologyMap n (overlapProjection A B) w) := by
  have hleft := congrArg (integralSingularHomologyMap n) (left_intersection_triangle A B)
  have hright := congrArg (integralSingularHomologyMap n) (right_intersection_triangle A B)
  simp only [integralSingularHomologyMap_comp] at hleft hright
  apply Prod.ext
  · change integralSingularHomologyMap n (leftOpenProjection A B)
        (integralSingularHomologyMap n
          (intersectionLeft (leftOpen A B) (rightOpen A B)) w) =
      integralSingularHomologyMap n (intersectionLeft A B)
        (integralSingularHomologyMap n (overlapProjection A B) w)
    exact (LinearMap.congr_fun hleft w).symm
  · change integralSingularHomologyMap n (rightOpenProjection A B)
        (- integralSingularHomologyMap n
          (intersectionRight (leftOpen A B) (rightOpen A B)) w) =
      - integralSingularHomologyMap n (intersectionRight A B)
        (integralSingularHomologyMap n (overlapProjection A B) w)
    rw [map_neg]
    exact congrArg Neg.neg (LinearMap.congr_fun hright w).symm

theorem sum_naturality (n : ℕ) (A B : Set X)
    (p : integralSingularHomology n ↥(leftOpen A B) ×
      integralSingularHomology n ↥(rightOpen A B)) :
    integralSingularHomologyMap n (cylinderProjection A B)
        (closedSum n (leftOpen A B) (rightOpen A B) p) =
      closedSum n A B
        (integralSingularHomologyMap n (leftOpenProjection A B) p.1,
          integralSingularHomologyMap n (rightOpenProjection A B) p.2) := by
  have hleft := congrArg (integralSingularHomologyMap n) (left_projection_triangle A B)
  have hright := congrArg (integralSingularHomologyMap n) (right_projection_triangle A B)
  simp only [integralSingularHomologyMap_comp] at hleft hright
  change integralSingularHomologyMap n (cylinderProjection A B)
      (integralSingularHomologyMap n (inclusion (leftOpen A B)) p.1 +
        integralSingularHomologyMap n (inclusion (rightOpen A B)) p.2) =
    integralSingularHomologyMap n (inclusion A)
        (integralSingularHomologyMap n (leftOpenProjection A B) p.1) +
      integralSingularHomologyMap n (inclusion B)
        (integralSingularHomologyMap n (rightOpenProjection A B) p.2)
  rw [map_add]
  exact congrArg₂ (fun a b => a + b) (LinearMap.congr_fun hleft p.1).symm
    (LinearMap.congr_fun hright p.2).symm

/-- Genuine closed-cover MV exactness in every degree.  A standard NDR
datum on ONE side suffices; the maps are the actual four inclusions. -/
theorem closed_ndr_exact_sum (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (d : ClosedNDRData A B) (n : ℕ) :
    Function.Exact (closedDifference n A B) (closedSum n A B) := by
  let eZ := integralSingularHomologyHomotopyEquiv n (d.cylinderHomotopyEquiv hA hB hcover)
  let eA := integralSingularHomologyHomotopyEquiv n (leftOpenHomotopyEquiv A B)
  let eB := integralSingularHomologyHomotopyEquiv n (rightOpenHomotopyEquiv A B)
  let eS := integralSingularHomologyHomotopyEquiv n (overlapHomotopyEquiv A B)
  have hopen := singularMayerVietoris_exact_sum integralSingularCoefficients
    (TopCat.of (DoubleCylinder A B)) (leftOpen A B) (rightOpen A B)
    (leftOpen_isOpen A B) (rightOpen_isOpen A B) (open_cover A B) n
  change Function.Exact (closedDifference n (leftOpen A B) (rightOpen A B))
    (closedSum n (leftOpen A B) (rightOpen A B)) at hopen
  intro p
  constructor
  · intro hp
    let q : integralSingularHomology n ↥(leftOpen A B) ×
        integralSingularHomology n ↥(rightOpen A B) := (eA.symm p.1,eB.symm p.2)
    have heq : (eA q.1,eB q.2) = p :=
      Prod.ext (eA.apply_symm_apply p.1) (eB.apply_symm_apply p.2)
    have hq : closedSum n (leftOpen A B) (rightOpen A B) q = 0 := by
      apply eZ.injective
      change integralSingularHomologyMap n (cylinderProjection A B)
        (closedSum n (leftOpen A B) (rightOpen A B) q) = eZ 0
      rw [map_zero,sum_naturality]
      change closedSum n A B (eA q.1,eB q.2) = 0
      rw [heq]
      exact hp
    obtain ⟨w,hw⟩ := (hopen q).mp hq
    refine ⟨eS w,?_⟩
    have hn := difference_naturality n A B w
    change (eA (closedDifference n (leftOpen A B) (rightOpen A B) w).1,
      eB (closedDifference n (leftOpen A B) (rightOpen A B) w).2) =
      closedDifference n A B (eS w) at hn
    rw [hw,heq] at hn
    exact hn.symm
  · rintro ⟨w,rfl⟩
    let w' := eS.symm w
    have hn := difference_naturality n A B w'
    change (eA (closedDifference n (leftOpen A B) (rightOpen A B) w').1,
      eB (closedDifference n (leftOpen A B) (rightOpen A B) w').2) =
      closedDifference n A B (eS (eS.symm w)) at hn
    rw [eS.apply_symm_apply] at hn
    rw [← hn]
    have hs := sum_naturality n A B
      (closedDifference n (leftOpen A B) (rightOpen A B) w')
    have h0 : closedSum n (leftOpen A B) (rightOpen A B)
        (closedDifference n (leftOpen A B) (rightOpen A B) w') = 0 :=
      hopen.apply_apply_eq_zero w'
    rw [h0,map_zero] at hs
    exact hs.symm

/-- Both ends vanish ⇒ the two actual member groups vanish.  In particular
this requires no H0 connectedness of a deleted shared arc. -/
theorem closed_ndr_homology_zero (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (d : ClosedNDRData A B) (n : ℕ)
    (hS : IsZero (integralSingularHomology n ↥(A ∩ B)))
    (hX : IsZero (integralSingularHomology n X)) :
    IsZero (integralSingularHomology n ↥A) ∧ IsZero (integralSingularHomology n ↥B) := by
  have hssS : Subsingleton (integralSingularHomology n ↥(A ∩ B)) :=
    ModuleCat.subsingleton_of_isZero hS
  have hssX : Subsingleton (integralSingularHomology n X) := ModuleCat.subsingleton_of_isZero hX
  have he := closed_ndr_exact_sum A B hA hB hcover d n
  have hpair (p : integralSingularHomology n ↥A × integralSingularHomology n ↥B) : p = 0 := by
    have hz : closedSum n A B p = 0 := @Subsingleton.elim _ hssX _ _
    obtain ⟨w,hw⟩ := (he p).mp hz
    have hw0 : w = 0 := @Subsingleton.elim _ hssS _ _
    rw [hw0,map_zero] at hw
    exact hw.symm
  have ha (a : integralSingularHomology n ↥A) : a = 0 :=
    congrArg Prod.fst (hpair (a,0))
  have hb (b : integralSingularHomology n ↥B) : b = 0 :=
    congrArg Prod.snd (hpair (0,b))
  letI : Subsingleton (integralSingularHomology n ↥A) :=
    ⟨fun a b => (ha a).trans (ha b).symm⟩
  letI : Subsingleton (integralSingularHomology n ↥B) :=
    ⟨fun a b => (hb a).trans (hb b).symm⟩
  exact ⟨ModuleCat.isZero_of_subsingleton _,ModuleCat.isZero_of_subsingleton _⟩

theorem closed_ndr_H1_zero (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (d : ClosedNDRData A B)
    (hS : IsZero (integralSingularHomology 1 ↥(A ∩ B)))
    (hX : IsZero (integralSingularHomology 1 X)) :
    IsZero (integralSingularHomology 1 ↥A) ∧ IsZero (integralSingularHomology 1 ↥B) :=
  closed_ndr_homology_zero A B hA hB hcover d 1 hS hX

/-- The original grouping may use the right-side NDR; no second NDR
datum is needed.  The conclusion retains the original member order. -/
theorem closed_ndr_H1_zero_right (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : ∀ x : X, x ∈ A ∨ x ∈ B)
    (d : ClosedNDRData B A)
    (hS : IsZero (integralSingularHomology 1 ↥(A ∩ B)))
    (hX : IsZero (integralSingularHomology 1 X)) :
    IsZero (integralSingularHomology 1 ↥A) ∧ IsZero (integralSingularHomology 1 ↥B) := by
  have hS' : IsZero (integralSingularHomology 1 ↥(B ∩ A)) := by
    rw [inter_comm]
    exact hS
  obtain ⟨hb,ha⟩ := closed_ndr_H1_zero B A hB hA (fun x => (hcover x).symm) d hS' hX
  exact ⟨ha,hb⟩

end IntegralHomology

end RauzyN4.R148ClosedNDRMayerVietoris
