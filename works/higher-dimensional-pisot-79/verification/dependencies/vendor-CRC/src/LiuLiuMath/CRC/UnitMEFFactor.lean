import LiuLiuMath.CRC.UnitMEFObservable
import Mathlib.Dynamics.Flow
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Pi

/-!
# Why the observable quotient is maximal equicontinuous

For a compact flow, evaluation on the admissible tests embeds the quotient
in a product of real lines. The quotient action is equicontinuous coordinate
by coordinate. Every compact Hausdorff equicontinuous factor factors uniquely
through this quotient, since continuous real functions separate its points.
This applies to both the integer and real actions.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.UnitMEF
open Topology Function Set

variable {X G Y : Type*} [TopologicalSpace X]

/-- The quotient by equality on all equicontinuous real tests. -/
abbrev Factor (A : G → X → X) := Quotient (mefSetoid A)

def project (A : G → X → X) : X → Factor A := Quotient.mk (mefSetoid A)

theorem project_quotient (A : G → X → X) : IsQuotientMap (project A) :=
  isQuotientMap_quotient_mk'

theorem project_eq_iff (A : G → X → X) (x y : X) :
    project A x = project A y ↔ MEF A x y := Quotient.eq

abbrev Test (A : G → X → X) := {f : C(X, ℝ) // Observable A f}

/-- All the observables, viewed as coordinates on the quotient. -/
def evaluate (A : G → X → X) : Factor A → Test A → ℝ :=
  Quotient.lift (fun x f => f.val x) (by
    intro x y h
    change MEF A x y at h
    exact funext fun f => h f.val f.property)

@[simp] theorem evaluate_project (A : G → X → X) (x : X) (f : Test A) :
    evaluate A (project A x) f = f.val x := rfl

theorem continuous_evaluate (A : G → X → X) : Continuous (evaluate A) := by
  apply (project_quotient A).continuous_iff.mpr
  exact continuous_pi fun f => f.val.continuous

theorem injective_evaluate (A : G → X → X) : Injective (evaluate A) := by
  intro p q
  obtain ⟨x,rfl⟩ := (project_quotient A).surjective p
  obtain ⟨y,rfl⟩ := (project_quotient A).surjective q
  intro h
  exact (project_eq_iff A x y).mpr fun f hf => congrFun h ⟨f,hf⟩

theorem embedding_evaluate [CompactSpace X] (A : G → X → X) : IsEmbedding (evaluate A) :=
  ((continuous_evaluate A).isClosedEmbedding (injective_evaluate A)).isEmbedding

theorem factor_t2 [CompactSpace X] (A : G → X → X) : T2Space (Factor A) :=
  (embedding_evaluate A).t2Space

/-- The uniformity from evaluation, with the original quotient topology. -/
abbrev factorUniformSpace [CompactSpace X] (A : G → X → X) : UniformSpace (Factor A) :=
  (embedding_evaluate A).comapUniformSpace (evaluate A)

private lemma equicontinuous_product {J : Type*} {F : G → X → J → ℝ}
    (h : ∀ j, Equicontinuous (fun g x => F g x j)) : Equicontinuous F := by
  rw [Pi.uniformSpace_eq, equicontinuous_iInf_rng]
  intro j
  let : UniformSpace (J → ℝ) := UniformSpace.comap (fun z : J → ℝ => z j) inferInstance
  have hu : IsUniformInducing (fun z : J → ℝ => z j) := ⟨rfl⟩
  exact hu.equicontinuous_iff.mpr (h j)

variable [TopologicalSpace G] [AddMonoid G] (A : Flow G X)

/-- The time map induced on observable classes. -/
def factorMap (g : G) : Factor A → Factor A :=
  Quotient.map (A g) (fun _ _ h => mef_map (A := A.toFun) A.continuous_toFun A.map_add h g)

@[simp] theorem factorMap_project (g : G) (x : X) :
    factorMap A g (project A x) = project A (A g x) := rfl

/-- Equicontinuity of the quotient action with the compatible product uniformity. -/
theorem factor_equicontinuous [CompactSpace X] :
    Equicontinuous (uα := factorUniformSpace A) (factorMap A) := by
  let : UniformSpace (Factor A) := factorUniformSpace A
  have hi : IsUniformInducing (evaluate A) := ⟨rfl⟩
  apply hi.equicontinuous_iff.mpr
  apply equicontinuous_product
  intro f
  apply (equicontinuous_quotient_iff (project_quotient A)).mpr
  exact f.property

variable [LocallyCompactSpace G]

/-- Descent of joint continuity, keeping the time parameter. -/
def factorFlow : Flow G (Factor A) where
  toFun := factorMap A
  cont' := by
    refine (project_quotient A).continuous_lift_prod_right
      (g := fun p : G × Factor A => factorMap A p.1 p.2) ?_
    exact (project_quotient A).continuous.comp A.cont'
  map_add' g h p := by
    obtain ⟨x,rfl⟩ := (project_quotient A).surjective p
    rw [factorMap_project, factorMap_project, factorMap_project, A.map_add]
  map_zero' p := by
    obtain ⟨x,rfl⟩ := (project_quotient A).surjective p
    rw [factorMap_project, A.map_zero_apply]

theorem project_semiconjugacy : Flow.IsSemiconjugacy (project A) A (factorFlow A) :=
  ⟨(project_quotient A).continuous, (project_quotient A).surjective, fun _ _ => rfl⟩

variable [UniformSpace Y] [CompactSpace Y] [T2Space Y] {A} {B : Flow G Y} {π : X → Y}

omit [LocallyCompactSpace G] in
/-- Equicontinuous compact Hausdorff factors cannot separate equivalent inputs. -/
theorem mef_le_factor (hπ : Flow.IsSemiconjugacy π A B) (he : Equicontinuous B.toFun)
    {x y : X} (h : MEF A x y) : π x = π y := by
  by_contra hn
  obtain ⟨f, hf, hne⟩ := separatesPoints_continuous_of_t35Space hn
  have hc : Continuous f := hf
  apply hne
  apply h ⟨f ∘ π, hc.comp hπ.cont⟩
  have hu := CompactSpace.uniformContinuous_of_continuous hc
  intro z U hU
  have hV := uniformContinuous_def.mp hu U hU
  have hq := he (π z) _ hV
  filter_upwards [(hπ.cont.tendsto z).eventually hq] with w hw
  intro g
  change (f (π (A g z)), f (π (A g w))) ∈ U
  rw [hπ.semiconj g z, hπ.semiconj g w]
  exact hw g

/-- The universal property, including uniqueness and equivariance of the induced map. -/
theorem factor_universal (hπ : Flow.IsSemiconjugacy π A B) (he : Equicontinuous B.toFun) :
    ∃! u : Factor A → Y, Flow.IsSemiconjugacy u (factorFlow A) B ∧
      ∀ x, u (project A x) = π x := by
  let u : Factor A → Y := Quotient.lift π (fun _ _ h => mef_le_factor hπ he h)
  have hu (x : X) : u (project A x) = π x := rfl
  refine ⟨u, ⟨⟨(project_quotient A).continuous_iff.mpr hπ.cont, ?_, ?_⟩, hu⟩, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hπ.surj y
    exact ⟨project A x, hu x⟩
  · intro g q
    obtain ⟨x,rfl⟩ := (project_quotient A).surjective q
    exact hπ.semiconj g x
  · intro v hv
    funext q
    obtain ⟨x,rfl⟩ := (project_quotient A).surjective q
    exact hv.2 x

end LiuLiuMath.CRC.UnitMEF
