import RauzyN4.FiniteClosedPasting
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Basic

/-!
Exact finite closed-patch gluing for the geometric part of Bing's argument.
The patch embeddings and their separation are inputs. This file does not
produce side approximations, embedded replacement disks, or an ambient
straightening from the small-circle filling condition.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap

namespace RauzyN4.BingFinitePatchGluing

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def glue [Finite I]
    (A : I → Set X) (hcover : ∀ x, ∃ i, x ∈ A i)
    (g : I → X → Y) (hclosed : ∀ i, IsClosed (A i))
    (hcont : ∀ i, ContinuousOn (g i) (A i))
    (hagree : ∀ i j, EqOn (g i) (g j) (A i ∩ A j)) : C(X, Y) :=
  ClosedPasting.paste A hclosed
    (eq_univ_of_forall fun x => mem_iUnion.mpr (hcover x))
    (fun i => ⟨fun x => g i x,
      continuousOn_iff_continuous_domRestrict.mp (hcont i)⟩)
    (fun i j x hi hj => hagree i j ⟨hi, hj⟩)

theorem glue_eq [Finite I]
    (A : I → Set X) (hcover : ∀ x, ∃ i, x ∈ A i)
    (g : I → X → Y) (hclosed : ∀ i, IsClosed (A i))
    (hcont : ∀ i, ContinuousOn (g i) (A i))
    (hagree : ∀ i j, EqOn (g i) (g j) (A i ∩ A j))
    (i : I) {x : X} (hx : x ∈ A i) :
    glue A hcover g hclosed hcont hagree x = g i x := by
  exact ClosedPasting.paste_on A hclosed
    (eq_univ_of_forall fun x => mem_iUnion.mpr (hcover x))
    (fun i => ⟨fun x => g i x,
      continuousOn_iff_continuous_domRestrict.mp (hcont i)⟩)
    (fun i j x hi hj => hagree i j ⟨hi, hj⟩) i ⟨x, hx⟩

theorem glue_injective [Finite I]
    (A : I → Set X) (hcover : ∀ x, ∃ i, x ∈ A i)
    (g : I → X → Y) (hclosed : ∀ i, IsClosed (A i))
    (hcont : ∀ i, ContinuousOn (g i) (A i))
    (hagree : ∀ i j, EqOn (g i) (g j) (A i ∩ A j))
    (hinj : ∀ i, InjOn (g i) (A i))
    (hmeet : ∀ i j, (g i '' A i) ∩ (g j '' A j) ⊆ g i '' (A i ∩ A j)) :
    Function.Injective (glue A hcover g hclosed hcont hagree) := by
  intro x y hxy
  obtain ⟨i, hxi⟩ := hcover x
  obtain ⟨j, hyj⟩ := hcover y
  rw [glue_eq A hcover g hclosed hcont hagree i hxi,
    glue_eq A hcover g hclosed hcont hagree j hyj] at hxy
  obtain ⟨z, hz, hzx⟩ := hmeet i j
    ⟨⟨x, hxi, rfl⟩, ⟨y, hyj, hxy.symm⟩⟩
  have hzx' : z = x := hinj i hz.1 hxi hzx
  have hzy : g j z = g j y :=
    (hagree i j hz).symm.trans (hzx.trans hxy)
  exact hzx'.symm.trans (hinj j hz.2 hyj hzy)

theorem glue_range [Finite I]
    (A : I → Set X) (hcover : ∀ x, ∃ i, x ∈ A i)
    (g : I → X → Y) (hclosed : ∀ i, IsClosed (A i))
    (hcont : ∀ i, ContinuousOn (g i) (A i))
    (hagree : ∀ i j, EqOn (g i) (g j) (A i ∩ A j)) :
    range (glue A hcover g hclosed hcont hagree) = ⋃ i, g i '' A i := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, hxi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i, x, hxi,
      (glue_eq A hcover g hclosed hcont hagree i hxi).symm⟩
  · intro hy
    obtain ⟨i, x, hxi, rfl⟩ := mem_iUnion.mp hy
    exact ⟨x, glue_eq A hcover g hclosed hcont hagree i hxi⟩

theorem exists_closedEmbedding_of_finite_closed_cover [Finite I]
    [CompactSpace X] [T2Space Y]
    (A : I → Set X) (hcover : ∀ x, ∃ i, x ∈ A i)
    (g : I → X → Y) (hclosed : ∀ i, IsClosed (A i))
    (hcont : ∀ i, ContinuousOn (g i) (A i))
    (hagree : ∀ i j, EqOn (g i) (g j) (A i ∩ A j))
    (hinj : ∀ i, InjOn (g i) (A i))
    (hmeet : ∀ i j, (g i '' A i) ∩ (g j '' A j) ⊆ g i '' (A i ∩ A j)) :
    ∃ h : C(X, Y), IsClosedEmbedding h ∧
      (∀ i, EqOn h (g i) (A i)) ∧ range h = ⋃ i, g i '' A i := by
  exact ⟨glue A hcover g hclosed hcont hagree,
    (glue A hcover g hclosed hcont hagree).continuous.isClosedEmbedding
      (glue_injective A hcover g hclosed hcont hagree hinj hmeet),
    fun i x hx => glue_eq A hcover g hclosed hcont hagree i hx,
    glue_range A hcover g hclosed hcont hagree⟩

section Metric

variable {Z : Type*} [MetricSpace Z] [CompactSpace X] [Finite I]

/-- Replace finitely many disjoint closed patches, preserving the retained
part and every seam exactly. Separation from the retained image and from
the other replacement images supplies global injectivity. -/
theorem exists_embedding_by_disjoint_patches
    (f : C(X, Z)) (hf : Function.Injective f)
    (R : Set X) (D : I → Set X)
    (hR : IsClosed R) (hD : ∀ i, IsClosed (D i))
    (hcover : ∀ x, x ∈ R ∨ ∃ i, x ∈ D i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (g : I → X → Z) (hc : ∀ i, ContinuousOn (g i) (D i))
    (hinj : ∀ i, InjOn (g i) (D i))
    (htrace : ∀ i, EqOn (g i) f (D i ∩ R))
    (himage : ∀ i j, i ≠ j → Disjoint (g i '' D i) (g j '' D j))
    (hretained : ∀ i, (g i '' D i) ∩ (f '' R) ⊆ f '' (D i ∩ R))
    (U : Set Z) (hfU : f '' R ⊆ U) (hgU : ∀ i, g i '' D i ⊆ U)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsmall : ∀ i x, x ∈ D i → dist (g i x) (f x) < epsilon) :
    ∃ h : C(X, Z), IsClosedEmbedding h ∧ EqOn h f R ∧
      (∀ i, EqOn h (g i) (D i)) ∧ range h ⊆ U ∧
      ∀ x, dist (h x) (f x) < epsilon := by
  let A : Option I → Set X := fun i => i.elim R D
  let q : Option I → X → Z := fun i => i.elim f g
  have hcov : ∀ x, ∃ i, x ∈ A i := by
    intro x
    rcases hcover x with hx | ⟨i, hx⟩
    · exact ⟨none, hx⟩
    · exact ⟨some i, hx⟩
  have hcl : ∀ i, IsClosed (A i) := by
    intro i
    cases i with
    | none => exact hR
    | some i => exact hD i
  have hct : ∀ i, ContinuousOn (q i) (A i) := by
    intro i
    cases i with
    | none => exact f.continuous.continuousOn
    | some i => exact hc i
  have hag : ∀ i j, EqOn (q i) (q j) (A i ∩ A j) := by
    intro i j x hx
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (htrace j ⟨hx.2, hx.1⟩).symm
    | some i =>
      cases j with
      | none => exact htrace i hx
      | some j =>
        by_cases hij : i = j
        · subst j; rfl
        · exact (Set.disjoint_left.mp (hdisj i j hij) hx.1 hx.2).elim
  have hqi : ∀ i, InjOn (q i) (A i) := by
    intro i
    cases i with
    | none => exact hf.injOn
    | some i => exact hinj i
  have hqm : ∀ i j, (q i '' A i) ∩ (q j '' A j) ⊆ q i '' (A i ∩ A j) := by
    intro i j y hy
    cases i with
    | none =>
      cases j with
      | none => simpa only [inter_self] using hy.1
      | some j =>
        obtain ⟨z, hz, hzy⟩ := hretained j ⟨hy.2, hy.1⟩
        exact ⟨z, ⟨hz.2, hz.1⟩, hzy⟩
    | some i =>
      cases j with
      | none =>
        obtain ⟨z, hz, hzy⟩ := hretained i hy
        exact ⟨z, hz, (htrace i hz).trans hzy⟩
      | some j =>
        by_cases hij : i = j
        · subst j
          simpa only [inter_self] using hy.1
        · exact (Set.disjoint_left.mp (himage i j hij) hy.1 hy.2).elim
  obtain ⟨h, he, hq, hrange⟩ :=
    exists_closedEmbedding_of_finite_closed_cover A hcov q hcl hct hag hqi hqm
  refine ⟨h, he, hq none, fun i => hq (some i), ?_, ?_⟩
  · rw [hrange]
    apply iUnion_subset
    intro i
    cases i with
    | none => exact hfU
    | some i => exact hgU i
  · intro x
    rcases hcover x with hx | ⟨i, hx⟩
    · rw [hq none hx]
      change dist (f x) (f x) < epsilon
      simpa only [dist_self] using hepsilon
    · rw [hq (some i) hx]
      exact hsmall i x hx

end Metric

end RauzyN4.BingFinitePatchGluing
