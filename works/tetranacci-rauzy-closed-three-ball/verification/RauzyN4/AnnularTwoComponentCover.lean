import RauzyN4.PinnedLoopCompatible
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.HNNExtension

/-!
Actual open-cover data and actual component-adapted path connectors
for the nonseparating cut.  The intersection is the disjoint union of
two open path-connected sets.  A path in the intersection is proved to
stay in one of these two sets; its lift is constructed explicitly.

The groupoid normalization functor below is the elementary conjugation
construction used in TorsionFreeCover (DifferentialGeometry contributors,
Apache 2.0).  Here it is used without any simply-connected overlap
assumption.  The later HNN gluing will retain both actual edge groups.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u v

structure Data (X : Type u) [TopologicalSpace X] where
  U : Set X
  V : Set X
  component : Bool → Set X
  openU : IsOpen U
  openV : IsOpen V
  openComponent : ∀ i, IsOpen (component i)
  cover : U ∪ V = univ
  overlap : U ∩ V = component false ∪ component true
  disjoint : Disjoint (component false) (component true)
  connectedU : PathConnectedSpace U
  connectedV : PathConnectedSpace V
  connectedComponent : ∀ i, PathConnectedSpace (component i)
  point : ∀ i, component i

namespace Data

variable {X : Type u} [TopologicalSpace X] (D : Data X)

theorem component_subset (i : Bool) : D.component i ⊆ D.U ∩ D.V := by
  rw [D.overlap]
  cases i
  · exact subset_union_left
  · exact subset_union_right

theorem component_subset_U (i : Bool) : D.component i ⊆ D.U :=
  (D.component_subset i).trans inter_subset_left

theorem component_subset_V (i : Bool) : D.component i ⊆ D.V :=
  (D.component_subset i).trans inter_subset_right

def componentToU (i : Bool) : C(D.component i, D.U) :=
  ⟨inclusion (D.component_subset_U i), continuous_inclusion (D.component_subset_U i)⟩

def componentToV (i : Bool) : C(D.component i, D.V) :=
  ⟨inclusion (D.component_subset_V i), continuous_inclusion (D.component_subset_V i)⟩

def pointU (i : Bool) : D.U := D.componentToU i (D.point i)
def pointV (i : Bool) : D.V := D.componentToV i (D.point i)

/-- The two-component hypothesis pays actual path containment. -/
theorem path_mem_component (i : Bool) {x y : ↥(D.U ∩ D.V)}
    (p : Path x y) (hx : (x : X) ∈ D.component i) :
    ∀ t, (p t : X) ∈ D.component i := by
  let f : unitInterval → X := fun t => (p t : X)
  have hpc : IsPreconnected (range f) :=
    isPreconnected_range (continuous_subtype_val.comp p.continuous)
  have hsub : range f ⊆ D.component false ∪ D.component true := by
    rintro _ ⟨t, rfl⟩
    rw [← D.overlap]
    exact (p t).property
  have hstart : (x : X) ∈ range f :=
    ⟨0, congrArg (fun z : ↥(D.U ∩ D.V) => (z : X)) p.source⟩
  have hsplit := IsPreconnected.subset_or_subset
    (D.openComponent false) (D.openComponent true) D.disjoint hsub hpc
  cases i with
  | false =>
      rcases hsplit with h | h
      · exact fun t => h ⟨t, rfl⟩
      · exact False.elim (Set.disjoint_left.mp D.disjoint hx (h hstart))
  | true =>
      rcases hsplit with h | h
      · exact False.elim (Set.disjoint_left.mp D.disjoint (h hstart) hx)
      · exact fun t => h ⟨t, rfl⟩

/-- An actual intersection path is restricted to its actual component,
with its original ambient values preserved exactly. -/
theorem exists_path_in_component (i : Bool) {x y : ↥(D.U ∩ D.V)}
    (p : Path x y) (hx : (x : X) ∈ D.component i) :
    ∃ (hy : (y : X) ∈ D.component i)
      (q : Path (⟨(x : X), hx⟩ : D.component i) ⟨(y : X), hy⟩),
      q.map continuous_subtype_val = p.map continuous_subtype_val := by
  have hm := D.path_mem_component i p hx
  have hy : (y : X) ∈ D.component i := by
    have h := hm 1
    rwa [p.target] at h
  let q : Path (⟨(x : X), hx⟩ : D.component i) ⟨(y : X), hy⟩ :=
    { toFun := fun t => ⟨(p t : X), hm t⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : ↥(D.U ∩ D.V) => (z : X)) p.source)
      target' := Subtype.ext (congrArg (fun z : ↥(D.U ∩ D.V) => (z : X)) p.target) }
  refine ⟨hy, q, ?_⟩
  apply Path.ext
  rfl

def normalizedPath {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (a x : Y) : Path a x :=
  if h : x = a then (Path.refl a).cast rfl h else PathConnectedSpace.somePath a x

theorem normalizedPath_self {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (a : Y) : normalizedPath a a = Path.refl a := by
  exact dif_pos rfl

def componentConnector (i : Bool) (x : D.component i) :
    Path.Homotopic.Quotient (D.point i) x := by
  letI := D.connectedComponent i
  exact Path.Homotopic.Quotient.mk (normalizedPath (D.point i) x)

theorem componentConnector_self (i : Bool) :
    D.componentConnector i (D.point i) = Path.Homotopic.Quotient.refl (D.point i) := by
  letI := D.connectedComponent i
  unfold componentConnector
  rw [normalizedPath_self]
  rfl

def leftSpoke (pU : Path (D.pointU false) (D.pointU true)) :
    (i : Bool) → Path.Homotopic.Quotient (D.pointU false) (D.pointU i)
  | false => Path.Homotopic.Quotient.refl _
  | true => Path.Homotopic.Quotient.mk pU

def rightSpoke (pV : Path (D.pointV false) (D.pointV true)) :
    (i : Bool) → Path.Homotopic.Quotient (D.pointV false) (D.pointV i)
  | false => Path.Homotopic.Quotient.refl _
  | true => Path.Homotopic.Quotient.mk pV

def leftConnector (pU : Path (D.pointU false) (D.pointU true)) (x : D.U) :
    Path.Homotopic.Quotient (D.pointU false) x := by
  letI := D.connectedU
  exact if h₀ : (x : X) ∈ D.component false then
    (D.leftSpoke pU false).trans (Path.Homotopic.Quotient.map
      (D.componentConnector false ⟨(x : X), h₀⟩) (D.componentToU false))
  else if h₁ : (x : X) ∈ D.component true then
    (D.leftSpoke pU true).trans (Path.Homotopic.Quotient.map
      (D.componentConnector true ⟨(x : X), h₁⟩) (D.componentToU true))
  else Path.Homotopic.Quotient.mk (normalizedPath (D.pointU false) x)

def rightConnector (pV : Path (D.pointV false) (D.pointV true)) (x : D.V) :
    Path.Homotopic.Quotient (D.pointV false) x := by
  letI := D.connectedV
  exact if h₀ : (x : X) ∈ D.component false then
    (D.rightSpoke pV false).trans (Path.Homotopic.Quotient.map
      (D.componentConnector false ⟨(x : X), h₀⟩) (D.componentToV false))
  else if h₁ : (x : X) ∈ D.component true then
    (D.rightSpoke pV true).trans (Path.Homotopic.Quotient.map
      (D.componentConnector true ⟨(x : X), h₁⟩) (D.componentToV true))
  else Path.Homotopic.Quotient.mk (normalizedPath (D.pointV false) x)

theorem leftConnector_on_component
    (pU : Path (D.pointU false) (D.pointU true)) (i : Bool)
    (x : D.U) (hx : (x : X) ∈ D.component i) :
    D.leftConnector pU x = (D.leftSpoke pU i).trans
      (Path.Homotopic.Quotient.map (D.componentConnector i ⟨(x : X), hx⟩)
        (D.componentToU i)) := by
  cases i with
  | false => simp only [leftConnector, dif_pos hx]
  | true =>
      have hnot : (x : X) ∉ D.component false :=
        fun h => Set.disjoint_left.mp D.disjoint h hx
      simp only [leftConnector, dif_neg hnot, dif_pos hx]

theorem rightConnector_on_component
    (pV : Path (D.pointV false) (D.pointV true)) (i : Bool)
    (x : D.V) (hx : (x : X) ∈ D.component i) :
    D.rightConnector pV x = (D.rightSpoke pV i).trans
      (Path.Homotopic.Quotient.map (D.componentConnector i ⟨(x : X), hx⟩)
        (D.componentToV i)) := by
  cases i with
  | false => simp only [rightConnector, dif_pos hx]
  | true =>
      have hnot : (x : X) ∉ D.component false :=
        fun h => Set.disjoint_left.mp D.disjoint h hx
      simp only [rightConnector, dif_neg hnot, dif_pos hx]

theorem leftConnector_point
    (pU : Path (D.pointU false) (D.pointU true)) (i : Bool) :
    D.leftConnector pU (D.pointU i) = D.leftSpoke pU i := by
  rw [D.leftConnector_on_component pU i (D.pointU i) (D.point i).property]
  change (D.leftSpoke pU i).trans
    (Path.Homotopic.Quotient.map (D.componentConnector i (D.point i))
      (D.componentToU i)) = _
  rw [D.componentConnector_self]
  exact Path.Homotopic.Quotient.trans_refl _

theorem rightConnector_point
    (pV : Path (D.pointV false) (D.pointV true)) (i : Bool) :
    D.rightConnector pV (D.pointV i) = D.rightSpoke pV i := by
  rw [D.rightConnector_on_component pV i (D.pointV i) (D.point i).property]
  change (D.rightSpoke pV i).trans
    (Path.Homotopic.Quotient.map (D.componentConnector i (D.point i))
      (D.componentToV i)) = _
  rw [D.componentConnector_self]
  exact Path.Homotopic.Quotient.trans_refl _

end Data

/-- Normalize arbitrary groupoid arrows using actual connectors. -/
def conjugationFunctor {C : Type u} [Groupoid C] (b : C) (q : ∀ x : C, b ⟶ x) :
    C ⥤ SingleObj (End b) where
  obj _ := SingleObj.star _
  map {x y} f := (q x ≫ f ≫ Groupoid.inv (q y) : b ⟶ b)
  map_id x := by
    change q x ≫ 𝟙 x ≫ Groupoid.inv (q x) = 𝟙 b
    simp
  map_comp {x y z} f g := by
    change q x ≫ (f ≫ g) ≫ Groupoid.inv (q z) =
      (q x ≫ f ≫ Groupoid.inv (q y)) ≫ (q y ≫ g ≫ Groupoid.inv (q z))
    simp [Category.assoc]

/-- A gauge at the vertices conjugates a one-object-valued functor,
and hence remains a functor.  This retains the stable letter. -/
def gaugeFunctor {C : Type u} [Category C] {G : Type v} [Group G]
    (F : C ⥤ SingleObj G) (d : C → G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map {x y} f := d y * F.map f * (d x)⁻¹
  map_id x := by
    rw [F.map_id]
    change d x * 1 * (d x)⁻¹ = 1
    simp
  map_comp {x y z} f g := by
    rw [F.map_comp]
    change d z * (F.map g * F.map f) * (d x)⁻¹ =
      (d z * F.map g * (d y)⁻¹) * (d y * F.map f * (d x)⁻¹)
    simp [mul_assoc]

variable {X : Type u} [TopologicalSpace X]

/-- Restrict an actual one-object-valued groupoid functor to the
actual fundamental group, with the correct multiplication convention. -/
def homOfFunctor {G : Type v} [Group G]
    (F : FundamentalGroupoid X ⥤ SingleObj G) (x : X) : FundamentalGroup X x →* G where
  toFun a := F.map a
  map_one' := F.map_id (FundamentalGroupoid.mk x)
  map_mul' a b := F.map_comp b a

end RauzyN4.AnnularTwoComponentCover
