import RauzyN4.ClosedCarrierFullExtension

/-! Label-preserving homotopies for finite closed covers.

The finite-cover extension theorem is applied on `unitInterval × Y`.  The
prescribed map is first made on the two closed time faces and then pasted;
the two faces are disjoint, so their agreement condition is discharged
without any seam-equality assumption on the endpoint maps. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace RauzyN4.ClosedCarrierHomotopy
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000

variable {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
variable {Y : Type u} [MetricSpace Y]
variable {Z : Type w} [TopologicalSpace Z]

/- A convenient spelling of label preservation for a map on the source. -/
def RespectsLabels (P : V → Set Y) (Q : V → Set Z) (h : C(Y,Z)) : Prop :=
  ∀ i y, y ∈ P i → h y ∈ Q i

theorem exists_label_respecting_homotopy
    (P : V → Set Y) (Q : V → Set Z)
    (hP : ∀ i, IsClosed (P i))
    (hcover : (⋃ i, P i) = (Set.univ : Set Y))
    (hpositive : ∀ s : Finset V, (ClosedCarrier.joint P s).Nonempty →
      (ClosedCarrier.joint Q s).Nonempty)
    (hQext : ∀ s : Finset V, s.Nonempty →
      (ClosedCarrier.joint Q s).Nonempty →
        TietzeExtension.{u,w} (ClosedCarrier.joint Q s))
    (f g : C(Y,Z))
    (hf : RespectsLabels P Q f) (hg : RespectsLabels P Q g) :
    ∃ H : f.Homotopy g,
      ∀ t : unitInterval, ∀ i : V, ∀ y : Y, y ∈ P i → H (t,y) ∈ Q i := by
  let D : V → Set (unitInterval × Y) := fun i => Prod.snd ⁻¹' P i
  have hD : ∀ i, IsClosed (D i) := by
    intro i
    exact (hP i).preimage continuous_snd
  have hDcover : (⋃ i, D i) = (Set.univ : Set (unitInterval × Y)) := by
    apply eq_univ_iff_forall.mpr
    intro ty
    have hy : ty.2 ∈ (⋃ i, P i) := by
      rw [hcover]
      exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hpositiveD : ∀ s : Finset V, (ClosedCarrier.joint D s).Nonempty →
      (ClosedCarrier.joint Q s).Nonempty := by
    intro s hs
    obtain ⟨ty, hty⟩ := hs
    apply hpositive s
    refine ⟨ty.2, ?_⟩
    intro i hi
    exact hty i hi

  let A0 : Set (unitInterval × Y) := {ty | ty.1 = (0 : unitInterval)}
  let A1 : Set (unitInterval × Y) := {ty | ty.1 = (1 : unitInterval)}
  have hA0 : IsClosed A0 := by
    change IsClosed {ty : unitInterval × Y | ty.1 = (0 : unitInterval)}
    exact isClosed_eq continuous_fst continuous_const
  have hA1 : IsClosed A1 := by
    change IsClosed {ty : unitInterval × Y | ty.1 = (1 : unitInterval)}
    exact isClosed_eq continuous_fst continuous_const
  have hA01 : Disjoint A0 A1 := by
    apply Set.disjoint_left.mpr
    intro ty h0 h1
    change ty.1 = (0 : unitInterval) at h0
    change ty.1 = (1 : unitInterval) at h1
    exact zero_ne_one (h0.symm.trans h1)
  have hA : IsClosed (A0 ∪ A1) := hA0.union hA1

  let snd0 : C(A0,Y) := {
    toFun := fun ty => ty.val.2
    continuous_toFun := continuous_snd.comp continuous_subtype_val }
  let snd1 : C(A1,Y) := {
    toFun := fun ty => ty.val.2
    continuous_toFun := continuous_snd.comp continuous_subtype_val }
  let f0 : C(A0,Z) := f.comp snd0
  let g1 : C(A1,Z) := g.comp snd1
  have hfg : ∀ ty (h0 : ty ∈ A0) (h1 : ty ∈ A1),
      f0 ⟨ty,h0⟩ = g1 ⟨ty,h1⟩ := by
    intro ty h0 h1
    exact (Set.disjoint_left.mp hA01 h0 h1).elim
  let endpoint : C(↥(A0 ∪ A1),Z) :=
    ClosedPasting.union A0 A1 hA0 hA1 f0 g1 hfg

  have hcompatible : ClosedCarrier.Compatible D Q (A0 ∪ A1) endpoint := by
    intro a i ha
    have haP : a.val.2 ∈ P i := ha
    rcases a.property with h0 | h1
    · rw [ClosedPasting.union_left A0 A1 hA0 hA1 f0 g1 hfg
        ⟨a.val,h0⟩]
      change f a.val.2 ∈ Q i
      exact hf i a.val.2 haP
    · rw [ClosedPasting.union_right A0 A1 hA0 hA1 f0 g1 hfg
        ⟨a.val,h1⟩]
      change g a.val.2 ∈ Q i
      exact hg i a.val.2 haP

  obtain ⟨F,hF,hFlabels⟩ :=
    ClosedCarrier.extend_finite_cover D Q hD hDcover hpositiveD hQext
      (A0 ∪ A1) hA endpoint hcompatible

  let H : f.Homotopy g := {
    toContinuousMap := F
    map_zero_left := by
      intro y
      calc
        F (0,y) = endpoint ⟨(0,y),Or.inl rfl⟩ := hF ⟨(0,y),Or.inl rfl⟩
        _ = f0 ⟨(0,y),rfl⟩ :=
          ClosedPasting.union_left A0 A1 hA0 hA1 f0 g1 hfg ⟨(0,y),rfl⟩
        _ = f y := rfl
    map_one_left := by
      intro y
      calc
        F (1,y) = endpoint ⟨(1,y),Or.inr rfl⟩ := hF ⟨(1,y),Or.inr rfl⟩
        _ = g1 ⟨(1,y),rfl⟩ :=
          ClosedPasting.union_right A0 A1 hA0 hA1 f0 g1 hfg ⟨(1,y),rfl⟩
        _ = g y := rfl }
  refine ⟨H, ?_⟩
  intro t i y hy
  change F (t,y) ∈ Q i
  apply hFlabels i (t,y)
  exact hy

/- With an empty prescribed domain, the same theorem gives a label-respecting
   map into the target cover.  This is useful when only a compatible starting
   map is needed and no endpoint data have yet been chosen. -/
theorem exists_label_respecting_map
    (P : V → Set Y) (Q : V → Set Z)
    (hP : ∀ i, IsClosed (P i))
    (hcover : (⋃ i, P i) = (Set.univ : Set Y))
    (hpositive : ∀ s : Finset V, (ClosedCarrier.joint P s).Nonempty →
      (ClosedCarrier.joint Q s).Nonempty)
    (hQext : ∀ s : Finset V, s.Nonempty →
      (ClosedCarrier.joint Q s).Nonempty →
        TietzeExtension.{u,w} (ClosedCarrier.joint Q s)) :
    ∃ F : C(Y,Z), ∀ i : V, ∀ y : Y, y ∈ P i → F y ∈ Q i := by
  let emptyMap : C((∅ : Set Y),Z) := {
    toFun := fun a => a.property.elim
    continuous_toFun := by
      apply continuous_iff_continuousAt.mpr
      intro a
      exact a.property.elim }
  obtain ⟨F,_,hF⟩ := ClosedCarrier.extend_finite_cover P Q hP hcover
    hpositive hQext (∅ : Set Y) isClosed_empty emptyMap (by
      intro a i ha
      exact a.property.elim)
  exact ⟨F,hF⟩

end RauzyN4.ClosedCarrierHomotopy
