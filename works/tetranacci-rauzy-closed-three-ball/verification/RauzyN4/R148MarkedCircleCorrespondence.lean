import RauzyN4.R148MarkedCircleArcs
import RauzyN4.R148CrosscutBoundaryExtension
import DifferentialGeometry.Topology.PlanarJordan.AmbientExtension

/-!
Whole embedded-circle correspondence at two arbitrary specified distinct
ordered marks.  Both complete complementary arcs are matched using the
same unit-interval parameter.  Their actual two-endpoint intersections
prove the full cross-piece equality needed for compact-union pasting.

For two curves already in Schoenflies.Plane, the resulting whole boundary
homeomorphism extends to that entire plane by the existing relative
Schoenflies theorem.  No whole abstract Cell/disk correspondence is assumed
or concluded.
-/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148MarkedCircleCorrespondence
open R148MarkedCircleArcs R148CrosscutBoundaryExtension
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- The entire embedded arc is matched by its original unit parameter. -/
def arcParameterHomeomorph {a b : X} {a' b' : Y}
    (α : Path a b) (α' : Path a' b')
    (hα : IsClosedEmbedding α) (hα' : IsClosedEmbedding α') :
    ↥(range α) ≃ₜ ↥(range α') :=
  hα.isEmbedding.toHomeomorph.symm.trans hα'.isEmbedding.toHomeomorph

theorem arcParameterHomeomorph_apply {a b : X} {a' b' : Y}
    (α : Path a b) (α' : Path a' b')
    (hα : IsClosedEmbedding α) (hα' : IsClosedEmbedding α')
    (t : unitInterval) :
    (arcParameterHomeomorph α α' hα hα'
      ⟨α t,mem_range_self t⟩ : Y) = α' t := by
  change (hα'.isEmbedding.toHomeomorph
    (hα.isEmbedding.toHomeomorph.symm ⟨α t,mem_range_self t⟩) : Y) = α' t
  rw [hα.isEmbedding.toHomeomorph_symm_apply]
  rfl

/-- Construct a whole-circle homeomorphism sending the two ordered marks
literally to the prescribed target marks.  The only geometric inputs are
the two actual circle embeddings and the distinct points on their ranges. -/
theorem exists_two_marked_circle_homeomorph
    (j : C(loopCircle,X)) (k : C(loopCircle,Y))
    (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k)
    (a b : X) (a' b' : Y)
    (ha : a ∈ range j) (hb : b ∈ range j) (hab : a ≠ b)
    (ha' : a' ∈ range k) (hb' : b' ∈ range k) (hab' : a' ≠ b') :
    ∃ e : ↥(range j) ≃ₜ ↥(range k),
      e ⟨a,ha⟩ = ⟨a',ha'⟩ ∧ e ⟨b,hb⟩ = ⟨b',hb'⟩ := by
  obtain ⟨α,β,hα,hβ,hcover,hmeet⟩ := exists_marked_arcs j hj a b ha hb hab
  obtain ⟨α',β',hα',hβ',hcover',hmeet'⟩ :=
    exists_marked_arcs k hk a' b' ha' hb' hab'
  let φ : ↥(range α) ≃ₜ ↥(range α') := arcParameterHomeomorph α α' hα hα'
  let ψ : ↥(range β) ≃ₜ ↥(range β') := arcParameterHomeomorph β β' hβ hβ'
  have hφ (t : unitInterval) : (φ ⟨α t,mem_range_self t⟩ : Y) = α' t :=
    arcParameterHomeomorph_apply α α' hα hα' t
  have hψ (t : unitInterval) : (ψ ⟨β t,mem_range_self t⟩ : Y) = β' t :=
    arcParameterHomeomorph_apply β β' hβ hβ' t
  have haα : a ∈ range α := ⟨0,α.source⟩
  have hbα : b ∈ range α := ⟨1,α.target⟩
  have haα' : a' ∈ range α' := ⟨0,α'.source⟩
  have hbα' : b' ∈ range α' := ⟨1,α'.target⟩
  have hφa : (φ ⟨a,haα⟩ : Y) = a' := by
    simpa only [α.source,α'.source] using hφ 0
  have hφb : (φ ⟨b,hbα⟩ : Y) = b' := by
    simpa only [α.target,α'.target] using hφ 1
  have hβα : range β ∩ range α = {b,a} := by
    calc
      range β ∩ range α = range α ∩ range β := inter_comm _ _
      _ = {a,b} := hmeet
      _ = {b,a} := pair_comm _ _
  have hβα' : range β' ∩ range α' = {b',a'} := by
    calc
      range β' ∩ range α' = range α' ∩ range β' := inter_comm _ _
      _ = {a',b'} := hmeet'
      _ = {b',a'} := pair_comm _ _
  have hcross (x : ↥(range α)) (y : ↥(range β)) :
      (x : X) = (y : X) ↔ (φ x : Y) = (ψ y : Y) := by
    rcases y with ⟨_,⟨t,rfl⟩⟩
    rw [hψ t]
    exact boundary_parameter_eq_iff (range α) (range α') φ
      b a b' a' hbα haα hbα' haα' hφb hφa
      β β' hβ hβ' hβα hβα' x t
  obtain ⟨H,hHα,_hHβ⟩ := glue_compact_union_homeomorph
    (range α) (range β) (range α') (range β')
    (isCompact_range α.continuous) (isCompact_range β.continuous) φ ψ hcross
  let e : ↥(range j) ≃ₜ ↥(range k) :=
    (Homeomorph.setCongr hcover.symm).trans
      (H.trans (Homeomorph.setCongr hcover'))
  have hαj : range α ⊆ range j := by
    rw [← hcover]
    exact subset_union_left
  have heα (x : ↥(range α)) :
      (e ⟨(x : X),hαj x.property⟩ : Y) = (φ x : Y) := by
    change (H (Set.inclusion subset_union_left x) : Y) = (φ x : Y)
    exact congrArg (fun z : ↥(range α' ∪ range β') => (z : Y)) (hHα x)
  refine ⟨e,?_,?_⟩
  · apply Subtype.ext
    exact (heα ⟨a,haα⟩).trans hφa
  · apply Subtype.ext
    exact (heα ⟨b,hbα⟩).trans hφb

/-- If both actual circles already lie in the genuine Euclidean plane,
extend the newly constructed whole-circle correspondence to a plane
homeomorphism.  The complete circle map and both ordered marks are retained.
This makes no identification of an abstract BoundarySpace with the plane. -/
theorem exists_two_marked_plane_homeomorph
    (j k : C(loopCircle,Schoenflies.Plane))
    (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k)
    (a b a' b' : Schoenflies.Plane)
    (ha : a ∈ range j) (hb : b ∈ range j) (hab : a ≠ b)
    (ha' : a' ∈ range k) (hb' : b' ∈ range k) (hab' : a' ≠ b') :
    ∃ (e : ↥(range j) ≃ₜ ↥(range k))
      (F : Schoenflies.Plane ≃ₜ Schoenflies.Plane),
      (∀ z : ↥(range j), F z = (e z : Schoenflies.Plane)) ∧
      F '' range j = range k ∧ F a = a' ∧ F b = b' := by
  obtain ⟨e,hea,heb⟩ := exists_two_marked_circle_homeomorph
    j k hj hk a b a' b' ha hb hab ha' hb' hab'
  have hJ : Schoenflies.IsJordanCurve (range j) :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
      (by norm_num : (1 : ℝ) ≠ 0) hj.isEmbedding
  have hK : Schoenflies.IsJordanCurve (range k) :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
      (by norm_num : (1 : ℝ) ≠ 0) hk.isEmbedding
  obtain ⟨F,hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph hJ hK e
  refine ⟨e,F,hF,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      rw [hF ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      refine ⟨(x : Schoenflies.Plane),x.property,?_⟩
      exact (hF x).trans (congrArg Subtype.val hx)
  · exact (hF ⟨a,ha⟩).trans (congrArg Subtype.val hea)
  · exact (hF ⟨b,hb⟩).trans (congrArg Subtype.val heb)

end RauzyN4.R148MarkedCircleCorrespondence
