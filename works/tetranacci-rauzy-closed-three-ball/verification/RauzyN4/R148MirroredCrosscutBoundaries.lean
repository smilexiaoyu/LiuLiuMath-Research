import RauzyN4.R148ProtectedJordanSubdivision
import RauzyN4.R148MarkedCircleCorrespondence
import DifferentialGeometry.Topology.PlanarJordan.Crosscut
import DifferentialGeometry.Topology.PlanarJordan.SmoothArc

/-!
Mirror one arbitrary actual BinarySplit through its entire parent-circle
boundary correspondence and the same parameter on its whole crosscut.
The two whole child circles are recognized after their graph images lie
in the genuine plane. Existing planar arc/cut-pair uniqueness proves that
these images are exactly the two corresponding complete crosscut circles,
with a possible exchange of the parent-arc labels.

No map on the abstract parent interior is assumed or constructed.
-/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148MirroredCrosscutBoundaries
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148CrosscutBoundaryExtension
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

section GraphImages
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {G : Set X} {G' : Set Y}

/-- Ambient image of a whole subset under the actual graph homeomorphism.
Subsets of G are represented by their complete subtype preimages. -/
def carrierImage (H : ↥G ≃ₜ ↥G') (A : Set X) : Set Y :=
  (fun x : ↥G => (H x : Y)) '' ((Subtype.val : ↥G → X) ⁻¹' A)

theorem carrierImage_union (H : ↥G ≃ₜ ↥G') (A B : Set X) :
    carrierImage H (A ∪ B) = carrierImage H A ∪ carrierImage H B := by
  unfold carrierImage
  rw [preimage_union,image_union]

theorem carrierImage_inter (H : ↥G ≃ₜ ↥G') (A B : Set X) :
    carrierImage H (A ∩ B) = carrierImage H A ∩ carrierImage H B := by
  have hi : Function.Injective (fun x : ↥G => (H x : Y)) := by
    intro x y he
    exact H.injective (Subtype.ext he)
  unfold carrierImage
  rw [preimage_inter,image_inter hi]

/-- The ambient carrier equality is exactly the whole-subtype image
equality. It does not mean correspondence only at selected points. -/
theorem image_preimage_eq_carrierImage (H : ↥G ≃ₜ ↥G') (A : Set X) :
    H '' ((Subtype.val : ↥G → X) ⁻¹' A) =
      (Subtype.val : ↥G' → Y) ⁻¹' carrierImage H A := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨x,hx,Subtype.ext hxy⟩

/-- Map every actual circle parameter through the whole graph map. -/
def mappedCircle (H : ↥G ≃ₜ ↥G') (j : C(loopCircle,X))
    (hjG : range j ⊆ G) : C(loopCircle,Y) where
  toFun t := (H ⟨j t,hjG (mem_range_self t)⟩ : Y)
  continuous_toFun := continuous_subtype_val.comp
    (H.continuous.comp (j.continuous.subtype_mk (fun t => hjG (mem_range_self t))))

theorem mappedCircle_embedded (H : ↥G ≃ₜ ↥G') (j : C(loopCircle,X))
    (hjG : range j ⊆ G) (hj : IsClosedEmbedding j) :
    IsClosedEmbedding (mappedCircle H j hjG) := by
  have hi : Function.Injective (mappedCircle H j hjG) := by
    intro s t he
    apply hj.injective
    exact congrArg (fun z : ↥G => (z : X)) (H.injective (Subtype.ext he))
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (mappedCircle H j hjG).continuous hi (mappedCircle H j hjG).continuous.isClosedMap

theorem range_mappedCircle (H : ↥G ≃ₜ ↥G') (j : C(loopCircle,X))
    (hjG : range j ⊆ G) :
    range (mappedCircle H j hjG) = carrierImage H (range j) := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨⟨j t,hjG (mem_range_self t)⟩,mem_range_self t,rfl⟩
  · rintro ⟨⟨x,hxG⟩,⟨t,rfl⟩,he⟩
    exact ⟨t,he⟩

end GraphImages

section PlanarRecognition
open Schoenflies
open DifferentialGeometry.Topology.PlanarJordan

/-- A complete Jordan circle in the actual planar theta graph, containing
the whole cut, is exactly cut plus one of the two complete parent arcs.
The complementary child arc and both arc identifications are proved from
genuine cut-pair uniqueness, not provided as a caller certificate. -/
theorem jordan_circle_in_theta
    {C K A₀ A₁ D : Set Schoenflies.Plane} {a b : Schoenflies.Plane}
    (hK : IsArcBetween K a b) (hpair : IsCutPair C a b A₀ A₁)
    (hD : IsJordanCurve D) (hKD : K ⊆ D) (hDsub : D ⊆ C ∪ K) :
    D = A₀ ∪ K ∨ D = A₁ ∪ K := by
  have haD : a ∈ D := hKD hK.left_mem
  have hbD : b ∈ D := hKD hK.right_mem
  have hab : a ≠ b := by
    obtain ⟨f,_,hi,_,hf0,hf1⟩ := hK
    intro he
    exact zero_ne_one (hi Schoenflies.zero_mem_I Schoenflies.one_mem_I
      (hf0.trans (he.trans hf1.symm)))
  obtain ⟨B₀,B₁,hchild⟩ := exists_isCutPair hD haD hbD hab
  have hcomplement : ∃ L : Set Schoenflies.Plane,
      IsArcBetween L a b ∧ K ∪ L = D ∧ K ∩ L = {a,b} := by
    rcases hK.eq_fst_or_eq_snd_of_subset hKD hchild with hKB | hKB
    · refine ⟨B₁,hchild.snd,?_,?_⟩
      · rw [hKB]
        exact hchild.union_eq
      · rw [hKB]
        exact hchild.inter_eq
    · refine ⟨B₀,hchild.fst,?_,?_⟩
      · rw [hKB,union_comm]
        exact hchild.union_eq
      · rw [hKB,inter_comm]
        exact hchild.inter_eq
  obtain ⟨L,hL,hcover,hmeet⟩ := hcomplement
  have hLC : L ⊆ C := by
    intro z hz
    by_cases he : z ∈ ({a,b} : Set Schoenflies.Plane)
    · rcases he with rfl | he
      · exact hpair.fst_subset hpair.fst.left_mem
      · rw [mem_singleton_iff] at he
        exact he ▸ hpair.fst_subset hpair.fst.right_mem
    · rcases hDsub (hcover.subset (Or.inr hz)) with hzC | hzK
      · exact hzC
      · exact False.elim (he (hmeet.subset ⟨hzK,hz⟩))
  rcases hL.eq_fst_or_eq_snd_of_subset hLC hpair with hL₀ | hL₁
  · left
    rw [← hcover,hL₀,union_comm]
  · right
    rw [← hcover,hL₁,union_comm]

/-- Two actual child circles in the theta graph identify the complete
standard pair, allowing only a swap. Equal labels are excluded by the
whole meet and by a parent arc having a genuine nonendpoint point. -/
theorem jordan_pair_in_theta
    {C K A₀ A₁ D₀ D₁ : Set Schoenflies.Plane} {a b : Schoenflies.Plane}
    (hK : IsArcBetween K a b) (hpair : IsCutPair C a b A₀ A₁)
    (hKC : K ∩ C = {a,b})
    (hD₀ : IsJordanCurve D₀) (hD₁ : IsJordanCurve D₁)
    (hun : D₀ ∪ D₁ = C ∪ K) (hin : D₀ ∩ D₁ = K) :
    (D₀ = A₀ ∪ K ∧ D₁ = A₁ ∪ K) ∨
      (D₀ = A₁ ∪ K ∧ D₁ = A₀ ∪ K) := by
  have hKD₀ : K ⊆ D₀ := hin.symm.subset.trans inter_subset_left
  have hKD₁ : K ⊆ D₁ := hin.symm.subset.trans inter_subset_right
  have h₀ := jordan_circle_in_theta hK hpair hD₀ hKD₀
    (subset_union_left.trans hun.subset)
  have h₁ := jordan_circle_in_theta hK hpair hD₁ hKD₁
    (subset_union_right.trans hun.subset)
  have no_repeat (A : Set Schoenflies.Plane) (hA : IsArcBetween A a b)
      (hAC : A ⊆ C) (h₀A : D₀ = A ∪ K) (h₁A : D₁ = A ∪ K) : False := by
    apply hA.not_subset_pair
    intro z hz
    have hz₀ : z ∈ D₀ := by
      rw [h₀A]
      exact Or.inl hz
    have hz₁ : z ∈ D₁ := by
      rw [h₁A]
      exact Or.inl hz
    have hzK : z ∈ K := hin.subset ⟨hz₀,hz₁⟩
    exact hKC.subset ⟨hzK,hAC hz⟩
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact False.elim (no_repeat A₀ hpair.fst hpair.fst_subset h₀ h₁)
  · exact Or.inl ⟨h₀,h₁⟩
  · exact Or.inr ⟨h₀,h₁⟩
  · exact False.elim (no_repeat A₁ hpair.snd hpair.snd_subset h₀ h₁)

/-- Once the whole circles have been recognized, the existing genuine
planar crosscut theorem supplies the actual two bounded domains and the
whole closed-cover equalities. -/
theorem recognized_crosscut_regions
    {C K A₀ A₁ D₀ D₁ : Set Schoenflies.Plane} {a b : Schoenflies.Plane}
    (hC : IsJordanCurve C) (hK : IsArcBetween K a b)
    (hpair : IsCutPair C a b A₀ A₁) (hKI : K \ {a,b} ⊆ inside C)
    (hpieces : (D₀ = A₀ ∪ K ∧ D₁ = A₁ ∪ K) ∨
      (D₀ = A₁ ∪ K ∧ D₁ = A₀ ∪ K)) :
    (inside C \ K = inside D₀ ∪ inside D₁) ∧
      Disjoint (inside D₀) (inside D₁) ∧
      closure (inside D₀) ∪ closure (inside D₁) = closure (inside C) ∧
      closure (inside D₀) ∩ closure (inside D₁) = K := by
  obtain ⟨hpart,hdis,_,_⟩ := crosscut_regions hC hK hpair hKI
  obtain ⟨hclun,hclin⟩ := closed_crosscut_regions hC hK hpair hKI
  have hCcl : C ∪ inside C = closure (inside C) := by
    rw [(IsRegionOf.inside C).closure_eq (jordan_curve_theorem hC),union_comm]
  have hclun' := hclun.trans hCcl
  rcases hpieces with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [h₀,h₁]
    exact ⟨hpart,hdis,hclun',hclin⟩
  · rw [h₀,h₁]
    refine ⟨?_,hdis.symm,?_,?_⟩
    · rw [union_comm]
      exact hpart
    · rw [union_comm]
      exact hclun'
    · rw [inter_comm]
      exact hclin

end PlanarRecognition

theorem split_a_on_parent {P : Cell} (S : BinarySplit P) : S.a ∈ range P.circle :=
  (S.parent_meet.symm.subset (Or.inl rfl)).2

theorem split_b_on_parent {P : Cell} (S : BinarySplit P) : S.b ∈ range P.circle :=
  (S.parent_meet.symm.subset (Or.inr rfl)).2

theorem split_left_circle_in_graph {P : Cell} (S : BinarySplit P) :
    range S.left.circle ⊆ range P.circle ∪ range S.cut :=
  subset_union_left.trans S.circle_union.subset

theorem split_right_circle_in_graph {P : Cell} (S : BinarySplit P) :
    range S.right.circle ⊆ range P.circle ∪ range S.cut :=
  subset_union_right.trans S.circle_union.subset

/-- Derived whole graph and actual planar child boundaries for one
arbitrary supplied split. The two children are labelled by their source
images; canonical parent-arc labels may be exchanged. -/
structure MirroredCrosscutData (P : Cell) (S : BinarySplit P)
    (k : C(loopCircle,Schoenflies.Plane))
    (e : ↥(range P.circle) ≃ₜ ↥(range k))
    (a' b' : Schoenflies.Plane) (η' : Path a' b') where
  graphHomeomorph : ↥(range P.circle ∪ range S.cut) ≃ₜ ↥(range k ∪ range η')
  parent_eq : ∀ x : ↥(range P.circle),
    graphHomeomorph (Set.inclusion subset_union_left x) =
      Set.inclusion subset_union_left (e x)
  cut_eq : ∀ t : unitInterval,
    graphHomeomorph ⟨S.cut t,Or.inr (mem_range_self t)⟩ =
      ⟨η' t,Or.inr (mem_range_self t)⟩
  leftCircle : C(loopCircle,Schoenflies.Plane)
  rightCircle : C(loopCircle,Schoenflies.Plane)
  leftEmbedded : IsClosedEmbedding leftCircle
  rightEmbedded : IsClosedEmbedding rightCircle
  leftImage : carrierImage graphHomeomorph (range S.left.circle) = range leftCircle
  rightImage : carrierImage graphHomeomorph (range S.right.circle) = range rightCircle
  leftJordan : Schoenflies.IsJordanCurve (range leftCircle)
  rightJordan : Schoenflies.IsJordanCurve (range rightCircle)
  parentArc0 : Set Schoenflies.Plane
  parentArc1 : Set Schoenflies.Plane
  cutPair : Schoenflies.IsCutPair (range k) a' b' parentArc0 parentArc1
  paired_circles :
    (range leftCircle = parentArc0 ∪ range η' ∧
      range rightCircle = parentArc1 ∪ range η') ∨
    (range leftCircle = parentArc1 ∪ range η' ∧
      range rightCircle = parentArc0 ∪ range η')
  circle_union : range leftCircle ∪ range rightCircle = range k ∪ range η'
  circle_meet : range leftCircle ∩ range rightCircle = range η'
  residual : Schoenflies.inside (range k) \ range η' =
    Schoenflies.inside (range leftCircle) ∪ Schoenflies.inside (range rightCircle)
  child_disjoint : Disjoint (Schoenflies.inside (range leftCircle))
    (Schoenflies.inside (range rightCircle))
  left_in : Schoenflies.inside (range leftCircle) ⊆ Schoenflies.inside (range k)
  right_in : Schoenflies.inside (range rightCircle) ⊆ Schoenflies.inside (range k)
  closure_union : closure (Schoenflies.inside (range leftCircle)) ∪
    closure (Schoenflies.inside (range rightCircle)) = closure (Schoenflies.inside (range k))
  closure_meet : closure (Schoenflies.inside (range leftCircle)) ∩
    closure (Schoenflies.inside (range rightCircle)) = range η'

/-- Literal whole-subtype image of the original left child circle. -/
theorem MirroredCrosscutData.left_whole_image
    {P : Cell} {S : BinarySplit P} {k : C(loopCircle,Schoenflies.Plane)}
    {e : ↥(range P.circle) ≃ₜ ↥(range k)}
    {a' b' : Schoenflies.Plane} {η' : Path a' b'}
    (D : MirroredCrosscutData P S k e a' b' η') :
    D.graphHomeomorph ''
      ((Subtype.val : ↥(range P.circle ∪ range S.cut) → BoundarySpace) ⁻¹'
        range S.left.circle) =
      (Subtype.val : ↥(range k ∪ range η') → Schoenflies.Plane) ⁻¹'
        range D.leftCircle := by
  rw [image_preimage_eq_carrierImage,D.leftImage]

/-- Literal whole-subtype image of the original right child circle. -/
theorem MirroredCrosscutData.right_whole_image
    {P : Cell} {S : BinarySplit P} {k : C(loopCircle,Schoenflies.Plane)}
    {e : ↥(range P.circle) ≃ₜ ↥(range k)}
    {a' b' : Schoenflies.Plane} {η' : Path a' b'}
    (D : MirroredCrosscutData P S k e a' b' η') :
    D.graphHomeomorph ''
      ((Subtype.val : ↥(range P.circle ∪ range S.cut) → BoundarySpace) ⁻¹'
        range S.right.circle) =
      (Subtype.val : ↥(range k ∪ range η') → Schoenflies.Plane) ⁻¹'
        range D.rightCircle := by
  rw [image_preimage_eq_carrierImage,D.rightImage]

/-- Derive the whole graph and both complete planar child boundaries.
Only a supplied parent boundary homeomorphism and a genuine prescribed
planar inside crosscut are inputs. Target endpoint intersection and all
child-circle and closed-region correspondences are proved. -/
theorem exists_mirrored_crosscut_boundaries
    (P : Cell) (S : BinarySplit P)
    (k : C(loopCircle,Schoenflies.Plane)) (hk : IsClosedEmbedding k)
    (e : ↥(range P.circle) ≃ₜ ↥(range k))
    (a' b' : Schoenflies.Plane) (η' : Path a' b') (hη' : IsClosedEmbedding η')
    (hea : (e ⟨S.a,split_a_on_parent S⟩ : Schoenflies.Plane) = a')
    (heb : (e ⟨S.b,split_b_on_parent S⟩ : Schoenflies.Plane) = b')
    (hint : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      η' t ∈ Schoenflies.inside (range k)) :
    Nonempty (MirroredCrosscutData P S k e a' b' η') := by
  have ha' : a' ∈ range k := hea ▸ (e ⟨S.a,split_a_on_parent S⟩).property
  have hb' : b' ∈ range k := heb ▸ (e ⟨S.b,split_b_on_parent S⟩).property
  have hab' : a' ≠ b' := by
    intro he
    apply S.distinct
    exact congrArg Subtype.val (e.injective (Subtype.ext (hea.trans (he.trans heb.symm))))
  have hK : Schoenflies.IsArcBetween (range η') a' b' := by
    simpa only [η'.source,η'.target] using
      Schoenflies.isArcBetween_range_of_isEmbedding hη'.isEmbedding
  have hKI : range η' \ {a',b'} ⊆ Schoenflies.inside (range k) := by
    rintro x ⟨⟨t,rfl⟩,hn⟩
    exact hint t
      (fun ht => hn (Or.inl ((congrArg η' ht).trans η'.source)))
      (fun ht => hn (Or.inr ((congrArg η' ht).trans η'.target)))
  have hmeet' : range η' ∩ range k = {a',b'} :=
    DifferentialGeometry.Topology.PlanarJordan.arc_inter_curve_eq_pair hK ha' hb' hKI
  obtain ⟨H,hHP,hHcut⟩ := exists_crosscut_boundary_extension
    (range P.circle) (range k) (isCompact_range P.circle.continuous)
    (isCompact_range k.continuous) e S.a S.b a' b'
    (split_a_on_parent S) (split_b_on_parent S) ha' hb' hea heb
    S.cut η' S.embedded hη' S.parent_meet hmeet'
  have hParentImage : carrierImage H (range P.circle) = range k := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he : (H x : Schoenflies.Plane) =
          (e ⟨(x : BoundarySpace),hx⟩ : Schoenflies.Plane) :=
        congrArg (fun z : ↥(range k ∪ range η') => (z : Schoenflies.Plane))
          (hHP ⟨(x : BoundarySpace),hx⟩)
      change (H x : Schoenflies.Plane) ∈ range k
      rw [he]
      exact (e ⟨(x : BoundarySpace),hx⟩).property
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      refine ⟨Set.inclusion subset_union_left x,x.property,?_⟩
      exact (congrArg (fun z : ↥(range k ∪ range η') => (z : Schoenflies.Plane))
        (hHP x)).trans (congrArg Subtype.val hx)
  have hCutImage : carrierImage H (range S.cut) = range η' := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht⟩ := hx
      have he : x = ⟨S.cut t,Or.inr (mem_range_self t)⟩ := Subtype.ext ht.symm
      refine ⟨t,?_⟩
      rw [he]
      exact (congrArg (fun z : ↥(range k ∪ range η') => (z : Schoenflies.Plane))
        (hHcut t)).symm
    · rintro ⟨t,rfl⟩
      refine ⟨⟨S.cut t,Or.inr (mem_range_self t)⟩,mem_range_self t,?_⟩
      exact congrArg (fun z : ↥(range k ∪ range η') => (z : Schoenflies.Plane)) (hHcut t)
  let k₀ := mappedCircle H S.left.circle (split_left_circle_in_graph S)
  let k₁ := mappedCircle H S.right.circle (split_right_circle_in_graph S)
  have hk₀ : IsClosedEmbedding k₀ :=
    mappedCircle_embedded H S.left.circle (split_left_circle_in_graph S) S.left.embedded
  have hk₁ : IsClosedEmbedding k₁ :=
    mappedCircle_embedded H S.right.circle (split_right_circle_in_graph S) S.right.embedded
  have hr₀ : range k₀ = carrierImage H (range S.left.circle) :=
    range_mappedCircle H S.left.circle (split_left_circle_in_graph S)
  have hr₁ : range k₁ = carrierImage H (range S.right.circle) :=
    range_mappedCircle H S.right.circle (split_right_circle_in_graph S)
  have hun : range k₀ ∪ range k₁ = range k ∪ range η' := by
    rw [hr₀,hr₁,← carrierImage_union,S.circle_union,carrierImage_union,
      hParentImage,hCutImage]
  have hin : range k₀ ∩ range k₁ = range η' := by
    rw [hr₀,hr₁,← carrierImage_inter,S.circle_meet,hCutImage]
  have hJ : Schoenflies.IsJordanCurve (range k) :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
      (by norm_num : (1 : ℝ) ≠ 0) hk.isEmbedding
  have hJ₀ : Schoenflies.IsJordanCurve (range k₀) :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
      (by norm_num : (1 : ℝ) ≠ 0) hk₀.isEmbedding
  have hJ₁ : Schoenflies.IsJordanCurve (range k₁) :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
      (by norm_num : (1 : ℝ) ≠ 0) hk₁.isEmbedding
  obtain ⟨A₀,A₁,hpair⟩ := Schoenflies.exists_isCutPair hJ ha' hb' hab'
  have hpieces := jordan_pair_in_theta hK hpair hmeet' hJ₀ hJ₁ hun hin
  obtain ⟨hpart,hdis,hclun,hclin⟩ := recognized_crosscut_regions hJ hK hpair hKI hpieces
  have h₀in : Schoenflies.inside (range k₀) ⊆ Schoenflies.inside (range k) := by
    intro x hx
    exact (hpart.symm.subset (Or.inl hx)).1
  have h₁in : Schoenflies.inside (range k₁) ⊆ Schoenflies.inside (range k) := by
    intro x hx
    exact (hpart.symm.subset (Or.inr hx)).1
  exact ⟨{
    graphHomeomorph := H, parent_eq := hHP, cut_eq := hHcut
    leftCircle := k₀, rightCircle := k₁, leftEmbedded := hk₀, rightEmbedded := hk₁
    leftImage := hr₀.symm, rightImage := hr₁.symm, leftJordan := hJ₀, rightJordan := hJ₁
    parentArc0 := A₀, parentArc1 := A₁, cutPair := hpair, paired_circles := hpieces
    circle_union := hun, circle_meet := hin, residual := hpart, child_disjoint := hdis
    left_in := h₀in, right_in := h₁in, closure_union := hclun, closure_meet := hclin }⟩

end RauzyN4.R148MirroredCrosscutBoundaries
