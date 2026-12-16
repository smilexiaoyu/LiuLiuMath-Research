import RauzyN4.R148SlitAnnulusBridges
import RauzyN4.R148CrosscutCirclePair

/-! Exact geometry of two bridges and a connecting arc. The same actual
paths will serve both as a crosscut outside the inner cell and as the two
candidate crosscuts of the parent. No side-identification is assumed. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148BridgeCrosscutGeometry
open R148FiniteJordanProtection R148CellBridges R148SlitAnnulusBridges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {X : Type} [MetricSpace X]

theorem symm_injective {a b : X} (γ : Path a b) (hγ : Function.Injective γ) :
    Function.Injective γ.symm := by
  intro s t he
  apply Subtype.ext
  have h := congrArg Subtype.val (hγ he)
  change 1-(s:ℝ) = 1-(t:ℝ) at h
  linarith

theorem three_paths {a b c d : X} (α : Path a b) (β : Path b c) (γ : Path c d)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hγ : Function.Injective γ)
    (hab : range α ∩ range β ⊆ {b}) (hbc : range β ∩ range γ ⊆ {c})
    (hac : Disjoint (range α) (range γ)) : IsClosedEmbedding (α.trans (β.trans γ)) := by
  have hrest : range α ∩ range (β.trans γ) ⊆ {b} := by
    rw [Path.trans_range]
    rintro z ⟨ha,hb|hc⟩
    · exact hab ⟨ha,hb⟩
    · exact False.elim (disjoint_left.mp hac ha hc)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (α.trans (β.trans γ)).continuous
    (injective_trans hα (injective_trans hβ hγ hbc) hrest)
    (α.trans (β.trans γ)).continuous.isClosedMap

variable {P D : Cell}

theorem Bridge.avoids_inner (T : Bridge P D) : Disjoint (range T.path) D.inside := by
  apply disjoint_left.mpr
  intro z ht hi
  have he : z = T.b := T.inner_meet.subset ⟨ht,subset_closure hi⟩
  exact disjoint_left.mp (circle_not_inside D) T.b_circle (he ▸ hi)

theorem Bridge.meets_parent (T : Bridge P D) :
    range T.path ∩ range P.circle = {T.a} := by
  apply Subset.antisymm
  · rintro z ⟨ht,hc⟩
    exact T.outer_meet.subset ⟨ht,fun hi => disjoint_left.mp (circle_not_inside P) hc hi⟩
  · rintro z rfl
    exact ⟨⟨0,T.path.source⟩,T.a_circle⟩

/-- A connecting arc on the parent circle creates a genuine crosscut of
D's EXTERIOR, whose whole image is the two bridges and that parent arc. -/
theorem exterior_crosscut (T S : Bridge P D)
    (hTS : Disjoint (range T.path) (range S.path))
    (τ : Path T.a S.a) (hτ : IsClosedEmbedding τ) (hτP : range τ ⊆ range P.circle)
    (hDP : D.closed ⊆ P.inside) :
    ∃ A : Path T.b S.b, IsClosedEmbedding A ∧
      range A = range T.path ∪ range τ ∪ range S.path ∧
      range A ⊆ closure D.outside ∧ range A ∩ range D.circle = {T.b,S.b} := by
  let A := T.path.symm.trans (τ.trans S.path)
  have htl : range T.path.symm ∩ range τ ⊆ {T.a} := by
    rw [Path.symm_range]
    rintro z ⟨ht,hl⟩
    exact (Bridge.meets_parent T).subset ⟨ht,hτP hl⟩
  have hls : range τ ∩ range S.path ⊆ {S.a} := by
    rintro z ⟨hl,hs⟩
    exact (Bridge.meets_parent S).subset ⟨hs,hτP hl⟩
  have hA : IsClosedEmbedding A := three_paths T.path.symm τ S.path
    (symm_injective T.path T.embedded.injective) hτ.injective S.embedded.injective
    htl hls (by simpa only [Path.symm_range] using hTS)
  have hr : range A = range T.path ∪ range τ ∪ range S.path := by
    rw [Path.trans_range,Path.symm_range,Path.trans_range,union_assoc]
  have hτD : Disjoint (range τ) D.closed := disjoint_left.mpr
    (fun z hl hd => disjoint_left.mp (circle_not_inside P) (hτP hl) (hDP hd))
  refine ⟨A,hA,hr,?_,?_⟩
  · rw [hr,D.outside_closure]
    rintro z ((ht|hl)|hs)
    · exact fun hi => disjoint_left.mp (Bridge.avoids_inner T) ht hi
    · exact fun hi => disjoint_left.mp hτD hl (subset_closure hi)
    · exact fun hi => disjoint_left.mp (Bridge.avoids_inner S) hs hi
  · apply Subset.antisymm
    · rintro z ⟨ht,hc⟩
      rw [hr] at ht
      rcases ht with (ht|hl)|hs
      · exact Or.inl (T.inner_meet.subset ⟨ht,circle_subset_closed D hc⟩)
      · exact False.elim (disjoint_left.mp hτD hl (circle_subset_closed D hc))
      · exact Or.inr (S.inner_meet.subset ⟨hs,circle_subset_closed D hc⟩)
    · rintro z (rfl|rfl)
      · exact ⟨⟨0,A.source⟩,T.b_circle⟩
      · exact ⟨⟨1,A.target⟩,S.b_circle⟩

/-- A connecting arc on the inner circle instead creates a crosscut of P. -/
theorem parent_crosscut (T S : Bridge P D)
    (hTS : Disjoint (range T.path) (range S.path))
    (μ : Path T.b S.b) (hμ : Function.Injective μ) (hμD : range μ ⊆ range D.circle)
    (hDP : D.closed ⊆ P.inside) :
    ∃ η : Path T.a S.a, IsClosedEmbedding η ∧
      range η = range T.path ∪ range μ ∪ range S.path ∧
      range η ⊆ P.closed ∧ range η ∩ range P.circle = {T.a,S.a} := by
  let η := T.path.trans (μ.trans S.path.symm)
  have htm : range T.path ∩ range μ ⊆ {T.b} := by
    rintro z ⟨ht,hm⟩
    exact T.inner_meet.subset ⟨ht,circle_subset_closed D (hμD hm)⟩
  have hms : range μ ∩ range S.path.symm ⊆ {S.b} := by
    rw [Path.symm_range]
    rintro z ⟨hm,hs⟩
    exact S.inner_meet.subset ⟨hs,circle_subset_closed D (hμD hm)⟩
  have hη : IsClosedEmbedding η := three_paths T.path μ S.path.symm
    T.embedded.injective hμ (symm_injective S.path S.embedded.injective) htm hms
    (by simpa only [Path.symm_range] using hTS)
  have hr : range η = range T.path ∪ range μ ∪ range S.path := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range,union_assoc]
  have hμP : range μ ⊆ P.inside := hμD.trans ((circle_subset_closed D).trans hDP)
  refine ⟨η,hη,hr,?_,?_⟩
  · rw [hr]
    exact union_subset (union_subset T.carrier_in (hμP.trans subset_closure)) S.carrier_in
  · apply Subset.antisymm
    · rintro z ⟨hz,hc⟩
      rw [hr] at hz
      rcases hz with (ht|hm)|hs
      · exact Or.inl ((Bridge.meets_parent T).subset ⟨ht,hc⟩)
      · exact False.elim (disjoint_left.mp (circle_not_inside P) hc (hμP hm))
      · exact Or.inr ((Bridge.meets_parent S).subset ⟨hs,hc⟩)
    · rintro z (rfl|rfl)
      · exact ⟨⟨0,η.source⟩,T.a_circle⟩
      · exact ⟨⟨1,η.target⟩,S.a_circle⟩

end RauzyN4.R148BridgeCrosscutGeometry
