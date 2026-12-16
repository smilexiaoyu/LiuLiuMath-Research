import RauzyN4.OriginalLocalH1SeparationObstruction

/-! A positive two-cell point joint is NOT an actual complete original germ.
Both full cells have nonempty punctured sides; their closed wedge would force
nonzero local H1, contradicting the verified original all-point local H1.
This removes a spurious branch rather than extrapolating a finite row table. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 10000000

/-- Every unchanged complete placed cell has a point away from any marker. -/
theorem placed_exists_away (c : Cell) (q : R4) : ∃ a ∈ placed c, a ≠ q := by
  obtain ⟨u,hu,v,hv,huv⟩ := Parents.original_parents_nontrivial c.1
  have huneq : proj c.2 + u ≠ proj c.2 + v := fun h => huv (add_left_cancel h)
  by_cases hq : proj c.2 + u = q
  · exact ⟨proj c.2+v,⟨v,hv,rfl⟩,fun he => huneq (hq.trans he.symm)⟩
  · exact ⟨proj c.2+u,⟨u,hu,rfl⟩,hq⟩

/-- Keep the entire UNION carrier and its actual marked common point. -/
theorem point_pair_local_H1_not_zero (i : Fin 1220)
    (hc : (Table.row i).members.toFinset.card = 2)
    (hp : (Table.row i).common ∈ Data.singletonIds)
    (q : K i) (hq : q.val ∈ contact (Table.row i).common) :
    ¬ IsZero (integralLocalHomology 1 q) := by
  intro hz
  letI : Subsingleton (integralLocalHomology 1 q) := ModuleCat.subsingleton_of_isZero hz
  obtain ⟨c,d,hcd,hcells⟩ := Finset.card_eq_two.mp hc
  have hm (e : Cell) : e ∈ (Table.row i).members ↔ e = c ∨ e = d := by
    rw [← List.mem_toFinset,hcells]
    simp
  have hcm : c ∈ (Table.row i).members := (hm c).mpr (Or.inl rfl)
  have hdm : d ∈ (Table.row i).members := (hm d).mpr (Or.inr rfl)
  have hqv : q.val = contactPoint (Table.row i).common := by
    simpa only [contact_singleton hp,mem_singleton_iff] using hq
  have hinter (y : R4) (hyc : y ∈ placed c) (hyd : y ∈ placed d) : y = q.val := by
    have hy : y ∈ joint (Table.row i).members := by
      refine ⟨placed_plane c hyc,?_⟩
      intro e he
      rcases (hm e).mp he with rfl | rfl
      · exact hyc
      · exact hyd
    rw [(Table.row i).full_joint,contact_singleton hp] at hy
    exact (mem_singleton_iff.mp hy).trans hqv.symm
  let A : Set (K i) := Subtype.val ⁻¹' placed c
  let B : Set (K i) := Subtype.val ⁻¹' placed d
  have hA : IsClosed A := (placed_compact c).isClosed.preimage continuous_subtype_val
  have hB : IsClosed B := (placed_compact d).isClosed.preimage continuous_subtype_val
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp y.property
    rcases (hm e).mp he with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  have hAB : A ∩ B ⊆ {q} := by
    intro y hy
    exact mem_singleton_iff.mpr (Subtype.ext (hinter y.val hy.1 hy.2))
  obtain ⟨a,ha,haq⟩ := placed_exists_away c q.val
  obtain ⟨b,hb,hbq⟩ := placed_exists_away d q.val
  have hak : a ∈ K i := mem_iUnion₂.mpr ⟨c,hcm,ha⟩
  have hbk : b ∈ K i := mem_iUnion₂.mpr ⟨d,hdm,hb⟩
  let aa : K i := ⟨a,hak⟩
  let bb : K i := ⟨b,hbk⟩
  have haq' : aa ≠ q := fun he => haq (congrArg Subtype.val he)
  have hbq' : bb ≠ q := fun he => hbq (congrArg Subtype.val he)
  letI : PathConnectedSpace (K i) :=
    isPathConnected_iff_pathConnectedSpace.mp (Table.row i).original_carrier_pathConnected
  exact LocalH1Separation.no_closed_wedge q A B hA hB hcover hAB aa bb ha hb haq' hbq'
    ⟨PathConnectedSpace.somePath aa bb⟩

variable {r : Fin 12} {n : ℕ} {x : rootContact r}

theorem Position.row_card_eq_multiplicity (P : Position r n x) :
    (Table.row P.index).members.toFinset.card = multiplicity r n x :=
  (same_shift_card P.binding).symm

/-- Positive pair-point rows cannot occur as any actual complete Position. -/
theorem Position.two_hit_not_singleton (P : Position r n x)
    (hc : multiplicity r n x = 2) :
    (Table.row P.index).common ∉ Data.singletonIds := by
  intro hp
  exact point_pair_local_H1_not_zero P.index (P.row_card_eq_multiplicity.trans hc)
    hp P.normalizedPoint P.normalizedPoint_in_common P.model_local_H1_zero

/-- No as-yet-unproved point-type or normalization premise is used. -/
theorem Position.two_hit_arc (P : Position r n x) (hc : multiplicity r n x = 2) :
    ∃ a : ArcData.ArcId, (Table.row P.index).common = ArcData.arcId a := by
  have hcard : 2 ≤ (Table.row P.index).members.toFinset.card := by
    rw [P.row_card_eq_multiplicity,hc]
  rcases table_proper_point_or_arc P.index hcard with hp | ha
  · exact False.elim (P.two_hit_not_singleton hc hp)
  · exact ha

theorem original_two_hit_trace_arc (r : Fin 12) (n : ℕ) (x : rootContact r)
    (h : (rootHitSet r n x).card = 2) :
    ∃ a : ArcData.ArcId, (Table.row (trace r x n).index).common = ArcData.arcId a := by
  apply (trace r x n).two_hit_arc
  rwa [multiplicity_eq_full_hit_card]

/-- The ENTIRE actual scaled two-cell joint is an affine image of an old
proved arc, not just a selected trace or a set of sampled points. -/
theorem original_two_hit_full_joint_arc (r : Fin 12) (n : ℕ) (x : rootContact r)
    (h : (rootHitSet r n x).card = 2) :
    ∃ a : ArcData.ArcId, ∃ b : Z4,
      scaledJoint n (hits r n x) =
        (fun y => (H^[n]) (proj b+y)) '' contact (ArcData.arcId a) := by
  obtain ⟨a,ha⟩ := original_two_hit_trace_arc r n x h
  let P := trace r x n
  refine ⟨a,P.shift,?_⟩
  have hn : hits r n x ≠ [] := by
    intro he
    have hc : multiplicity r n x = 2 := by rwa [multiplicity_eq_full_hit_card]
    simp [multiplicity,he] at hc
  rw [scaled_joint_exact n _ hn,joint_same P.binding,joint_shift,
    (Table.row P.index).full_joint,ha,image_image]
  rfl

end RauzyN4.PunctureGeometry.CompleteHitTower
