import RauzyN4.BingEssentialSeamComponent
import RauzyN4.BingTargetSeamPunctures
import RauzyN4.BingWholeSeamSides
import DifferentialGeometry.Topology.PiecewiseLinear.CoveringLift
import DifferentialGeometry.Topology.LocalDegree.SphereDegree

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.LocalDegree
open scoped ContinuousMap

namespace RauzyN4.BingEssentialSeamPoles

open BingOriginalSphereRetraction BingEssentialSeamComponent BingWholeSeamSides

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private instance rankThree : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩

/-- Omitting a point of the standard target sphere would give a factorization
through its stereographic plane, hence a nullhomotopy. -/
theorem surjective_of_not_nullhomotopic {X : Type*} [TopologicalSpace X]
    (f : C(X,S2)) (hf : ¬ f.Nullhomotopic) : Function.Surjective f := by
  intro p
  by_contra hn
  let k := stereographic' 2 p
  have havoid (x : X) : f x ≠ p := fun hx => hn ⟨x,hx⟩
  have hsource (x : X) : f x ∈ k.source := (stereographic'_source p).symm.subset (havoid x)
  let c : C(X, EuclideanSpace ℝ (Fin 2)) := ⟨fun x => k (f x), by
    apply continuousOn_univ.mp
    exact k.continuousOn.comp f.continuous.continuousOn (fun x _ => hsource x)⟩
  let b : C(EuclideanSpace ℝ (Fin 2), S2) := ⟨k.symm, by
    apply continuousOn_univ.mp
    have htarget : k.target = univ := stereographic'_target p
    exact k.symm.continuousOn.mono (fun x _ => htarget.symm.subset (mem_univ x))⟩
  have he : b.comp c = f := by
    apply ContinuousMap.ext
    intro x
    exact k.left_inv (hsource x)
  have hnull : (b.comp c).Nullhomotopic :=
    ((id_nullhomotopic (EuclideanSpace ℝ (Fin 2))).comp_left c).comp_right b
  exact hf (he ▸ hnull)

/-- An explicitly parametrized nonzero sphere degree gives surjectivity of
the same original map on its physical source. -/
theorem surjective_of_sphere_degree_ne_zero {X : Type*} [TopologicalSpace X]
    (f : C(X,S2)) (p : S2 ≃ₜ X)
    (hne : euclideanSphereDegree (f.comp (p : C(S2,X))) ≠ 0) : Function.Surjective f := by
  apply surjective_of_not_nullhomotopic f
  rintro ⟨q,⟨H⟩⟩
  have he := euclideanSphereDegree_eq_of_homotopy (H.compContinuousMap (p : C(S2,X)))
  change euclideanSphereDegree (f.comp (p : C(S2,X))) =
    euclideanSphereDegree (ContinuousMap.const S2 q) at he
  rw [euclideanSphereDegree_const] at he
  exact hne he

section Disk

variable {P J : Set E} {f : C(P,S2)} {h : C(S2,ℝ)} {r : ℝ}
  {j : loopCircle ≃ₜ ↥{y : S2 | h y = r}}

private theorem seam_at_level (A : EssentialComponent f h r j J) (x : P) (hx : x.val ∈ J) :
    h (f x) = r :=
  A.range_eq.subset ⟨⟨x.val,hx⟩,rfl⟩

/-- Every actual closed PL disk containing this entire essential seam
has a preimage of a pole in the part away from the seam. -/
theorem closed_disk_hits_pole (A : EssentialComponent f h r j J) {D : Set E}
    (hD : IsPLBall 2 D) (hDP : D ⊆ P) (hJD : J ⊆ D) {N S : S2}
    (hN : h N ≠ r) (hS : h S ≠ r)
    (R : C(↥{q : S2 | q ≠ S ∧ q ≠ N}, ↥{q : S2 | h q = r}))
    (hfix : ∀ q : ↥{q : S2 | q ≠ S ∧ q ≠ N}, h q.val = r → (R q).val = q.val) :
    ∃ x : P, x.val ∈ D \ J ∧ (f x = N ∨ f x = S) := by
  classical
  by_contra hn
  have hav (x : D) : f (Set.inclusion hDP x) ≠ S ∧ f (Set.inclusion hDP x) ≠ N := by
    have hout (q : S2) (hq : h q ≠ r) (he : f (Set.inclusion hDP x) = q) : x.val ∉ J := by
      intro hx
      have hs := seam_at_level A (Set.inclusion hDP x) hx
      rw [he] at hs
      exact hq hs
    exact ⟨fun he => hn ⟨Set.inclusion hDP x, ⟨x.property,hout S hS he⟩, Or.inr he⟩,
      fun he => hn ⟨Set.inclusion hDP x, ⟨x.property,hout N hN he⟩, Or.inl he⟩⟩
  let g : C(D, ↥{q : S2 | q ≠ S ∧ q ≠ N}) :=
    ⟨fun x => ⟨f (Set.inclusion hDP x),hav x⟩,
      (f.continuous.comp (continuous_inclusion hDP)).subtype_mk _⟩
  let b : C(loopCircle,D) :=
    (⟨Set.inclusion hJD,continuous_inclusion hJD⟩ : C(J,D)).comp (A.p : C(loopCircle,J))
  let w : C(D,loopCircle) := (j.symm : C(↥{q : S2 | h q = r}, loopCircle)).comp (R.comp g)
  have ht (t : loopCircle) : w (b t) = A.ρ t := by
    have he : (g (b t)).val = (j (A.ρ t)).val := A.map_eq t
    have hlevel : h (g (b t)).val = r := by rw [he]; exact (j (A.ρ t)).property
    apply j.injective
    change j (j.symm (R (g (b t)))) = j (A.ρ t)
    rw [j.apply_symm_apply]
    exact Subtype.ext ((hfix (g (b t)) hlevel).trans he)
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk_surjective (w (b 0))
  have hcov : IsCoveringMap ((↑) : ℝ → loopCircle) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  obtain ⟨F,⟨hF,_⟩,_⟩ := hcov.exists_unique_lift_of_isPLBall hD w (b 0) c hc
  let π : C(ℝ,loopCircle) := ⟨fun t => (t : loopCircle),AddCircle.continuous_mk' (1 : ℝ)⟩
  let G : C(ℝ,ℝ) := (F.comp b).comp π
  have hl (t : ℝ) : (G t : loopCircle) = A.ρ (t : loopCircle) := by
    change (F (b (t : loopCircle)) : loopCircle) = A.ρ (t : loopCircle)
    exact (congrFun hF (b (t : loopCircle))).trans (ht (t : loopCircle))
  have hshift (t : ℝ) : G (t + 1) = G t + ((0 : ℤ) : ℝ) := by
    change F (b ((t + 1 : ℝ) : loopCircle)) = F (b (t : loopCircle)) + ((0 : ℤ) : ℝ)
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero, Int.cast_zero, add_zero]
  exact A.nonzero (A.shift_unique G 0 hl hshift)

end Disk

/-- In the two full open complementary disks of the same seam one can select
preimages of different poles. The order of the poles is determined by the
choice and is not tied to any preassigned local sign order. -/
theorem opposite_disks_hit_opposite_poles {δ : ℝ} {s : Stage δ}
    {J : Set E} {x y : s.P.space} {f : C(s.P.space,S2)} {h : C(S2,ℝ)} {r : ℝ}
    {j : loopCircle ≃ₜ ↥{q : S2 | h q = r}}
    (A : EssentialComponent f h r j J) (W : DiskSides s J x y) {N S : S2}
    (_hNS : N ≠ S) (hN : h N ≠ r) (hS : h S ≠ r)
    (R : C(↥{q : S2 | q ≠ S ∧ q ≠ N}, ↥{q : S2 | h q = r}))
    (hfix : ∀ q : ↥{q : S2 | q ≠ S ∧ q ≠ N}, h q.val = r → (R q).val = q.val)
    (hf : ¬ f.Nullhomotopic) :
    ∃ u v : s.P.space, u.val ∈ W.lower \ J ∧ v.val ∈ W.upper \ J ∧
      ((f u = N ∧ f v = S) ∨ (f u = S ∧ f v = N)) := by
  have hsurj := surjective_of_not_nullhomotopic f hf
  have hPlo : W.lower ⊆ s.P.space := subset_union_left.trans W.covers.subset
  have hPhi : W.upper ⊆ s.P.space := subset_union_right.trans W.covers.subset
  have hJlo : J ⊆ W.lower := W.meets.symm.subset.trans inter_subset_left
  have hJhi : J ⊆ W.upper := W.meets.symm.subset.trans inter_subset_right
  obtain ⟨u,hu,huPole⟩ := closed_disk_hits_pole A ⟨W.lo,W.lower_disk⟩ hPlo hJlo hN hS R hfix
  obtain ⟨v,hv,hvPole⟩ := closed_disk_hits_pole A ⟨W.hi,W.upper_disk⟩ hPhi hJhi hN hS R hfix
  have any_pole (p : S2) (hpr : h p ≠ r) :
      ∃ z : s.P.space, (z.val ∈ W.lower \ J ∨ z.val ∈ W.upper \ J) ∧ f z = p := by
    obtain ⟨z,hz⟩ := hsurj p
    have hout : z.val ∉ J := by
      intro hm
      have hz' := seam_at_level A z hm
      rw [hz] at hz'
      exact hpr hz'
    have hside := W.covers.symm.subset z.property
    exact ⟨z, hside.imp (fun hh => ⟨hh,hout⟩) (fun hh => ⟨hh,hout⟩), hz⟩
  rcases huPole with huN | huS <;> rcases hvPole with hvN | hvS
  · obtain ⟨z,hz,hzS⟩ := any_pole S hS
    rcases hz with hz | hz
    · exact ⟨z,v,hz,hv,Or.inr ⟨hzS,hvN⟩⟩
    · exact ⟨u,z,hu,hz,Or.inl ⟨huN,hzS⟩⟩
  · exact ⟨u,v,hu,hv,Or.inl ⟨huN,hvS⟩⟩
  · exact ⟨u,v,hu,hv,Or.inr ⟨huS,hvN⟩⟩
  · obtain ⟨z,hz,hzN⟩ := any_pole N hN
    rcases hz with hz | hz
    · exact ⟨z,v,hz,hv,Or.inl ⟨hzN,hvS⟩⟩
    · exact ⟨u,z,hu,hz,Or.inr ⟨huS,hzN⟩⟩

open BingOriginalTargetSeam BingTargetSeamPunctures BingR148PullbackFaces

/-- The two poles and the punctured-target retraction are those of the actual
R148 seam. The two opposite points lie on the given source sphere and on
opposite sides of this same essential component. -/
theorem opposite_disks_hit_actual_poles {δ : ℝ} {s : Stage δ} {B : AdjacentFaces}
    (T : Seam B) {J : Set E} {x y : s.P.space} {f : C(s.P.space,S2)}
    {j : loopCircle ≃ₜ ↥(level B T.t)}
    (A : EssentialComponent f (height B) T.t j J) (W : DiskSides s J x y)
    (hf : ¬ f.Nullhomotopic) :
    ∃ u v : s.P.space, u.val ∈ W.lower \ J ∧ v.val ∈ W.upper \ J ∧
      ((f u = north B ∧ f v = south B) ∨ (f u = south B ∧ f v = north B)) := by
  have hn : height B (north B) ≠ T.t := by
    rw [north_height]
    linarith [T.t_lt,T.upper]
  have hs : height B (south B) ≠ T.t := by
    rw [south_height]
    linarith [T.lower,T.l_lt]
  apply opposite_disks_hit_opposite_poles A W (south_ne_north B).symm hn hs (retract_away_poles T) _ hf
  intro q hq
  exact retract_away_poles_fixed T q.val hq

end RauzyN4.BingEssentialSeamPoles
