import RauzyNonball.TopologyVendor.Domain
import RauzyNonball.TopologyVendor.Brouwer

/-! The local separation obstruction for a Rauzy tile in a real Euclidean space. -/

open Set Metric
open scoped Topology

namespace RauzyNonball.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "IOD" => LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain.BrouwerFixedPoint

/-- The fixed-point input to invariance of domain follows from the cubical Sperner proof. -/
private noncomputable instance : IOD E where
  brouwer_fixed_point f hf :=
    _root_.brouwer_fixed_point (closedBall (0 : E) 1) (convex_closedBall ..)
      (isCompact_closedBall ..) (nonempty_closedBall.mpr zero_le_one) ⟨f, hf⟩

/-- Invariance of domain in the ambient Euclidean space, with no fixed-point hypothesis. -/
theorem open_image_of_continuousOn_injOn
    (f : E → E) (U : Set E) (hU : IsOpen U)
    (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) :=
  LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain.invariance_of_domain_open_map
    f U hU hf hi

/-- Every relative neighborhood in an embedded closed unit ball contains the
closure, relative to a smaller neighborhood, of a preconnected ambient-open set.
This includes the case when the marked preimage is on the unit sphere. -/
theorem connected_interior_neighborhood
    {K : Set E} (e : (closedBall (0 : E) 1) ≃ₜ K)
    (x : K) {N : Set E} (hN : IsOpen N) (hxN : (x : E) ∈ N) :
    ∃ (V O : Set E), IsOpen V ∧ IsPreconnected V ∧
      V ⊆ interior K ∩ N ∧ IsOpen O ∧ (x : E) ∈ O ∧ (O ∩ K) ⊆ closure V := by
  classical
  let D : Set E := closedBall 0 1
  let q : D := e.symm x
  let g : D → E := fun t => (e t : E)
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have hq : q ∈ g ⁻¹' N := by simpa [q, g] using hxN
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hN.preimage hg) q hq
  let S : Set E := ball 0 1 ∩ ball (q : E) r
  let f : E → E := fun z => if hz : z ∈ D then g ⟨z, hz⟩ else 0
  have hfe (z : D) : f z = g z := by simp [f, z.property]
  have hf : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : D.domRestrict f = g := funext hfe
    rwa [heq]
  have hinj : InjOn f D := by
    intro a ha b hb hab
    have heq : e (⟨a,ha⟩ : D) = e (⟨b,hb⟩ : D) := by
      apply Subtype.ext
      exact (hfe ⟨a,ha⟩).symm.trans (hab.trans (hfe ⟨b,hb⟩))
    exact congrArg Subtype.val (e.injective heq)
  have hSD : S ⊆ D := fun _ hy => ball_subset_closedBall hy.1
  let V := f '' S
  have hV : IsOpen V := open_image_of_continuousOn_injOn f S
    (isOpen_ball.inter isOpen_ball) (hf.mono hSD) (hinj.mono hSD)
  have hpre : IsPreconnected V :=
    ((convex_ball (0 : E) 1).inter (convex_ball (q : E) r)).isPreconnected.image f (hf.mono hSD)
  have hVK : V ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hfe ⟨y,hSD hy⟩]
    exact (e ⟨y,hSD hy⟩).property
  have hVN : V ⊆ N := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hfe ⟨y,hSD hy⟩]
    exact hrsub (a := (⟨y,hSD hy⟩ : D)) hy.2
  let W : Set K := e '' ball q r
  have hW : IsOpen W := e.isOpenMap _ isOpen_ball
  have hxW : x ∈ W := ⟨q, mem_ball_self hr, e.apply_symm_apply x⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have hxO : (x : E) ∈ O := by
    change x ∈ (Subtype.val : K → E) ⁻¹' O
    rwa [hOW]
  refine ⟨V, O, hV, hpre, subset_inter (interior_maximal hVK hV) hVN, hO, hxO, ?_⟩
  rintro y ⟨hyO,hyK⟩
  have hyW : (⟨y,hyK⟩ : K) ∈ W := by
    rw [← hOW]
    exact hyO
  obtain ⟨z,hzr,hez⟩ := hyW
  have hzcl : (z : E) ∈ closure S := by
    apply isOpen_ball.closure_inter
    refine ⟨?_, hzr⟩
    rw [closure_ball (0 : E) one_ne_zero]
    exact z.property
  have hzimg : f z ∈ closure V := ((hf (z : E) z.property).mono hSD).mem_closure hzcl (mapsTo_image f S)
  have hzy : f z = y := (hfe z).trans (congrArg Subtype.val hez)
  rwa [hzy] at hzimg

/-- A complete local contact on the ambient boundary, with both closed sides
having interiors accumulating at the mark, rules out an intrinsic closed ball. -/
theorem not_homeomorphic_closedBall_of_local_separation
    {K N A B : Set E} {x : E}
    (hxK : x ∈ K) (hN : IsOpen N) (hxN : x ∈ N)
    (hA : IsClosed A) (hB : IsClosed B) (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hcover : K ∩ N ⊆ A ∪ B) (hsep : Disjoint (interior K ∩ N) (A ∩ B))
    (hxA : x ∈ closure (interior A)) (hxB : x ∈ closure (interior B)) :
    ¬ Nonempty ((closedBall (0 : E) 1) ≃ₜ K) := by
  rintro ⟨e⟩
  obtain ⟨V, O, _, hpre, hV, hO, hxO, hcl⟩ :=
    connected_interior_neighborhood e ⟨x,hxK⟩ hN hxN
  have meet (T : Set E) (hTK : T ⊆ K) (hxT : x ∈ closure (interior T)) :
      (V ∩ T).Nonempty := by
    obtain ⟨y,hyO,hyT⟩ := mem_closure_iff.mp hxT O hO hxO
    obtain ⟨z,hzT,hzV⟩ := mem_closure_iff.mp (hcl ⟨hyO,hTK (interior_subset hyT)⟩)
      (interior T) isOpen_interior hyT
    exact ⟨z,hzV,interior_subset hzT⟩
  have hc : V ⊆ A ∪ B := fun _ hy => hcover ⟨interior_subset (hV hy).1,(hV hy).2⟩
  obtain ⟨y,hyV,hyAB⟩ := isPreconnected_closed_iff.mp hpre A B hA hB hc (meet A hAK hxA) (meet B hBK hxB)
  exact Set.disjoint_left.mp hsep (hV hyV) hyAB

end RauzyNonball.Topology
