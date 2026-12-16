import RauzyN4.R148ProtectedCyclicReduction
import RauzyN4.R148PathArcExtraction
import DifferentialGeometry.Topology.LoopSpace.InjectiveLoop

/-! A nonconstant cyclically non-returning actual loop has the image of an
embedded circle. Two different actual values determine two non-returning
interval paths. Their exact-image reparametrizations meet only at endpoints.
No planar chart, separator recognition, or homology-to-injectivity shortcut. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148CyclicLoopCircle
open R148ProtectedFreeLoops R148ProtectedCyclicReduction
open R148PathParameterErasure (NonReturning)
open R148PathArcExtraction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {X : Type} [MetricSpace X]

private theorem comb_monotone {a b : I} (hab : a ≤ b) : Monotone (Icc.convexComb a b) := by
  intro s t hst
  change (1-(s:ℝ))*(a:ℝ)+(s:ℝ)*(b:ℝ) ≤ (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)
  nlinarith [show (a:ℝ) ≤ (b:ℝ) from hab,show (s:ℝ) ≤ (t:ℝ) from hst]

theorem subpath_nonreturning (g : ClosedLoop X) (hg : CyclicNonReturning g)
    (a b : I) (hab : a ≤ b) (hne : g.val a ≠ g.val b) :
    NonReturning ((asPath g).subpath a b) := by
  intro s t u hst htu he
  let τ := Icc.convexComb a b
  have hs := Icc.le_convexComb hab s
  have hu := Icc.convexComb_le hab u
  have hst' := comb_monotone hab hst
  have htu' := comb_monotone hab htu
  rcases hg (τ s) (τ u) (hst'.trans htu') he with hi | ho
  · exact hi (τ t) ⟨hst',htu'⟩
  · exact (hne ((ho.1 a hs).trans (ho.2 b hu).symm)).elim

/-- AS gives the identical image, not only a smaller arbitrary arc, when
its input already has interval fibers. Endpoints are transported literally. -/
theorem nonreturning_path_exact_arc {a b : X} (p : Path a b) (hp : NonReturning p)
    (hab : a ≠ b) : ∃ η : Path a b, Function.Injective η ∧ range η = range p := by
  have hends : p 0 ≠ p 1 := by simpa only [p.source,p.target] using hab
  obtain ⟨η,hη,himage⟩ := injective_reparametrization p.toContinuousMap hp hends
  refine ⟨η.cast p.source.symm p.target.symm,?_,?_⟩
  · exact hη
  · exact himage

theorem split_images_intersection (g : ClosedLoop X) (hg : CyclicNonReturning g)
    (t : I) :
    g.val '' Icc 0 t ∩ g.val '' Icc t 1 ⊆ {g.val 0,g.val t} := by
  rintro x ⟨⟨s,hs,hxs⟩,⟨u,hu,hxu⟩⟩
  have he : g.val s = g.val u := hxs.trans hxu.symm
  rcases hg s u (hs.2.trans hu.1) he with hi | ho
  · exact Or.inr (hxs.symm.trans (hi t ⟨hs.2,hu.1⟩).symm)
  · exact Or.inl (hxs.symm.trans (ho.1 0 hs.1).symm)

theorem toCircle_range {a : X} (p : Path a a) : range (pathToCircle p) = range p := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
    exact ⟨t,(pathToCircle_coe p t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(t.val : loopCircle),pathToCircle_coe p t⟩

/-- Full circle embedding with image exactly equal to the original cyclic
loop image. Stops in its original parametrization do not create new points. -/
theorem cyclic_loop_image_circle (g : ClosedLoop X) (hg : CyclicNonReturning g)
    (t : I) (hne : g.val 0 ≠ g.val t) :
    ∃ j : C(loopCircle,X), IsClosedEmbedding j ∧ range j = range g.val := by
  let P : Path (g.val 0) (g.val t) := (asPath g).subpath 0 t
  let Q : Path (g.val t) (g.val 0) := ((asPath g).subpath t 1).cast rfl g.property
  have hP : NonReturning P := subpath_nonreturning g hg 0 t t.property.1 hne
  have hQ : NonReturning Q := by
    have hn : g.val t ≠ g.val 1 := by rw [← g.property]; exact Ne.symm hne
    exact subpath_nonreturning g hg t 1 t.property.2 hn
  obtain ⟨η,hη,hηP⟩ := nonreturning_path_exact_arc P hP hne
  obtain ⟨ξ,hξ,hξQ⟩ := nonreturning_path_exact_arc Q hQ (Ne.symm hne)
  have hPi : range P = g.val '' Icc 0 t := Path.range_subpath_of_le (asPath g) 0 t t.property.1
  have hQi : range Q = g.val '' Icc t 1 := Path.range_subpath_of_le (asPath g) t 1 t.property.2
  have hdis : range η ∩ range ξ ⊆ {g.val 0,g.val t} := by
    rw [hηP,hξQ,hPi,hQi]
    exact split_images_intersection g hg t
  let j := pathToCircle (η.trans ξ)
  have hj : IsClosedEmbedding j :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap j.continuous
      (pathToCircle_trans_injective hη hξ hdis) j.continuous.isClosedMap
  refine ⟨j,hj,?_⟩
  rw [toCircle_range,Path.trans_range,hηP,hξQ,hPi,hQi]
  ext x
  constructor
  · rintro (⟨s,_,rfl⟩ | ⟨s,_,rfl⟩) <;> exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    rcases le_total s t with hst | hts
    · exact Or.inl ⟨s,⟨s.property.1,hst⟩,rfl⟩
    · exact Or.inr ⟨s,⟨hts,s.property.2⟩,rfl⟩

end RauzyN4.R148CyclicLoopCircle
