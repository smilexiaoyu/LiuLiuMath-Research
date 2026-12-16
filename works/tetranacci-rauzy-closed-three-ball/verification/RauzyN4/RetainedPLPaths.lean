import RauzyN4.RetainedConnectedCarrier
import DifferentialGeometry.Topology.PiecewiseLinear.PLPath

/-! Existing finite-complex path approximation, applied only INSIDE the
same prescribed closed source carrier. Paths keep endpoints and based
homotopy classes; their actual traces become finite polyhedra. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedPLPaths
open MixedCoreGoal MixedTraceCarriedLoops
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

theorem pl_approximation_in_same_carrier (C:MultiCoreIn U)(he:C.carrier=U)
    {x y:U}(p:Path x y):∃q:Path x y,IsPLPath q ∧ p.Homotopic q:=by
  have theoremFor (T:Set E)(hT:C.carrier=T):
      ∀(x y:T)(p:Path x y),∃q:Path x y,IsPLPath q ∧ p.Homotopic q:=by
    subst T
    intro x y p
    exact exists_isPLPath_homotopic C.complex p
  exact theoremFor U he x y p

theorem pl_trace_polyhedron {x y:U}(p:Path x y)(hp:IsPLPath p):
    IsPolyhedron (FinitePathCarrier.trace p):=by
  have he:FinitePathCarrier.trace p=
      (fun t:ℝ=>(p.extend t).val) '' Icc (0:ℝ) 1:=by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,by
        change (p.extend t.val).val=(p t).val
        rw [Path.extend_apply p t.property]⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,by
        change (p ⟨t,ht⟩).val=(p.extend t).val
        rw [Path.extend_apply p ht]⟩
  rw [he]
  exact hp.isPolyhedron_image isHPolytope_Icc.isPolyhedron

theorem transport_unchanged {A X:Type}[TopologicalSpace A][TopologicalSpace X]
    (f:C(A,X))(x:A){b:X}{p q:Path b (f x)}(h:p.Homotopic q)(g:FundamentalGroup A x):
    transportedMap f x p g=transportedMap f x q g:=by
  change fundamentalGroupChangeBasepoint p (FundamentalGroup.map f x g)=
    fundamentalGroupChangeBasepoint q (FundamentalGroup.map f x g)
  rw [fundamentalGroupChangeBasepoint_apply,fundamentalGroupChangeBasepoint_apply]
  exact congrArg (fun w:Path.Homotopic.Quotient b (f x)=>
    (w.trans (FundamentalGroup.map f x g)).trans w.symm) (Path.Homotopic.Quotient.eq.mpr h)

theorem finite_polyhedral_path_carrier {I J:Type}[Finite I][Finite J]
    (P:I→Set E)(hPU:∀i,P i⊆U)(b:U)(a:∀i,P i)
    (p:∀i,Path b (Set.inclusion (hPU i) (a i)))(q:J→Path b b)
    (hP:∀i,IsPolyhedron (P i))(hp:∀i,IsPLPath (p i))(hq:∀j,IsPLPath (q j)):
    IsPolyhedron (FinitePathCarrier.carrier P hPU b a p q):=by
  letI:Fintype I:=Fintype.ofFinite I
  letI:Fintype J:=Fintype.ofFinite J
  have hbase:IsPolyhedron ({b.val}:Set E):=by
    simpa only [Finset.coe_singleton,convexHull_singleton] using (isPolyhedron_convexHull_finset ({b.val}:Finset E))
  apply hbase.union
  apply IsPolyhedron.iUnion
  intro z
  rcases z with i|j
  · exact (hP i).union (pl_trace_polyhedron (p i) (hp i))
  · exact pl_trace_polyhedron (q j) (hq j)

end RauzyN4.RetainedPLPaths
