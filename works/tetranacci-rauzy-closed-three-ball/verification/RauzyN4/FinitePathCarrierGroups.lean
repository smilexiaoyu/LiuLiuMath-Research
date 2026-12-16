import RauzyN4.FinitePathCarrier
import RauzyN4.FrozenRetractiveCompressionGoal

/-! The original component images and actual handle-loop representatives
lift into ONE actual compact carrier. All map and basepoint comparisons are
literal; ordinary generation, not merely normal generation, gives surjection. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.FinitePathCarrierGroups
open MixedTraceCarriedLoops
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {X:Type}[TopologicalSpace X]{U:Set X}{I J:Type}
variable (P:I→Set X)(hPU:∀i,P i⊆U)(b:U)(a:∀i,P i)
variable (p:∀i,Path b (Set.inclusion (hPU i) (a i)))(q:J→Path b b)

abbrev K:=FinitePathCarrier.carrier P hPU b a p q

def base:K P hPU b a p q:=⟨b.val,FinitePathCarrier.base_mem P hPU b a p q⟩
def inclusion:C(K P hPU b a p q,U):=ContinuousMap.inclusion (FinitePathCarrier.inside P hPU b a p q)
def pieceMap (i:I):C(P i,K P hPU b a p q):=ContinuousMap.inclusion (FinitePathCarrier.piece_subset P hPU b a p q i)

def connector (i:I):Path (base P hPU b a p q) (pieceMap P hPU b a p q i (a i)) where
  toFun t:=⟨(p i t).val,FinitePathCarrier.connector_trace_subset P hPU b a p q i ⟨t,rfl⟩⟩
  continuous_toFun:=(continuous_subtype_val.comp (p i).continuous).subtype_mk _
  source':=Subtype.ext (congrArg (fun z:U=>z.val) (p i).source)
  target':=Subtype.ext (congrArg (fun z:U=>z.val) (p i).target)

def loopLift (j:J):Path (base P hPU b a p q) (base P hPU b a p q) where
  toFun t:=⟨(q j t).val,FinitePathCarrier.loop_trace_subset P hPU b a p q j ⟨t,rfl⟩⟩
  continuous_toFun:=(continuous_subtype_val.comp (q j).continuous).subtype_mk _
  source':=Subtype.ext (congrArg (fun z:U=>z.val) (q j).source)
  target':=Subtype.ext (congrArg (fun z:U=>z.val) (q j).target)

theorem connector_map (i:I):
    (connector P hPU b a p q i).map (inclusion P hPU b a p q).continuous=p i:=by
  ext t
  rfl

theorem loop_map (j:J):
    (loopLift P hPU b a p q j).map (inclusion P hPU b a p q).continuous=q j:=by
  ext t
  rfl

theorem component_generator_lift (i:I)(γ:FundamentalGroup (P i) (a i)):
    FundamentalGroup.map (inclusion P hPU b a p q) (base P hPU b a p q)
      (transportedMap (pieceMap P hPU b a p q i) (a i) (connector P hPU b a p q i) γ)=
      transportedMap (ContinuousMap.inclusion (hPU i)) (a i) (p i) γ:=by
  change FundamentalGroup.map (inclusion P hPU b a p q) (base P hPU b a p q)
    (fundamentalGroupChangeBasepoint (connector P hPU b a p q i)
      (FundamentalGroup.map (pieceMap P hPU b a p q i) (a i) γ))=_
  rw [←fundamentalGroupChangeBasepoint_map,connector_map]
  apply congrArg (fundamentalGroupChangeBasepoint (p i))
  induction γ using Path.Homotopic.Quotient.ind with
  | mk u=>rfl

theorem loop_generator_lift (j:J):
    FundamentalGroup.map (inclusion P hPU b a p q) (base P hPU b a p q)
      (Path.Homotopic.Quotient.mk (loopLift P hPU b a p q j))=Path.Homotopic.Quotient.mk (q j):=by
  change Path.Homotopic.Quotient.mk ((loopLift P hPU b a p q j).map (inclusion P hPU b a p q).continuous)=_
  rw [loop_map]

def generators:Set (FundamentalGroup U b):=
  {g|∃i:I,∃v:FundamentalGroup (P i) (a i),transportedMap (ContinuousMap.inclusion (hPU i)) (a i) (p i) v=g} ∪
    {g|∃j:J,Path.Homotopic.Quotient.mk (q j)=g}

theorem based_surjective (h:Subgroup.closure (generators P hPU b a p q)=⊤):
    Function.Surjective (FundamentalGroup.map (inclusion P hPU b a p q) (base P hPU b a p q)):=by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [←h]
  apply (Subgroup.closure_le _).mpr
  rintro g (⟨i,v,rfl⟩|⟨j,rfl⟩)
  · exact ⟨transportedMap (pieceMap P hPU b a p q i) (a i) (connector P hPU b a p q i) v,
      component_generator_lift P hPU b a p q i v⟩
  · exact ⟨Path.Homotopic.Quotient.mk (loopLift P hPU b a p q j),loop_generator_lift P hPU b a p q j⟩

theorem surjective_at_other_basepoint {A B:Type}[TopologicalSpace A][TopologicalSpace B]
    (f:C(A,B)){x y:A}(r:Path x y)(h:Function.Surjective (FundamentalGroup.map f x)):
    Function.Surjective (FundamentalGroup.map f y):=by
  intro g
  obtain ⟨v,hv⟩:=h (fundamentalGroupChangeBasepoint (r.map f.continuous) g)
  refine ⟨(fundamentalGroupChangeBasepoint r).symm v,?_⟩
  apply (fundamentalGroupChangeBasepoint (r.map f.continuous)).injective
  rw [fundamentalGroupChangeBasepoint_map,MulEquiv.apply_symm_apply,hv]

theorem all_basepoints_surjective (hP:∀i,IsPathConnected (P i))
    (h:Subgroup.closure (generators P hPU b a p q)=⊤)(x:K P hPU b a p q):
    Function.Surjective (FundamentalGroup.map (inclusion P hPU b a p q) x):=by
  letI:PathConnectedSpace (K P hPU b a p q):=isPathConnected_iff_pathConnectedSpace.mp
    (FinitePathCarrier.pathConnected P hPU b a p q hP)
  exact surjective_at_other_basepoint (inclusion P hPU b a p q)
    (PathConnectedSpace.somePath (base P hPU b a p q) x) (based_surjective P hPU b a p q h)

end RauzyN4.FinitePathCarrierGroups
