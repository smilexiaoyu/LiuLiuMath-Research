import RauzyN4.OriginalEndLayerGenerators

/-! Extract a cofinal clean original exhaustion whose consecutive actual
interlayers generate their whole original closed end branches. Only indices
change: the original domain, literal retained surfaces and layers are kept. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalCapturedCleanExhaustion
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps OriginalLayerExhaustion OriginalEndPi1Goal
open OriginalCleanEndExhaustion OriginalEndLayerGenerators
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem inclusion_capture_of_equal_sets {X:Type*}[TopologicalSpace X]
    {S T S' T':Set X}(hS:S=S')(hT:T=T')(hST:S⊆T)(hST':S'⊆T')
    (h:∀x:S,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hST) x)) :
    ∀x:S',Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hST') x) := by
  subst S'
  subst T'
  exact h

variable (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)

theorem clean_layer_capture (m n:ℕ)(i:Index O)
    (h:LayerCapture (sequence O hO p hp m) (sequence O hO p hp n) i) :
    LayerCapture (cleanSequence O hO p hp m) (cleanSequence O hO p hp n) i :=
  inclusion_capture_of_equal_sets
    (all_original_interlayers_unchanged O hO p hp m n i).symm
    (clean_closed_branch (sequence O hO p hp m) hp i).symm
    (carrier_in_earlier_branch _ _ i) (carrier_in_earlier_branch _ _ i) h

def nextIndex (m:ℕ):ℕ:=Classical.choose (all_ends_uniform_capture O hO p hp m)

theorem nextIndex_gt (m:ℕ):m<nextIndex O hO p hp m:=
  (Classical.choose_spec (all_ends_uniform_capture O hO p hp m)).1

theorem nextIndex_captures (m:ℕ)(i:Index O) :
    LayerCapture (cleanSequence O hO p hp m) (cleanSequence O hO p hp (nextIndex O hO p hp m)) i :=
  clean_layer_capture O hO p hp m _ i
    ((Classical.choose_spec (all_ends_uniform_capture O hO p hp m)).2 _ le_rfl i)

def selectedIndex:ℕ→ℕ:=Nat.rec 0 (fun _ m=>nextIndex O hO p hp m)

theorem selectedIndex_zero:selectedIndex O hO p hp 0=0:=rfl

theorem selectedIndex_succ (n:ℕ):selectedIndex O hO p hp (n+1)=
    nextIndex O hO p hp (selectedIndex O hO p hp n):=rfl

theorem selectedIndex_strictMono:StrictMono (selectedIndex O hO p hp):=
  strictMono_nat_of_lt_succ (fun n=>nextIndex_gt O hO p hp (selectedIndex O hO p hp n))

theorem index_cofinal (n:ℕ):n ≤ selectedIndex O hO p hp n:=by
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    have hs:=selectedIndex_strictMono O hO p hp (Nat.lt_succ_self n)
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt hs)

def capturedCore(n:ℕ):EndSurfaceCore O hO p:=
  cleanSequence O hO p hp (selectedIndex O hO p hp n)

theorem consecutive_capture (n:ℕ)(i:Index O) :
    LayerCapture (capturedCore O hO p hp n) (capturedCore O hO p hp (n+1)) i:=
  nextIndex_captures O hO p hp (selectedIndex O hO p hp n) i

theorem clean_carrier_mono:Monotone (fun n=>(cleanSequence O hO p hp n).carrier):=
  monotone_nat_of_le_succ (fun n=>(cleanSequence_nested O hO p hp n).trans interior_subset)

theorem capturedCore_nested(n:ℕ):
    (capturedCore O hO p hp n).carrier⊆interior (capturedCore O hO p hp (n+1)).carrier :=
  (cleanSequence_nested O hO p hp (selectedIndex O hO p hp n)).trans
    (interior_mono (clean_carrier_mono O hO p hp
      (Nat.succ_le_of_lt (selectedIndex_strictMono O hO p hp (Nat.lt_succ_self n)))))

theorem capturedCore_compact_cofinal (K:Set SphereThree)(hK:IsCompact K)(hKO:K⊆O) :
    ∃n:ℕ,K⊆interior (capturedCore O hO p hp n).carrier := by
  obtain ⟨n,hn⟩:=cleanSequence_cofinal O hO p hp K hK hKO
  exact ⟨n,hn.trans (interior_mono (clean_carrier_mono O hO p hp (index_cofinal O hO p hp n)))⟩

theorem capturedCore_covers:⋃n,(capturedCore O hO p hp n).carrier=O:=by
  apply Subset.antisymm (iUnion_subset (fun n=>(capturedCore O hO p hp n).inside))
  intro x hx
  obtain ⟨n,hn⟩:=capturedCore_compact_cofinal O hO p hp {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact mem_iUnion.mpr ⟨n,interior_subset (hn (mem_singleton x))⟩

theorem capturedCore_boundary_bijective(n:ℕ):
    Function.Bijective (surfaceIndex (capturedCore O hO p hp n)):=
  clean_boundary_bijective _ hp

theorem capturedCore_no_cavities(n:ℕ):
    OriginalFiniteTails.filledCore O (capturedCore O hO p hp n).carrier=
      (capturedCore O hO p hp n).carrier:=clean_filling_fixed _ hp

end RauzyN4.OriginalCapturedCleanExhaustion
