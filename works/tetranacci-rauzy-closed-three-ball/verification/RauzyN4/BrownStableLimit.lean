import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! A two-sided stabilized limit of actual ambient homeomorphisms. Both
source and target compact exhaustions are controlled, so the limit is onto
and its inverse is continuous. No uniform-convergence assertion is used. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.BrownStableLimit
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {X:Type*}[TopologicalSpace X]

structure Data (U:Set X) where
  source:ℕ→Set X
  source_mono:Monotone source
  source_cover:∀x:X,∃n,x∈interior (source n)
  target:ℕ→Set X
  target_inside:∀n,target n⊆U
  target_mono:Monotone target
  target_cover:∀y:U,∃n,y.val∈interior (target n)
  stage:ℕ→X≃ₜX
  image_inside:∀n,stage n '' source n⊆U
  stable:∀n,EqOn (stage (n+1)) (stage n) (source n)
  inverse_stable:∀n,EqOn (stage (n+1)).symm (stage n).symm (target n)

namespace Data
variable {U:Set X} (d:Data U)

theorem forward_stable {n m:ℕ}(h:n≤m):EqOn (d.stage m) (d.stage n) (d.source n):=by
  induction m,h using Nat.le_induction with
  | base=>intro x hx;rfl
  | succ m hnm ih=>
    intro x hx
    exact (d.stable m (d.source_mono hnm hx)).trans (ih hx)

theorem backward_stable {n m:ℕ}(h:n≤m):EqOn (d.stage m).symm (d.stage n).symm (d.target n):=by
  induction m,h using Nat.le_induction with
  | base=>intro x hx;rfl
  | succ m hnm ih=>
    intro x hx
    exact (d.inverse_stable m (d.target_mono hnm hx)).trans (ih hx)

def srcIndex (x:X):ℕ:=Classical.choose (d.source_cover x)
def tgtIndex (y:U):ℕ:=Classical.choose (d.target_cover y)

def forward (x:X):U:=
  ⟨d.stage (d.srcIndex x) x,d.image_inside _
    ⟨x,interior_subset (Classical.choose_spec (d.source_cover x)),rfl⟩⟩

def backward (y:U):X:=(d.stage (d.tgtIndex y)).symm y.val

theorem forward_eq (n:ℕ){x:X}(hx:x∈d.source n):(d.forward x).val=d.stage n x:=by
  let k:=max n (d.srcIndex x)
  have hn:=d.forward_stable (show n≤k from le_max_left _ _) hx
  have hs:=d.forward_stable (show d.srcIndex x≤k from le_max_right _ _)
    (interior_subset (Classical.choose_spec (d.source_cover x)))
  exact hs.symm.trans hn

theorem backward_eq (n:ℕ){y:U}(hy:y.val∈d.target n):d.backward y=(d.stage n).symm y.val:=by
  let k:=max n (d.tgtIndex y)
  have hn:=d.backward_stable (show n≤k from le_max_left _ _) hy
  have hs:=d.backward_stable (show d.tgtIndex y≤k from le_max_right _ _)
    (interior_subset (Classical.choose_spec (d.target_cover y)))
  exact hs.symm.trans hn

theorem left_inverse (x:X):d.backward (d.forward x)=x:=by
  obtain ⟨n,hn⟩:=d.source_cover x
  obtain ⟨m,hm⟩:=d.target_cover (d.forward x)
  let k:=max n m
  rw [d.backward_eq k (d.target_mono (le_max_right _ _) (interior_subset hm)),
    d.forward_eq k (d.source_mono (le_max_left _ _) (interior_subset hn)),
    (d.stage k).symm_apply_apply]

theorem right_inverse (y:U):d.forward (d.backward y)=y:=by
  obtain ⟨n,hn⟩:=d.source_cover (d.backward y)
  obtain ⟨m,hm⟩:=d.target_cover y
  let k:=max n m
  apply Subtype.ext
  rw [d.forward_eq k (d.source_mono (le_max_left _ _) (interior_subset hn)),
    d.backward_eq k (d.target_mono (le_max_right _ _) (interior_subset hm)),
    (d.stage k).apply_symm_apply]

theorem continuous_forward:Continuous d.forward:=by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,hn⟩:=d.source_cover x
  apply (d.stage n).continuous.continuousAt.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hn] with y hy
  exact d.forward_eq n (interior_subset hy)

theorem continuous_backward:Continuous d.backward:=by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨n,hn⟩:=d.target_cover y
  have hc:Continuous (fun z:U=>(d.stage n).symm z.val):=
    (d.stage n).symm.continuous.comp continuous_subtype_val
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_interior.preimage continuous_subtype_val).mem_nhds hn] with z hz
  exact d.backward_eq n (interior_subset hz)

def homeomorph:X≃ₜU where
  toFun:=d.forward
  invFun:=d.backward
  left_inv:=d.left_inverse
  right_inv:=d.right_inverse
  continuous_toFun:=d.continuous_forward
  continuous_invFun:=d.continuous_backward

end Data
end RauzyN4.BrownStableLimit
