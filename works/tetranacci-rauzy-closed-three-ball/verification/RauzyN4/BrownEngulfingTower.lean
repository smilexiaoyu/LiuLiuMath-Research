import RauzyN4.BrownStableLimit

/-! Produce both stabilized directions from finite relative engulfing.
The stage is chosen before all points; target exhaustion is included in the
protected set so the limiting map cannot miss target points. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.BrownEngulfingTower
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {X:Type*}[TopologicalSpace X]

def CanEngulf (U:Set X):Prop:=
  ∀P K:Set X,IsCompact P → P⊆U → IsCompact K →
    ∃h:X≃ₜX,EqOn h id P ∧ h '' K⊆U

variable (U:Set X)(hU:IsOpen U)(A:CompactExhaustion X)(B:CompactExhaustion U)
  (h:CanEngulf U)

def target (n:ℕ):Set X:=(Subtype.val:U→X) '' B n

structure State (n:ℕ) where
  map:X≃ₜX
  captures:map '' A n⊆U

def initial:State U A 0:=
  ⟨Classical.choose (h ∅ (A 0) isCompact_empty (empty_subset _) (A.isCompact 0)),
    (Classical.choose_spec (h ∅ (A 0) isCompact_empty (empty_subset _) (A.isCompact 0))).2⟩

include h in
theorem exists_step (n:ℕ)(s:State U A n):
    ∃t:State U A (n+1),EqOn t.map s.map (A n) ∧
      EqOn t.map.symm s.map.symm (target U B n):=by
  have hp:IsCompact (s.map '' A n ∪ target U B n):=
    ((A.isCompact n).image s.map.continuous).union ((B.isCompact n).image continuous_subtype_val)
  have hpu:s.map '' A n ∪ target U B n⊆U:=by
    apply union_subset s.captures
    rintro x ⟨y,_,rfl⟩;exact y.property
  obtain ⟨f,hfix,hf⟩:=h _ (s.map '' A (n+1)) hp hpu ((A.isCompact _).image s.map.continuous)
  let t:State U A (n+1):=⟨s.map.trans f,by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=hx
    exact hf ⟨s.map y,⟨y,hy,rfl⟩,rfl⟩⟩
  refine ⟨t,?_,?_⟩
  · intro x hx
    exact hfix (Or.inl ⟨x,hx,rfl⟩)
  · intro y hy
    have he:f.symm y=y:=by
      apply f.injective
      rw [f.apply_symm_apply,hfix (Or.inr hy)]
      rfl
    change s.map.symm (f.symm y)=s.map.symm y
    rw [he]

def step (n:ℕ)(s:State U A n):State U A (n+1):=
  Classical.choose (exists_step U A B h n s)

def stages:(n:ℕ)→State U A n:=
  Nat.rec (initial U A h) (fun n s=>step U A B h n s)

def data:BrownStableLimit.Data U where
  source:=A
  source_mono:=fun _ _ hij=>A.subset hij
  source_cover:=fun x=>by
    obtain ⟨n,hn⟩:=A.exists_mem x
    exact ⟨n+1,A.subset_interior_succ n hn⟩
  target:=target U B
  target_inside:=fun n x hx=>by obtain ⟨y,_,rfl⟩:=hx;exact y.property
  target_mono:=fun _ _ hij=>image_mono (B.subset hij)
  target_cover:=fun y=>by
    obtain ⟨n,hn⟩:=B.exists_mem y
    refine ⟨n+1,?_⟩
    have hop:IsOpen ((Subtype.val:U→X) '' interior (B (n+1))):=
      hU.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    exact interior_maximal (image_mono interior_subset) hop
      ⟨y,B.subset_interior_succ n hn,rfl⟩
  stage:=fun n=>(stages U A B h n).map
  image_inside:=fun n=>(stages U A B h n).captures
  stable:=fun n=>(Classical.choose_spec (exists_step U A B h n (stages U A B h n))).1
  inverse_stable:=fun n=>(Classical.choose_spec (exists_step U A B h n (stages U A B h n))).2

def homeomorph:X≃ₜU:=(data U hU A B h).homeomorph

end RauzyN4.BrownEngulfingTower
