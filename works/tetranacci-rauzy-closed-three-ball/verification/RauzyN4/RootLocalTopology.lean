import RauzyN4.RootLocalConnected
import RauzyN4.RootNerve

/-! Transfer of complete carrier topology to all twelve original A3 roots. -/
noncomputable section
open Set Topology
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 3000000

def rootCoreIndex : Fin 12 → Fin 10 := ![9,7,4,3,1,0,0,1,3,4,7,9]
def rootCoreReverse : Fin 12 → Bool := ![true,true,true,true,true,true,false,false,false,false,false,false]

theorem rootCore_vector : ∀ r : Fin 12,
    pairVector (corePair (rootCoreIndex r))=if rootCoreReverse r then -rootAt r else rootAt r := by decide

theorem proj_neg (q : Z4) : proj (-q)= -proj q := by
  simpa using proj_sub (0 : Z4) q

def vectorTranslate (q : R4) : R4 ≃ₜ R4 where
  toFun x := q+x
  invFun x := x-q
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := continuous_const.add continuous_id
  continuous_invFun := continuous_id.sub continuous_const

theorem pair_negative_image (q : Z4) :
    vectorTranslate (proj q) '' (originalTile ∩ shiftedSet (-q))=originalTile ∩ shiftedSet q := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hyq⟩,rfl⟩
    have hq : proj q+y ∈ originalTile := by
      change y-proj (-q) ∈ originalTile at hyq
      rw [proj_neg,sub_neg_eq_add,add_comm] at hyq
      exact hyq
    refine ⟨hq,?_⟩
    change proj q+y-proj q ∈ originalTile
    simpa using hy
  · rintro ⟨hx,hxq⟩
    refine ⟨x-proj q,⟨hxq,?_⟩,?_⟩
    · change (x-proj q)-proj (-q) ∈ originalTile
      rw [proj_neg,sub_neg_eq_add,sub_add_cancel]
      exact hx
    · change proj q+(x-proj q)=x
      abel

def rootCoreTransport (r : Fin 12) : R4 ≃ₜ R4 :=
  if rootCoreReverse r then vectorTranslate (proj (rootAt r)) else Homeomorph.refl _

theorem rootCoreTransport_image (r : Fin 12) :
    rootCoreTransport r '' coreSet (rootCoreIndex r)=originalTile ∩ translatedTile (rootAt r) := by
  have hA := (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1
  change rootCoreTransport r '' pairSet (corePair (rootCoreIndex r))=_
  rw [pairSet_eq,rootCore_vector]
  unfold rootCoreTransport
  cases h : rootCoreReverse r
  · simp only [h,Bool.false_eq_true,ite_false,Homeomorph.refl_apply,image_id]
    rw [shiftedSet_of_A3 hA]
  · simp only [h,ite_true]
    rw [pair_negative_image,shiftedSet_of_A3 hA]

def rootContact (r : Fin 12) : Set R4 := originalTile ∩ translatedTile (rootAt r)

def rootCoreHomeomorph (r : Fin 12) : coreSet (rootCoreIndex r) ≃ₜ rootContact r :=
  ((rootCoreTransport r).image _).trans (Homeomorph.setCongr (rootCoreTransport_image r))

theorem rootContact_isConnected (r : Fin 12) : IsConnected (rootContact r) := by
  rw [rootContact,← rootCoreTransport_image]
  exact (coreSet_isConnected _).image _ (rootCoreTransport r).continuous.continuousOn

theorem rootContact_locallyConnectedSpace (r : Fin 12) : LocallyConnectedSpace (rootContact r) := by
  letI := coreSet_locallyConnectedSpace (rootCoreIndex r)
  exact (rootCoreHomeomorph r).symm.locallyConnectedSpace

theorem rootContact_isCompact (r : Fin 12) : IsCompact (rootContact r) := by
  rw [rootContact,← rootCoreTransport_image]
  exact (pairSet_compact _).image (rootCoreTransport r).continuous

/-- All twelve actual root contacts are compact connected locally connected
continua. This does not assert that they are disks or ANRs. -/
theorem original_roots_compact_connected_locallyConnected :
    ∀ r : Fin 12,IsCompact (rootContact r) ∧ IsConnected (rootContact r) ∧
      LocallyConnectedSpace (rootContact r) :=
  fun r => ⟨rootContact_isCompact r,rootContact_isConnected r,rootContact_locallyConnectedSpace r⟩

end RauzyN4
