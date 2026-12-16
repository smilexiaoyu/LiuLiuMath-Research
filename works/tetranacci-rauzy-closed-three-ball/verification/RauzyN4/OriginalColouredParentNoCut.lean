import RauzyN4.OriginalRootNoCutPoints
import RauzyN4.OriginalOrderedPuncturedInterfaceNDR

/-! Exact full-set transport from original uncoloured cores to coloured
parents. Point deletion is transported by actual continuous injections;
no deleted-member homology is inferred from absolute contractibility. -/
noncomputable section
open Set Topology
namespace RauzyN4.Coloured.Common.Parents
open Data OccurrenceData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

/-- The two complete colour-zero tiles pull back to the indicated original
core. The equality includes every infinite address. -/
theorem zeroColourPair_as_coreImage (p : ParentId) (i : Fin 10)
    (hc : config (parentId p) =
      [(0,0),(0,integerM (pairVector (corePair i)))]) :
    K p = H '' coreSet i := by
  change realize (config (parentId p)) = _
  rw [hc]
  ext x
  constructor
  · intro hx
    have hx0 : x ∈ tile 0 := by
      simpa only [proj_zero,sub_zero] using hx.2 (0,0) (by simp)
    have hxq : x - proj (integerM (pairVector (corePair i))) ∈ tile 0 :=
      hx.2 (0,integerM (pairVector (corePair i))) (by simp)
    change x ∈ H '' originalTile at hx0
    obtain ⟨y,hy,rfl⟩ := hx0
    change H y - proj (integerM (pairVector (corePair i))) ∈ H '' originalTile at hxq
    obtain ⟨z,hz,he⟩ := hxq
    refine ⟨y,?_,rfl⟩
    rw [coreSet,pairSet_eq]
    refine ⟨hy,?_⟩
    change y - proj (pairVector (corePair i)) ∈ originalTile
    have hz' : z = y - proj (pairVector (corePair i)) := by
      apply H_injective_on_plane (originalTile_subset_plane hz)
        (stable_difference (originalTile_subset_plane hy) (total_P _))
      change H z = H (y - RauzyN4.proj (pairVector (corePair i)))
      calc
        H z = H y - RauzyN4.proj (integerM (pairVector (corePair i))) := he
        _ = H y - H (RauzyN4.proj (pairVector (corePair i))) := by
          rw [RauzyN4.proj_integerM]
        _ = H (y - RauzyN4.proj (pairVector (corePair i))) := by
          simp only [H,M_sub,P_sub]
    exact hz' ▸ hz
  · rintro ⟨y,hy,rfl⟩
    have hy' : y ∈ originalTile ∩ shiftedSet (pairVector (corePair i)) := by
      simpa only [coreSet,pairSet_eq] using hy
    refine ⟨H_mem_plane y,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · simp only [proj_zero,sub_zero]
      exact ⟨y,hy'.1,rfl⟩
    · refine ⟨y - proj (pairVector (corePair i)),hy'.2,?_⟩
      simp only [returnMap,proj_integerM,H,M_sub,P_sub]

/-- Four concrete parent-to-core full-set equalities. -/
def directCoreParent : Fin 4 → ParentId := ![6,10,13,15]
def directCoreIndex : Fin 4 → Fin 10 := ![1,4,7,9]

theorem directCore_config (k : Fin 4) :
    config (parentId (directCoreParent k)) =
      [(0,0),(0,integerM (pairVector (corePair (directCoreIndex k))))] := by
  fin_cases k <;> decide +kernel

theorem directCore_image (k : Fin 4) :
    K (directCoreParent k) = H '' coreSet (directCoreIndex k) :=
  zeroColourPair_as_coreImage _ _ (directCore_config k)

/-- Every actual point deletion, including the marked seam points, remains
connected in each of these complete coloured parents. -/
theorem directCore_puncture_connected (k : Fin 4) (q : R4) :
    IsConnected (K (directCoreParent k) \ {q}) := by
  rw [directCore_image]
  exact Noncut.image_puncture_connected (coreSet_isConnected _)
    (Noncut.core_puncture_connected _) continuous_H
    (fun _ hx _ hy he => H_injective_on_plane
      (RauzyN4.pairSet_plane (corePair (directCoreIndex k)) hx)
      (RauzyN4.pairSet_plane (corePair (directCoreIndex k)) hy) he) q

/-- A complete single-child recursion gives a genuine affine image. -/
theorem singleChild_image (p t : ParentId)
    (ht : ∀ j : Fin 5, ParentData.childParent p j = t)
    (hl : ∀ j : Fin 5, label p j = label p 0) :
    K p = branchAffine (label p 0) '' K t := by
  rw [K_equation]
  have he (j : Fin 5) : piece p j = branchAffine (label p 0) '' K t := by
    simp only [piece,ht j,hl j]
  simp only [he,iUnion_const]

/-- No-cut-point transport in BOTH directions of the actual affine image.
This uses the continuous inverse on the original stable plane. -/
theorem affine_image_noCut_iff (p t : ParentId) (l : Z4)
    (he : K p = branchAffine l '' K t) :
    (∀ q : R4, IsConnected (K p \ {q})) ↔
      (∀ q : R4, IsConnected (K t \ {q})) := by
  have left (x : R4) (hx : x ∈ K t) : G (branchAffine l x - proj l) = x := by
    change G (proj l + H x - proj l) = x
    rw [add_sub_cancel_left,G_H,P_eq_self (K_plane t hx)]
  constructor
  · intro hp q
    have invimage : K t = (fun x => G (x - proj l)) '' K p := by
      rw [he,image_image]
      ext x
      constructor
      · intro hx
        exact ⟨x,hx,left x hx⟩
      · rintro ⟨y,hy,hxy⟩
        have hyx : y = x := (left y hy).symm.trans hxy
        exact hyx ▸ hy
    rw [invimage]
    refine Noncut.image_puncture_connected (original_parents_connected p) hp
      (continuous_G.comp (continuous_id.sub continuous_const)) ?_ q
    intro x hx y hy hxy
    rw [he] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    change G (branchAffine l u - proj l) = G (branchAffine l v - proj l) at hxy
    rw [left u hu,left v hv] at hxy
    exact congrArg (branchAffine l) hxy
  · intro ht q
    rw [he]
    exact Noncut.image_puncture_connected (original_parents_connected t) ht
      (continuous_branchAffine l) ((branchAffine_injOn l).mono (K_plane t)) q

def singleNoCutParent : Fin 7 → ParentId := ![10,19,25,27,30,31,34]
def singleNoCutChild : Fin 7 → ParentId := ![22,10,13,6,22,25,19]

theorem singleNoCut_checks (k : Fin 7) :
    (∀ j : Fin 5, ParentData.childParent (singleNoCutParent k) j = singleNoCutChild k) ∧
    (∀ j : Fin 5, label (singleNoCutParent k) j = label (singleNoCutParent k) 0) := by
  fin_cases k <;> decide +kernel

theorem singleNoCut_iff (k : Fin 7) :
    (∀ q : R4, IsConnected (K (singleNoCutParent k) \ {q})) ↔
      (∀ q : R4, IsConnected (K (singleNoCutChild k) \ {q})) :=
  affine_image_noCut_iff _ _ _
    (singleChild_image _ _ (singleNoCut_checks k).1 (singleNoCut_checks k).2)

def noCutMemberParents : Finset ParentId := {6,10,13,19,22,25,27,30,31,34}

/-- Ten of the thirteen member-parent types are completely noncut. This is
an all-point theorem on the actual sets, not a count of a finite graph. -/
theorem ten_member_parents_no_cut (p : ParentId) (hp : p ∈ noCutMemberParents)
    (q : R4) : IsConnected (K p \ {q}) := by
  have h6 : ∀ q : R4, IsConnected (K 6 \ {q}) := directCore_puncture_connected 0
  have h10 : ∀ q : R4, IsConnected (K 10 \ {q}) := directCore_puncture_connected 1
  have h13 : ∀ q : R4, IsConnected (K 13 \ {q}) := directCore_puncture_connected 2
  have h22 : ∀ q : R4, IsConnected (K 22 \ {q}) := (singleNoCut_iff 0).mp h10
  have h19 : ∀ q : R4, IsConnected (K 19 \ {q}) := (singleNoCut_iff 1).mpr h10
  have h25 : ∀ q : R4, IsConnected (K 25 \ {q}) := (singleNoCut_iff 2).mpr h13
  have h27 : ∀ q : R4, IsConnected (K 27 \ {q}) := (singleNoCut_iff 3).mpr h6
  have h30 : ∀ q : R4, IsConnected (K 30 \ {q}) := (singleNoCut_iff 4).mpr h22
  have h31 : ∀ q : R4, IsConnected (K 31 \ {q}) := (singleNoCut_iff 5).mpr h25
  have h34 : ∀ q : R4, IsConnected (K 34 \ {q}) := (singleNoCut_iff 6).mpr h19
  simp only [noCutMemberParents,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
  | exact h6 q
  | exact h10 q
  | exact h13 q
  | exact h19 q
  | exact h22 q
  | exact h25 q
  | exact h27 q
  | exact h30 q
  | exact h31 q
  | exact h34 q

end RauzyN4.Coloured.Common.Parents
