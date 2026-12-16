import RauzyN4.EssentialAnchorSeparation

/-! A connected boundary-attached deletion cannot be swallowed by a closed
filling whose boundary avoids it. The SAME original filling is retained;
no PL sphere, fundamental group or irreducibility hypothesis is needed. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
variable {X:Type*}[TopologicalSpace X]

structure Deletion (A T:Set X):Prop where
  witness:∃B:Set X,IsConnected B ∧ closure (interior B)=B ∧ B⊆A ∧
    T⊆A ∧ A\B⊆T ∧ T⊆(interior B)ᶜ ∧ (B∩frontier A).Nonempty

def Retains (A T:Set X):Prop:=T⊆A ∧
  ∀Q:Set X,IsClosed Q → Q⊆interior A → frontier Q⊆interior T → Q⊆interior T

theorem deletion_retains {A T:Set X}(h:Deletion A T):Retains A T:=by
  obtain ⟨B,hBc,hBreg,_,hTA,hout,havoid,z,hzB,hzA⟩:=h.witness
  have hi:interior T⊆Bᶜ:=by
    have hh:=interior_mono havoid
    rwa [interior_compl,hBreg] at hh
  refine ⟨hTA,?_⟩
  intro Q hQc hQA hf
  have hd:Disjoint B (frontier Q):=disjoint_left.mpr (fun x hb hq=>hi (hf hq) hb)
  have hBQ:B⊆Qᶜ:=by
    rcases EssentialAnchorSeparation.connected_avoiding_frontier hBc.isPreconnected hQc hd with hin|hout'
    · exact (hzA.2 (hQA (interior_subset (hin hzB)))).elim
    · exact hout'
  have hQT:Q⊆T:=fun x hx=>hout ⟨interior_subset (hQA hx),fun hb=>hBQ hb hx⟩
  intro x hx
  by_cases hxi:x∈interior Q
  · exact interior_mono hQT hxi
  · exact hf ⟨subset_closure hx,hxi⟩

theorem retains_refl (A:Set X):Retains A A:=⟨subset_rfl,fun _ _ h _=>h⟩

theorem retains_trans {A B C:Set X}(hAB:Retains A B)(hBC:Retains B C):Retains A C:=by
  refine ⟨hBC.1.trans hAB.1,?_⟩
  intro Q hQc hQA hf
  exact hBC.2 Q hQc (hAB.2 Q hQc hQA (hf.trans (interior_mono hBC.1))) hf

end RauzyN4.BoundaryDeletionRetention
