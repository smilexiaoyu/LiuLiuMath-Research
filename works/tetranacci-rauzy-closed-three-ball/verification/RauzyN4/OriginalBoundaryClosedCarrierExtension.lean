import RauzyN4.OriginalBoundarySeamComparison

/-! The forward extension in R148 Lemma 9.1, with the actual original
boundary as target. The source may be any metric space with a finite closed
cover; the prescribed closed seam contains every distinct-piece overlap.
All target-root absolute extensors are already instantiated, not hypotheses. -/
noncomputable section
open Set Topology
namespace RauzyN4.BoundaryComparison
universe u
set_option maxHeartbeats 5000000
attribute [local fun_prop] boundaryVal_continuous

theorem original_boundary_closed_carrier_extension
    {X : Type u} [MetricSpace X]
    (D : Fin 12 → Set X) (hD : ∀ r, IsClosed (D r))
    (hc : (⋃ r, D r) = univ)
    (A : Set X) (hA : IsClosed A)
    (ho : ∀ r s, r ≠ s → D r ∩ D s ⊆ A)
    (f : C(A, BoundarySpace))
    (hf : ∀ r (x : A), x.val ∈ D r → f x ∈ boundaryFace r) :
    ∃ F : C(X, BoundarySpace),
      (∀ r x, x ∈ D r → F x ∈ boundaryFace r) ∧
      (∀ x : A, F x.val = f x) := by
  have piece : ∀ r, ∃ q : C(D r, rootContact r),
      ∀ (x : D r) (hx : x.val ∈ A),
        (q x).val = boundaryVal (f ⟨x.val,hx⟩) := by
    intro r
    let B : Set (D r) := Subtype.val ⁻¹' A
    let b : C(B, rootContact r) := {
      toFun x := ⟨boundaryVal (f ⟨x.val.val,x.property⟩),
        hf r ⟨x.val.val,x.property⟩ x.val.property⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact boundaryVal_continuous.comp (f.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) }
    obtain ⟨q,hq⟩ := OriginalExtensor.original_root_absolute_extension r B
      (hA.preimage continuous_subtype_val) b
    refine ⟨q, ?_⟩
    intro x hx
    exact congrArg (fun k : C(B,rootContact r) => (k ⟨x,hx⟩).val) hq
  choose q hq using piece
  let maps : ∀ r, C(D r, BoundarySpace) := fun r => (rootInclusion r).comp (q r)
  have agrees (r : Fin 12) (x : D r) (hx : x.val ∈ A) :
      maps r x = f ⟨x.val,hx⟩ := by
    apply boundaryVal_embedding.injective
    exact hq r x hx
  have compatible : ∀ r s x (hr : x ∈ D r) (hs : x ∈ D s),
      maps r ⟨x,hr⟩ = maps s ⟨x,hs⟩ := by
    intro r s x hr hs
    by_cases hrs : r = s
    · subst s; rfl
    · have hx := ho r s hrs ⟨hr,hs⟩
      exact (agrees r ⟨x,hr⟩ hx).trans (agrees s ⟨x,hs⟩ hx).symm
  let F := ClosedPasting.paste D hD hc maps compatible
  refine ⟨F, ?_, ?_⟩
  · intro r x hx
    have he := ClosedPasting.paste_on D hD hc maps compatible r ⟨x,hx⟩
    change F x = maps r ⟨x,hx⟩ at he
    rw [he]
    exact (q r ⟨x,hx⟩).property
  · intro x
    have hh : x.val ∈ ⋃ r, D r := by rw [hc]; trivial
    obtain ⟨r,hr⟩ := mem_iUnion.mp hh
    exact (ClosedPasting.paste_on D hD hc maps compatible r ⟨x.val,hr⟩).trans
      (agrees r ⟨x.val,hr⟩ x.property)

/-- Any continuous map of the ENTIRE original seam which preserves its
root labels extends to the entire unchanged boundary with the same labels. -/
theorem original_seam_map_extension (f : C(seam, BoundarySpace))
    (hf : ∀ r (x : seam), x.val ∈ boundaryFace r → f x ∈ boundaryFace r) :
    ∃ F : C(BoundarySpace, BoundarySpace), RespectsFaces F ∧
      ∀ x : seam, F x.val = f x := by
  have hc : (⋃ r : Fin 12, boundaryFace r) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨r,hr⟩ := boundaryFace_cover x
    exact mem_iUnion.mpr ⟨r,hr⟩
  exact original_boundary_closed_carrier_extension boundaryFace boundaryFace_isClosed hc
    seam seam_closed (fun _ _ hrs _ hx => overlap_mem_seam hrs hx.1 hx.2) f hf

/-- In particular every such extension of the actual seam identity is
homotopic to the actual boundary identity, relative to that entire seam. -/
theorem original_seam_identity_extension_homotopic
    (F : C(BoundarySpace, BoundarySpace)) (hF : RespectsFaces F)
    (hfix : ∀ x : seam, F x.val = x.val) : F.Homotopic (ContinuousMap.id _) :=
  original_boundary_map_homotopic_id F hF (fun x hx => hfix ⟨x,hx⟩)

end RauzyN4.BoundaryComparison
