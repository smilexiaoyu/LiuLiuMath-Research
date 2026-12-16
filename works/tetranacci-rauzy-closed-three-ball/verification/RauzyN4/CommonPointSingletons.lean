import RauzyN4.CommonPointSemantics
import RauzyN4.GraphDirectedComparison

/-! Complete original singleton sets, via every child and compact coinduction. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common
open Data
set_option maxHeartbeats 4000000

theorem rationalPoint_affine {p q l : Z4}
    (h : p=(3:ℤ) • l+integerM q) :
    Kernel.rationalPoint p=branchAffine l (Kernel.rationalPoint q) := by
  unfold Kernel.rationalPoint branchAffine
  rw [h,proj_add,Kernel.proj_zsmul,proj_integerM,smul_add,smul_smul,H_smul]
  norm_num [Kernel.witnessDenominator]

abbrev SingletonState := {s : Data.StateId // s ∈ singletonIds}

theorem contact_singleton {s : Data.StateId} (hs : s ∈ singletonIds) :
    contact s={contactPoint s} := by
  let K : SingletonState → Set R4 := fun t => contact t.val
  let F : SingletonState → Set R4 := fun t => {contactPoint t.val}
  let Step : SingletonState → SingletonState → Z4 → Prop := fun a b l =>
    ∃ e ∈ outgoing a.val,rowTarget e=b.val ∧ l=integerM (rowShift e)
  have hcover : ∀ t,∀ x ∈ K t,∃ u l,Step t u l ∧ x ∈ branchAffine l '' K u := by
    intro t x hx
    change x ∈ contact t.val at hx
    rw [contact_graph] at hx
    obtain ⟨e,he,y,hy,hxy⟩ := mem_iUnion₂.mp hx
    have hr := (original_common_point_nonempty_iff _).mp ⟨y,hy⟩
    have ht := (singleton_closed t.val t.property e he hr).1
    exact ⟨⟨rowTarget e,ht⟩,integerM (rowShift e),⟨e,he,rfl,rfl⟩,y,hy,hxy⟩
  have hpost : ∀ a b l,Step a b l → branchAffine l '' F b ⊆ F a := by
    rintro a b l ⟨e,he,ht,rfl⟩ x ⟨y,hy,rfl⟩
    have hy' : y=contactPoint b.val := hy
    rw [hy']
    have hr := singleton_live b.val b.property
    have hcert := (singleton_closed a.val a.property e he (ht ▸ hr)).2
    have hv := rationalPoint_affine hcert
    rw [ht] at hv
    exact hv.symm
  have hsub := graph_directed_compact_inclusion K F Step
    (fun t => contact_compact t.val) (fun t => contact_plane t.val)
    (fun _ => isClosed_singleton) (fun _ => singleton_nonempty _)
    (fun t x hx => by
      have he : x=contactPoint t.val := hx
      rw [he]
      exact Kernel.rationalPoint_plane _) hcover hpost ⟨s,hs⟩
  exact Set.Subset.antisymm hsub
    (singleton_subset_iff.mpr (contactPoint_mem s (singleton_live s hs)))

end RauzyN4.Coloured.Common
