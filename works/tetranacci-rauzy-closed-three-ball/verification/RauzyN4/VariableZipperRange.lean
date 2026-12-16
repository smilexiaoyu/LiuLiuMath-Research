import RauzyN4.VariableZipperParameters

/-! Graph-directed curve ranges equal the COMPLETE compact original sets.
No subset or finite-prefix approximation is substituted for an arc. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.VariableZipper
open ReversingZipper
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : Data S)

structure CarrierData (D : Data S) where
  carrier : S → Set R4
  compact : ∀ s,IsCompact (carrier s)
  nonempty : ∀ s,(carrier s).Nonempty
  plane : ∀ s,carrier s ⊆ stablePlane
  equation : ∀ s,carrier s=⋃ j : Fin 3,⋃ (_ : j.val ≤ (D.lastIndex s).val),
    branchAffine (D.label s j) '' carrier (D.target s j)

variable (C : CarrierData D)

theorem CarrierData.curve_range (s : S) : range (curve D s)=C.carrier s := by
  let Step (s t : S) (l : Z4) : Prop :=
    ∃ j : Fin 3,j.val ≤ (D.lastIndex s).val ∧ t=D.target s j ∧ l=D.label s j
  have Kform (K : S → Set R4) (s : S) :
      (⋃ j : Fin 3,⋃ (_ : j.val ≤ (D.lastIndex s).val),branchAffine (D.label s j) '' K (D.target s j))=
      ⋃ t : S,⋃ l : Z4,⋃ (_ : Step s t l),branchAffine l '' K t := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨D.target s j,mem_iUnion₂.mpr ⟨D.label s j,⟨j,hj,rfl,rfl⟩,hx⟩⟩
    · intro hx
      obtain ⟨t,hx⟩ := mem_iUnion.mp hx
      obtain ⟨l,hstep,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨j,hj,rfl,rfl⟩ := hstep
      exact mem_iUnion₂.mpr ⟨j,hj,hx⟩
  apply graph_directed_compact_unique (fun s => range (curve D s)) C.carrier Step
    (fun s => isCompact_range (curve D s).continuous)
    (fun s => ⟨curve D s leftEnd,⟨leftEnd,rfl⟩⟩)
    (fun s x hx => by obtain ⟨t,rfl⟩ := hx; exact curve_plane D s t)
    C.compact C.nonempty C.plane
  · intro s
    rw [range_graph]
    exact Kform (fun t => range (curve D t)) s
  · intro s
    rw [C.equation,Kform]

theorem CarrierData.curve_mem (s : S) (t : Interval) : curve D s t ∈ C.carrier s := by
  rw [← C.curve_range D]
  exact mem_range_self t

def endParam (k : Fin 2) : Interval := if k=0 then leftEnd else rightEnd

theorem curve_endpoint (s : S) (k : Fin 2) : curve D s (endParam k)=D.point s k := by
  fin_cases k <;> simp [endParam]

theorem CarrierData.point_mem (s : S) (k : Fin 2) : D.point s k ∈ C.carrier s := by
  rw [← curve_endpoint D s k]
  exact C.curve_mem D s _

theorem branch_injective_plane (l : Z4) {x y : R4} (hx : x ∈ stablePlane)
    (hy : y ∈ stablePlane) (he : branchAffine l x=branchAffine l y) : x=y := by
  apply H_injective_on_plane hx hy
  exact add_left_cancel he

theorem interval_coverage (s : S) (t : Interval) :
    ∃ j : Fin 3,∃ hj : j.val ≤ (D.lastIndex s).val,∃ u : Interval,t=embed D s j hj u := by
  refine ⟨select D s t,select_valid D s t,stretch D s (select D s t) t,?_⟩
  apply Subtype.ext
  change (t:ℝ)=((select D s t:ℝ)+(stretch D s (select D s t) t:ℝ))/denom D s
  rw [eq_div_iff (denom_pos D s).ne']
  simpa only [mul_comm] using selected_coordinate D s t

end RauzyN4.VariableZipper
