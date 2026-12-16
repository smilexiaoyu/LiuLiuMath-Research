import RauzyN4.ColouredSubtiles

/-! Exact simultaneous subdivision for any nonempty family of original
COLOURED translates. Every child comes from the seven original edges; the
same affine map is used for all tracks. No pairwise/nonempty oracle, finite
carry box, or assumption about a graph's geometric realization is used. -/
noncomputable section
open Set
namespace RauzyN4.Coloured
set_option maxHeartbeats 3000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {ι : Type*}
abbrev Configuration (ι : Type*) := ι → Colour × Z4

def realization (Q : Configuration ι) : Set R4 := {x | ∀ i,x-proj (Q i).2 ∈ tile (Q i).1}

def Compatible (Q : Configuration ι) (e : ι → Fin 7) : Prop := ∀ i,edgeSource (e i)=(Q i).1

def childLabel (Q : Configuration ι) (e : ι → Fin 7) (i0 : ι) : Z4 :=
  (Q i0).2+digitVector (edgeDigit (e i0))

def childConfig (Q : Configuration ι) (e : ι → Fin 7) (i0 : ι) : Configuration ι := fun i =>
  (edgeTarget (e i),carryNext ((Q i).2-(Q i0).2) (edgeDigit (e i)) (edgeDigit (e i0)))

theorem integer_child_identity (q b : Z4) (a c : Bool) :
    q+digitVector a=b+digitVector c+integerM (carryNext (q-b) a c) := by
  ext i
  fin_cases i <;> cases a <;> cases c <;>
    simp [digitVector,intE0,integerM,mass,carryNext,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem child_identity (Q : Configuration ι) (e : ι → Fin 7) (i0 i : ι) :
    proj (Q i).2+(if edgeDigit (e i) then (1:ℝ) else 0) • v=
      proj (childLabel Q e i0)+H (proj (childConfig Q e i0 i).2) := by
  have h := congrArg proj (integer_child_identity (Q i).2 (Q i0).2 (edgeDigit (e i)) (edgeDigit (e i0)))
  simpa only [proj_add,proj_digitVector,proj_integerM,childLabel,childConfig] using h

theorem realization_stable (Q : Configuration ι) (i0 : ι) {x : R4} (hx : x ∈ realization Q) : x ∈ stablePlane := by
  have h := originalTile_subset_plane (tile_subset _ (hx i0))
  have ht : total (x-proj (Q i0).2)=0 := h
  rw [total_sub] at ht
  have hp : total (proj (Q i0).2)=0 := total_P _
  change total x=0
  linarith

theorem child_to_parent (Q : Configuration ι) (e : ι → Fin 7) (i0 : ι) (he : Compatible Q e) :
    branchAffine (childLabel Q e i0) '' realization (childConfig Q e i0) ⊆ realization Q := by
  rintro x ⟨y,hy,rfl⟩ i
  have hm := edge_image_subset (e i) (Set.mem_image_of_mem (digitMap (edgeDigit (e i))) (hy i))
  rw [he i] at hm
  change proj (childLabel Q e i0)+H y-proj (Q i).2 ∈ tile (Q i).1
  have hh := child_identity Q e i0 i
  have hs : H (y-proj (childConfig Q e i0 i).2)=H y-H (proj (childConfig Q e i0 i).2) := by
    simp [H,M_sub,P_sub]
  have hid : digitMap (edgeDigit (e i)) (y-proj (childConfig Q e i0 i).2)=
      proj (childLabel Q e i0)+H y-proj (Q i).2 := by
    unfold digitMap
    rw [hs]
    have hd : (if edgeDigit (e i) then (1:ℝ) else 0) • v=
        proj (childLabel Q e i0)+H (proj (childConfig Q e i0 i).2)-proj (Q i).2 := by rw [← hh]; abel
    rw [hd]
    abel
  rwa [hid] at hm

theorem parent_to_child (Q : Configuration ι) (i0 : ι) {x : R4} (hx : x ∈ realization Q) :
    ∃ e : ι → Fin 7,Compatible Q e ∧ x ∈ branchAffine (childLabel Q e i0) '' realization (childConfig Q e i0) := by
  have hp (i : ι) := edge_preimage (hx i)
  choose e he z hz hval using hp
  let l := childLabel Q e i0
  let y := G (x-proj l)
  have hy : y ∈ stablePlane := G_mem_plane _
  have hxplane := realization_stable Q i0 hx
  have hxy : H y=x-proj l := (H_G _).trans (P_eq_self (stable_difference hxplane (total_P _)))
  refine ⟨e,he,y,?_,?_⟩
  · intro i
    have hh := child_identity Q e i0 i
    have hzP : z i ∈ stablePlane := originalTile_subset_plane (tile_subset _ (hz i))
    have hid : y=proj (childConfig Q e i0 i).2+z i := by
      apply H_injective_on_plane hy
      · change total (proj (childConfig Q e i0 i).2+z i)=0
        rw [total_add]
        have hr : total (proj (childConfig Q e i0 i).2)=0 := total_P _
        rw [hr,hzP,add_zero]
      · rw [H_add,hxy]
        have hv := hval i
        change (if edgeDigit (e i) then (1:ℝ) else 0) • v+H (z i)=x-proj (Q i).2 at hv
        have hid : x=proj (Q i).2+(if edgeDigit (e i) then (1:ℝ) else 0) • v+H (z i) := by rw [add_assoc,hv]; abel
        rw [hid,hh]
        change (proj l+H (proj (childConfig Q e i0 i).2)+H (z i))-proj l=_
        abel
    rw [hid]
    simpa only [add_sub_cancel_left,childConfig] using hz i
  · change proj l+H y=x
    rw [hxy]
    abel

/-- Full original-set equality for every common translated coloured family. -/
theorem realization_subdivision (Q : Configuration ι) (i0 : ι) :
    realization Q=⋃ e : ι → Fin 7,⋃ (_ : Compatible Q e),
      branchAffine (childLabel Q e i0) '' realization (childConfig Q e i0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := parent_to_child Q i0 hx
    exact mem_iUnion₂.mpr ⟨e,he,hx⟩
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    exact child_to_parent Q e i0 he hx

end RauzyN4.Coloured
