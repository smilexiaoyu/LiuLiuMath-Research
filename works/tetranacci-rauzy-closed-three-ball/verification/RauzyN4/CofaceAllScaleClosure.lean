import RauzyN4.CofaceParentTransport
import RauzyN4.CofaceRootData
import RauzyN4.CofaceChildClosure

/-! All-scale original coface coverage from a FINITE COMPLETE classifier.
Every nonempty actual joint at every integer depth is an exact translated
row of the 1220-row table. No finite-depth extrapolation or deleted exits. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.Faces
open _root_.RauzyN4.Coloured.Common.Cofaces.Faces.Finite
set_option maxHeartbeats 4000000

def level (r : Fin 12) : ℕ → Cells
  | 0 => (rootCover r).members
  | n+1 => children (level r n)

theorem all_level_cofaces (r : Fin 12) (n : ℕ) :
    ∀ A : Cells,A ≠ [] → (∀ c ∈ A,c ∈ level r n) → (joint A).Nonempty → Recognized A := by
  induction n with
  | zero =>
    intro A hA hsub hpos
    exact (rootClassifier r).subfamily_classified A hA hsub hpos
  | succ n ih =>
    intro A hA hsub hpos
    exact recognized_children allClassifiers (level r n) ih A hA hsub hpos

/-- Entire sets at every level still cover the unchanged original root. -/
theorem original_root_all_level_cover (r : Fin 12) (n : ℕ) :
    rootContact r=(H^[n]) '' carrier (level r n) := by
  induction n with
  | zero => simpa only [Function.iterate_zero,Set.image_id,level] using (rootCover r).original_cover
  | succ n ih =>
    rw [ih,complete_children,image_image]
    change ((H^[n]) ∘ H) '' carrier (level r (n+1))=(H^[n+1]) '' carrier (level r (n+1))
    congr 1

theorem H_iterate_plane (n : ℕ) {x : R4} (hx : x ∈ stablePlane) : (H^[n]) x ∈ stablePlane := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact H_mem_plane _

theorem H_iterate_injective (n : ℕ) {x y : R4} (hx : x ∈ stablePlane) (hy : y ∈ stablePlane)
    (h : (H^[n]) x=(H^[n]) y) : x=y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
    exact ih (H_injective_on_plane (H_iterate_plane n hx) (H_iterate_plane n hy) h)

def scaledJoint (n : ℕ) (A : Cells) : Set R4 :=
  {x | x ∈ stablePlane ∧ ∀ c ∈ A,x ∈ (H^[n]) '' placed c}

theorem scaled_joint_exact (n : ℕ) (A : Cells) (hne : A ≠ []) :
    scaledJoint n A=(H^[n]) '' joint A := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil A hne
    obtain ⟨y,hy,hyx⟩ := hx.2 c hc
    refine ⟨y,⟨placed_plane c hy,?_⟩,hyx⟩
    intro d hd
    obtain ⟨z,hz,hzx⟩ := hx.2 d hd
    have he : y=z := H_iterate_injective n (placed_plane c hy) (placed_plane d hz) (hyx.trans hzx.symm)
    rwa [he]
  · rintro ⟨y,hy,rfl⟩
    exact ⟨H_iterate_plane n hy.1,fun c hc => ⟨y,hy.2 c hc,rfl⟩⟩

/-- Exact full-family normalization of ANY nonempty original joint at ANY
scale, including every multi-address and periodic boundary point. -/
theorem every_original_scale_joint_is_in_table (r : Fin 12) (n : ℕ) (A : Cells)
    (hne : A ≠ []) (hsub : ∀ c ∈ A,c ∈ level r n) (hp : (scaledJoint n A).Nonempty) :
    ∃ i : Fin 1220,∃ b : Z4,sameCells A (shiftCells b (Table.row i).members) ∧
      scaledJoint n A=(fun x => (H^[n]) (proj b+x)) '' contact (Table.row i).common := by
  have hpos : (joint A).Nonempty := by
    rw [scaled_joint_exact n A hne,image_nonempty] at hp
    exact hp
  obtain ⟨i,b,he⟩ := all_level_cofaces r n A hne hsub hpos
  refine ⟨i,b,he,?_⟩
  rw [scaled_joint_exact n A hne,joint_same he,joint_shift,(Table.row i).full_joint,image_image]
  rfl

end RauzyN4.Coloured.Common.Cofaces.Faces
