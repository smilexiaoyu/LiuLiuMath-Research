import RauzyN4.BingPaidCrossingUpdates
import RauzyN4.BingFiniteUpdatePayment
import RauzyN4.BingMatchedSurfaceSections
import RauzyN4.BingFiniteMarkedCrossings

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteSurfaceBatch

open BingRadialSuccessor (E)
open BingShortAffineSlices (Height)
open BingTransversePrismPair (Space mark disk)
open BingPhysicalTransversePair (Sections boxCell)
open BingPaidCrossingCells (Paid physical)
open BingTwoLocalUpdates (Carries drift Updates)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

/-- The same two ambient maps operate at every mark. Their first move sends the
entire old disk to the intermediate disk, and their second uses this exact
output. The maps move a common open ball at every artificial interface. -/
structure Batch {ι : Type*} (S T : Set E) (H h k : E ≃ₜ E) (x y : ι → E)
    (U : ι → Set E) (G : ι → Space ≃ₜ E) (r ε : ℝ) : Prop where
  local_maps : ∃ a b : ι → E ≃ₜ E,
    BingFiniteUpdatePayment.Payment H h k U a b ε ∧ ∀ i, Updates (G i) H (a i) (b i) (U i) r ε
  sections : ∀ i, Sections S T (x i) (y i) (fun side => boxCell (G i) side r) (h.trans k) (h.trans k).symm
  stages : ∀ i side,
    Carries h (S ∩ boxCell (G i) side r) (G i '' disk side r (3/2)) ∧
    Carries k (G i '' disk side r (3/2)) (T ∩ boxCell (G i) side r)
  midpoint : ∀ i, h (x i) = G i (mark (3/2)) ∧ k (G i (mark (3/2))) = y i
  overlap : ∀ i, ∃ ρ > 0, ball (G i (mark (3/2))) ρ ⊆ U i ∩ {z | h z ≠ z ∧ k z ≠ z}

variable {ι : Type*} {S T : Set E} {H h k : E ≃ₜ E} {x y : ι → E}
  {U : ι → Set E} {G : ι → Space ≃ₜ E} {r ε : ℝ}

theorem Batch.total (P : Batch S T H h k x y U G r ε) :
    drift H (H.trans h) + drift H.symm (H.trans h).symm +
      drift (H.trans h) ((H.trans h).trans k) +
      drift (H.trans h).symm ((H.trans h).trans k).symm < ε := by
  obtain ⟨_,_,pay,_⟩ := P.local_maps
  exact pay.total

theorem Batch.fixed_outside (P : Batch S T H h k x y U G r ε) :
    EqOn h id (⋃ i, U i)ᶜ ∧ EqOn k id (⋃ i, U i)ᶜ := by
  obtain ⟨_,_,pay,_⟩ := P.local_maps
  exact ⟨pay.first_fixed,pay.second_fixed⟩

theorem Batch.outside_inverse (P : Batch S T H h k x y U G r ε) :
    EqOn ((H.trans h).trans k).symm H.symm (⋃ i, U i)ᶜ := by
  obtain ⟨a,b⟩ := P.fixed_outside
  intro z hz
  change H.symm (h.symm (k.symm z)) = H.symm z
  rw [show k.symm z = z from k.symm_apply_eq.mpr (b hz).symm,
      show h.symm z = z from h.symm_apply_eq.mpr (a hz).symm]

private theorem carries_of_image (f : E ≃ₜ E) {P Q : Set E} (e : f '' P = Q) : Carries f P Q := by
  refine ⟨e,?_⟩
  rw [← e,f.image_symm,f.preimage_image]

/-- Each move preserves each physical cell, including its full boundary. -/
theorem Batch.each_cell (P : Batch S T H h k x y U G r ε) (i : ι) (side : Bool) :
    let C := boxCell (G i) side r
    Carries h C C ∧ Carries k C C := by
  obtain ⟨f,g,pay,steps⟩ := P.local_maps
  have sub := (steps i).cells_in side
  exact ⟨carries_of_image _ (((pay.first_on i).mono sub).image_eq.trans ((steps i).first.preserve_cells side)),
    carries_of_image _ (((pay.second_on i).mono sub).image_eq.trans ((steps i).second.preserve_cells side))⟩

/-- In both directions the first rim lands exactly on the intermediate rim
and the second move starts from that very rim. -/
theorem Batch.rims (P : Batch S T H h k x y U G r ε) (i : ι) (side : Bool) :
    let C := boxCell (G i) side r
    let M := G i '' disk side r (3/2)
    Carries h ((S ∩ C) ∩ frontier C) (M ∩ frontier C) ∧
    Carries k (M ∩ frontier C) ((T ∩ C) ∩ frontier C) := by
  let C := boxCell (G i) side r
  obtain ⟨one,two⟩ := P.each_cell i side
  obtain ⟨first,second⟩ := P.stages i side
  constructor
  · apply carries_of_image
    rw [image_inter h.injective,first.forward,h.image_frontier,one.forward]
  · apply carries_of_image
    rw [image_inter k.injective,second.forward,k.image_frontier,two.forward]

/-- One and the same point on both artificial cell boundaries is moved by
each update. The common nonfixed neighborhood has positive radius. -/
theorem Batch.artificial_face_moves (P : Batch S T H h k x y U G r ε) (hr : 0 < r) (i : ι) :
    let m := G i (mark (3/2))
    (∀ side, m ∈ frontier (boxCell (G i) side r)) ∧
      ∃ ρ > 0, ball m ρ ⊆ U i ∩ {z | h z ≠ z ∧ k z ≠ z} := by
  refine ⟨?_,P.overlap i⟩
  intro side
  have ht : (3/2 : ℝ) ∈ Icc (1-r) (2+r) := ⟨by linarith,by linarith⟩
  have middle := (BingTransversePrismPair.cell_inter_cell hr).subset
    (show mark (3/2) ∈ BingTransversePrismPair.cell false r (1-r) (2+r) ∩
       BingTransversePrismPair.cell true r (1-r) (2+r) from
       ⟨BingTransversePrismPair.mark_mem_cell false hr ht,BingTransversePrismPair.mark_mem_cell true hr ht⟩)
  rw [boxCell,← (G i).image_frontier]
  exact mem_image_of_mem (G i) (BingTransversePrismPair.face_subset_cell_frontier side hr middle)

/-- Choose one width before either stage is performed. The finite composition
agrees with both original local ambient maps on every whole support window. -/
theorem finite_surface_batch {ι : Type*} [Fintype ι] {S T : Set E} {H : E ≃ₜ E}
    {x y : ι → E} {U : ι → Set E} {Q : ι → Space ≃ᵃ[ℝ] E} {a b : ι → Height} {ε w : ℝ}
    (hε : 0 < ε) (hw : 0 < w) (apart : Pairwise (fun i j => Disjoint (U i) (U j)))
    (P : ∀ i, Paid S T H (x i) (y i) ε (Q i) (a i) (b i) (U i) w) :
    ∃ d > (0:ℝ), d ≤ w ∧ ∀ r ∈ Ioo (0:ℝ) d, ∃ h k : E ≃ₜ E,
      Batch S T H h k x y U (fun i => physical (Q i) (a i) (b i)) r ε := by
  classical
  let G := fun i => physical (Q i) (a i) (b i)
  choose dw pos small moves using fun i => BingPaidCrossingUpdates.paid_two_moves (P i)
  obtain ⟨d,hd,cap,all⟩ := BingFiniteMarkedCrossings.common_positive_width dw pos hw
  refine ⟨d,hd,cap,?_⟩
  intro r hr
  have width : r ∈ Ioo (0:ℝ) w := ⟨hr.1,hr.2.trans_le cap⟩
  choose f g steps hit carries _ using fun i => moves i r ⟨hr.1,hr.2.trans_le (all i)⟩
  obtain ⟨h,k,pay⟩ := BingFiniteUpdatePayment.finite_update_payment apart H f g
    (fun i => (steps i).first.pl) (fun i => (steps i).second.pl)
    (fun i => (steps i).first.fixed) (fun i => (steps i).second.fixed) hε
    (fun i => (P i).bounded) (fun i => (P i).inverse_bounded)
    (fun i => (P i).forward_cost) (fun i => (P i).inverse_cost)
  let C := fun i side => boxCell (G i) side r
  have cin (i : ι) (side : Bool) : C i side ⊆ U i := (steps i).cells_in side
  have xU (i : ι) : x i ∈ U i := (P i).segment_in (left_mem_segment ℝ _ _)
  have midU (i : ι) : G i (mark (3/2)) ∈ U i := by
    have old := (P i).old_mark
    have hit' : f i (x i) = G i (mark (3/2)) := (congrArg (f i) old.symm).trans (steps i).first.mark_to
    exact (steps i).first.preserve_open.subset ⟨x i,xU i,hit'⟩
  have midpoint (i : ι) : h (x i) = G i (mark (3/2)) ∧ k (G i (mark (3/2))) = y i :=
    ⟨((pay.first_on i) (xU i)).trans
       ((congrArg (f i) (P i).old_mark.symm).trans (steps i).first.mark_to),
     ((pay.second_on i) (midU i)).trans ((steps i).second.mark_to.trans (P i).new_mark)⟩
  refine ⟨h,k,⟨⟨f,g,pay,steps⟩,?_,?_,midpoint,?_⟩⟩
  · intro i
    obtain ⟨fi,gi,geom⟩ := ((P i).uniform_width r width).2.2.2
    have agree :=  (pay.composite_on i).1
    apply BingMatchedSurfaceSections.sections_of_carried_caps geom (h.trans k) (pay.first_pl.trans pay.second_pl)
    · intro side
      exact ((agree.mono (cin i side)).image_eq).trans (carries i side).1.forward
    · intro side
      exact ((agree.mono (inter_subset_right.trans (cin i side))).image_eq).trans (carries i side).2.forward
    · exact (agree (xU i)).trans (hit i)
  · intro i side
    obtain ⟨old,newDisk⟩ := ((P i).uniform_width r width).2.2.1 side
    have oldMove : f i '' (S ∩ C i side) = G i '' disk side r (3/2) := by
      change f i '' (S ∩ boxCell (physical (Q i) (a i) (b i)) side r) = _
      rw [old]
      exact (steps i).first.disk_to side
    have into : G i '' disk side r (3/2) ⊆ U i := by
      rw [← oldMove]
      exact (image_mono (inter_subset_right.trans (cin i side))).trans (steps i).first.preserve_open.subset
    have newMove : g i '' (G i '' disk side r (3/2)) = T ∩ C i side :=
      ((steps i).second.disk_to side).trans newDisk.symm
    exact ⟨carries_of_image _ (((pay.first_on i).mono (inter_subset_right.trans (cin i side))).image_eq.trans oldMove),
      carries_of_image _ (((pay.second_on i).mono into).image_eq.trans newMove)⟩
  · intro i
    obtain ⟨ρ,hρ,loc⟩ := (steps i).overlap_ball (P i).open_window
    refine ⟨ρ,hρ,?_⟩
    intro z hz
    obtain ⟨inside,one,two⟩ := loc hz
    exact ⟨inside,fun eq => one (((pay.first_on i) inside).symm.trans eq),
      fun eq => two (((pay.second_on i) inside).symm.trans eq)⟩

end RauzyN4.BingFiniteSurfaceBatch
