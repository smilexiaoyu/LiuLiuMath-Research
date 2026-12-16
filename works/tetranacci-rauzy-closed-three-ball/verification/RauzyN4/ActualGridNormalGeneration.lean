import RauzyN4.FrozenGridNormalGoal

noncomputable section
open Classical
namespace RauzyN4.ActualGridNormalGeneration
open ActualPathGrid GridBoundaryCancellation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Every small face uses the SAME actual grid anchor system. -/
theorem outer_mem_normal {n m : ℕ} (d : Grid (X := X) n m)
    (N : Subgroup (FundamentalGroup X (d.point 0 0))) [N.Normal]
    (hf : ∀ (i : Fin n) (j : Fin m),
      word (d.anchors i.castSucc j.castSucc) (d.face i j)
        (d.anchors i.castSucc j.castSucc) ∈ N) :
    (Path.Homotopic.Quotient.mk d.outer : FundamentalGroup X (d.point 0 0)) ∈ N := by
  let h := fun (i : Fin n) (j : Fin (m+1)) =>
    word (d.anchors i.castSucc j) (d.horizontal i j) (d.anchors i.succ j)
  let v := fun (i : Fin (n+1)) (j : Fin m) =>
    word (d.anchors i j.castSucc) (d.vertical i j) (d.anchors i j.succ)
  let q := QuotientGroup.mk' N
  have hcell : ∀ i j, q (v i.succ j) * q (h i j.castSucc) =
      q (h i j.succ) * q (v i.castSucc j) := by
    intro i j
    have hz : q (word (d.anchors i.castSucc j.castSucc) (d.face i j)
      (d.anchors i.castSucc j.castSucc)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hf i j)
    have hs := word_square (d.anchors i.castSucc j.castSucc)
      (d.anchors i.succ j.castSucc) (d.anchors i.succ j.succ)
      (d.anchors i.castSucc j.succ) (d.horizontal i j.castSucc)
      (d.vertical i.succ j) (d.horizontal i j.succ) (d.vertical i.castSucc j)
    change word (d.anchors i.castSucc j.castSucc) (d.face i j)
      (d.anchors i.castSucc j.castSucc) =
        (h i j.succ * v i.castSucc j)⁻¹ * (v i.succ j * h i j.castSucc) at hs
    rw [hs, map_mul, map_inv, map_mul, map_mul] at hz
    exact (inv_mul_eq_one.mp hz).symm
  have ht := rectangle_telescope n m (fun i j => q (h i j))
    (fun i j => q (v i j)) hcell
  have hw := word_square (d.anchors 0 0) (d.anchors (Fin.last n) 0)
    (d.anchors (Fin.last n) (Fin.last m)) (d.anchors 0 (Fin.last m))
    (d.row 0) (d.column (Fin.last n)) (d.row (Fin.last m)) (d.column 0)
  change word (d.anchors 0 0) d.outer (d.anchors 0 0) = _ at hw
  rw [word_of_refl_class _ (d.anchors_zero)] at hw
  have hrow (j : Fin (m+1)) :
      word (d.anchors 0 j) (d.row j) (d.anchors (Fin.last n) j) =
        reverseProduct (fun i => h i j) :=
    word_concat n (fun i => d.point i j) (fun i => d.horizontal i j) (fun i => d.anchors i j)
  have hcol (i : Fin (n+1)) :
      word (d.anchors i 0) (d.column i) (d.anchors i (Fin.last m)) =
        reverseProduct (v i) := word_concat m (d.point i) (d.vertical i) (d.anchors i)
  rw [hrow, hcol, hcol, hrow] at hw
  apply (QuotientGroup.eq_one_iff (G := FundamentalGroup X (d.point 0 0)) (N := N) _).mp
  change q (Path.Homotopic.Quotient.mk d.outer) = 1
  rw [hw, map_mul, map_inv, map_mul, map_mul, map_reverseProduct,
    map_reverseProduct, map_reverseProduct, map_reverseProduct]
  rw [ht, inv_mul_cancel]

theorem outer_mem_face_normalClosure {n m : ℕ} (d : Grid (X := X) n m) :
    (Path.Homotopic.Quotient.mk d.outer : FundamentalGroup X (d.point 0 0)) ∈
      Subgroup.normalClosure (Set.range (fun ij : Fin n × Fin m =>
        word (d.anchors ij.1.castSucc ij.2.castSucc) (d.face ij.1 ij.2)
          (d.anchors ij.1.castSucc ij.2.castSucc))) := by
  apply outer_mem_normal d
  intro i j
  exact Subgroup.subset_normalClosure ⟨(i,j),rfl⟩

theorem original_frozen_goal : GridNormalGoal.GridNormalGenerationGoal := by
  intro X _ n m d
  exact outer_mem_face_normalClosure d

end RauzyN4.ActualGridNormalGeneration
