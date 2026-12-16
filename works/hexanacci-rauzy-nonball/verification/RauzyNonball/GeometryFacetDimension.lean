import RauzyNonball.GeometryCellTiling
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! The ambient affine-dimension criterion for a projected facet. -/

open scoped Pointwise BigOperators
namespace RauzyNonball.Geometry
open Set
noncomputable section

variable {n p : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private def fillFree (s : Finset (Fin n)) : (↥(sᶜ) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u k := if h : k ∈ s then 0 else u ⟨k,Finset.mem_compl.mpr h⟩
  map_add' u v := by funext k; by_cases h : k ∈ s <;> simp [h]
  map_smul' a u := by funext k; by_cases h : k ∈ s <;> simp [h]

/-- A cube with s pinned coordinates has at most n−|s| affine dimensions after
any linear map. The proof represents every difference in the free coordinate space. -/
theorem image_cubicalFace_finrank_le (F : (Fin n → ℝ) →ₗ[ℝ] E)
    (z : Fin n → ℤ) (s : Finset (Fin n)) :
    Module.finrank ℝ (vectorSpan ℝ (F '' cubicalFace z s)) ≤ n-s.card := by
  let L := F.comp (fillFree s)
  have hs : vectorSpan ℝ (F '' cubicalFace z s) ≤ LinearMap.range L := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨fun i => x i.val - y i.val,?_⟩
    change F (fillFree s _) = F x - F y
    rw [← map_sub]
    congr 1
    funext k
    by_cases h : k ∈ s
    · simp [fillFree,h,(hx k).2.2 h,(hy k).2.2 h]
    · simp [fillFree,h]
  calc
    _ ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hs
    _ ≤ Module.finrank ℝ (↥(sᶜ) → ℝ) := L.finrank_range_le
    _ = n-s.card := by simp

/-- A nonempty intersection whose image has affine dimension at least p−1
actually contains a whole elementary two-coordinate-pinned ridge. -/
theorem common_ridge_of_image_finrank (hp : 0 < p) (F : (Fin (p+1) → ℝ) →ₗ[ℝ] E)
    {z w : Fin (p+1) → ℤ} {i j : Fin (p+1)}
    (hi : (lowerFace z i ∩ lowerFace w j).Nonempty)
    (hd : p-1 ≤ Module.finrank ℝ (vectorSpan ℝ (F '' (lowerFace z i ∩ lowerFace w j)))) :
    ∃ (a : Fin (p+1) → ℤ) (u v : Fin (p+1)), u ≠ v ∧
      cubicalFace a {u,v} ⊆ lowerFace z i ∩ lowerFace w j := by
  let a (k : Fin (p+1)) := max (z k) (w k)
  let s := ({i} : Finset (Fin (p+1))) ∪ {j} ∪ Finset.univ.filter (fun k => z k ≠ w k)
  have he : lowerFace z i ∩ lowerFace w j = cubicalFace a s := cubicalFace_inter hi
  rw [he] at hd
  have hs := hd.trans (image_cubicalFace_finrank_le F a s)
  have hu : s.card ≤ p+1 := by simpa using Finset.card_le_univ s
  have hs2 : s.card ≤ 2 := by omega
  obtain ⟨t,hst,_,ht⟩ := Finset.exists_subsuperset_card_eq (s.subset_univ) hs2
    (by simp; omega : 2 ≤ (Finset.univ : Finset (Fin (p+1))).card)
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp ht
  refine ⟨a,u,v,huv,?_⟩
  rw [he]
  intro x hx k
  exact ⟨(hx k).1,(hx k).2.1,fun hk => (hx k).2.2 (hst hk)⟩

/-- A facet in the ordinary affine-dimension sense forces hinge at most one. -/
theorem projected_facet_finrank_hinge (hp : 0 < p) {z w : Fin (p+1) → ℤ} {i j : Fin (p+1)}
    (hz : ActiveFace (p+1) z i) (hw : ActiveFace (p+1) w j)
    (hI : (projectedCell (p+1) z i ∩ projectedCell (p+1) w j).Nonempty)
    (hd : p-1 ≤ Module.finrank ℝ (vectorSpan ℝ (projectedCell (p+1) z i ∩ projectedCell (p+1) w j))) :
    nu (z-w) ≤ 1 := by
  rw [projectedCell_inter hz hw] at hI hd
  obtain ⟨a,u,v,huv,hsub⟩ := common_ridge_of_image_finrank hp (project (p+1)).toLinearMap hI.of_image hd
  exact nu_le_one_of_common_ridge (k := i) (l := j) huv (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2)

/-- The same affine-dimension test on the actual scaled cells bounds the hinge
of their level-k parent corners. -/
theorem scaled_facet_ancestor_hinge (hp : 0 < p) (m k : ℕ) (q t : ActiveCellIndex (p+1))
    (hi : (scaledCell (p+1) m q ∩ scaledCell (p+1) m t).Nonempty)
    (hd : p-1 ≤ Module.finrank ℝ (vectorSpan ℝ (scaledCell (p+1) m q ∩ scaledCell (p+1) m t))) :
    nu ((parent (rho (p+1)))^[k] q.val.1 - (parent (rho (p+1)))^[k] t.val.1) ≤ 1 := by
  let F := (H (p+1)^m).toLinearMap.comp (project (p+1)).toLinearMap
  have hinj : Function.Injective (H (p+1)^m) := (HpowEquiv (p+1) m).injective
  have he : scaledCell (p+1) m q ∩ scaledCell (p+1) m t =
      F '' (lowerFace q.val.1 q.val.2 ∩ lowerFace t.val.1 t.val.2) := by
    unfold scaledCell
    rw [← image_inter hinj,projectedCell_inter q.property t.property]
    exact (Set.image_comp _ _ _).symm
  rw [he] at hi hd
  obtain ⟨a,u,v,huv,hsub⟩ := common_ridge_of_image_finrank hp F hi.of_image hd
  have hhinge := nu_le_one_of_common_ridge (k := q.val.2) (l := t.val.2) huv
    (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2)
  have hn := Nat.succ_pos p
  have hstrip (v : ActiveCellIndex (p+1)) : InStrip (rho (p+1)) v.val.1 :=
    ⟨v.property.1,v.property.2.trans_le (weight_le_one (rho_spec hn).1.le (standard_root hn) _)⟩
  exact (nu_ancestor_le (half_lt_rho hn) (standard_root hn) (hstrip q) (hstrip t) k).trans hhinge

#print axioms image_cubicalFace_finrank_le
#print axioms common_ridge_of_image_finrank
#print axioms projected_facet_finrank_hinge
#print axioms scaled_facet_ancestor_hinge
end
end RauzyNonball.Geometry
