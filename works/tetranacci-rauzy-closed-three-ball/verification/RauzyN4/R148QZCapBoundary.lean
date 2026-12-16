import RauzyN4.R148QZCapChains

/-!
The signed cap boundary identity for an arbitrary abelian coefficient group.
This is proved on actual simplex summands, with an integral chain input and
coefficient-group chain output.  It is not inferred from an integral homology
isomorphism.  The Q/Z specialization uses the accepted R and S complexes.

The simplex-category identities below are the same geometric identities as
in the fixed vendor CapProduct source; the coefficient calculation replaces
integer multiplication by the actual linear coproduct-insertion maps.
-/

noncomputable section
open CategoryTheory AlgebraicTopology Module
open scoped Simplicial
open DifferentialGeometry.Topology
open RauzyN4.R148QZCapChains

namespace RauzyN4.R148QZCapBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X]

private theorem simplex_subinterval_front_face_le (k m : ℕ) (i : Fin (k + m + 2))
    (hi : i.val ≤ k) :
    SimplexCategory.subinterval 0 k (show 0 + k ≤ k + m by omega) ≫ SimplexCategory.δ i =
      SimplexCategory.δ (⟨i.val, by omega⟩ : Fin (k + 2)) ≫
        SimplexCategory.subinterval 0 (k + 1) (show 0 + (k + 1) ≤ k + m + 1 by omega) := by
  ext j
  have hj : j.val < k + 1 := j.isLt
  change (i.succAbove ⟨j.val, by omega⟩).val =
    ((⟨i.val, by omega⟩ : Fin (k + 2)).succAbove j).val
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem simplex_subinterval_front_face_lt (k m : ℕ) (i : Fin (k + m + 2))
    (hi : k < i.val) :
    SimplexCategory.subinterval 0 k (show 0 + k ≤ k + m by omega) ≫ SimplexCategory.δ i =
      SimplexCategory.subinterval 0 k (show 0 + k ≤ k + m + 1 by omega) := by
  ext j
  have hj : j.val < k + 1 := j.isLt
  change (i.succAbove ⟨j.val, by omega⟩).val = j.val
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem simplex_subinterval_back_face_le (k m : ℕ) (i : Fin (k + m + 2))
    (hi : i.val ≤ k) :
    SimplexCategory.subinterval k m (show k + m ≤ k + m by omega) ≫ SimplexCategory.δ i =
      SimplexCategory.subinterval (k + 1) m (show k + 1 + m ≤ k + m + 1 by omega) := by
  ext j
  have hj : j.val < m + 1 := j.isLt
  change (i.succAbove ⟨j.val + k, by omega⟩).val = j.val + (k + 1)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem simplex_subinterval_back_face_lt (k m : ℕ) (i : Fin (k + m + 2))
    (hi : k < i.val) :
    SimplexCategory.subinterval k m (show k + m ≤ k + m by omega) ≫ SimplexCategory.δ i =
      SimplexCategory.δ (⟨i.val - k, by omega⟩ : Fin (m + 2)) ≫
        SimplexCategory.subinterval k (m + 1) (show k + (m + 1) ≤ k + m + 1 by omega) := by
  ext j
  have hj : j.val < m + 1 := j.isLt
  change (i.succAbove ⟨j.val + k, by omega⟩).val =
    ((⟨i.val - k, by omega⟩ : Fin (m + 2)).succAbove j).val + k
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem simplexSubinterval_front_face_le
    (k m : ℕ) (i : Fin (k + m + 2)) (hi : i.val ≤ k)
    (σ : integralSingularSimplex (k + m + 1) X) :
    simplexSubinterval 0 k (by omega)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ (⟨i.val, by omega⟩ : Fin (k + 2))
        (simplexSubinterval 0 (k + 1) (by omega) σ) := by
  have h := congrArg (fun θ : ⦋k⦌ ⟶ ⦋k + m + 1⦌ =>
    (TopCat.toSSet.obj (TopCat.of X)).map θ.op σ)
    (simplex_subinterval_front_face_le k m i hi)
  simpa only [simplexSubinterval, SimplicialObject.δ,
    op_comp, Functor.map_comp, types_comp_apply] using h

private theorem simplexSubinterval_front_face_lt
    (k m : ℕ) (i : Fin (k + m + 2)) (hi : k < i.val)
    (σ : integralSingularSimplex (k + m + 1) X) :
    simplexSubinterval 0 k (by omega)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      simplexSubinterval 0 k (by omega) σ := by
  have h := congrArg (fun θ : ⦋k⦌ ⟶ ⦋k + m + 1⦌ =>
    (TopCat.toSSet.obj (TopCat.of X)).map θ.op σ)
    (simplex_subinterval_front_face_lt k m i hi)
  simpa only [simplexSubinterval, SimplicialObject.δ,
    op_comp, Functor.map_comp, types_comp_apply] using h

private theorem simplexSubinterval_back_face_le
    (k m : ℕ) (i : Fin (k + m + 2)) (hi : i.val ≤ k)
    (σ : integralSingularSimplex (k + m + 1) X) :
    simplexSubinterval k m le_rfl
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      simplexSubinterval (k + 1) m (by omega) σ := by
  have h := congrArg (fun θ : ⦋m⦌ ⟶ ⦋k + m + 1⦌ =>
    (TopCat.toSSet.obj (TopCat.of X)).map θ.op σ)
    (simplex_subinterval_back_face_le k m i hi)
  simpa only [simplexSubinterval, SimplicialObject.δ,
    op_comp, Functor.map_comp, types_comp_apply] using h

private theorem simplexSubinterval_back_face_lt
    (k m : ℕ) (i : Fin (k + m + 2)) (hi : k < i.val)
    (σ : integralSingularSimplex (k + m + 1) X) :
    simplexSubinterval k m le_rfl
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ (⟨i.val - k, by omega⟩ : Fin (m + 2))
        (simplexSubinterval k (m + 1) (by omega) σ) := by
  have h := congrArg (fun θ : ⦋m⦌ ⟶ ⦋k + m + 1⦌ =>
    (TopCat.toSSet.obj (TopCat.of X)).map θ.op σ)
    (simplex_subinterval_back_face_lt k m i hi)
  simpa only [simplexSubinterval, SimplicialObject.δ,
    op_comp, Functor.map_comp, types_comp_apply] using h

private theorem sum_fin_front_back {A : Type*} [AddCommMonoid A]
    (k m : ℕ) (F : Fin (k + m + 2) → A) :
    ∑ i, F i = (∑ i : Fin (k + 1), F ⟨i.val, by omega⟩) +
      ∑ j : Fin (m + 1), F ⟨k + 1 + j.val, by omega⟩ := by
  calc
    ∑ i, F i = ∑ i : Fin ((k + 1) + (m + 1)), F (i.cast (by omega)) :=
      (Fin.sum_congr' F (by omega)).symm
    _ = _ := by rw [Fin.sum_univ_add]; rfl

private theorem coefficientCapProduct_boundary_simplex_split
    (D : ModuleCat.{0} ℤ) (k m : ℕ) (φ : coefficientCochain D k X)
    (σ : integralSingularSimplex (k + m + 1) X) :
    coefficientCapProduct D k m φ
        ((integralSingularChains X).d (k + m + 1) (k + m)
          (integralSimplexChain (k + m + 1) σ)) =
      (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        coefficientSimplex D m (simplexSubinterval (k + 1) m (by omega) σ)
          (φ (integralSimplexChain k ((TopCat.toSSet.obj (TopCat.of X)).δ i.castSucc
            (simplexSubinterval 0 (k + 1) (by omega) σ))))) +
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ (k + 1 + j.val) •
        coefficientSimplex D m ((TopCat.toSSet.obj (TopCat.of X)).δ j.succ
          (simplexSubinterval k (m + 1) (by omega) σ))
          (φ (integralSimplexChain k (simplexSubinterval 0 k (by omega) σ))) := by
  rw [integralSimplexChain_boundary, map_sum]
  simp_rw [map_zsmul, coefficientCapProduct_simplex]
  rw [sum_fin_front_back k m]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [simplexSubinterval_front_face_le k m _ (by change i.val ≤ k; omega),
      simplexSubinterval_back_face_le k m _ (by change i.val ≤ k; omega)]
    rfl
  · apply Finset.sum_congr rfl
    intro j _
    rw [simplexSubinterval_front_face_lt k m _ (by
      change k < k + 1 + j.val
      omega), simplexSubinterval_back_face_lt k m _ (by
      change k < k + 1 + j.val
      omega)]
    congr 3
    apply congrArg (fun i : Fin (m + 2) =>
      (TopCat.toSSet.obj (TopCat.of X)).δ i
        (simplexSubinterval k (m + 1) (by omega) σ))
    apply Fin.ext
    change k + 1 + j.val - k = j.val + 1
    omega

/-- Only integer signs act on D; values of D are never used as scalars. -/
private theorem signed_cap_boundary_sum
    {D A : Type*} [AddCommGroup D] [AddCommGroup A]
    (k m : ℕ) (r : Fin (k + 2) → D) (B : Fin (m + 2) → D →+ A) :
    (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val • B 0 (r i.castSucc)) +
        (∑ j : Fin (m + 1), (-1 : ℤ) ^ (k + 1 + j.val) •
          B j.succ (r (Fin.last (k + 1)))) =
      B 0 (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • r i) +
        (-1 : ℤ) ^ k • ∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val •
          B j (r (Fin.last (k + 1))) := by
  have hhigh :
      (∑ j : Fin (m + 1), (-1 : ℤ) ^ (k + 1 + j.val) •
        B j.succ (r (Fin.last (k + 1)))) =
      (-1 : ℤ) ^ k • ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j.val + 1) •
        B j.succ (r (Fin.last (k + 1))) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_smul]
    congr 1
    rw [pow_add, pow_succ, pow_succ]
    ring
  rw [hhigh, Fin.sum_univ_castSucc (fun i : Fin (k + 2) =>
    (-1 : ℤ) ^ i.val • r i), Fin.sum_univ_succ (fun j : Fin (m + 2) =>
      (-1 : ℤ) ^ j.val • B j (r (Fin.last (k + 1))))]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero,
    one_smul, map_add, map_sum, map_zsmul, map_neg, smul_add, smul_smul, pow_succ,
    mul_neg, mul_one, neg_mul, neg_smul, one_zsmul, neg_one_zsmul]
  abel

private theorem simplexSubinterval_front_last (k m : ℕ)
    (σ : integralSingularSimplex (k + m + 1) X) :
    (TopCat.toSSet.obj (TopCat.of X)).δ (Fin.last (k + 1))
        (simplexSubinterval 0 (k + 1) (by omega) σ) =
      simplexSubinterval 0 k (by omega) σ := by
  have h : SimplexCategory.δ (Fin.last (k + 1)) ≫
      SimplexCategory.subinterval 0 (k + 1) (show 0 + (k + 1) ≤ k + m + 1 by omega) =
        SimplexCategory.subinterval 0 k (show 0 + k ≤ k + m + 1 by omega) := by
    ext j
    change ((Fin.last (k + 1)).succAbove j).val + 0 = j.val + 0
    rw [Fin.succAbove_last, Fin.val_castSucc]
  have hm := congrArg (fun θ : ⦋k⦌ ⟶ ⦋k + m + 1⦌ =>
    (TopCat.toSSet.obj (TopCat.of X)).map θ.op σ) h
  simpa only [simplexSubinterval, SimplicialObject.δ,
    op_comp, Functor.map_comp, types_comp_apply] using hm

private theorem simplexSubinterval_back_first (k m : ℕ)
    (σ : integralSingularSimplex (k + m + 1) X) :
    (TopCat.toSSet.obj (TopCat.of X)).δ (0 : Fin (m + 2))
        (simplexSubinterval k (m + 1) (by omega) σ) =
      simplexSubinterval (k + 1) m (by omega) σ := by
  have h : SimplexCategory.δ (0 : Fin (m + 2)) ≫
      SimplexCategory.subinterval k (m + 1) (show k + (m + 1) ≤ k + m + 1 by omega) =
        SimplexCategory.subinterval (k + 1) m (show (k + 1) + m ≤ k + m + 1 by omega) := by
    ext j
    change ((0 : Fin (m + 2)).succAbove j).val + k = j.val + (k + 1)
    rw [Fin.succAbove_zero, Fin.val_succ]
    omega
  have hm := congrArg (fun θ : ⦋m⦌ ⟶ ⦋k + m + 1⦌ =>
    (TopCat.toSSet.obj (TopCat.of X)).map θ.op σ) h
  simpa only [simplexSubinterval, SimplicialObject.δ,
    op_comp, Functor.map_comp, types_comp_apply] using hm

theorem coefficientCoboundary_simplex (D : ModuleCat.{0} ℤ) (k : ℕ)
    (φ : coefficientCochain D k X) (σ : integralSingularSimplex (k + 1) X) :
    coefficientCoboundary D k (k + 1) φ (integralSimplexChain (k + 1) σ) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val •
        φ (integralSimplexChain k ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) := by
  change φ ((integralSingularChains X).d (k + 1) k
    (integralSimplexChain (k + 1) σ)) = _
  rw [integralSimplexChain_boundary, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_zsmul φ _ _

private theorem coefficientCapProduct_boundary_simplex
    (D : ModuleCat.{0} ℤ) (k m : ℕ) (φ : coefficientCochain D k X)
    (σ : integralSingularSimplex (k + m + 1) X) :
    coefficientCapProduct D k m φ
        ((integralSingularChains X).d (k + m + 1) (k + m)
          (integralSimplexChain (k + m + 1) σ)) =
      coefficientSimplex D m (simplexSubinterval (k + 1) m (by omega) σ)
        (coefficientCoboundary D k (k + 1) φ
          (integralSimplexChain (k + 1) (simplexSubinterval 0 (k + 1) (by omega) σ))) +
      (-1 : ℤ) ^ k • (coefficientChains D X).d (m + 1) m
        (coefficientCapProduct D k (m + 1) φ (integralSimplexChain (k + m + 1) σ)) := by
  let r (i : Fin (k + 2)) : D := φ (integralSimplexChain k
    ((TopCat.toSSet.obj (TopCat.of X)).δ i (simplexSubinterval 0 (k + 1) (by omega) σ)))
  let B (j : Fin (m + 2)) : D →ₗ[ℤ] (coefficientChains D X).X m :=
    coefficientSimplex D m ((TopCat.toSSet.obj (TopCat.of X)).δ j
      (simplexSubinterval k (m + 1) (by omega) σ))
  rw [coefficientCapProduct_boundary_simplex_split, coefficientCoboundary_simplex]
  have hc := coefficientCapProduct_simplex D k (m + 1) φ σ
  change coefficientCapProduct D k (m + 1) φ
    (integralSimplexChain (k + m + 1) σ) = _ at hc
  rw [hc, coefficientSimplex_boundary]
  simpa only [r, B, LinearMap.toAddMonoidHom_coe,
    simplexSubinterval_front_last, simplexSubinterval_back_first] using!
    signed_cap_boundary_sum k m r (fun j => (B j).toAddMonoidHom)

private theorem integralSimplexChain_XIsoOfEq {p q : ℕ} (hpq : p = q)
    (σ : integralSingularSimplex p X) :
    ((integralSingularChains X).XIsoOfEq hpq).hom (integralSimplexChain p σ) =
      integralSimplexChain q (hpq ▸ σ) := by
  subst q
  rfl

private theorem simplexSubinterval_cast {p q : ℕ} (hpq : p = q)
    (j k : ℕ) (hjk : j + k ≤ q) (σ : integralSingularSimplex p X) :
    simplexSubinterval j k hjk (hpq ▸ σ) = simplexSubinterval j k (by omega) σ := by
  subst q
  rfl

private theorem coefficientCapProduct_XIsoOfEq_simplex
    (D : ModuleCat.{0} ℤ) (k m : ℕ) (φ : coefficientCochain D (k + 1) X)
    (σ : integralSingularSimplex (k + m + 1) X) :
    coefficientCapProduct D (k + 1) m φ
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom
            (integralSimplexChain (k + m + 1) σ)) =
      coefficientSimplex D m (simplexSubinterval (k + 1) m (by omega) σ)
        (φ (integralSimplexChain (k + 1) (simplexSubinterval 0 (k + 1) (by omega) σ))) := by
  rw [integralSimplexChain_XIsoOfEq, coefficientCapProduct_simplex,
    simplexSubinterval_cast, simplexSubinterval_cast]

/-- The actual signed cap boundary identity with arbitrary coefficients. -/
theorem coefficientCapProduct_boundary (D : ModuleCat.{0} ℤ) (k m : ℕ)
    (φ : coefficientCochain D k X) :
    (coefficientCapProduct D k m φ).comp
        ((integralSingularChains X).d (k + m + 1) (k + m)).hom =
      (coefficientCapProduct D (k + 1) m (coefficientCoboundary D k (k + 1) φ)).comp
          (((integralSingularChains X).XIsoOfEq
            (show k + m + 1 = (k + 1) + m by omega)).hom.hom) +
        (-1 : ℤ) ^ k • (((coefficientChains D X).d (m + 1) m).hom.comp
          (coefficientCapProduct D k (m + 1) φ)) := by
  apply (integralSingularChainBasis (k + m + 1) X).ext
  intro σ
  simp only [LinearMap.comp_apply, LinearMap.add_apply,
    integralSingularChainBasis_apply, coefficientCapProduct_XIsoOfEq_simplex]
  exact coefficientCapProduct_boundary_simplex D k m φ σ

/-- A cocycle capped with an integral cycle is an actual D-valued cycle. -/
theorem coefficientCapProduct_boundary_eq_zero (D : ModuleCat.{0} ℤ) (k m : ℕ)
    (φ : coefficientCochain D k X) (hφ : coefficientCoboundary D k (k + 1) φ = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c = 0) :
    (coefficientChains D X).d (m + 1) m (coefficientCapProduct D k (m + 1) φ c) = 0 := by
  have h := congrArg (fun f : (integralSingularChains X).X (k + m + 1) →ₗ[ℤ]
    (coefficientChains D X).X m => f c) (coefficientCapProduct_boundary D k m φ)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, hφ, hc, map_zero,
    LinearMap.zero_apply, zero_add] at h
  have heval := map_zsmul
    (LinearMap.applyₗ (R := ℤ) (M₂ := (coefficientChains D X).X m) c)
    ((-1 : ℤ) ^ k) (((coefficientChains D X).d (m + 1) m).hom.comp
      (coefficientCapProduct D k (m + 1) φ))
  change ((-1 : ℤ) ^ k • (((coefficientChains D X).d (m + 1) m).hom.comp
    (coefficientCapProduct D k (m + 1) φ))) c =
      (-1 : ℤ) ^ k • (coefficientChains D X).d (m + 1) m
        (coefficientCapProduct D k (m + 1) φ c) at heval
  have hz := heval.symm.trans h.symm
  rcases Nat.even_or_odd k with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using hz
  · simpa only [hk.neg_one_pow, neg_one_zsmul, neg_eq_zero] using hz

/-- The boundary identity for the precise R cochains and S Q/Z chains. -/
theorem qzCapProduct_boundary (k m : ℕ)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X k) :
    (qzCapProduct k m φ).comp ((integralSingularChains X).d (k + m + 1) (k + m)).hom =
      (qzCapProduct (k + 1) m
        ((R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).d k (k + 1) φ)).comp
          (((integralSingularChains X).XIsoOfEq
            (show k + m + 1 = (k + 1) + m by omega)).hom.hom) +
        (-1 : ℤ) ^ k •
          (((R148QZReducedH0.chains.obj (TopCat.of X)).d (m + 1) m).hom.comp
            (qzCapProduct k (m + 1) φ)) := by
  dsimp only [qzCapProduct]
  rw [qzCochainOnVendor_d]
  exact coefficientCapProduct_boundary R148QZReducedH0.coefficients k m
    (qzCochainOnVendor X k φ)

theorem qzCapProduct_boundary_eq_zero (k m : ℕ)
    (φ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).X k)
    (hφ : (R148InjectiveHomologyDual.qzSingularCochains (TopCat.of X)).d k (k + 1) φ = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c = 0) :
    (R148QZReducedH0.chains.obj (TopCat.of X)).d (m + 1) m
      (qzCapProduct k (m + 1) φ c) = 0 := by
  apply coefficientCapProduct_boundary_eq_zero R148QZReducedH0.coefficients k m
    (qzCochainOnVendor X k φ) _ c hc
  rw [← qzCochainOnVendor_d, hφ]
  simp [qzCochainOnVendor]

end RauzyN4.R148QZCapBoundary
