/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ATGP8.ExactWidth
import ATGP8.HeavyDisplays
import ATGP8.RoundedSynthesis
import ATGP8.NinePrimeDecomposition
import ATGP8.ExplicitRatio

/-!
# Manuscript hypotheses, arbitrary rectangular competitors and one minimizing cube

The positive ordinary field norm determines the integer multiplication determinant.
The cyclic-product prime and the chosen valuation prime have separate binders.
-/

namespace ATG.P8.PaperEndpoints

open ATGV3.Realization ATGV3.Realization.OrbitEvaluation ATGV3.Realization.Criterion
open ATGV3.Center ATGV3.Center.Compression ATGV3.Upper.PairFrame ATGV3.Minors
open ATGV3.Descent NumberField IsDedekindDomain
open scoped Classical

noncomputable section

variable {E J : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Fintype J] [DecidableEq J]

theorem self_closure (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    IsNormalClosure ℚ E E := by
  apply Algebra.IsAlgebraic.isNormalClosure_iff.mpr
  refine ⟨fun x => (inferInstance : Normal ℚ E).splits x, ?_⟩
  apply top_unique
  intro x _
  exact normalClosure_le_iff.mp (le_refl (IntermediateField.normalClosure ℚ E E))
    (AlgHom.id ℚ E) (show x ∈ (AlgHom.id ℚ E).fieldRange from ⟨x, rfl⟩)

def autToHom (E : Type) [Field E] [NumberField E] : FieldGroup E ≃ (E →ₐ[ℚ] E) := by
  let f : FieldGroup E → (E →ₐ[ℚ] E) := fun σ => σ.toAlgHom
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g h eq
    exact AlgEquiv.ext fun x => congrArg (fun t : E →ₐ[ℚ] E => t x) eq
  · intro g
    have inj : Function.Injective g.toLinearMap := g.injective
    exact ⟨AlgEquiv.ofBijective g
      ⟨g.injective, LinearMap.injective_iff_surjective.mp inj⟩, rfl⟩

theorem ordinary_norm (R : Subring E) (hR : Submodule.span ℚ (R : Set E) = ⊤)
    (basis : Module.Basis J ℤ R) (ι : J ≃ (E →ₐ[ℚ] E)) (α : R)
    (m : ℕ) (hm : Algebra.norm ℚ (α : E) = (m : ℚ)) :
    orderNorm basis α = (m : ℤ) := by
  let := self_closure E
  apply Int.cast_injective (α := E)
  rw [orderNorm_eq_product basis (orderEmb R ι) (orderEmb_distinct R ι hR)
    (Equiv.refl J), Int.cast_natCast, ← map_natCast (algebraMap ℚ E),
    ← hm, Algebra.norm_eq_prod_automorphisms]
  apply Fintype.prod_equiv (ι.trans (autToHom E).symm)
  intro j
  have he := (autToHom E).apply_symm_apply (ι j)
  exact (congrArg (fun f : E →ₐ[ℚ] E => f (α : E)) he).symm

variable {B X Y : Type} [Fintype B] [DecidableEq B]
  [Group X] [Group Y] [IsCyclic X] [IsCyclic Y] [Fintype (FieldGroup E)]

set_option maxHeartbeats 6200000 in
theorem prime_product_width
    {p a ell : ℕ} (hp : Nat.Prime p) (_odd : Odd p) (ha : 1 ≤ a)
    (e : (X × Y) ≃* FieldGroup E) (hX : Nat.card X = p) (hY : Nat.card Y = p ^ a)
    (R : Subring E) (hR : Submodule.span ℚ (R : Set E) = ⊤)
    (basis : Module.Basis J ℤ R) (ι : J ≃ (E →ₐ[ℚ] E))
    (α : R) (hα : α ≠ 0) (heavy : B) (blocks : Fintype.card B = Fintype.card J)
    (m H D : ℕ) (hm : 0 < m) (hH : 0 < H) (hD : 0 < D)
    (norm : Algebra.norm ℚ (α : E) = (m : ℚ))
    (inverse : ∀ j i, scaledInverse basis (orderEmb R ι) (orderEmb_distinct R ι hR)
      (Equiv.refl J) (H : ℤ) j i ∈ integerImage E)
    (cop : H.Coprime m) (denom : H * budgetThreshold (Fintype.card J) m ∣ D)
    (hell : Nat.Prime ell) (good : ¬ell ∣ H)
    (w : HeightOneSpectrum (RingOfIntegers E)) (over : (ell : RingOfIntegers E) ∈ w.asIdeal)
    (star : J) (_positive : 0 < (fieldOrders E).v w (orderEmb R ι star α))
    (off : ∀ i, i ≠ star → (fieldOrders E).v w (orderEmb R ι i α) = 0)
    (gap : 3 * D.factorization ell < m.factorization ell) :
    let L := p ^ a * (p ^ 2 - p + 1)
    let A := orderTable basis (heavySource heavy (m : ℤ))
    let C := orderTable basis (fun _ : B => α)
    (∀ (U V W : Type*) [Fintype U] [Fintype V] [Fintype W]
        [DecidableEq U] [DecidableEq V] [DecidableEq W] (K : Tensor ℤ U V W),
      K ≠ 0 → Rectangular.MatrixWitness A C (D : ℤ) K →
        L ≤ rowRank K ∧ L ≤ rowRank (fun v u w => K u v w) ∧
          L ≤ rowRank (fun w u v => K u v w)) ∧
    IsLeast (heavyWidths R basis α heavy m D) L ∧
    heavyMinimum R basis α heavy m D = (L : WithTop ℕ) ∧
    ∃ (S : Type) (hs : Fintype S),
      letI := hs
      Fintype.card S = L ∧
      ∃ K : Tensor ℤ S S S, K ≠ 0 ∧ rowRank K = L ∧
        rowRank (fun v u w => K u v w) = L ∧ rowRank (fun w u v => K u v w) = L ∧
        Rectangular.MatrixWitness A C (D : ℤ) K := by
  let := self_closure E
  have mass : m = (orderNorm basis α).natAbs := by
    rw [ordinary_norm R hR basis ι α m norm, Int.natAbs_natCast]
  refine ⟨?_, exact_prime_width R hR basis ι e hp ha hX hY α hα heavy blocks m D
    mass hD.ne' H hH.ne' inverse cop denom w star off hell over good gap⟩
  intro U V W _ _ _ _ _ _ K nz witness
  obtain ⟨comm, size, exp⟩ := cyclic_product_data e ha hX hY
  have dv : ell ∣ m := (hell.dvd_iff_one_le_factorization hm.ne').mpr (by omega)
  have normal := normalized_prime (fieldOrders E) w hell
    (good_prime R hR basis ι hH.ne' inverse cop hell dv w over)
  have unitH : (fieldOrders E).v w (H : E) = 0 := by
    rw [normal.nat_eq H hH.ne', Nat.factorization_eq_zero_of_not_dvd good, Nat.cast_zero]
  have localGap : 0 < (fieldOrders E).v w (m : E) - 3 * (fieldOrders E).v w (D : E) := by
    rw [normal.nat_eq m hm.ne', normal.nat_eq D hD.ne']
    omega
  simpa only [prime_width_formula hp] using
    prime_each_station R hR basis ι α hα heavy m D mass hD.ne' w star off localGap
      H hH.ne' inverse unitH comm hp size exp K nz witness

end
end ATG.P8.PaperEndpoints
