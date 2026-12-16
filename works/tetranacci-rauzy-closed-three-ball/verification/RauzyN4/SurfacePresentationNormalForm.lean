import RauzyN4.SurfacePresentationKernel

/-! Exact two-sided normal form, not merely a faithful embedding. All
integer translates of the remaining generators are explicitly recovered. -/
noncomputable section
namespace RauzyN4.SurfacePresentationNormalForm
open SurfacePresentationGoal SurfaceFreeShift SurfacePresentationMaps
open SurfacePresentationReturn SurfacePresentationKernel GroupIntertwining
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {A : Type*} (twisted : Bool) (w : FreeGroup A)

theorem shift_power_letter (k : ℤ) (a : A) :
    (shift twisted w ^ k) (letter 0 a) = letter k a := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [show (n : ℤ)+1 = 1+(n : ℤ) by omega,zpow_add,zpow_one]
    change forward twisted w ((shift twisted w ^ (n : ℤ)) (letter 0 a)) = _
    rw [ih,forward_letter]
    congr 1 <;> omega
  | pred n ih =>
    rw [show -(n : ℤ)-1 = -1 + -(n : ℤ) by omega,zpow_add,zpow_neg_one]
    change backward twisted w ((shift twisted w ^ (-(n : ℤ))) (letter 0 a)) = _
    rw [ih,backward_letter]
    congr 1 <;> omega

theorem T_power (k : ℤ) : T twisted w ^ k =
    (SemidirectProduct.inr (Multiplicative.ofAdd k) : Model twisted w) := by
  have he : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
    change k • (1 : ℤ) = k
    simp
  change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : Model twisted w) ^ k = _
  rw [← map_zpow,he]

theorem conjugated_layer (k : ℤ) (a : A) :
    T twisted w ^ k * SemidirectProduct.inl (letter 0 a) * (T twisted w ^ k)⁻¹ =
      (SemidirectProduct.inl (letter k a) : Model twisted w) := by
  have h := SemidirectProduct.inl_aut (φ := action twisted w)
    (Multiplicative.ofAdd k) (letter 0 a)
  have ha : action twisted w (Multiplicative.ofAdd k) (letter 0 a) = letter k a :=
    shift_power_letter twisted w k a
  rw [ha] at h
  simpa only [T_power,map_inv] using h.symm

theorem into_after_return :
    (intoModel twisted w).comp (backToPresentation twisted w) = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · apply FreeGroup.ext_hom
    intro a
    cases a with
    | none =>
      change intoModel twisted w (backToPresentation twisted w
        (SemidirectProduct.inl meridian)) = SemidirectProduct.inl meridian
      simp only [backToPresentation,SemidirectProduct.lift_inl,kernelEvaluation_meridian,
        sourceB,intoModel_of,modelGenerator,B]
    | some p =>
      rcases p with ⟨k,a⟩
      change intoModel twisted w (backToPresentation twisted w
        (SemidirectProduct.inl (letter k a))) = SemidirectProduct.inl (letter k a)
      simp only [backToPresentation,SemidirectProduct.lift_inl,kernelEvaluation_letter,
        map_mul,map_inv,map_zpow,sourceT,sourceA,intoModel_of,modelGenerator]
      exact conjugated_layer twisted w k a
  · apply MonoidHom.ext
    intro n
    change intoModel twisted w (backToPresentation twisted w
      (SemidirectProduct.inr n)) = SemidirectProduct.inr n
    simp only [backToPresentation,SemidirectProduct.lift_inr]
    change intoModel twisted w (sourceT twisted w ^ Multiplicative.toAdd n) = _
    rw [map_zpow]
    have ht : intoModel twisted w (sourceT twisted w) = T twisted w :=
      intoModel_of twisted w (Sum.inl false)
    rw [ht]
    exact T_power twisted w (Multiplicative.toAdd n)

/-- A literal isomorphism; no normal form theorem is a hypothesis. -/
def presentationEquivModel : SurfaceGroup twisted w ≃* Model twisted w where
  toFun := intoModel twisted w
  invFun := backToPresentation twisted w
  left_inv x := DFunLike.congr_fun (SurfacePresentationReturn.return_after_into twisted w) x
  right_inv x := DFunLike.congr_fun (into_after_return twisted w) x
  map_mul' := (intoModel twisted w).map_mul

theorem presentationEquivModel_t : presentationEquivModel twisted w (sourceT twisted w) = T twisted w :=
  intoModel_of twisted w (Sum.inl false)

theorem presentationEquivModel_b : presentationEquivModel twisted w (sourceB twisted w) = B twisted w :=
  intoModel_of twisted w (Sum.inl true)

end RauzyN4.SurfacePresentationNormalForm
