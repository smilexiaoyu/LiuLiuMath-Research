import FiniteData

/-!
Authors: Chunqing Liu, Chuyu Liu.
The first rational cellular cohomology of the displayed finite complex is Q^4.
This is a theorem about the actual displayed chain complex, not a substitute
definition for the Čech cohomology of the original legal tiling space.
-/

namespace Pisot79.Finite
open Matrix
noncomputable section

abbrev EdgeCochain := Fin 24 → ℚ
abbrev VertexCochain := Fin 6 → ℚ
abbrev CountCochain := Fin 4 → ℚ

def closed : Submodule ℚ EdgeCochain := LinearMap.ker D2.transpose.mulVecLin

theorem boundary_closed (v : VertexCochain) :
    D1.transpose *ᵥ v ∈ closed := by
  change D2.transpose *ᵥ (D1.transpose *ᵥ v) = 0
  rw [mulVec_mulVec, ← transpose_mul, boundary_square_zero]
  simp

def coboundary : VertexCochain →ₗ[ℚ] closed :=
  D1.transpose.mulVecLin.codRestrict closed boundary_closed

def exactClasses : Submodule ℚ closed := LinearMap.range coboundary

abbrev CellularH1 := closed ⧸ exactClasses

def coordinates : closed →ₗ[ℚ] CountCochain :=
  P1.mulVecLin.comp closed.subtype

theorem count_closed (c : CountCochain) : C *ᵥ c ∈ closed := by
  change D2.transpose *ᵥ (C *ᵥ c) = 0
  rw [mulVec_mulVec, counts_closed]
  simp

theorem coordinates_surjective : Function.Surjective coordinates := by
  intro c
  refine ⟨⟨C *ᵥ c, count_closed c⟩, ?_⟩
  change P1 *ᵥ (C *ᵥ c) = c
  rw [mulVec_mulVec, coefficient_retraction, one_mulVec]

theorem closed_normal_form (z : closed) :
    (z : EdgeCochain) =
      D1.transpose *ᵥ (P0 *ᵥ (z : EdgeCochain)) +
      C *ᵥ (P1 *ᵥ (z : EdgeCochain)) := by
  have hz : D2.transpose *ᵥ (z : EdgeCochain) = 0 := z.property
  have he := congrArg (fun M : Matrix (Fin 24) (Fin 24) ℚ =>
    M *ᵥ (z : EdgeCochain)) cochain_decomposition
  simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, add_zero,
    one_mulVec] at he
  exact he.symm

theorem coordinates_kernel : LinearMap.ker coordinates = exactClasses := by
  ext z
  constructor
  · intro hz
    have hz' : P1 *ᵥ (z : EdgeCochain) = 0 := hz
    refine ⟨P0 *ᵥ (z : EdgeCochain), ?_⟩
    apply Subtype.ext
    change D1.transpose *ᵥ (P0 *ᵥ (z : EdgeCochain)) = (z : EdgeCochain)
    simpa [hz'] using (closed_normal_form z).symm
  · rintro ⟨v, rfl⟩
    change P1 *ᵥ (D1.transpose *ᵥ v) = 0
    rw [mulVec_mulVec, coefficient_kills_exact]
    simp

noncomputable def cellularH1Equiv : CellularH1 ≃ₗ[ℚ] CountCochain := by
  unfold CellularH1
  rw [← coordinates_kernel]
  exact LinearMap.quotKerEquivOfSurjective coordinates coordinates_surjective

theorem cellular_h1_finrank : Module.finrank ℚ CellularH1 = 4 := by
  rw [cellularH1Equiv.finrank_eq]
  simp [CountCochain]

#print axioms closed_normal_form
#print axioms cellularH1Equiv
#print axioms cellular_h1_finrank
#check @cellular_h1_finrank
end
end Pisot79.Finite
