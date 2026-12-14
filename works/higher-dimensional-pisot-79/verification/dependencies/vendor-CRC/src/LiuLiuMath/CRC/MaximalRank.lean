import LiuLiuMath.CRC.NativeRank
import LiuLiuMath.CRC.UnitMEFFactor

/-! # Coincidence rank via the universal compact equicontinuous factor
The predicate here does not use any special address or observable equivalence.
It quantifies over all compact Hausdorff equicontinuous factors in Type. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set

/-- Universal property of a maximal equicontinuous factor. -/
def IsMaximalEquicontinuous {X Z : Type} [TopologicalSpace X] [UniformSpace Z]
    (A : Flow ℝ X) (B : Flow ℝ Z) (π : X → Z) : Prop :=
  Flow.IsSemiconjugacy π A B ∧ Equicontinuous B.toFun ∧
    ∀ (W : Type) [UniformSpace W] [CompactSpace W] [T2Space W]
      (D : Flow ℝ W) (f : X → W), Flow.IsSemiconjugacy f A D → Equicontinuous D.toFun →
      ∃! u : Z → W, Flow.IsSemiconjugacy u B D ∧ ∀ x, u (π x) = f x

/-- Minimum fibre cardinality of a maximal equicontinuous factor. -/
def HasMaximalRank {X : Type} [TopologicalSpace X] (A : Flow ℝ X) (c : ℕ) : Prop :=
  ∃ (Z : Type) (_ : UniformSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
    (B : Flow ℝ Z) (π : X → Z), IsMaximalEquicontinuous A B π ∧
    IsLeast (range fun z => ENat.card {x // π x = z}) (c : ℕ∞)

theorem rank_maximal {X : Type} [TopologicalSpace X] [CompactSpace X] (A : Flow ℝ X)
    {c : ℕ} (hc : CoincidenceRank A.toFun c) : HasMaximalRank A c := by
  let Z := UnitMEF.Factor A
  let : UniformSpace Z := UnitMEF.factorUniformSpace A
  let : T2Space Z := UnitMEF.factor_t2 A
  let B := UnitMEF.factorFlow A
  let π := UnitMEF.project A
  have e (x : X) : UnitMEF.Fibre A x ≃ {y // π y = π x} :=
    Equiv.subtypeEquivRight fun y => (UnitMEF.project_eq_iff A x y).symm.trans eq_comm
  refine ⟨Z,inferInstance,inferInstance,inferInstance,B,π,?_,?_⟩
  · refine ⟨UnitMEF.project_semiconjugacy A,UnitMEF.factor_equicontinuous A,?_⟩
    intro W _ _ _ D f hf he
    exact UnitMEF.factor_universal hf he
  · obtain ⟨⟨x,hx⟩,low⟩ := hc
    constructor
    · exact ⟨π x,(ENat.card_congr (e x)).symm.trans hx⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := (UnitMEF.project_quotient A).surjective z
      exact (low (mem_range_self y)).trans_eq (ENat.card_congr (e y))

namespace Nine
variable {A : Type} [TopologicalSpace A]
def realFlow (τ : A → List A) : Flow ℝ (Hull τ) := UnitMEF.flow (action τ)

theorem universal_rank [Finite A] [DiscreteTopology A] (τ : A → List A) {c : ℕ}
    (hc : CoincidenceRank (realMove τ) c) : HasMaximalRank (realFlow τ) c := by
  let := compact_shift τ
  exact rank_maximal (realFlow τ) hc
end Nine
end LiuLiuMath.CRC
