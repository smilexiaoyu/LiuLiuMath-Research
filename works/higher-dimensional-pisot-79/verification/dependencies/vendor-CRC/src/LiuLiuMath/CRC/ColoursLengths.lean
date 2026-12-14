import LiuLiuMath.CRC.ColoursResidual

/-!
# The length lattice from real word lengths

Given the positive real lengths and the substitution length identities,
multiplication by the expansion preserves their additive subgroup. Neither
an abstract lattice nor an endomorphism has to be supplied by a caller.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC
open Filter

structure RealSubstitution (A : Type*) where
  ℓ : A → ℝ
  pos : ∀ i, 0 < ℓ i
  σ : A → List A
  ρ : ℝ
  positive : 0 < ρ
  lengths : ∀ i, total ℓ (σ i) = ρ * ℓ i

namespace RealSubstitution
variable {A : Type*} (S : RealSubstitution A) {c : ℕ}

def lattice : AddSubgroup ℝ := AddSubgroup.closure (Set.range S.ℓ)

def liftLength (i : A) : S.lattice :=
  ⟨S.ℓ i,AddSubgroup.subset_closure (Set.mem_range_self i)⟩

lemma lift_total (w : List A) :
    S.lattice.subtype (total S.liftLength w) = total S.ℓ w := by
  induction w with
  | nil => exact map_zero _
  | cons i w ih => rw [total,map_add,ih,total]; rfl

lemma generated : AddSubgroup.closure (Set.range S.liftLength) = ⊤ := by
  have he : Set.range S.liftLength = S.lattice.subtype ⁻¹' Set.range S.ℓ := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,Subtype.ext hi⟩
  rw [he]
  exact AddSubgroup.closure_preimage_eq_top _

lemma stable {x : ℝ} (hx : x ∈ S.lattice) : S.ρ * x ∈ S.lattice := by
  change x ∈ AddSubgroup.closure (Set.range S.ℓ) at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [← S.lengths,← S.lift_total]
    exact (total S.liftLength (S.σ i)).property
  | zero => rw [mul_zero]; exact S.lattice.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact S.lattice.add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact S.lattice.neg_mem hx

def dilation : S.lattice →+ S.lattice where
  toFun x := ⟨S.ρ * x.val,S.stable x.property⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' x y := Subtype.ext (mul_add S.ρ x.val y.val)

def geometry : Geometry S.lattice A where
  len := S.lattice.subtype
  faithful := S.lattice.subtype_injective
  B := S.dilation
  ρ := S.ρ
  positive := S.positive
  scale _ := rfl
  ℓ := S.liftLength
  gen := S.generated
  pos := S.pos
  σ := S.σ
  lengths i := Subtype.ext ((S.lift_total (S.σ i)).trans (S.lengths i))

/-- Starting directly from positive lengths and a local class count. -/
def tiles (H : S.geometry.Generic c) : Tiles S.lattice H.Obs A := H.tiles

theorem degree_of_residual [Finite A] (hc : 0 < c)
    (h : ∀ᶠ t in residual ℝ, Nat.card (S.geometry.Fibre t) = c)
    (hρ : 1 < S.ρ) (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (symbolic S.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic S.σ).Coinvariants ≤ (minpoly ℤ S.ρ).natDegree) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  let : Module.Finite ℚ (symbolic S.geometry.σ).Coinvariants :=
    inferInstanceAs (Module.Finite ℚ (symbolic S.σ).Coinvariants)
  exact S.geometry.degree_of_residual hc h hρ prim proper dim

end RealSubstitution
end LiuLiuMath.CRC
