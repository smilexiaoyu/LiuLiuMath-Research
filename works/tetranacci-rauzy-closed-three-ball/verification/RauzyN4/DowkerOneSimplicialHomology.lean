import RauzyN4.DowkerOneEquivalence

/-! Identify the auxiliary edge-cycle kernel with the literal integral chain
quotient ker d1 / im d2. This ensures the Dowker comparison is a theorem
about actual zero/one/two-simplex chains, not a renamed invariant. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

theorem range_d2 : LinearMap.range (d2 R) = boundaries R :=
  Finsupp.range_linearCombination ℤ

theorem d1_comp_d2 : (d1 R).comp (d2 R) = 0 := by
  apply Finsupp.lhom_ext
  intro t z
  simp [d2,LinearMap.comp_apply,d1_triangleBoundary]

def cycleBoundaries : Submodule ℤ (LinearMap.ker (d1 R)) :=
  (LinearMap.range (d2 R)).comap (LinearMap.ker (d1 R)).subtype
abbrev SimplicialH1 := (LinearMap.ker (d1 R)) ⧸ cycleBoundaries R

def cyclesToEdgeCycles : LinearMap.ker (d1 R) →ₗ[ℤ] H1 R where
  toFun z := ⟨(boundaries R).mkQ z.val,by
    change d1 R z.val = 0
    exact z.property⟩
  map_add' a b := Subtype.ext (map_add (boundaries R).mkQ a.val b.val)
  map_smul' z a := Subtype.ext (map_smul (boundaries R).mkQ z a.val)

theorem cyclesToEdgeCycles_surjective : Function.Surjective (cyclesToEdgeCycles R) := by
  intro z
  obtain ⟨c,hc⟩ := (boundaries R).mkQ_surjective z.val
  have hz : boundary R z.val = 0 := z.property
  have hh := congrArg (boundary R) hc
  change d1 R c = boundary R z.val at hh
  have hc0 : d1 R c = 0 := hh.trans hz
  exact ⟨⟨c,hc0⟩,Subtype.ext hc⟩

theorem cyclesToEdgeCycles_ker : LinearMap.ker (cyclesToEdgeCycles R) =
    cycleBoundaries R := by
  ext z
  change cyclesToEdgeCycles R z = 0 ↔ z.val ∈ LinearMap.range (d2 R)
  rw [range_d2]
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    exact (Submodule.Quotient.mk_eq_zero (boundaries R)).mp hh
  · intro h
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero (boundaries R)).mpr h)

def simplicialH1ToEdgeCycles : SimplicialH1 R ≃ₗ[ℤ] H1 R :=
  (Submodule.quotEquivOfEq _ _ (cyclesToEdgeCycles_ker R).symm).trans
    ((cyclesToEdgeCycles R).quotKerEquivOfSurjective (cyclesToEdgeCycles_surjective R))

def simplicialH1Equiv : SimplicialH1 R ≃ₗ[ℤ] SimplicialH1 (transpose R) :=
  (simplicialH1ToEdgeCycles R).trans
    ((cycleEquiv R).trans (simplicialH1ToEdgeCycles (transpose R)).symm)

end RauzyN4.DowkerOne
