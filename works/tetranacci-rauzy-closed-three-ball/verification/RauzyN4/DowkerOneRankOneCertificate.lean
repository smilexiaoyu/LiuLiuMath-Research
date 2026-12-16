import RauzyN4.DowkerOneSimplicialHomology

/-! Integral rank-one normal form certificate for an actual relation chain
presentation. A primitive cocycle and an exact edge decomposition, not rational
matrix rank, certify the entire integer H1 including torsion. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

structure RankOneCertificate where
  weight : Edge R → ℤ
  cocycle : ∀ t : Triangle R, weight (t.bc R) - weight (t.ac R) + weight (t.ab R) = 0
  generator : EdgeQuotient R
  generator_cycle : boundary R generator = 0
  potential : Vertex R → EdgeQuotient R
  normal_form : ∀ e : Edge R,
    edge R e.a e.b e.common = potential e.b - potential e.a + weight e • generator
  primitive : lift R weight cocycle generator = 1

namespace RankOneCertificate
variable {R} (D : RankOneCertificate R)

def coordinate : EdgeQuotient R →ₗ[ℤ] ℤ := lift R D.weight D.cocycle

def potentialMap : C0 R →ₗ[ℤ] EdgeQuotient R :=
  Finsupp.linearCombination ℤ D.potential

theorem decomposition (q : EdgeQuotient R) :
    q = D.potentialMap (boundary R q) + D.coordinate q • D.generator := by
  have h : (LinearMap.id : EdgeQuotient R →ₗ[ℤ] EdgeQuotient R) =
      D.potentialMap.comp (boundary R) +
        (LinearMap.toSpanSingleton ℤ (EdgeQuotient R) D.generator).comp D.coordinate := by
    apply edge_ext R
    intro a b hab
    simp only [LinearMap.id_apply,LinearMap.add_apply,LinearMap.comp_apply,
      boundary_edge,potentialMap,map_sub,Finsupp.linearCombination_single,
      one_smul,LinearMap.toSpanSingleton_apply,coordinate,lift_edge]
    exact D.normal_form ⟨a,b,hab⟩
  exact LinearMap.congr_fun h q

def cycleCoordinate : H1 R →ₗ[ℤ] ℤ := D.coordinate.comp (LinearMap.ker (boundary R)).subtype

theorem cycleCoordinate_injective : Function.Injective D.cycleCoordinate := by
  intro a b hab
  apply Subtype.ext
  have ha := D.decomposition a.val
  have hb := D.decomposition b.val
  have za : boundary R a.val = 0 := a.property
  have zb : boundary R b.val = 0 := b.property
  simp only [za,zb,map_zero,zero_add] at ha hb
  exact ha.trans ((congrArg (fun k : ℤ => k • D.generator) hab).trans hb.symm)

theorem cycleCoordinate_surjective : Function.Surjective D.cycleCoordinate := by
  intro k
  refine ⟨⟨k • D.generator,?_⟩,?_⟩
  · change boundary R (k • D.generator) = 0
    rw [map_smul,D.generator_cycle,smul_zero]
  · change D.coordinate (k • D.generator) = k
    rw [map_smul,show D.coordinate D.generator = 1 from D.primitive]
    simp

def cycleEquivInt : H1 R ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective D.cycleCoordinate
    ⟨D.cycleCoordinate_injective,D.cycleCoordinate_surjective⟩

def simplicialH1EquivInt : SimplicialH1 R ≃ₗ[ℤ] ℤ :=
  (simplicialH1ToEdgeCycles R).trans D.cycleEquivInt

end RankOneCertificate
end RauzyN4.DowkerOne
