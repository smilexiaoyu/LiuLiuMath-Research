import RauzyN4.DowkerOneSimplicialHomology

/-! Actual component-cone triangle witnesses give an integral H1 contraction,
including the empty relation; no ghost base vertex is added. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

structure ComponentCones where
  center : Vertex R → Vertex R
  joined : ∀ a, Common R (center a) a
  centers_agree : ∀ e : Edge R, center e.a = center e.b
  triangles : ∀ e : Edge R, Triple R (center e.a) e.a e.b

namespace ComponentCones
variable {R} (D : ComponentCones R)

def spoke (a : Vertex R) : Edge R := ⟨D.center a,a,D.joined a⟩
def triangle (e : Edge R) : Triangle R := ⟨D.center e.a,e.a,e.b,D.triangles e⟩
def cone0 : C0 R →ₗ[ℤ] C1 R :=
  Finsupp.linearCombination ℤ (fun a => Finsupp.single (D.spoke a) 1)
def cone1 : C1 R →ₗ[ℤ] C2 R :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (D.triangle e) 1)

theorem triangle_ab (e : Edge R) : (D.triangle e).ab R = D.spoke e.a := rfl
theorem triangle_bc (e : Edge R) : (D.triangle e).bc R = e := by cases e; rfl
theorem triangle_ac (e : Edge R) : (D.triangle e).ac R = D.spoke e.b := by
  have h := D.centers_agree e
  unfold Triangle.ac triangle spoke
  congr 1

/-- Exact identity on all free integer one-chains. -/
theorem cone_boundary : (d2 R).comp D.cone1 =
    LinearMap.id - D.cone0.comp (d1 R) := by
  apply Finsupp.lhom_ext'
  intro e
  apply LinearMap.ext_ring
  change d2 R (D.cone1 (Finsupp.single e 1)) =
    Finsupp.single e 1 - D.cone0 (d1 R (Finsupp.single e 1))
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    cone0,cone1,d2,d1,Finsupp.linearCombination_single,one_smul,
    triangleBoundary,D.triangle_ab,D.triangle_bc,D.triangle_ac,map_sub]
  abel

theorem cone_fills_cycle (z : LinearMap.ker (d1 R)) : d2 R (D.cone1 z.val) = z.val := by
  have h := LinearMap.congr_fun D.cone_boundary z.val
  have hz : d1 R z.val = 0 := z.property
  simpa only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    hz,map_zero,sub_zero] using h

include D in
theorem simplicialH1_eq_zero (a : SimplicialH1 R) : a = 0 := by
  induction a using Submodule.Quotient.induction_on with
  | _ z =>
    apply (Submodule.Quotient.mk_eq_zero (cycleBoundaries R)).mpr
    exact ⟨D.cone1 z.val,D.cone_fills_cycle z⟩

include D in
theorem simplicialH1_subsingleton : Subsingleton (SimplicialH1 R) :=
  ⟨fun a b => (D.simplicialH1_eq_zero a).trans (D.simplicialH1_eq_zero b).symm⟩

end ComponentCones
end RauzyN4.DowkerOne
