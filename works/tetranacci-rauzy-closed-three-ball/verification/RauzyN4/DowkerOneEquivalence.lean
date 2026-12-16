import RauzyN4.DowkerOneDualMap

/-! The two degree-one relation maps are inverse on cycles. Their composites
are explicitly identity plus a vertex correction times the boundary. Thus
triangle boundaries and the kernel condition, not matrix ranks or assumed
nerve theorems, establish the integral equivalence. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

theorem dual_spoke (a : Vertex R) (w : Vertex (transpose R))
    (h : R a.val w.val) :
    dual (transpose R) (spoke R a w h) =
      spoke (transpose R) (vertexChoice R a) a (vertexChoice_rel R a) -
      spoke (transpose R) w a h :=
  dual_edge_via (transpose R) _ _ _ a (vertexChoice_rel R a) h

def correction (a : Vertex R) : EdgeQuotient R :=
  -spoke (transpose R) (vertexChoice R a) a (vertexChoice_rel R a)
def correctionMap : C0 R →ₗ[ℤ] EdgeQuotient R :=
  Finsupp.linearCombination ℤ (correction R)

theorem double_dual_edge (a b : Vertex R) (h : Common R a b) :
    dual (transpose R) (dual R (edge R a b h)) =
      edge R a b h + correction R b - correction R a := by
  let e : Edge R := ⟨a,b,h⟩
  let w := edgeChoice R e
  have ha : R a.val w.val := (edgeChoice_rel R e).1
  have hb : R b.val w.val := (edgeChoice_rel R e).2
  rw [dual_edge_via R a b h w ha hb,map_sub,dual_spoke,dual_spoke]
  have hm := edge_add R ⟨w.val,vertexChoice_rel (transpose R) w,ha,hb⟩
    ⟨w.val,vertexChoice_rel (transpose R) w,ha⟩ h
    ⟨w.val,vertexChoice_rel (transpose R) w,hb⟩
  change spoke (transpose R) w a ha + edge R a b h =
    spoke (transpose R) w b hb at hm
  rw [← hm]
  unfold correction
  abel

theorem dual_comp_dual : (dual (transpose R)).comp (dual R) =
    LinearMap.id + (correctionMap R).comp (boundary R) := by
  apply edge_ext
  intro a b h
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,double_dual_edge,
    boundary_edge,map_sub]
  simp [correctionMap]
  abel

def cycleMap : H1 R →ₗ[ℤ] H1 (transpose R) where
  toFun z := ⟨dual R z.val,by
    change boundary (transpose R) (dual R z.val) = 0
    have hh := LinearMap.congr_fun (boundary_dual R) z.val
    change boundary (transpose R) (dual R z.val) = vertexMap R (boundary R z.val) at hh
    have hz : boundary R z.val = 0 := z.property
    rw [hh,hz,map_zero]⟩
  map_add' a b := Subtype.ext (map_add (dual R) a.val b.val)
  map_smul' z a := Subtype.ext (map_smul (dual R) z a.val)

theorem cycleMap_inverse (z : H1 R) : cycleMap (transpose R) (cycleMap R z) = z := by
  apply Subtype.ext
  change dual (transpose R) (dual R z.val) = z.val
  have hz : boundary R z.val = 0 := z.property
  have hh := LinearMap.congr_fun (dual_comp_dual R) z.val
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,hz,map_zero,add_zero]
    using hh

def cycleEquiv : H1 R ≃ₗ[ℤ] H1 (transpose R) where
  toFun := cycleMap R
  invFun := cycleMap (transpose R)
  left_inv := cycleMap_inverse R
  right_inv := cycleMap_inverse (transpose R)
  map_add' := (cycleMap R).map_add
  map_smul' := (cycleMap R).map_smul

end RauzyN4.DowkerOne
