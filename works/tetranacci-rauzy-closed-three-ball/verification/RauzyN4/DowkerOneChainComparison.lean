import RauzyN4.DowkerOneSimplicialHomology

/-! Actual degree-zero, degree-one and degree-two integral chain maps.
The degree-two lifts are constructed from the proved triangle-boundary
relations; no filling or homology equivalence is a hypothesis. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

def spokeChain (a : Vertex R) (w : Vertex (transpose R)) (hw : R a.val w.val) :
    C1 (transpose R) :=
  Finsupp.single (Edge.mk (vertexChoice R a) w
    ⟨a.val,vertexChoice_rel R a,hw⟩) 1

def rawEdgeImage (e : Edge R) : C1 (transpose R) :=
  spokeChain R e.a (edgeChoice R e) (edgeChoice_rel R e).1 -
    spokeChain R e.b (edgeChoice R e) (edgeChoice_rel R e).2

def rawDual1 : C1 R →ₗ[ℤ] C1 (transpose R) :=
  Finsupp.linearCombination ℤ (rawEdgeImage R)

@[simp] theorem quotient_spokeChain (a : Vertex R) (w : Vertex (transpose R))
    (hw : R a.val w.val) :
    (boundaries (transpose R)).mkQ (spokeChain R a w hw) = spoke R a w hw := rfl

@[simp] theorem quotient_rawEdgeImage (e : Edge R) :
    (boundaries (transpose R)).mkQ (rawEdgeImage R e) = edgeImage R e := by
  simp only [rawEdgeImage,map_sub,quotient_spokeChain,edgeImage]

theorem quotient_rawDual1 : (boundaries (transpose R)).mkQ.comp (rawDual1 R) =
    (dual R).comp (boundaries R).mkQ := by
  apply Finsupp.lhom_ext
  intro e z
  have hs : Finsupp.single e z = z • Finsupp.single e (1 : ℤ) := by simp
  rw [hs,map_smul,map_smul]
  apply congrArg (fun q => z • q)
  change (boundaries (transpose R)).mkQ (rawDual1 R (Finsupp.single e 1)) =
    dual R (edge R e.a e.b e.common)
  rw [dual_edge]
  change (boundaries (transpose R)).mkQ
    (Finsupp.linearCombination ℤ (rawEdgeImage R) (Finsupp.single e 1)) = edgeImage R e
  rw [Finsupp.linearCombination_single,one_smul]
  exact quotient_rawEdgeImage R e

theorem rawDual1_boundary : (d1 (transpose R)).comp (rawDual1 R) =
    (vertexMap R).comp (d1 R) := by
  apply Finsupp.lhom_ext
  intro e z
  have hs : Finsupp.single e z = z • Finsupp.single e (1 : ℤ) := by simp
  rw [hs,map_smul,map_smul]
  apply congrArg (fun q => z • q)
  simp [LinearMap.comp_apply,rawDual1,rawEdgeImage,spokeChain,d1,vertexMap]

theorem rawTriangleImage_bounds (t : Triangle R) :
    ∃ z : C2 (transpose R), d2 (transpose R) z = rawDual1 R (triangleBoundary R t) := by
  have hb : (boundaries R).mkQ (triangleBoundary R t) = 0 :=
    (Submodule.Quotient.mk_eq_zero (boundaries R)).mpr (Submodule.subset_span ⟨t,rfl⟩)
  have hq := LinearMap.congr_fun (quotient_rawDual1 R) (triangleBoundary R t)
  change (boundaries (transpose R)).mkQ (rawDual1 R (triangleBoundary R t)) =
    dual R ((boundaries R).mkQ (triangleBoundary R t)) at hq
  rw [hb,map_zero] at hq
  have hm := (Submodule.Quotient.mk_eq_zero (boundaries (transpose R))).mp hq
  rw [← range_d2] at hm
  exact hm

def rawDual2 : C2 R →ₗ[ℤ] C2 (transpose R) :=
  Finsupp.linearCombination ℤ (fun s => Classical.choose (rawTriangleImage_bounds R s))

theorem rawDual2_boundary : (d2 (transpose R)).comp (rawDual2 R) =
    (rawDual1 R).comp (d2 R) := by
  apply Finsupp.lhom_ext
  intro t z
  simp only [LinearMap.comp_apply,rawDual2,d2,Finsupp.linearCombination_single,map_smul]
  exact congrArg (fun q => z • q) (Classical.choose_spec (rawTriangleImage_bounds R t))

def rawCycleMap : LinearMap.ker (d1 R) →ₗ[ℤ] LinearMap.ker (d1 (transpose R)) where
  toFun z := ⟨rawDual1 R z.val,by
    have hh := LinearMap.congr_fun (rawDual1_boundary R) z.val
    change d1 (transpose R) (rawDual1 R z.val) = vertexMap R (d1 R z.val) at hh
    have hz : d1 R z.val = 0 := z.property
    change d1 (transpose R) (rawDual1 R z.val) = 0
    rw [hh,hz,map_zero]⟩
  map_add' a b := Subtype.ext (map_add (rawDual1 R) a.val b.val)
  map_smul' z a := Subtype.ext (map_smul (rawDual1 R) z a.val)

theorem rawCycleMap_compatibility (z : LinearMap.ker (d1 R)) :
    cyclesToEdgeCycles (transpose R) (rawCycleMap R z) = cycleMap R (cyclesToEdgeCycles R z) := by
  apply Subtype.ext
  exact LinearMap.congr_fun (quotient_rawDual1 R) z.val

@[simp] theorem simplicialH1ToEdgeCycles_mk (z : LinearMap.ker (d1 R)) :
    simplicialH1ToEdgeCycles R (Submodule.Quotient.mk z) = cyclesToEdgeCycles R z := by
  simp only [simplicialH1ToEdgeCycles,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The certified isomorphism is induced by the actual raw chain map. -/
theorem simplicialH1Equiv_on_cycle (z : LinearMap.ker (d1 R)) :
    simplicialH1Equiv R (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (rawCycleMap R z) := by
  apply (simplicialH1ToEdgeCycles (transpose R)).injective
  simp only [simplicialH1Equiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    simplicialH1ToEdgeCycles_mk]
  exact (rawCycleMap_compatibility R z).symm

end RauzyN4.DowkerOne
