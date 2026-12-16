import RauzyN4.OriginalRootSeedConeHomology
import RauzyN4.DowkerOneRankOneCertificate

/-! The two cyclic seed regimes: exact integral H1 = Z, with a primitive
three-edge cycle. This is an initial-stage value; no claim about its image in
the punctured root or its identification with the actual perimeter is made. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace CyclicSeed

def mask : Fin 6 → ℕ := ![1,4,8,12,16,24]
def Facet0 (i : Fin 6) : Prop := i.val < 4
def Facet1 (i : Fin 6) : Prop := i = 0 ∨ i = 4
def Facet2 (i : Fin 6) : Prop := i = 2 ∨ i = 4 ∨ i = 5
def Pair (i j : Fin 6) : Prop :=
  (Facet0 i ∧ Facet0 j) ∨ (Facet1 i ∧ Facet1 j) ∨ (Facet2 i ∧ Facet2 j)
def Triple (i j k : Fin 6) : Prop :=
  (Facet0 i ∧ Facet0 j ∧ Facet0 k) ∨
  (Facet1 i ∧ Facet1 j ∧ Facet1 k) ∨ (Facet2 i ∧ Facet2 j ∧ Facet2 k)
instance (i : Fin 6) : Decidable (Facet0 i) := inferInstanceAs (Decidable (i.val < 4))
instance (i : Fin 6) : Decidable (Facet1 i) := inferInstanceAs (Decidable (i = 0 ∨ i = 4))
instance (i : Fin 6) : Decidable (Facet2 i) := inferInstanceAs (Decidable (i = 2 ∨ i = 4 ∨ i = 5))
instance (i j : Fin 6) : Decidable (Pair i j) := by unfold Pair; infer_instance
instance (i j k : Fin 6) : Decidable (Triple i j k) := by unfold Triple; infer_instance

theorem pair_self : ∀ i : Fin 6, Pair i i := by decide +kernel
theorem pair_symm : ∀ i j : Fin 6, Pair i j ↔ Pair j i := by decide +kernel
theorem triple_pairs : ∀ i j k : Fin 6, Triple i j k → Pair i j ∧ Pair j k ∧ Pair i k := by decide +kernel
theorem mask_injective : Function.Injective mask := by decide +kernel

def weight (i j : Fin 6) : ℤ :=
  if i = 0 ∧ j = 4 then 1 else if i = 4 ∧ j = 0 then -1 else 0

theorem weight_triangle : ∀ i j k : Fin 6, Triple i j k →
    weight j k - weight i k + weight i j = 0 := by decide +kernel

variable (r : Fin 12) (hr : r = 5 ∨ r = 6)

include hr in
theorem survivors_exact : survivingCodes r 2 = [1,4,8,12,16,24] := by
  rcases hr with rfl | rfl <;> decide +kernel

include hr in
theorem mask_mem : ∀ i : Fin 6, mask i ∈ survivingCodes r 2 := by
  rw [survivors_exact r hr]
  decide +kernel

include hr in
theorem mask_surjective (m : ℕ) (hm : m ∈ survivingCodes r 2) : ∃ i : Fin 6, mask i = m := by
  rw [survivors_exact r hr] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩

include hr in
theorem pair_checked : ∀ i j : Fin 6, PairCode r 2 (mask i) (mask j) ↔ Pair i j := by
  rcases hr with rfl | rfl <;> decide +kernel

include hr in
theorem triple_checked : ∀ i j k : Fin 6,
    TripleCode r 2 (mask i) (mask j) (mask k) ↔ Triple i j k := by
  rcases hr with rfl | rfl <;> decide +kernel

variable (x : rootContact r) (hp : seedHitCells r x = maskCells r 2)

abbrev Rel := HitRelation r x 0

def vertex (i : Fin 6) : HitVertex r x 0 :=
  vertexOfCode r x 2 hp (mask i) (mask_mem r hr i)

@[simp] theorem code_vertex (i : Fin 6) : vertexCode r x 2 hp (vertex r hr x hp i) = mask i :=
  vertexCode_ofCode r x 2 hp _ _

theorem vertex_injective : Function.Injective (vertex r hr x hp) := by
  intro i j hij
  apply mask_injective
  have h := congrArg (vertexCode r x 2 hp) hij
  simpa only [code_vertex] using h

theorem vertex_surjective : Function.Surjective (vertex r hr x hp) := by
  intro a
  obtain ⟨i,hi⟩ := mask_surjective r hr _ (vertexCode_mem r x 2 hp a)
  refine ⟨i,?_⟩
  apply vertexCode_injective r x 2 hp
  rw [code_vertex,hi]

def vertexEquiv : Fin 6 ≃ HitVertex r x 0 :=
  Equiv.ofBijective (vertex r hr x hp) ⟨vertex_injective r hr x hp,vertex_surjective r hr x hp⟩
def index (a : HitVertex r x 0) : Fin 6 := (vertexEquiv r hr x hp).symm a

@[simp] theorem index_vertex (i : Fin 6) : index r hr x hp (vertex r hr x hp i) = i :=
  (vertexEquiv r hr x hp).symm_apply_apply i
@[simp] theorem vertex_index (a : HitVertex r x 0) : vertex r hr x hp (index r hr x hp a) = a :=
  (vertexEquiv r hr x hp).apply_symm_apply a

theorem pair_actual (i j : Fin 6) :
    DowkerOne.Common (Rel r x) (vertex r hr x hp i) (vertex r hr x hp j) ↔ Pair i j := by
  rw [actualCommon_iff_codes r x 2 hp,code_vertex,code_vertex]
  exact pair_checked r hr i j

theorem triple_actual (i j k : Fin 6) :
    DowkerOne.Triple (Rel r x) (vertex r hr x hp i) (vertex r hr x hp j)
      (vertex r hr x hp k) ↔ Triple i j k := by
  rw [actualTriple_iff_codes r x 2 hp,code_vertex,code_vertex,code_vertex]
  exact triple_checked r hr i j k

/-- Total notation; only valid edges are used in the cycle certificate. -/
def qedge (i j : Fin 6) : DowkerOne.EdgeQuotient (Rel r x) :=
  if h : Pair i j then
    DowkerOne.edge (Rel r x) (vertex r hr x hp i) (vertex r hr x hp j)
      ((pair_actual r hr x hp i j).mpr h) else 0

theorem qedge_eq (i j : Fin 6) (h : Pair i j) : qedge r hr x hp i j =
    DowkerOne.edge (Rel r x) (vertex r hr x hp i) (vertex r hr x hp j)
      ((pair_actual r hr x hp i j).mpr h) := by simp only [qedge,dif_pos h]

theorem qedge_self (i : Fin 6) : qedge r hr x hp i i = 0 := by
  rw [qedge_eq r hr x hp i i (pair_self i)]
  exact DowkerOne.edge_self _ _

theorem qedge_reverse (i j : Fin 6) : qedge r hr x hp j i = -qedge r hr x hp i j := by
  by_cases h : Pair i j
  · rw [qedge_eq r hr x hp i j h,qedge_eq r hr x hp j i ((pair_symm i j).mp h)]
    exact DowkerOne.edge_reverse _ _
  · have h' : ¬ Pair j i := fun h' => h ((pair_symm i j).mpr h')
    simp only [qedge,dif_neg h,dif_neg h',neg_zero]

theorem qedge_triangle (i j k : Fin 6) (h : Triple i j k) :
    qedge r hr x hp i j + qedge r hr x hp j k = qedge r hr x hp i k := by
  have hs := triple_pairs i j k h
  rw [qedge_eq r hr x hp i j hs.1,qedge_eq r hr x hp j k hs.2.1,
    qedge_eq r hr x hp i k hs.2.2]
  exact DowkerOne.edge_add _ ((triple_actual r hr x hp i j k).mpr h) _ _ _

theorem qedge_via (i j k : Fin 6) (h : Triple i j k) :
    qedge r hr x hp j k = qedge r hr x hp i k - qedge r hr x hp i j := by
  have hh := qedge_triangle r hr x hp i j k h
  apply sub_eq_zero.mp
  calc
    _ = (qedge r hr x hp i j + qedge r hr x hp j k) - qedge r hr x hp i k := by abel
    _ = 0 := by rw [hh,sub_self]

def generator : DowkerOne.EdgeQuotient (Rel r x) :=
  qedge r hr x hp 0 4 - qedge r hr x hp 0 2 - qedge r hr x hp 2 4

def potential : Fin 6 → DowkerOne.EdgeQuotient (Rel r x) :=
  ![0,qedge r hr x hp 0 1,qedge r hr x hp 0 2,qedge r hr x hp 0 3,
    qedge r hr x hp 0 2 + qedge r hr x hp 2 4,
    qedge r hr x hp 0 2 + qedge r hr x hp 2 5]

theorem edge_normal_form (i j : Fin 6) (h : Pair i j) :
    qedge r hr x hp i j = potential r hr x hp j - potential r hr x hp i +
      weight i j • generator r hr x hp := by
  fin_cases i <;> fin_cases j
  · change qedge r hr x hp 0 0 = potential r hr x hp 0 - potential r hr x hp 0 + weight 0 0 • generator r hr x hp
    rw [qedge_self]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 0 1 = potential r hr x hp 1 - potential r hr x hp 0 + weight 0 1 • generator r hr x hp
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 0 2 = potential r hr x hp 2 - potential r hr x hp 0 + weight 0 2 • generator r hr x hp
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 0 3 = potential r hr x hp 3 - potential r hr x hp 0 + weight 0 3 • generator r hr x hp
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 0 4 = potential r hr x hp 4 - potential r hr x hp 0 + weight 0 4 • generator r hr x hp
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 0 5 = potential r hr x hp 5 - potential r hr x hp 0 + weight 0 5 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 1 0 = potential r hr x hp 0 - potential r hr x hp 1 + weight 1 0 • generator r hr x hp
    rw [qedge_reverse r hr x hp 0 1]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 1 1 = potential r hr x hp 1 - potential r hr x hp 1 + weight 1 1 • generator r hr x hp
    rw [qedge_self]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 1 2 = potential r hr x hp 2 - potential r hr x hp 1 + weight 1 2 • generator r hr x hp
    rw [qedge_via r hr x hp 0 1 2 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 1 3 = potential r hr x hp 3 - potential r hr x hp 1 + weight 1 3 • generator r hr x hp
    rw [qedge_via r hr x hp 0 1 3 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 1 4 = potential r hr x hp 4 - potential r hr x hp 1 + weight 1 4 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 1 5 = potential r hr x hp 5 - potential r hr x hp 1 + weight 1 5 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 2 0 = potential r hr x hp 0 - potential r hr x hp 2 + weight 2 0 • generator r hr x hp
    rw [qedge_reverse r hr x hp 0 2]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 2 1 = potential r hr x hp 1 - potential r hr x hp 2 + weight 2 1 • generator r hr x hp
    rw [qedge_reverse r hr x hp 1 2]
    rw [qedge_via r hr x hp 0 1 2 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 2 2 = potential r hr x hp 2 - potential r hr x hp 2 + weight 2 2 • generator r hr x hp
    rw [qedge_self]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 2 3 = potential r hr x hp 3 - potential r hr x hp 2 + weight 2 3 • generator r hr x hp
    rw [qedge_via r hr x hp 0 2 3 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 2 4 = potential r hr x hp 4 - potential r hr x hp 2 + weight 2 4 • generator r hr x hp
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 2 5 = potential r hr x hp 5 - potential r hr x hp 2 + weight 2 5 • generator r hr x hp
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 3 0 = potential r hr x hp 0 - potential r hr x hp 3 + weight 3 0 • generator r hr x hp
    rw [qedge_reverse r hr x hp 0 3]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 3 1 = potential r hr x hp 1 - potential r hr x hp 3 + weight 3 1 • generator r hr x hp
    rw [qedge_reverse r hr x hp 1 3]
    rw [qedge_via r hr x hp 0 1 3 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 3 2 = potential r hr x hp 2 - potential r hr x hp 3 + weight 3 2 • generator r hr x hp
    rw [qedge_reverse r hr x hp 2 3]
    rw [qedge_via r hr x hp 0 2 3 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 3 3 = potential r hr x hp 3 - potential r hr x hp 3 + weight 3 3 • generator r hr x hp
    rw [qedge_self]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 3 4 = potential r hr x hp 4 - potential r hr x hp 3 + weight 3 4 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 3 5 = potential r hr x hp 5 - potential r hr x hp 3 + weight 3 5 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 4 0 = potential r hr x hp 0 - potential r hr x hp 4 + weight 4 0 • generator r hr x hp
    rw [qedge_reverse r hr x hp 0 4]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 4 1 = potential r hr x hp 1 - potential r hr x hp 4 + weight 4 1 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 4 2 = potential r hr x hp 2 - potential r hr x hp 4 + weight 4 2 • generator r hr x hp
    rw [qedge_reverse r hr x hp 2 4]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 4 3 = potential r hr x hp 3 - potential r hr x hp 4 + weight 4 3 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 4 4 = potential r hr x hp 4 - potential r hr x hp 4 + weight 4 4 • generator r hr x hp
    rw [qedge_self]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 4 5 = potential r hr x hp 5 - potential r hr x hp 4 + weight 4 5 • generator r hr x hp
    rw [qedge_via r hr x hp 2 4 5 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 5 0 = potential r hr x hp 0 - potential r hr x hp 5 + weight 5 0 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 5 1 = potential r hr x hp 1 - potential r hr x hp 5 + weight 5 1 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 5 2 = potential r hr x hp 2 - potential r hr x hp 5 + weight 5 2 • generator r hr x hp
    rw [qedge_reverse r hr x hp 2 5]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 5 3 = potential r hr x hp 3 - potential r hr x hp 5 + weight 5 3 • generator r hr x hp
    exact False.elim (by simpa [Pair,Facet0,Facet1,Facet2] using h)
  · change qedge r hr x hp 5 4 = potential r hr x hp 4 - potential r hr x hp 5 + weight 5 4 • generator r hr x hp
    rw [qedge_reverse r hr x hp 4 5]
    rw [qedge_via r hr x hp 2 4 5 (by decide)]
    simp [potential,weight,generator] <;> abel
  · change qedge r hr x hp 5 5 = potential r hr x hp 5 - potential r hr x hp 5 + weight 5 5 • generator r hr x hp
    rw [qedge_self]
    simp [potential,weight,generator] <;> abel

def edgeWeight (e : DowkerOne.Edge (Rel r x)) : ℤ :=
  weight (index r hr x hp e.a) (index r hr x hp e.b)

theorem edgeWeight_cocycle (t : DowkerOne.Triangle (Rel r x)) :
    edgeWeight r hr x hp (t.bc (Rel r x)) - edgeWeight r hr x hp (t.ac (Rel r x)) +
      edgeWeight r hr x hp (t.ab (Rel r x)) = 0 := by
  have ht : Triple (index r hr x hp t.a) (index r hr x hp t.b) (index r hr x hp t.c) :=
    (triple_actual r hr x hp _ _ _).mp (by simpa only [vertex_index] using t.common)
  exact weight_triangle _ _ _ ht

def weightMap : DowkerOne.EdgeQuotient (Rel r x) →ₗ[ℤ] ℤ :=
  DowkerOne.lift _ (edgeWeight r hr x hp) (edgeWeight_cocycle r hr x hp)

theorem weightMap_qedge (i j : Fin 6) (h : Pair i j) :
    weightMap r hr x hp (qedge r hr x hp i j) = weight i j := by
  rw [qedge_eq r hr x hp i j h]
  change DowkerOne.lift _ (edgeWeight r hr x hp) (edgeWeight_cocycle r hr x hp)
    (DowkerOne.edge _ _ _ _) = _
  rw [DowkerOne.lift_edge]
  simp only [edgeWeight,index_vertex]

theorem generator_primitive : weightMap r hr x hp (generator r hr x hp) = 1 := by
  rw [generator,map_sub,map_sub,
    weightMap_qedge r hr x hp 0 4 (by decide),
    weightMap_qedge r hr x hp 0 2 (by decide),
    weightMap_qedge r hr x hp 2 4 (by decide)]
  decide

theorem generator_cycle : DowkerOne.boundary (Rel r x) (generator r hr x hp) = 0 := by
  rw [generator,map_sub,map_sub,
    qedge_eq r hr x hp 0 4 (by decide),qedge_eq r hr x hp 0 2 (by decide),
    qedge_eq r hr x hp 2 4 (by decide),DowkerOne.boundary_edge,
    DowkerOne.boundary_edge,DowkerOne.boundary_edge]
  abel

def rankOneCertificate : DowkerOne.RankOneCertificate (Rel r x) where
  weight := edgeWeight r hr x hp
  cocycle := edgeWeight_cocycle r hr x hp
  generator := generator r hr x hp
  generator_cycle := generator_cycle r hr x hp
  potential a := potential r hr x hp (index r hr x hp a)
  normal_form e := by
    obtain ⟨i,hi⟩ := vertex_surjective r hr x hp e.a
    obtain ⟨j,hj⟩ := vertex_surjective r hr x hp e.b
    have h : Pair i j := (pair_actual r hr x hp i j).mp (by simpa only [hi,hj] using e.common)
    have he := edge_normal_form r hr x hp i j h
    rw [qedge_eq r hr x hp i j h] at he
    have ei : index r hr x hp e.a = i := by rw [← hi,index_vertex]
    have ej : index r hr x hp e.b = j := by rw [← hj,index_vertex]
    change DowkerOne.edge _ _ _ _ = _
    simpa only [hi,hj,edgeWeight,ei,ej] using he
  primitive := generator_primitive r hr x hp

def original_seed_H1_equiv_int : hitSimplicialH1 r x 0 ≃ₗ[ℤ] ℤ :=
  (rankOneCertificate r hr x hp).simplicialH1EquivInt

end CyclicSeed
end RauzyN4.PunctureGeometry.SeedHit
