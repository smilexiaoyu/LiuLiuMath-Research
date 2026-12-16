import RauzyN4.CommonPointFiniteSets
import RauzyN4.RationalProjectionInjective

/-! Explicit complete rational point lists for every proved finite contact. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common
open Data FiniteData
set_option maxHeartbeats 3000000

def finiteNumerators (s : Data.StateId) : List Z4 :=
  if s ∈ singletonIds then [pointNum s] else [doubleNumA,doubleNumB]

theorem double_not_singleton : ∀ i : Fin 4,doubleId i ∉ singletonIds := by decide

theorem finite_contact_membership {s : Data.StateId} (hs : s ∈ finiteIds) (x : R4) :
    x ∈ contact s ↔ ∃ p ∈ finiteNumerators s,Kernel.rationalPoint p=x := by
  rcases Finset.mem_union.mp hs with hsingle|hdouble
  · have h := List.mem_toFinset.mp hsingle
    rw [contact_singleton h,finiteNumerators,if_pos h]
    simp only [mem_singleton_iff,List.mem_singleton,exists_eq_left]
    exact eq_comm
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hdouble
    rw [contact_double,finiteNumerators,if_neg (double_not_singleton i)]
    simp only [mem_insert_iff,mem_singleton_iff,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (hx|hx)
      · exact ⟨doubleNumA,Or.inl rfl,hx.symm⟩
      · exact ⟨doubleNumB,Or.inr rfl,hx.symm⟩
    · rintro ⟨p,hp,he⟩
      rcases hp with rfl|rfl
      · exact Or.inl he.symm
      · exact Or.inr he.symm

theorem finite_numerator_mem {s : Data.StateId} (hs : s ∈ finiteIds) {p : Z4}
    (hp : p ∈ finiteNumerators s) : Kernel.rationalPoint p ∈ contact s :=
  (finite_contact_membership hs _).mpr ⟨p,hp,rfl⟩

end RauzyN4.Coloured.Common
