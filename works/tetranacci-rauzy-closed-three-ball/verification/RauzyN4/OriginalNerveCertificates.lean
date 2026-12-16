import RauzyN4.FiniteNerveContraction
import RauzyN4.CofaceFaceClassifier

/-! Bind a finite simplicial nerve to the ENTIRE original intersections.
The positive face list is exhaustive by the already kernel-checked original
classifier, and each positive face has an actual all-tail common point.
The geometric nerve is not silently identified with its fractal cover union. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.Nerves
open Faces NerveCollapse
set_option maxHeartbeats 4000000
abbrev Vertex := Fin 13

def positions (m : ℕ) : Finset Vertex := Finset.univ.filter (fun k => m.testBit k.val)

/-- The standard barycentric realization of the full original-cover nerve.
A simplex is present precisely when all chosen ORIGINAL sets intersect. -/
def originalNerve (L : Cells) : Set (Vertex → ℝ) :=
  {x | ∃ m : ℕ,0 < m ∧ m < 2^L.length ∧ (joint (select L m)).Nonempty ∧ inSimplex (positions m) x}

structure Data (L : Cells) where
  classifier : Classifier L
  masks : List ℕ
  mask_binding : masks=classifier.good.map (fun g => g.1)
  valid : ∀ m∈masks,0 < m ∧ m < 2^L.length
  length_bound : L.length ≤ 13
  complex : NerveCollapse.Faces Vertex
  complex_binding : complex=(masks.map positions).toFinset
  collapse : NerveCollapse.Certificate complex

variable {L : Cells} (D : Data L)

theorem realization_exact : NerveCollapse.realization D.complex=originalNerve L := by
  ext x
  constructor
  · rintro ⟨s,hs,hx⟩
    rw [D.complex_binding,List.mem_toFinset] at hs
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hs
    have bounds := D.valid m hm
    have hg : ∃ g∈D.classifier.good,g.1=m := by
      rw [D.mask_binding] at hm
      exact List.mem_map.mp hm
    obtain ⟨g,hg,he⟩ := hg
    have hp := D.classifier.positive_nonempty g hg
    rw [he] at hp
    exact ⟨m,bounds.1,bounds.2,hp,hx⟩
  · rintro ⟨m,hm0,hm,hp,hx⟩
    obtain ⟨g,hg,he,_⟩ := D.classifier.mask_classified hm (Nat.ne_of_gt hm0) hp
    refine ⟨positions m,?_,hx⟩
    rw [D.complex_binding,List.mem_toFinset]
    apply List.mem_map.mpr
    refine ⟨m,?_,rfl⟩
    rw [D.mask_binding]
    exact List.mem_map.mpr ⟨g,hg,he⟩

include D

/-- Contractibility is transferred to a realization defined directly from
actual original-set intersections, with no graph clique approximation. -/
theorem originalNerve_contractible : ContractibleSpace (originalNerve L) := by
  rw [← realization_exact D]
  exact D.collapse.contractible

end RauzyN4.Coloured.Common.Cofaces.Nerves
