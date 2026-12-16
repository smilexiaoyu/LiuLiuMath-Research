import RauzyN4.ExteriorQuotientKernelTrace
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Exact finite relations for successive exterior quotients.

The geometric trace supplies its actual quotient maps and actual one-meridian
kernel identities. Each new meridian is lifted through the already proved
surjective composite, so every recorded relation belongs to the ORIGINAL
source group. No change to the geometric trace type is required.

Local scratch draft; not compiled by the read-only research agent.
-/

noncomputable section

namespace RauzyN4.FiniteQuotientRelations

set_option autoImplicit false
set_option Elab.async false

universe u v w z

variable {G : Type u} {H : Type v} {K : Type w}
  [Group G] [Group H] [Group K]

/-- Pulling back the new relations adjoins them to the OLD kernel relations.
Only the first quotient needs to be surjective for this identity. -/
theorem ker_comp_eq_normalClosure_union
    (q : G →* H) (r : H →* K) (hq : Function.Surjective q)
    (S T : Set G)
    (hqker : q.ker = Subgroup.normalClosure S)
    (hrker : r.ker = Subgroup.normalClosure (q '' T)) :
    (r.comp q).ker = Subgroup.normalClosure (S ∪ T) := by
  change r.ker.comap q = Subgroup.normalClosure (S ∪ T)
  rw [hrker, ← Subgroup.map_normalClosure T q hq, Subgroup.comap_map_eq,
    hqker, Subgroup.normalClosure_union]
  exact sup_comm _ _

/-- A specified lift of the actual next meridian gives one new original
relation, with no extra relations silently added. -/
theorem ker_comp_eq_normalClosure_lifted_meridian
    (q : G →* H) (r : H →* K) (hq : Function.Surjective q)
    (S : Set G) (hqker : q.ker = Subgroup.normalClosure S)
    (γ : H) (hrker : r.ker = Subgroup.normalClosure ({γ} : Set H))
    (μ : G) (hμ : q μ = γ) :
    (r.comp q).ker = Subgroup.normalClosure (S ∪ {μ}) := by
  apply ker_comp_eq_normalClosure_union q r hq S {μ} hqker
  simpa only [Set.image_singleton, hμ] using hrker

/-- The ordered record may contain repetitions; this makes chronological
length exact while its underlying finite set has cardinality at most that length. -/
def relationSet (L : List G) : Set G := {x | x ∈ L}

@[simp] theorem relationSet_nil : relationSet ([] : List G) = ∅ := by
  ext x
  simp [relationSet]

@[simp] theorem relationSet_singleton (μ : G) : relationSet [μ] = {μ} := by
  ext x
  simp [relationSet]

@[simp] theorem relationSet_append (L M : List G) :
    relationSet (L ++ M) = relationSet L ∪ relationSet M := by
  ext x
  simp [relationSet]

/-- Start a geometric trace at the identity with no relations. -/
theorem ker_id_eq_normalClosure_nil :
    (MonoidHom.id G).ker = Subgroup.normalClosure (relationSet ([] : List G)) := by
  rw [MonoidHom.ker_id, relationSet_nil, Subgroup.normalClosure_empty]

/-- The induction step keeps every previous original relation and appends
the chosen original lift of exactly the next actual meridian. -/
theorem ker_comp_eq_normalClosure_append_meridian
    (q : G →* H) (r : H →* K) (hq : Function.Surjective q)
    (L : List G) (hqker : q.ker = Subgroup.normalClosure (relationSet L))
    (γ : H) (hrker : r.ker = Subgroup.normalClosure ({γ} : Set H))
    (μ : G) (hμ : q μ = γ) :
    (r.comp q).ker = Subgroup.normalClosure (relationSet (L ++ [μ])) := by
  simpa only [relationSet_append, relationSet_singleton] using
    ker_comp_eq_normalClosure_lifted_meridian q r hq (relationSet L) hqker
      γ hrker μ hμ

/-- Surjectivity chooses an original lift. This adds exactly one entry to
the record, even if the resulting finite relation set has a repeated element. -/
theorem exists_lifted_meridian_relations
    (q : G →* H) (r : H →* K) (hq : Function.Surjective q)
    (L : List G) (hqker : q.ker = Subgroup.normalClosure (relationSet L))
    (γ : H) (hrker : r.ker = Subgroup.normalClosure ({γ} : Set H)) :
    ∃ μ : G, q μ = γ ∧
      (r.comp q).ker = Subgroup.normalClosure (relationSet (L ++ [μ])) ∧
      (L ++ [μ]).length = L.length + 1 := by
  obtain ⟨μ, hμ⟩ := hq γ
  exact ⟨μ, hμ,
    ker_comp_eq_normalClosure_append_meridian q r hq L hqker γ hrker μ hμ,
    by simp⟩

/-- The normal relation record presents the actual final quotient. -/
noncomputable def quotientEquivOfRelations
    (q : G →* H) (hq : Function.Surjective q)
    (L : List G) (hker : q.ker = Subgroup.normalClosure (relationSet L)) :
    G ⧸ Subgroup.normalClosure (relationSet L) ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq)

section Ambient

variable {A : Type z} [Group A]

/-- The literal ambient triangle puts EVERY recorded original relation in
the exact original ambient kernel. This does not assert that they generate it. -/
theorem relations_mem_original_ambient_kernel
    (q : G →* H) (α : G →* A) (β : H →* A)
    (h : β.comp q = α) (L : List G)
    (hker : q.ker = Subgroup.normalClosure (relationSet L)) :
    ∀ μ ∈ L, μ ∈ α.ker := by
  intro μ hμ
  apply ExteriorQuotientKernelTrace.quotient_kernel_le_original_kernel q α β h
  rw [hker]
  exact Subgroup.subset_normalClosure hμ

/-- One actual further quotient simultaneously preserves the full old
relation record, adds the lifted meridian, and locates all of it in the
original ambient kernel. -/
theorem exists_lifted_meridian_relations_in_original_kernel
    (q : G →* H) (r : H →* K) (hq : Function.Surjective q)
    (L : List G) (hqker : q.ker = Subgroup.normalClosure (relationSet L))
    (γ : H) (hrker : r.ker = Subgroup.normalClosure ({γ} : Set H))
    (α : G →* A) (β : K →* A) (h : β.comp (r.comp q) = α) :
    ∃ μ : G, q μ = γ ∧
      (r.comp q).ker = Subgroup.normalClosure (relationSet (L ++ [μ])) ∧
      (L ++ [μ]).length = L.length + 1 ∧
      ∀ x ∈ L ++ [μ], x ∈ α.ker := by
  obtain ⟨μ, hμ, hker, hlen⟩ :=
    exists_lifted_meridian_relations q r hq L hqker γ hrker
  exact ⟨μ, hμ, hker, hlen,
    relations_mem_original_ambient_kernel (r.comp q) α β h (L ++ [μ]) hker⟩

/-- A trace with at most n recorded meridians gives at most n distinct
original normal generators, all lying in the exact original ambient kernel. -/
theorem finite_relation_set_of_list
    (q : G →* H) (α : G →* A) (β : H →* A)
    (h : β.comp q = α) (L : List G)
    (hker : q.ker = Subgroup.normalClosure (relationSet L))
    (n : ℕ) (hlen : L.length ≤ n) :
    ∃ S : Finset G, S.card ≤ n ∧
      q.ker = Subgroup.normalClosure (S : Set G) ∧
      ∀ x ∈ S, x ∈ α.ker := by
  classical
  refine ⟨L.toFinset, (List.toFinset_card_le L).trans hlen, ?_, ?_⟩
  · have hset : (L.toFinset : Set G) = relationSet L := by
      ext x
      simp [relationSet]
    rw [hset]
    exact hker
  · intro x hx
    exact relations_mem_original_ambient_kernel q α β h L hker x
      (by simpa using hx)

end Ambient

end RauzyN4.FiniteQuotientRelations
