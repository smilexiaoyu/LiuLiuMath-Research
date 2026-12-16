import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingDisjointRetimings

abbrev E := EuclideanSpace ℝ (Fin 3)

set_option autoImplicit false
set_option Elab.async false

private theorem identity_pl : IsPLHomeomorphOn (Homeomorph.refl E) univ univ := by
  change IsPLHomeomorphOn (id : E → E) univ univ
  have ha : IsPiecewiseAffineOn (id : E → E) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E) isOpen_univ
  refine ⟨bijOn_id univ, ha, ha.congr fun _ hx => ?_⟩
  exact (bijOn_id univ).invOn_invFunOn.2 hx

/-- A finite composition performs each move on its own disjoint neighborhood.
It fixes the complement of the union and every common fixed point. -/
theorem disjoint_retimings {ι : Type*} [Fintype ι] {V : ι → Set E} {T : Set E}
    (hdisj : Pairwise (fun i j => Disjoint (V i) (V j))) (h : ι → E ≃ₜ E)
    (hPL : ∀ i, IsPLHomeomorphOn (h i) univ univ)
    (hfix : ∀ i, EqOn (h i) id (V i)ᶜ) (hT : ∀ i, EqOn (h i) id T) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧
      (∀ i, EqOn g (h i) (V i)) ∧ (∀ i, EqOn g.symm (h i).symm (V i)) ∧
      EqOn g id (⋃ i, V i)ᶜ ∧ EqOn g id T := by
  classical
  have hKeep (i : ι) : h i '' V i = V i := by
    have heq := (hfix i).image_eq_self
    rw [image_compl_eq (h i).bijective] at heq
    exact compl_inj_iff.mp heq
  have compose_on : ∀ s : Finset ι, ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧
      (∀ i ∈ s, EqOn g (h i) (V i)) ∧ (∀ x, (∀ i ∈ s, x ∉ V i) → g x = x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl E, identity_pl, ?_, fun _ _ => rfl⟩
      exact fun i hi => (Finset.notMem_empty i hi).elim
    | @insert a s ha ih =>
      obtain ⟨g, hg, hgOn, hgOff⟩ := ih
      refine ⟨g.trans (h a), hg.trans (hPL a), ?_, ?_⟩
      · intro i hi x hx
        rcases Finset.mem_insert.mp hi with hia | his
        · subst i
          have hgx := hgOff x fun j hj => by
            have haj : a ≠ j := fun eq => ha (eq.symm ▸ hj)
            exact Set.disjoint_left.mp (hdisj haj) hx
          exact congrArg (h a) hgx
        · have hia : i ≠ a := fun eq => ha (eq ▸ his)
          have hx' : h i x ∈ V i := (hKeep i).subset (mem_image_of_mem (h i) hx)
          have hout : h i x ∉ V a := Set.disjoint_left.mp (hdisj hia) hx'
          exact (congrArg (h a) (hgOn i his hx)).trans (hfix a hout)
      · intro x hx
        have hgx := hgOff x fun i hi => hx i (Finset.mem_insert_of_mem hi)
        exact (congrArg (h a) hgx).trans (hfix a (hx a (Finset.mem_insert_self a s)))
  obtain ⟨g, hg, hgOn', hgOff'⟩ := compose_on (Finset.univ : Finset ι)
  have hgOn (i : ι) : EqOn g (h i) (V i) := hgOn' i (Finset.mem_univ i)
  have hgOff : EqOn g id (⋃ i, V i)ᶜ := by
    intro x hx
    exact hgOff' x fun i _ hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨g, hg, hgOn, ?_, hgOff, ?_⟩
  · intro i x hx
    obtain ⟨y, hy, eq⟩ := (hKeep i).symm.subset hx
    have hgy : g y = x := (hgOn i hy).trans eq
    change g.symm x = (h i).symm x
    calc
      g.symm x = y := by rw [← hgy, g.symm_apply_apply]
      _ = (h i).symm x := by rw [← eq, (h i).symm_apply_apply]
  · intro x hx
    by_cases hi : x ∈ ⋃ i, V i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hi
      exact (hgOn i hxi).trans (hT i hx)
    · exact hgOff hi

/-- The incoming root chart sends each entire arc to the same inverse image
after the common move as it does after the corresponding local move. -/
theorem retimed_inverse_image_eq (Hbar : E ≃ₜ E) {g h : E ≃ₜ E} {Γ V : Set E}
    (hΓ : Γ ⊆ V) (hinv : EqOn g.symm h.symm V) :
    (Hbar.trans g).symm '' Γ = (Hbar.trans h).symm '' Γ := by
  apply EqOn.image_eq
  intro z hz
  simp only [Homeomorph.symm_trans_apply, hinv (hΓ hz)]

theorem disjoint_retimings_with_arc_budgets {ι : Type*} [Fintype ι]
    {V Γ U : ι → Set E} {T : Set E} (hdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (Hbar : E ≃ₜ E) (h : ι → E ≃ₜ E) (hPL : ∀ i, IsPLHomeomorphOn (h i) univ univ)
    (hfix : ∀ i, EqOn (h i) id (V i)ᶜ) (hT : ∀ i, EqOn (h i) id T)
    (hΓ : ∀ i, Γ i ⊆ V i) (hbudget : ∀ i, (Hbar.trans (h i)).symm '' Γ i ⊆ U i) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧
      (∀ i, EqOn g (h i) (V i)) ∧ (∀ i, EqOn g.symm (h i).symm (V i)) ∧
      EqOn g id (⋃ i, V i)ᶜ ∧ EqOn g id T ∧
      (∀ i, (Hbar.trans g).symm '' Γ i ⊆ U i) := by
  obtain ⟨g, hg, hgOn, hgInv, hgOff, hgT⟩ := disjoint_retimings hdisj h hPL hfix hT
  refine ⟨g, hg, hgOn, hgInv, hgOff, hgT, ?_⟩
  intro i
  rw [retimed_inverse_image_eq Hbar (g := g) (h := h i) (hΓ i) (hgInv i)]
  exact hbudget i

end RauzyN4.BingDisjointRetimings
