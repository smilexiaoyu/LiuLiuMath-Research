import RauzyN4.PinnedLoopCompatible
import RauzyN4.TerminalCollaredCover
import RauzyN4.TerminalCollarNeighborhoodEquivalence
import RauzyN4.AnnularTwoComponentCover

/-!
The actual two-component open cover of a closed cut with two collared
seams.  The two overlap components are the literal images of the two
components of the given collar.  Their homotopy equivalences and those
of the two enlarged closed pieces are constructed here.  No fundamental
group presentation or cut-piece equivalence is supplied as an input.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
open RauzyN4.TerminalCollarPrimitives

namespace RauzyN4.AnnularCollaredClosedCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {e : Bool × A → X} (c : ThreeManifold.TwoSidedCollar e)

def componentMap (i : Bool) (p : A × ℝ) : X := c.toFun ((i, p.1), p.2)

def component (i : Bool) : Set X := range (componentMap c i)

theorem continuous_componentMap (i : Bool) : Continuous (componentMap c i) :=
  c.isOpenEmbedding_toFun.continuous.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

theorem component_subset_range (i : Bool) : component c i ⊆ c.range := by
  rintro x ⟨p, rfl⟩
  exact ⟨((i, p.1), p.2), rfl⟩

theorem isOpen_component (i : Bool) : IsOpen (component c i) := by
  have he : component c i = c.toFun '' {p : (Bool × A) × ℝ | p.1.1 = i} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨((i, p.1), p.2), rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1.2, p.2), ?_⟩
      change c.toFun ((i, p.1.2), p.2) = c.toFun p
      rw [← hp]
  rw [he]
  exact c.isOpenEmbedding_toFun.isOpenMap _
    ((isOpen_discrete ({i} : Set Bool)).preimage
      (continuous_fst.comp continuous_fst))

theorem components_disjoint : Disjoint (component c false) (component c true) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p, hp⟩ ⟨q, hq⟩
  have hh := c.isOpenEmbedding_toFun.injective (hp.trans hq.symm)
  have hf : false = true := congrArg (fun z : (Bool × A) × ℝ => z.1.1) hh
  cases hf

theorem components_union : component c false ∪ component c true = c.range := by
  apply Subset.antisymm (union_subset (component_subset_range c false)
    (component_subset_range c true))
  rintro x ⟨p, rfl⟩
  rcases p with ⟨⟨i, a⟩, t⟩
  cases i
  · exact Or.inl ⟨(a, t), rfl⟩
  · exact Or.inr ⟨(a, t), rfl⟩

def componentHomeomorph (i : Bool) : (A × ℝ) ≃ₜ component c i where
  toFun p := ⟨componentMap c i p, ⟨p, rfl⟩⟩
  invFun x :=
    let p := c.homeomorphRange.symm ⟨x.val, component_subset_range c i x.property⟩
    (p.1.2, p.2)
  left_inv p := by
    have hp := c.homeomorphRange.symm_apply_apply ((i, p.1), p.2)
    exact congrArg (fun z : (Bool × A) × ℝ => (z.1.2, z.2)) hp
  right_inv x := by
    rcases x with ⟨x, ⟨p, rfl⟩⟩
    apply Subtype.ext
    have hp := c.homeomorphRange.symm_apply_apply ((i, p.1), p.2)
    exact congrArg (fun z : (Bool × A) × ℝ => c.toFun ((i, z.1.2), z.2)) hp
  continuous_toFun := (continuous_componentMap c i).subtype_mk _
  continuous_invFun := by
    have hp := c.homeomorphRange.symm.continuous.comp
      (continuous_subtype_val.subtype_mk
        (fun x : component c i => component_subset_range c i x.property))
    exact (continuous_snd.comp (continuous_fst.comp hp)).prodMk (continuous_snd.comp hp)

def zeroSection (i : Bool) : C(A, component c i) :=
  ⟨fun a => componentHomeomorph c i (a, 0),
    (componentHomeomorph c i).continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem zeroSection_coe (i : Bool) (a : A) : (zeroSection c i a : X) = e (i, a) :=
  c.zero_eq (i, a)

def componentHomotopyEquiv (i : Bool) : component c i ≃ₕ A :=
  (componentHomeomorph c i).symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl A).prodCongr
      (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodUnique A Unit).toHomotopyEquiv)

theorem componentHomotopyEquiv_zeroSection (i : Bool) (a : A) :
    componentHomotopyEquiv c i (zeroSection c i a) = a :=
  congrArg Prod.fst ((componentHomeomorph c i).symm_apply_apply (a, 0))

theorem zeroSection_pi1_bijective (i : Bool) (a : A) :
    Function.Bijective (FundamentalGroup.map (zeroSection c i) a) :=
  bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    (componentHomotopyEquiv c i) (zeroSection c i)
    (componentHomotopyEquiv_zeroSection c i) a

/-- Every object in this package uses the same actual closed pieces and
the same ambient space.  The original seam is fixed pointwise by the
collar orientation; each open overlap component is exhibited explicitly. -/
structure Data (a0 : A) (P Q : Set X) where
  collar : ThreeManifold.TwoSidedCollar e
  collar_range : collar.range = c.range
  left_side : ∀ p : (Bool × A) × ℝ, collar.toFun p ∈ P ↔ p.2 ≤ 0
  right_side : ∀ p : (Bool × A) × ℝ, collar.reverse.toFun p ∈ Q ↔ p.2 ≤ 0
  cover : AnnularTwoComponentCover.Data X
  left_set : cover.U = domainNeighborhood collar P
  right_set : cover.V = domainNeighborhood collar.reverse Q
  component_set : ∀ i, cover.component i = component collar i
  point_value : ∀ i, (cover.point i : X) = e (i, a0)
  left_equiv : cover.U ≃ₕ P
  right_equiv : cover.V ≃ₕ Q
  left_equiv_inverse : ∀ x : P, (left_equiv.symm x : X) = (x : X)
  right_equiv_inverse : ∀ x : Q, (right_equiv.symm x : X) = (x : X)

theorem exists_actual_cover [PathConnectedSpace A] (a0 : A)
    {P Q : Set X} [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q) :
    Nonempty (Data c a0 P Q) := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hPf : frontier P = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq
      ((union_comm Q P).trans hcover) hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, hdc, hdP, hdQ, hdcov, hdmeet⟩ :=
    TerminalCollaredCover.exists_open_cover_of_closed_cover c hcover hmeet hPcl hQcl
  let eP := TerminalCollarNeighborhoodEquivalence.domainHomotopyEquiv d hP hPf.subset hdP
  let eQ := TerminalCollarNeighborhoodEquivalence.domainHomotopyEquiv d.reverse hQ hQf.subset hdQ
  let D : AnnularTwoComponentCover.Data X := {
    U := domainNeighborhood d P
    V := domainNeighborhood d.reverse Q
    component := component d
    openU := isOpen_domainNeighborhood d P
    openV := isOpen_domainNeighborhood d.reverse Q
    openComponent := isOpen_component d
    cover := hdcov
    overlap := hdmeet.trans (components_union d).symm
    disjoint := components_disjoint d
    connectedU := pathConnectedSpace_of_homotopyEquiv eP.symm
    connectedV := pathConnectedSpace_of_homotopyEquiv eQ.symm
    connectedComponent := fun i =>
      pathConnectedSpace_of_homotopyEquiv (componentHomotopyEquiv d i).symm
    point := fun i => zeroSection d i a0
  }
  exact ⟨{
    collar := d
    collar_range := hdc
    left_side := hdP
    right_side := hdQ
    cover := D
    left_set := rfl
    right_set := rfl
    component_set := fun _ => rfl
    point_value := fun i => zeroSection_coe d i a0
    left_equiv := eP
    right_equiv := eQ
    left_equiv_inverse := fun _ => rfl
    right_equiv_inverse := fun _ => rfl
  }⟩

end RauzyN4.AnnularCollaredClosedCover
