import RauzyN4.OpenCoverLoopGeneration

/-! The original left-piece fundamental group and one geometric crossing loop
generate the full ambient group when the overlap has two path components.
The crossing loop is specified by paths in the original two open pieces. -/

noncomputable section

open Set CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.TwoOverlapGenerators

set_option autoImplicit false
set_option Elab.async false

universe u
variable {X : Type u} [TopologicalSpace X]

def crossingLoop (U V : Set X) (x₀ x₁ : X)
    (hx₀ : x₀ ∈ U ∩ V) (hx₁ : x₁ ∈ U ∩ V)
    (α : Path (leftBasepoint U x₀ hx₀.1) (leftBasepoint U x₁ hx₁.1))
    (β : Path (rightBasepoint V x₀ hx₀.2) (rightBasepoint V x₁ hx₁.2)) :
    FundamentalGroup X x₀ :=
  (FundamentalGroupoid.map (subsetToAmbient U)).map (Path.Homotopic.Quotient.mk α) ≫
    Groupoid.inv ((FundamentalGroupoid.map (subsetToAmbient V)).map
      (Path.Homotopic.Quotient.mk β))

set_option backward.isDefEq.respectTransparency false in
/-- A subgroup containing every original left-piece loop and the specified
geometric crossing loop contains all ambient loops. The overlap hypothesis is
only path connectivity to one of two actual overlap representatives. -/
theorem subgroup_eq_top_of_two_overlap_representatives
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) [PathConnectedSpace U] [SimplyConnectedSpace V]
    (x₀ x₁ : X) (hx₀ : x₀ ∈ U ∩ V) (hx₁ : x₁ ∈ U ∩ V)
    (α : Path (leftBasepoint U x₀ hx₀.1) (leftBasepoint U x₁ hx₁.1))
    (β : Path (rightBasepoint V x₀ hx₀.2) (rightBasepoint V x₁ hx₁.2))
    (hcomponents : ∀ z : ↑(U ∩ V),
      Joined z (overlapBasepoint U V x₀ hx₀) ∨
      Joined z (overlapBasepoint U V x₁ hx₁))
    (H : Subgroup (FundamentalGroup X x₀))
    (himage : ∀ p : FundamentalGroup U (leftBasepoint U x₀ hx₀.1),
      FundamentalGroup.map (subsetToAmbient U) (leftBasepoint U x₀ hx₀.1) p ∈ H)
    (hcrossing : crossingLoop U V x₀ x₁ hx₀ hx₁ α β ∈ H) : H = ⊤ := by
  classical
  letI (x y : FundamentalGroupoid V) : Subsingleton (x ⟶ y) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x.as y.as))
  let u₀ : U := leftBasepoint U x₀ hx₀.1
  let v₀ : V := rightBasepoint V x₀ hx₀.2
  let fU := FundamentalGroupoid.map (subsetToAmbient U)
  let fV := FundamentalGroupoid.map (subsetToAmbient V)
  let cU (x : FundamentalGroupoid U) : FundamentalGroupoid.mk u₀ ⟶ x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath u₀ x.as)
  let cV (x : FundamentalGroupoid V) : FundamentalGroupoid.mk v₀ ⟶ x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath v₀ x.as)
  let qU (x : U) : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x.val :=
    fU.map (cU (FundamentalGroupoid.mk x))
  let qV (x : V) : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x.val :=
    fV.map (cV (FundamentalGroupoid.mk x))
  have hcoherent (x y : V)
      (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
      qV x ≫ fV.map p = qV y := by
    change fV.map (cV _) ≫ fV.map p = fV.map (cV _)
    rw [← fV.map_comp]
    exact congrArg fV.map (Subsingleton.elim _ _)
  have hleftLoop (x y : U)
      (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
      qU x ≫ fU.map p ≫ Groupoid.inv (qU y) ∈ H := by
    let l : FundamentalGroup U u₀ :=
      cU (FundamentalGroupoid.mk x) ≫ p ≫ Groupoid.inv (cU (FundamentalGroupoid.mk y))
    have hl := himage l
    change fU.map l ∈ H at hl
    simp only [l, qU, Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv] at hl ⊢
    exact hl
  have hcomp {p r : FundamentalGroup X x₀} (hp : p ∈ H) (hr : r ∈ H) :
      p ≫ r ∈ H := H.mul_mem hr hp
  let δ (z : ↑(U ∩ V)) : FundamentalGroup X x₀ :=
    qU ⟨z.val, z.property.1⟩ ≫ Groupoid.inv (qV ⟨z.val, z.property.2⟩)
  have hzero : δ (overlapBasepoint U V x₀ hx₀) ∈ H := by
    have hvzero : qV v₀ = 𝟙 (FundamentalGroupoid.mk x₀) := by
      change fV.map (cV (FundamentalGroupoid.mk v₀)) = _
      rw [show cV (FundamentalGroupoid.mk v₀) = 𝟙 _ from Subsingleton.elim _ _,
        fV.map_id] <;> rfl
    have hu := himage (cU (FundamentalGroupoid.mk u₀))
    change qU u₀ ∈ H at hu
    change qU u₀ ≫ Groupoid.inv (qV v₀) ∈ H
    simp only [hvzero, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id]
    exact (Category.comp_id (qU u₀)).symm ▸ hu
  have hone : δ (overlapBasepoint U V x₁ hx₁) ∈ H := by
    let u₁ : U := leftBasepoint U x₁ hx₁.1
    let v₁ : V := rightBasepoint V x₁ hx₁.2
    let a : FundamentalGroupoid.mk u₀ ⟶ FundamentalGroupoid.mk u₁ :=
      Path.Homotopic.Quotient.mk α
    let b : FundamentalGroupoid.mk v₀ ⟶ FundamentalGroupoid.mk v₁ :=
      Path.Homotopic.Quotient.mk β
    have hvone : qV v₁ = fV.map b :=
      congrArg fV.map (Subsingleton.elim _ _)
    let l : FundamentalGroup U u₀ := cU (FundamentalGroupoid.mk u₁) ≫ Groupoid.inv a
    have hl := himage l
    change fU.map l ∈ H at hl
    have hh := hcomp hl hcrossing
    change fU.map l ≫ (fU.map a ≫ Groupoid.inv (fV.map b)) ∈ H at hh
    change qU u₁ ≫ Groupoid.inv (qV v₁) ∈ H
    rw [hvone]
    simp only [l, qU, Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
      Category.assoc, IsIso.inv_hom_id_assoc, Category.id_comp] at hh ⊢
    exact hh
  have hstep (z w : ↑(U ∩ V)) (p : Path z w) (hw : δ w ∈ H) : δ z ∈ H := by
    let pu := (FundamentalGroupoid.map (interToLeft U V)).map
      (Path.Homotopic.Quotient.mk p)
    let pv := (FundamentalGroupoid.map (interToRight U V)).map
      (Path.Homotopic.Quotient.mk p)
    have hsame : fU.map pu = fV.map pv :=
      eq_of_heq (Functor.hcongr_hom
        (fundamentalGroupoid_coverSquare_commutes U V) (Path.Homotopic.Quotient.mk p))
    have hc := hcoherent (⟨z.val, z.property.2⟩ : V)
      (⟨w.val, w.property.2⟩ : V) pv
    have hl := hleftLoop (⟨z.val, z.property.1⟩ : U)
      (⟨w.val, w.property.1⟩ : U) pu
    have hh := hcomp hl hw
    dsimp only [δ] at hh ⊢
    rw [← hc, ← hsame] at hh
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc,
      IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc, Category.id_comp] at hh ⊢
    exact hh
  have hdelta (z : ↑(U ∩ V)) : δ z ∈ H := by
    rcases hcomponents z with hz | hz
    · exact hstep z _ hz.somePath hzero
    · exact hstep z _ hz.somePath hone
  let q (x : FundamentalGroupoid X) : FundamentalGroupoid.mk x₀ ⟶ x := by
    by_cases hx : x.as ∈ U
    · exact qU ⟨x.as, hx⟩
    · have hxV : x.as ∈ V := by
        have h : x.as ∈ U ∪ V := by rw [hcover]; trivial
        exact h.resolve_left hx
      exact qV ⟨x.as, hxV⟩
  have hql (x : U) : q (FundamentalGroupoid.mk x.val) = qU x := by
    simp only [q, x.property, ↓reduceDIte]
  have hdiff (x : V) :
      q (FundamentalGroupoid.mk x.val) ≫ Groupoid.inv (qV x) ∈ H := by
    by_cases hx : x.val ∈ U
    · simpa only [q, hx, ↓reduceDIte, δ] using hdelta ⟨x.val, hx, x.property⟩
    · simp only [q, hx, ↓reduceDIte, Groupoid.comp_inv]
      change (1 : FundamentalGroup X x₀) ∈ H
      exact H.one_mem
  apply OpenCoverLoopGeneration.subgroup_eq_top_of_open_cover_local_paths
    U V hU hV hcover x₀ q H
  · intro x y p
    change q (FundamentalGroupoid.mk x.as.val) ≫ fU.map p ≫
      Groupoid.inv (q (FundamentalGroupoid.mk y.as.val)) ∈ H
    rw [hql, hql]
    exact hleftLoop x.as y.as p
  · intro x y p
    change q (FundamentalGroupoid.mk x.as.val) ≫ fV.map p ≫
      Groupoid.inv (q (FundamentalGroupoid.mk y.as.val)) ∈ H
    have hh := hcomp (hdiff x.as) (H.inv_mem (hdiff y.as))
    have he : q (FundamentalGroupoid.mk x.as.val) ≫ fV.map p ≫
        Groupoid.inv (q (FundamentalGroupoid.mk y.as.val)) =
      (q (FundamentalGroupoid.mk x.as.val) ≫ Groupoid.inv (qV x.as)) ≫
        Groupoid.inv (q (FundamentalGroupoid.mk y.as.val) ≫ Groupoid.inv (qV y.as)) := by
      rw [← hcoherent x.as y.as p]
      simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc,
        IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc, Category.id_comp]
    rw [he]
    exact hh

/-- The original inclusion image and the one explicitly specified crossing
loop generate the full fundamental group. -/
theorem closure_image_union_crossing_eq_top
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) [PathConnectedSpace U] [SimplyConnectedSpace V]
    (x₀ x₁ : X) (hx₀ : x₀ ∈ U ∩ V) (hx₁ : x₁ ∈ U ∩ V)
    (α : Path (leftBasepoint U x₀ hx₀.1) (leftBasepoint U x₁ hx₁.1))
    (β : Path (rightBasepoint V x₀ hx₀.2) (rightBasepoint V x₁ hx₁.2))
    (hcomponents : ∀ z : ↑(U ∩ V),
      Joined z (overlapBasepoint U V x₀ hx₀) ∨
      Joined z (overlapBasepoint U V x₁ hx₁)) :
    Subgroup.closure
      (Set.range (FundamentalGroup.map (subsetToAmbient U) (leftBasepoint U x₀ hx₀.1)) ∪
        {crossingLoop U V x₀ x₁ hx₀ hx₁ α β}) = ⊤ := by
  apply subgroup_eq_top_of_two_overlap_representatives
    U V hU hV hcover x₀ x₁ hx₀ hx₁ α β hcomponents
  · intro p
    exact Subgroup.subset_closure (Or.inl ⟨p, rfl⟩)
  · exact Subgroup.subset_closure (Or.inr rfl)

end RauzyN4.TwoOverlapGenerators
