import RauzyN4.FinitePLNetworkCover
import DifferentialGeometry.Topology.FundamentalGroup.Retraction

/-! Transfer the already paid faithfulness of the actual disjoint pieces
to the vertex side of the actual finite-network open cover.  This is an
injectivity proof for the real side inclusion, not for a formal presentation.
Together with OpenCoverFreeKernel it gives the actual network's free kernel. -/
noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.FinitePLNetworkFaithfulCover
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem map_comp_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (x : X) (u : FundamentalGroup X x) :
    FundamentalGroup.map g (f x) (FundamentalGroup.map f x u) =
      FundamentalGroup.map (g.comp f) x u := by
  induction u using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem injective_of_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (x : X)
    (hg : Function.Injective (FundamentalGroup.map g x)) :
    Function.Injective (FundamentalGroup.map f x) := by
  let η := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  intro u v huv
  apply hg
  change (FundamentalGroupoid.map g).map u =
    (FundamentalGroupoid.map g).map v
  apply (cancel_epi (η.app (FundamentalGroupoid.mk x))).mp
  rw [← η.naturality u, ← η.naturality v]
  change (FundamentalGroupoid.map f).map u =
    (FundamentalGroupoid.map f).map v at huv
  exact congrArg (fun q => q ≫ η.app (FundamentalGroupoid.mk x)) huv

theorem path_range_in_open_member {X I : Type*} [TopologicalSpace X]
    (Q : I → Set X) (hQ : ∀ i, IsOpen (Q i))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hc : ⋃ i, Q i = univ) {x y : X} (p : Path x y) (i : I) (hx : x ∈ Q i) :
    range p ⊆ Q i := by
  let V := ⋃ j, ⋃ (_ : j ≠ i), Q j
  have hV : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => hQ j
  have hdV : Disjoint (Q i) V := by
    simp only [V, disjoint_iUnion_right]
    intro j hji
    exact hd (Ne.symm hji)
  have hcov : range p ⊆ Q i ∪ V := by
    intro z _
    have hz : z ∈ ⋃ j, Q j := by rw [hc]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, hj⟩⟩)
  exact (isPreconnected_range p.continuous).subset_left_of_subset_union
    (hQ i) hV hdV hcov ⟨x, ⟨0, p.source⟩, hx⟩

/-- Actual inclusion of a clopen cover member is surjective on the based
fundamental group of its ambient disjoint union. -/
theorem member_map_surjective {X I : Type*} [TopologicalSpace X]
    (Q : I → Set X) (hQ : ∀ i, IsOpen (Q i))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hc : ⋃ i, Q i = univ)
    (i : I) (x : Q i) :
    Function.Surjective (FundamentalGroup.map (subsetToAmbient (Q i)) x) := by
  intro g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    have hp := path_range_in_open_member Q hQ hd hc p i x.property
    let q : Path x x := {
      toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
    refine ⟨Path.Homotopic.Quotient.mk q, ?_⟩
    change Path.Homotopic.Quotient.mk (q.map (subsetToAmbient (Q i)).continuous) =
      Path.Homotopic.Quotient.mk p
    congr 1

theorem injective_of_disjoint_open_cover {X Y I : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (Q : I → Set X) (hQ : ∀ i, IsOpen (Q i))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hc : ⋃ i, Q i = univ)
    (f : C(X, Y))
    (hf : ∀ i (x : Q i), Function.Injective
      (FundamentalGroup.map (f.comp (subsetToAmbient (Q i))) x)) (x : X) :
    Function.Injective (FundamentalGroup.map f x) := by
  have hx : x ∈ ⋃ i, Q i := by rw [hc]; trivial
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  let a : Q i := ⟨x, hxi⟩
  intro u v huv
  obtain ⟨u', hu⟩ := member_map_surjective Q hQ hd hc i a u
  obtain ⟨v', hv⟩ := member_map_surjective Q hQ hd hc i a v
  have he : u' = v' := hf i a (by
    rw [← map_comp_apply, ← map_comp_apply, hu, hv]
    exact huv)
  exact hu.symm.trans ((congrArg (FundamentalGroup.map (subsetToAmbient (Q i)) a) he).trans hv)

theorem open_of_finite_disjoint_closed_cover {X I : Type*} [TopologicalSpace X] [Finite I]
    (Q : I → Set X) (hQ : ∀ i, IsClosed (Q i))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hc : ⋃ i, Q i = univ) (i : I) :
    IsOpen (Q i) := by
  let V := ⋃ j : {j : I // j ≠ i}, Q j.val
  have hV : IsClosed V := isClosed_iUnion_of_finite fun j => hQ j.val
  have he : Q i = Vᶜ := by
    ext x
    constructor
    · intro hx hVx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hVx
      exact Set.disjoint_left.mp (hd (Ne.symm j.property)) hx hxj
    · intro hx
      have hxu : x ∈ ⋃ j, Q j := by rw [hc]; trivial
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxu
      by_cases hji : j = i
      · exact hji ▸ hxj
      · exact (hx (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩)).elim
  rw [he]
  exact hV.isOpen_compl

section PositiveNeighborhood
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
variable {Y : Type*} [TopologicalSpace Y]

/-- Internal retraction pays the faithful vertex-side inclusion, at every
basepoint, from the faithful actual base-subcomplex inclusion. -/
theorem neighborhood_injective (hLK : L.faces ⊆ K.faces)
    (hfull : OpenSubcomplexRetraction.IsFull K L) (f : C(K.space, Y))
    (hL : ∀ x : L.space, Function.Injective (FundamentalGroup.map
      (f.comp (ContinuousMap.inclusion (space_mono_of_faces_subset hLK))) x))
    (x : OpenSubcomplexRetraction.neighborhood K L) :
    Function.Injective (FundamentalGroup.map
      (f.comp (subsetToAmbient (OpenSubcomplexRetraction.neighborhood K L))) x) := by
  let r := OpenSubcomplexRetraction.retraction K L hfull
  let i := OpenSubcomplexRetraction.inclusion K L hLK
  let fU := f.comp (subsetToAmbient (OpenSubcomplexRetraction.neighborhood K L))
  let fL := f.comp (ContinuousMap.inclusion (space_mono_of_faces_subset hLK))
  have hr : Function.Injective (FundamentalGroup.map r x) := by
    let e := FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      (OpenSubcomplexRetraction.homotopyEquiv K L hLK hfull).symm
    exact (e.fullyFaithfulFunctor.map_bijective _ _).1
  have hg : Function.Injective (FundamentalGroup.map (fL.comp r) x) := by
    intro u v huv
    apply hr
    apply hL (r x)
    rw [map_comp_apply, map_comp_apply]
    exact huv
  let H := OpenSubcomplexRetraction.homotopy K L hLK hfull
  let Hf : ContinuousMap.Homotopy fU (fL.comp r) := {
    toFun := fun z => fU (H z)
    continuous_toFun := fU.continuous.comp H.continuous
    map_zero_left := fun z => by rw [H.apply_zero]; rfl
    map_one_left := fun z => by rw [H.apply_one]; rfl }
  exact injective_of_homotopy Hf x hg

end PositiveNeighborhood

section FinitePieces
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [Finite I] (P : I → Set E) (F B T : Set E)
variable (hP : ∀ i, IsClosed (P i)) (hF : F.Finite)
variable (hd : Pairwise fun i j => Disjoint (P i) (P j))
variable (hB : B = (⋃ i, P i) ∪ F) (hBT : B ⊆ T) (hPT : ∀ i, P i ⊆ T)

include F hP hF hd hB in
theorem pieces_and_finite_points_injective
    (hfaith : ∀ i (x : P i), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (hPT i)) x)) (x : B) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hBT) x) := by
  classical
  let Extra := {v : E // v ∈ F ∧ v ∉ ⋃ i, P i}
  letI : Finite Extra := (hF.subset (fun _ h => h.1)).to_subtype
  let pt : Extra → B := fun v => ⟨v.val, hB.symm.subset (Or.inr v.property.1)⟩
  let Q : I ⊕ Extra → Set B
    | Sum.inl i => Subtype.val ⁻¹' P i
    | Sum.inr v => {pt v}
  have hQclosed : ∀ j, IsClosed (Q j) := by
    intro j
    rcases j with i | v
    · exact (hP i).preimage continuous_subtype_val
    · exact isClosed_singleton
  have hQdisjoint : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro j k hjk
    refine Set.disjoint_left.mpr ?_
    intro z hzj hzk
    rcases j with i | v <;> rcases k with l | w
    · exact Set.disjoint_left.mp (hd (fun h => hjk (congrArg Sum.inl h))) hzj hzk
    · have hz : z = pt w := Set.mem_singleton_iff.mp hzk
      rw [hz] at hzj
      exact w.property.2 (mem_iUnion.mpr ⟨i, hzj⟩)
    · have hz : z = pt v := Set.mem_singleton_iff.mp hzj
      rw [hz] at hzk
      exact v.property.2 (mem_iUnion.mpr ⟨l, hzk⟩)
    · have he : pt v = pt w := (Set.mem_singleton_iff.mp hzj).symm.trans
        (Set.mem_singleton_iff.mp hzk)
      have hvw : v = w := by
        apply Subtype.ext
        exact congrArg (fun z : B => z.val) he
      exact hjk (congrArg Sum.inr hvw)
  have hQcover : ⋃ j, Q j = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hzP : z.val ∈ ⋃ i, P i
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hzP
      exact mem_iUnion.mpr ⟨Sum.inl i, hzi⟩
    · have hzF : z.val ∈ F := (hB.subset z.property).resolve_left hzP
      exact mem_iUnion.mpr ⟨Sum.inr ⟨z.val, hzF, hzP⟩, rfl⟩
  have hQopen : ∀ j, IsOpen (Q j) :=
    open_of_finite_disjoint_closed_cover Q hQclosed hQdisjoint hQcover
  apply injective_of_disjoint_open_cover Q hQopen hQdisjoint hQcover
    (ContinuousMap.inclusion hBT) _ x
  intro j z
  rcases j with i | v
  · have hPiB : P i ⊆ B := fun y hy => hB.symm.subset
      (Or.inl (mem_iUnion.mpr ⟨i, hy⟩))
    let e := FinitePLNetworkCover.preimageHomeomorph hPiB
    let e' : C(Q (Sum.inl i), P i) := ⟨e, e.continuous⟩
    have hej : Function.Injective (FundamentalGroup.map e' z) :=
      injective_fundamentalGroup_map_of_leftInverse e' ⟨e.symm, e.symm.continuous⟩
        (fun y => e.symm_apply_apply y) z
    have he : (ContinuousMap.inclusion hBT).comp (subsetToAmbient (Q (Sum.inl i))) =
        (ContinuousMap.inclusion (hPT i)).comp e' := by
      ext y
      rfl
    rw [he]
    intro u w huw
    apply hej
    apply hfaith i (e' z)
    rw [map_comp_apply, map_comp_apply]
    exact huw
  · haveI : Subsingleton (Q (Sum.inr v)) := by
      change Subsingleton ({pt v} : Set B)
      infer_instance
    haveI : Subsingleton (Path z z) :=
      ⟨fun p q => DFunLike.ext p q (fun t => Subsingleton.elim (p t) (q t))⟩
    exact fun _ _ _ => Subsingleton.elim _ _

end FinitePieces

structure CoverData {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) where
  left : Set X
  right : Set X
  left_open : IsOpen left
  right_open : IsOpen right
  cover : left ∪ right = univ
  overlap : ∀ z : ↑(left ∩ right), Subsingleton (FundamentalGroup ↑(left ∩ right) z)
  left_faithful : ∀ z : left,
    Function.Injective (FundamentalGroup.map (f.comp (subsetToAmbient left)) z)
  right_faithful : ∀ z : right,
    Function.Injective (FundamentalGroup.map (f.comp (subsetToAmbient right)) z)

def restrictHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set Y) : (e ⁻¹' S) ≃ₜ S where
  toFun x := ⟨e x.val, x.property⟩
  invFun y := ⟨e.symm y.val, by simpa using y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

def CoverData.comapHomeomorph {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] {f : C(X, Y)} (c : CoverData f) (e : X' ≃ₜ X) :
    CoverData (f.comp ⟨e, e.continuous⟩) where
  left := e ⁻¹' c.left
  right := e ⁻¹' c.right
  left_open := c.left_open.preimage e.continuous
  right_open := c.right_open.preimage e.continuous
  cover := by rw [← preimage_union, c.cover, preimage_univ]
  overlap := by
    intro z
    let eI : ↑((e ⁻¹' c.left) ∩ (e ⁻¹' c.right)) ≃ₜ ↑(c.left ∩ c.right) :=
      restrictHomeomorph e (c.left ∩ c.right)
    let g : C(↑((e ⁻¹' c.left) ∩ (e ⁻¹' c.right)), ↑(c.left ∩ c.right)) := ⟨eI, eI.continuous⟩
    have hi := injective_fundamentalGroup_map_of_leftInverse g
      ⟨eI.symm, eI.symm.continuous⟩ (fun x => eI.symm_apply_apply x) z
    letI := c.overlap (eI z)
    exact ⟨fun u v => hi (Subsingleton.elim _ _)⟩
  left_faithful := by
    intro z
    let eL := restrictHomeomorph e c.left
    let g : C(e ⁻¹' c.left, c.left) := ⟨eL, eL.continuous⟩
    have hi := injective_fundamentalGroup_map_of_leftInverse g
      ⟨eL.symm, eL.symm.continuous⟩ (fun x => eL.symm_apply_apply x) z
    intro u v huv
    apply hi
    apply c.left_faithful (g z)
    rw [map_comp_apply, map_comp_apply]
    exact huv
  right_faithful := by
    intro z
    let eR := restrictHomeomorph e c.right
    let g : C(e ⁻¹' c.right, c.right) := ⟨eR, eR.continuous⟩
    have hi := injective_fundamentalGroup_map_of_leftInverse g
      ⟨eR.symm, eR.symm.continuous⟩ (fun x => eR.symm_apply_apply x) z
    intro u v huv
    apply hi
    apply c.right_faithful (g z)
    rw [map_comp_apply, map_comp_apply]
    exact huv

section ActualNormalForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [Finite I] {P : I → Set E} {A T : Set E}
variable (d : FinitePLNetwork.NormalForm P A) (hAT : A ⊆ T)
variable (hd : Pairwise fun i j => Disjoint (P i) (P j)) (hPT : ∀ i, P i ⊆ T)
variable (hf : ∀ i (x : P i), Function.Injective
  (FundamentalGroup.map (ContinuousMap.inclusion (hPT i)) x))

/-- All the cover data are produced from the literal finite network.  The
only faithfulness premise is on its actual vertex pieces, as paid by the
original bi-incompressible terminal trace. -/
def actual_cover : CoverData (ContinuousMap.inclusion hAT) := by
  classical
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  let B := FinitePLNetworkCover.NormalFormPair.base d
  letI : Finite B.faces := (FinitePLNetworkCover.NormalFormPair.base_finite d).to_subtype
  let K := barycentricSubdivision d.complex
  let L := barycentricSubdivision B
  let g := FinitePLNetworkCover.NormalFormPair.data d
  have hKA : K.space = A := FinitePLNetworkCover.NormalFormPair.source_exact d
  have hKT : K.space ⊆ T := hKA.subset.trans hAT
  let f : C(K.space, T) := ContinuousMap.inclusion hKT
  have hLT : L.space ⊆ T := (space_mono_of_faces_subset g.subcomplex).trans hKT
  have hPclosed : ∀ i, IsClosed (P i) := by
    intro i
    letI : Finite (restrict d.complex (P i)).faces := (restrict_faces_finite _ _).to_subtype
    rw [← d.pieces i]
    exact (isPolyhedron_space _).isClosed
  have hLfaith : ∀ x : L.space, Function.Injective
      (FundamentalGroup.map (f.comp (ContinuousMap.inclusion (space_mono_of_faces_subset g.subcomplex))) x) := by
    exact pieces_and_finite_points_injective P d.complex.vertices L.space T hPclosed
      (SimplicialComplex.finite_vertices d.complex) hd
      (FinitePLNetworkCover.NormalFormPair.base_exact d) hLT hPT hf
  let c : CoverData f := {
    left := g.vertexSide
    right := g.edgeSide
    left_open := g.vertexSide_open
    right_open := g.edgeSide_open
    cover := g.cover
    overlap := fun z => g.overlap_pathQuotient_subsingleton z z
    left_faithful := neighborhood_injective g.subcomplex g.full f hLfaith
    right_faithful := fun z => by
      letI : Subsingleton (FundamentalGroup g.edgeSide z) :=
        g.edgeSide_pathQuotient_subsingleton z z
      exact fun _ _ _ => Subsingleton.elim _ _ }
  let e : A ≃ₜ K.space := Homeomorph.setCongr hKA.symm
  exact c.comapHomeomorph e

end ActualNormalForm

end RauzyN4.FinitePLNetworkFaithfulCover
