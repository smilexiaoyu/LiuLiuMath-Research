import RauzyN4.TuckerSurgeryCertified

section IntrinsicUnit0

/-! Intrinsic, cofinal compact-complement control. Transport this condition,
NOT a polyhedron under an arbitrary homeomorphism. Ordinary test sets are
reconstructed in the destination chart by the already paid double buffer. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.IntrinsicCoreControl
open TuckerCompactSurgery ExteriorCapping
open OrdinaryPLCore ActualPLCoreTransfer PolyhedralDomains CompactCoreTransfer
open DisconnectedCoverFG
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Actual component quotient and the actual nonabelian based pi1 at every point. -/
def ComplementControl (X : Type*) [TopologicalSpace X] : Prop :=
  Finite (ZerothHomotopy X) ∧ ∀ x : X, Group.FG (FundamentalGroup X x)

/-- Cofinal good compacta; NO assertion about complements of all wild compacta. -/
def CoreControl (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∃ C : Set X,
    IsCompact C ∧ K ⊆ C ∧ ComplementControl ↥(Cᶜ)

/-- The same condition written with literal ambient subsets. -/
def AmbientCoreControl {X : Type*} [TopologicalSpace X] (U : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∃ C : Set X,
    IsCompact C ∧ K ⊆ C ∧ C ⊆ U ∧ ComplementControl ↥(U \ C)

theorem finite_pi0_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [Finite (ZerothHomotopy X)] : Finite (ZerothHomotopy Y) := by
  let f : ZerothHomotopy X → ZerothHomotopy Y := ZerothHomotopy.lift
    (fun x => ZerothHomotopy.mk (e x)) (fun {x y} p => Quotient.sound ⟨p.map e.continuous⟩)
  apply Finite.of_surjective f
  intro z
  obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective z
  exact ⟨ZerothHomotopy.mk (e.symm y),by change ZerothHomotopy.mk (e (e.symm y)) = _; rw [e.apply_symm_apply]⟩

theorem complementControl_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : ComplementControl X) : ComplementControl Y := by
  letI := h.1
  refine ⟨finite_pi0_homeomorph e,?_⟩
  intro y
  letI := h.2 (e.symm y)
  let r : C(X,Y) := ⟨e,e.continuous⟩
  let i : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  exact fg_of_retraction r i (fun z => e.apply_symm_apply z) y

/-- The structural invariant is preserved by EVERY homeomorphism. -/
theorem coreControl_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : CoreControl X) : CoreControl Y := by
  intro K hK
  obtain ⟨C,hC,hKC,hF⟩ := h (e.symm '' K) (hK.image e.symm.continuous)
  refine ⟨e '' C,hC.image e.continuous,?_,?_⟩
  · intro y hy
    exact ⟨e.symm y,hKC ⟨y,hy,rfl⟩,e.apply_symm_apply y⟩
  · have he : e '' Cᶜ = (e '' C)ᶜ := e.image_compl C
    exact complementControl_homeomorph ((e.image Cᶜ).trans (Homeomorph.setCongr he)) hF

theorem coreControl_homeomorph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : CoreControl X ↔ CoreControl Y :=
  ⟨coreControl_homeomorph e,coreControl_homeomorph e.symm⟩

private def subtypeRemainder {X : Type*} [TopologicalSpace X]
    (U C : Set X) : ↥(U \ C) ≃ₜ ↥((Subtype.val ⁻¹' C : Set ↥U)ᶜ) where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem compact_subtype_preimage {X : Type*} [TopologicalSpace X]
    (U K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact (Subtype.val ⁻¹' K : Set ↥U) := by
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' hK
  intro x hx
  exact ⟨⟨x,hKU hx⟩,rfl⟩

/-- This equivalence changes notation only; the original topology is retained. -/
theorem ambientCoreControl_iff {X : Type*} [TopologicalSpace X] (U : Set X) :
    AmbientCoreControl U ↔ CoreControl ↥U := by
  constructor
  · intro h K hK
    obtain ⟨C,hC,hKC,hCU,hCF⟩ := h (Subtype.val '' K)
      (hK.image continuous_subtype_val) (fun x hx => by obtain ⟨z,_,rfl⟩ := hx; exact z.property)
    refine ⟨Subtype.val ⁻¹' C,compact_subtype_preimage U C hC hCU,?_,?_⟩
    · intro x hx
      exact hKC ⟨x,hx,rfl⟩
    · exact complementControl_homeomorph (subtypeRemainder U C) hCF
  · intro h K hK hKU
    obtain ⟨C,hC,hKC,hCF⟩ := h (Subtype.val ⁻¹' K) (compact_subtype_preimage U K hK hKU)
    let D : Set X := Subtype.val '' C
    refine ⟨D,hC.image continuous_subtype_val,?_,?_,?_⟩
    · intro x hx
      exact ⟨⟨x,hKU hx⟩,hKC hx,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      exact z.property
    · have he : (Subtype.val ⁻¹' D : Set ↥U) = C :=
        Set.preimage_image_eq C Subtype.val_injective
      have hf : ComplementControl ↥((Subtype.val ⁻¹' D : Set ↥U)ᶜ) := he.symm ▸ hCF
      exact complementControl_homeomorph (subtypeRemainder U D).symm hf

/-- Ordinary tests provide cofinal good compacta. We may choose an ordinary
core; no claim is made that arbitrary compact-set deletion is well behaved. -/
theorem polyhedralTucker_to_core (U : Set stablePlane)
    (hU : IsOpen U) (hConn : IsPathConnected U) (hT : PolyhedralTucker U) :
    AmbientCoreControl U := by
  intro K hK hKU
  obtain ⟨N,hNfin,hN,hNc,hKN,hNU⟩ := actual_compact_PL_neighborhood K U hK hU hKU
  letI : Finite N.faces := hNfin.to_subtype
  let C := plCarrier N
  have hP : IsPolyhedron (stableChart '' C) := plCarrier_polyhedral N
  exact ⟨C,hNc,hKN.trans interior_subset,hNU,
    ordinary_test_components_finite U C hU hConn hP hNU,hT C hP hNU⟩

/-- Core control rebuilds all ordinary tests in the destination chart. -/
theorem core_to_polyhedralTucker (U : Set stablePlane) (hU : IsOpen U)
    (h : AmbientCoreControl U) : PolyhedralTucker U := by
  intro K hK hKU b
  obtain ⟨C,hC,hKC,hCU,hCF⟩ := h K (polyhedral_compact K hK) hKU
  obtain ⟨NQ,hNQfin,hNQ,hQc,hCQ,hQU⟩ := actual_compact_PL_neighborhood C U hC hU hCU
  letI : Finite NQ.faces := hNQfin.to_subtype
  let Q := plCarrier NQ
  obtain ⟨NL,hNLfin,hNL,hLc,hQL,hLU⟩ := actual_compact_PL_neighborhood Q U hQc hU hQU
  letI : Finite NL.faces := hNLfin.to_subtype
  let L := plCarrier NL
  have hKL : K ⊆ L := hKC.trans ((hCQ.trans interior_subset).trans (hQL.trans interior_subset))
  obtain ⟨hUf,hUg⟩ := actual_PL_open_shell_finite NL hNL K hK hKL
  obtain ⟨hVf,_⟩ := actual_PL_open_shell_finite NL hNL Q (plCarrier_polyhedral NQ)
    (hQL.trans interior_subset)
  letI := hCF.1
  letI := hCF.2
  letI := hUf
  letI := hUg
  letI := hVf
  letI : LocallyPathConnectedSpace stablePlane := stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  exact double_buffer_core_transfer U K C Q L hU (polyhedral_compact K hK).isClosed
    hC.isClosed hQc.isClosed hKC (hCQ.trans interior_subset) hQL hLU b

/-- The fixed-chart ordinary test is exactly an intrinsic cofinal condition. -/
theorem polyhedralTucker_iff_coreControl (U : Set stablePlane)
    (hU : IsOpen U) (hConn : IsPathConnected U) :
    PolyhedralTucker U ↔ CoreControl ↥U := by
  rw [← ambientCoreControl_iff]
  exact ⟨polyhedralTucker_to_core U hU hConn,core_to_polyhedralTucker U hU⟩

/-- No PL assumption on e. The polyhedra themselves are NOT transported. -/
theorem polyhedralTucker_homeomorph_transport (U V : Set stablePlane)
    (hU : IsOpen U) (hV : IsOpen V) (hConn : IsPathConnected U)
    (e : ↥U ≃ₜ ↥V) (hT : PolyhedralTucker U) : PolyhedralTucker V := by
  have h := (polyhedralTucker_iff_coreControl U hU hConn).mp hT
  have h' := coreControl_homeomorph e h
  exact core_to_polyhedralTucker V hV ((ambientCoreControl_iff V).mpr h')

end RauzyN4.IntrinsicCoreControl
end
end IntrinsicUnit0

section IntrinsicUnit1

/-! Remove the precompactness restriction from exterior capping.
Cut at an ordinary envelope of the cap, test its frontier in the original
open domain, then fill ONLY that frontier. No arbitrary image is called PL. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.ExteriorCapClosure
open IntrinsicCoreControl TuckerCompactSurgery ExteriorCapping FullSpacePolyhedralFG
open OrdinaryPLCore ActualPLCoreTransfer DisconnectedCoverFG
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem inside_saturated {X : Type*} [TopologicalSpace X]
    (T C : Set X) (hC : IsClosed C) (x : X) (hx : x ∈ T ∩ interior C) :
    pathComponentIn (T \ frontier C) x ⊆ T ∩ interior C := by
  intro y hy
  have hyT : y ∈ T := (pathComponentIn_subset hy).1
  have hyfr : y ∉ frontier C := (pathComponentIn_subset hy).2
  have hyC : y ∈ C := by
    by_contra hn
    have hh := outside_saturated T C hC y ⟨hyT,hn⟩ hy.symm
    exact hh.2 (interior_subset hx.2)
  exact ⟨hyT,(mem_interior_iff_notMem_frontier hyC).mpr hyfr⟩

/-- A saturated inclusion induces a SURJECTION on the ambient based pi1
when the basepoint is in that subset. This does not assert subgroup heredity. -/
theorem fg_of_saturated_inclusion {X : Type*} [TopologicalSpace X]
    (S T : Set X) (hST : S ⊆ T)
    (hsat : ∀ x ∈ S, pathComponentIn T x ⊆ S)
    (b : ↥T) (hb : b.val ∈ S)
    [Group.FG (FundamentalGroup ↥S ⟨b.val,hb⟩)] :
    Group.FG (FundamentalGroup ↥T b) := by
  let a : ↥S := ⟨b.val,hb⟩
  let inc : C(↥S,↥T) := ⟨fun x => ⟨x.val,hST x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hab : inc a = b := rfl
  apply Group.fg_of_surjective (f := FundamentalGroup.mapOfEq inc hab)
  intro g
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hp (t : I) : (p t).val ∈ S := by
    apply hsat b.val hb
    apply (joinedIn_iff_joined b.property (p t).property).mpr
    exact ⟨(p.subpath 0 t).cast p.source.symm rfl⟩
  let q : Path a a := {
    toFun := fun t => ⟨(p t).val,hp t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : ↥T => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : ↥T => z.val) p.target) }
  refine ⟨Path.Homotopic.Quotient.mk q,?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk ((q.map inc.continuous).cast hab.symm hab.symm) = _
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  rfl

theorem disjoint_open_union_fg {X : Type*} [TopologicalSpace X]
    (S T : Set X) (hS : IsOpen S) (hT : IsOpen T) (hd : Disjoint S T)
    (hFS : ∀ x : ↥S, Group.FG (FundamentalGroup ↥S x))
    (hFT : ∀ x : ↥T, Group.FG (FundamentalGroup ↥T x))
    (b : ↥(S ∪ T)) : Group.FG (FundamentalGroup ↥(S ∪ T) b) := by
  have hsat (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) :
      ∀ x ∈ A, pathComponentIn (A ∪ B) x ⊆ A := by
    intro x hx y hy
    let W := ↥(A ∪ B)
    let F : Set W := Subtype.val ⁻¹' A
    have hco : Fᶜ = (Subtype.val ⁻¹' B : Set W) := by
      ext z
      constructor
      · intro hz; exact z.property.resolve_left hz
      · intro hz ha; exact Set.disjoint_left.mp hAB ha hz
    have hcl : IsClopen F := ⟨by
      have h := hB.preimage (continuous_subtype_val : Continuous (Subtype.val : W → X))
      rw [← hco] at h
      simpa only [compl_compl] using h.isClosed_compl,
      hA.preimage continuous_subtype_val⟩
    let xx : W := ⟨x,Or.inl hx⟩
    let yy : W := ⟨y,pathComponentIn_subset hy⟩
    exact hcl.connectedComponent_subset hx (pathComponent_subset_component xx
      ((joinedIn_iff_joined xx.property yy.property).mp hy))
  rcases b.property with hb | hb
  · letI := hFS ⟨b.val,hb⟩
    exact fg_of_saturated_inclusion S (S ∪ T) Set.subset_union_left (hsat S T hS hT hd) b hb
  · have hall : ∀ z : ↥(T ∪ S), Group.FG (FundamentalGroup ↥(T ∪ S) z) := by
      intro z
      by_cases hz : z.val ∈ T
      · letI := hFT ⟨z.val,hz⟩
        exact fg_of_saturated_inclusion T (T ∪ S) Set.subset_union_left (hsat T S hT hS hd.symm) z hz
      · have hzS : z.val ∈ S := z.property.resolve_left hz
        letI := hFS ⟨z.val,hzS⟩
        have hsatS : ∀ x ∈ S, pathComponentIn (T ∪ S) x ⊆ S := by
          rw [Set.union_comm T S]; exact hsat S T hS hT hd
        exact fg_of_saturated_inclusion S (T ∪ S) Set.subset_union_right hsatS z hzS
    rw [Set.union_comm T S] at hall
    exact hall b

/-- The collar may be complicated, but deleting the ordinary envelope frontier
splits the problem into two genuinely disjoint open regions. -/
theorem envelope_cut_test (U D : Set stablePlane)
    (hU : IsOpen U) (hD : IsPolyhedron (stableChart '' D))
    (hFrPoly : IsPolyhedron (stableChart '' frontier D))
    (hFr : frontier D ⊆ U) (hOld : PolyhedralTucker U) :
    PolyhedralTucker ((U ∩ interior D) ∪ Dᶜ) := by
  letI : LocallyPathConnectedSpace stablePlane := stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  have hDc := polyhedral_compact D hD
  intro K hK hKW b
  let K0 := K ∩ D
  have hK0 : IsPolyhedron (stableChart '' K0) := by
    change IsPolyhedron (stableChart '' (K ∩ D))
    rw [Set.image_inter stableChart.injective]
    exact hK.inter hD
  have hK0U : K0 ⊆ U := by
    intro x hx
    exact ((hKW hx.1).resolve_right (fun hn => hn hx.2)).1
  let F := K0 ∪ frontier D
  have hFpoly : IsPolyhedron (stableChart '' F) := by
    change IsPolyhedron (stableChart '' (K0 ∪ frontier D))
    rw [Set.image_union]
    exact hK0.union hFrPoly
  let M := U \ F
  let S := (U ∩ interior D) \ K0
  have hSM : S ⊆ M := fun x hx => ⟨hx.1.1,fun h => h.elim hx.2
    (fun hf => hf.2 hx.1.2)⟩
  have hsat : ∀ x ∈ S, pathComponentIn M x ⊆ S := by
    intro x hx y hy
    have hno : M ⊆ U \ frontier D := fun z hz => ⟨hz.1,fun hf => hz.2 (Or.inr hf)⟩
    have hh := inside_saturated U D hDc.isClosed x hx.1 (hy.mono hno)
    exact ⟨hh,fun hk => (pathComponentIn_subset hy).2 (Or.inl hk)⟩
  have hSF (z : ↥S) : Group.FG (FundamentalGroup ↥S z) := by
    letI := hOld F hFpoly (Set.union_subset hK0U hFr) ⟨z.val,hSM z.property⟩
    exact saturated_subset_group_fg S M (hU.sdiff (polyhedral_compact F hFpoly).isClosed) hSM hsat z
  have hDP : IsPolyhedron (stableChart '' (D ∪ K)) := by
    rw [Set.image_union]; exact hD.union hK
  obtain ⟨_,hOut⟩ := actual_polyhedral_complement_finite (D ∪ K) hDP
  have hdis : Disjoint S (D ∪ K)ᶜ := Set.disjoint_left.mpr (fun x hx hn =>
    hn (Or.inl (interior_subset hx.1.2)))
  have he : S ∪ (D ∪ K)ᶜ = ((U ∩ interior D) ∪ Dᶜ) \ K := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨Or.inl hx.1,fun hk => hx.2 ⟨hk,interior_subset hx.1.2⟩⟩
      · exact ⟨Or.inr (fun hd => hx (Or.inl hd)),fun hk => hx (Or.inr hk)⟩
    · intro hx
      rcases hx.1 with hi | ho
      · exact Or.inl ⟨hi,fun hk => hx.2 hk.1⟩
      · exact Or.inr (fun h => h.elim ho hx.2)
  have hall := disjoint_open_union_fg S (D ∪ K)ᶜ
    ((hU.inter isOpen_interior).sdiff (polyhedral_compact K0 hK0).isClosed)
    (polyhedral_compact (D ∪ K) hDP).isClosed.isOpen_compl hdis hSF hOut
  rw [he] at hall
  exact hall b

/-- Both bounded and unbounded U are allowed. Only the cap B is compact. -/
theorem exterior_cap_test_without_precompactness (U B : Set stablePlane)
    (hU : IsOpen U) (hB : IsCompact B) (hFrB : frontier B ⊆ U)
    (hVConn : IsPathConnected (U ∪ Bᶜ)) (hOld : PolyhedralTucker U) :
    PolyhedralTucker (U ∪ Bᶜ) := by
  obtain ⟨N,hNfin,hN,hDc,hBD,hDU⟩ := actual_compact_PL_neighborhood B (U ∪ B)
    hB (union_cap_isOpen U B hU hFrB) Set.subset_union_right
  letI : Finite N.faces := hNfin.to_subtype
  let D := plCarrier N
  have hFrU : frontier D ⊆ U := by
    intro x hx
    rcases hDU (hDc.isClosed.frontier_subset hx) with hu | hb
    · exact hu
    · exact (hx.2 (hBD hb)).elim
  let W := (U ∩ interior D) ∪ Dᶜ
  let V := U ∪ Bᶜ
  have hWo : IsOpen W := (hU.inter isOpen_interior).union hDc.isClosed.isOpen_compl
  have hVo : IsOpen V := hU.union hB.isClosed.isOpen_compl
  have hWT : PolyhedralTucker W := envelope_cut_test U D hU (plCarrier_polyhedral N)
    (plCarrier_frontier_polyhedral N hN) hFrU hOld
  have hWV : W ⊆ V := by
    intro x hx
    rcases hx with hi | ho
    · exact Or.inl hi.1
    · exact Or.inr (fun hb => ho (interior_subset (hBD hb)))
  have hnew : V \ W ⊆ frontier D := by
    intro x hx
    have hxD : x ∈ D := by by_contra hn; exact hx.2 (Or.inr hn)
    have hxN : x ∉ interior D := by
      intro hi
      have hxU : x ∈ U := by
        rcases hx.1 with hu | hnB
        · exact hu
        · exact (hDU hxD).resolve_right hnB
      exact hx.2 (Or.inl ⟨hxU,hi⟩)
    rw [hDc.isClosed.frontier_eq]
    exact ⟨hxD,hxN⟩
  exact compact_enlargement_preserves_polyhedralTucker W V (frontier D) hWo hVo hVConn
    hWV (hDc.of_isClosed_subset isClosed_frontier hDc.isClosed.frontier_subset)
    (hFrU.trans Set.subset_union_left) hnew hWT

end RauzyN4.ExteriorCapClosure
end
end IntrinsicUnit1

section IntrinsicUnit2

/-! Adjoin the actual missing point using compact cofinal control, not a
claim that a stereographic chart preserves ordinary polyhedra. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.PointCompletionCore
open IntrinsicCoreControl ExteriorCapClosure TuckerCompactSurgery
open OrdinaryPLCore ActualPLCoreTransfer PolyhedralDomains
open OpenCoverFG DisconnectedCoverFG
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]

theorem puncture_ne (f : C(stablePlane,Y)) (p : Y)
    (hr : Set.range f = ({p}ᶜ : Set Y)) (x : stablePlane) : f x ≠ p := by
  have h : f x ∈ Set.range f := ⟨x,rfl⟩
  rw [hr] at h
  exact h

theorem completion_isOpen (f : C(stablePlane,Y)) (hf : IsOpenEmbedding f)
    (p : Y) (hr : Set.range f = ({p}ᶜ : Set Y))
    (U B : Set stablePlane) (hU : IsOpen U) (hB : IsCompact B) (hExt : Bᶜ ⊆ U) :
    IsOpen (f '' U ∪ {p}) := by
  have he : f '' U ∪ {p} = f '' U ∪ (f '' B)ᶜ := by
    ext y
    constructor
    · rintro (hy | hyp)
      · exact Or.inl hy
      · right
        rintro ⟨x,hx,he⟩
        exact puncture_ne f p hr x (he.trans hyp)
    · rintro (hy | hn)
      · exact Or.inl hy
      · by_cases hy : y = p
        · exact Or.inr hy
        · have hyr : y ∈ Set.range f := hr.symm.subset hy
          obtain ⟨x,rfl⟩ := hyr
          have hx : x ∉ B := fun h => hn ⟨x,h,rfl⟩
          exact Or.inl ⟨x,hExt hx,rfl⟩
  rw [he]
  exact (hf.isOpenMap U hU).union (hB.image f.continuous).isClosed.isOpen_compl

/-- Every compact test subset of the completed domain can meet the missing
point. Its good larger core includes a whole closed neighborhood of that point. -/
theorem completion_ambient_core (f : C(stablePlane,Y)) (hf : IsOpenEmbedding f)
    (p : Y) (hr : Set.range f = ({p}ᶜ : Set Y))
    (U B : Set stablePlane) (hU : IsOpen U) (hConn : IsPathConnected U)
    (hB : IsCompact B) (hExt : Bᶜ ⊆ U) (hT : PolyhedralTucker U) :
    AmbientCoreControl (f '' U ∪ {p}) := by
  let W := f '' U ∪ {p}
  intro K hK hKW
  obtain ⟨NL,hNLfin,hNL,hLc,hBL,_⟩ := actual_compact_PL_neighborhood B Set.univ
    hB isOpen_univ (Set.subset_univ B)
  letI : Finite NL.faces := hNLfin.to_subtype
  let L := plCarrier NL
  let A : Set Y := (f '' interior L)ᶜ
  have hAc : IsCompact A := (hf.isOpenMap (interior L) isOpen_interior).isClosed_compl.isCompact
  have hAW : A ⊆ W := by
    intro y hy
    by_cases h : y = p
    · exact Or.inr h
    · obtain ⟨x,rfl⟩ := hr.symm.subset h
      have hxB : x ∉ B := fun hx => hy ⟨x,hBL hx,rfl⟩
      exact Or.inl ⟨x,hExt hxB,rfl⟩
  have hpA : p ∈ A := by
    rintro ⟨x,hx,he⟩
    exact puncture_ne f p hr x he
  let K0 : Set stablePlane := L ∩ f ⁻¹' K
  have hK0c : IsCompact K0 := hLc.inter_right (hK.isClosed.preimage f.continuous)
  have hK0U : K0 ⊆ U := by
    intro x hx
    rcases hKW hx.2 with hi | he
    · obtain ⟨z,hz,he⟩ := hi
      exact hf.injective he ▸ hz
    · exact (puncture_ne f p hr x he).elim
  have hFrU : frontier L ⊆ U := by
    intro x hx
    apply hExt
    exact fun hb => hx.2 (hBL hb)
  let H := K0 ∪ frontier L
  have hHc : IsCompact H := hK0c.union
    (hLc.of_isClosed_subset isClosed_frontier hLc.isClosed.frontier_subset)
  obtain ⟨C,hC,hHC,hCU,hCF⟩ := polyhedralTucker_to_core U hU hConn hT H hHc
    (Set.union_subset hK0U hFrU)
  let D := f '' C ∪ A
  refine ⟨D,(hC.image f.continuous).union hAc,?_,?_,?_⟩
  · intro y hy
    by_cases hyA : y ∈ A
    · exact Or.inr hyA
    · have hyL : y ∈ f '' interior L := not_not.mp hyA
      obtain ⟨x,hx,rfl⟩ := hyL
      exact Or.inl ⟨x,hHC (Or.inl ⟨interior_subset hx,hy⟩),rfl⟩
  · exact Set.union_subset (Set.image_mono hCU |>.trans Set.subset_union_left) hAW
  · let M := U \ C
    let R := M ∩ interior L
    have hno : M ⊆ U \ frontier L := fun x hx =>
      ⟨hx.1,fun hf => hx.2 (hHC (Or.inr hf))⟩
    have hsat : ∀ x ∈ R, pathComponentIn M x ⊆ R := by
      intro x hx y hy
      have hi := inside_saturated U L hLc.isClosed x ⟨hx.1.1,hx.2⟩ (hy.mono hno)
      exact ⟨pathComponentIn_subset hy,hi.2⟩
    letI := hCF.1
    have hRF : ComplementControl ↥R := by
      refine ⟨finite_components_of_saturated_subset R M Set.inter_subset_left hsat,?_⟩
      intro x
      letI := hCF.2 ⟨x.val,x.property.1⟩
      letI : LocallyPathConnectedSpace stablePlane := stableChart.symm.isQuotientMap.locallyPathConnectedSpace
      exact saturated_subset_group_fg R M (hU.sdiff hC.isClosed) Set.inter_subset_left hsat x
    have he : f '' R = W \ D := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        refine ⟨Or.inl ⟨x,hx.1.1,rfl⟩,?_⟩
        rintro (hC' | hA')
        · obtain ⟨z,hz,hzx⟩ := hC'
          exact hx.1.2 (hf.injective hzx ▸ hz)
        · exact hA' ⟨x,hx.2,rfl⟩
      · intro hy
        have hyA : y ∉ A := fun h => hy.2 (Or.inr h)
        obtain ⟨x,hx,rfl⟩ := (show y ∈ f '' interior L from not_not.mp hyA)
        have hxU : x ∈ U := by
          rcases hy.1 with hU' | hp
          · obtain ⟨z,hz,he⟩ := hU'
            exact hf.injective he ▸ hz
          · exact (puncture_ne f p hr x hp).elim
        exact ⟨x,⟨⟨hxU,fun hc => hy.2 (Or.inl ⟨x,hc,rfl⟩)⟩,hx⟩,rfl⟩
    exact complementControl_homeomorph
      ((hf.isEmbedding.homeomorphImage R).trans (Homeomorph.setCongr he)) hRF

theorem completion_coreControl (f : C(stablePlane,Y)) (hf : IsOpenEmbedding f)
    (p : Y) (hr : Set.range f = ({p}ᶜ : Set Y))
    (U B : Set stablePlane) (hU : IsOpen U) (hConn : IsPathConnected U)
    (hB : IsCompact B) (hExt : Bᶜ ⊆ U) (hT : PolyhedralTucker U) :
    CoreControl ↥(f '' U ∪ {p}) :=
  (ambientCoreControl_iff _).mp (completion_ambient_core f hf p hr U B hU hConn hB hExt hT)

/-- Connectivity at the new point is paid separately, rather than inferred
from connectedness of an arbitrary one-point extension. -/
theorem completion_pathConnected [LocallyPathConnectedSpace Y]
    (f : C(stablePlane,Y)) (hf : IsOpenEmbedding f) (hdense : DenseRange f)
    (p : Y) (hr : Set.range f = ({p}ᶜ : Set Y))
    (U B : Set stablePlane) (hU : IsOpen U) (hConn : IsPathConnected U)
    (hB : IsCompact B) (hExt : Bᶜ ⊆ U) : IsPathConnected (f '' U ∪ {p}) := by
  have hpcl : p ∈ closure (f '' U) := by
    apply mem_closure_iff.mpr
    intro N hN hpN
    have hpB : p ∉ f '' B := by rintro ⟨x,hx,he⟩; exact puncture_ne f p hr x he
    obtain ⟨y,hy,⟨x,rfl⟩⟩ := mem_closure_iff.mp (hdense p) (N ∩ (f '' B)ᶜ)
      (hN.inter (hB.image f.continuous).isClosed.isOpen_compl) ⟨hpN,hpB⟩
    exact ⟨f x,hy.1,⟨x,hExt (fun hx => hy.2 ⟨x,hx,rfl⟩),rfl⟩⟩
  have hc : IsConnected (f '' U ∪ {p}) := (hConn.image f.continuous).isConnected.subset_closure
    Set.subset_union_left (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hpcl))
  exact (completion_isOpen f hf p hr U B hU hB hExt).isConnected_iff_isPathConnected.mp hc

end RauzyN4.PointCompletionCore
end
end IntrinsicUnit2

section IntrinsicUnit3

/-! A chart-independent surgery class of literal open subsets of standard S3.
Every new exterior chart recreates ordinary tests from intrinsic core control.
No chart transition is assumed to be piecewise linear. -/
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology
namespace RauzyN4.SphericalCoreDomains
open R148ActualSphereCompactification IntrinsicCoreControl PointCompletionCore
open ExteriorCapClosure TuckerCompactSurgery ComplementRank
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

def chartHomeomorph (p : SphereThree) : stablePlane ≃ₜ ({p}ᶜ : Set SphereThree) :=
  planeEuclideanHomeomorph.trans (R148ActualSphereCompactification.spherePunctureHomeomorph p).symm

def chartMap (p : SphereThree) : C(stablePlane,SphereThree) :=
  ⟨fun x => (chartHomeomorph p x).val,continuous_subtype_val.comp (chartHomeomorph p).continuous⟩

theorem chartMap_openEmbedding (p : SphereThree) : IsOpenEmbedding (chartMap p) :=
  isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp (chartHomeomorph p).isOpenEmbedding

theorem chartMap_range (p : SphereThree) : Set.range (chartMap p) = ({p}ᶜ : Set SphereThree) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (chartHomeomorph p x).property
  · intro hy
    obtain ⟨x,hx⟩ := (chartHomeomorph p).surjective ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩

theorem chartMap_dense (p : SphereThree) : DenseRange (chartMap p) := by
  change Dense (Set.range (chartMap p))
  rw [chartMap_range]
  apply dense_compl_singleton_iff_not_open.mpr
  intro hop
  have he : ({p} : Set SphereThree) = Set.univ :=
    (show IsClopen ({p} : Set SphereThree) from ⟨isClosed_singleton,hop⟩).eq_univ
      (Set.singleton_nonempty p)
  let x0 : stablePlane := stableChart.symm (0 : R3Coordinates)
  have hmem : chartMap p x0 ∈ ({p} : Set SphereThree) := he.symm.subset (Set.mem_univ _)
  exact puncture_ne (chartMap p) p (chartMap_range p) x0 hmem

@[simp] theorem chartMap_infinity : chartMap infinity = planeToSphere := rfl

def chartDomain (O : Set SphereThree) (p : SphereThree) : Set stablePlane := chartMap p ⁻¹' O

theorem domain_subset_range (O : Set SphereThree) (p : SphereThree) (hp : p ∉ O) :
    O ⊆ Set.range (chartMap p) := by
  intro y hy
  rw [chartMap_range]
  intro he
  exact hp (he ▸ hy)

def domainHomeomorph (O : Set SphereThree) (p : SphereThree) (hp : p ∉ O) :
    ↥(chartDomain O p) ≃ₜ ↥O :=
  (chartMap_openEmbedding p).isEmbedding.homeomorphOfSubsetRange (domain_subset_range O p hp)

theorem chartDomain_image (O : Set SphereThree) (p : SphereThree) (hp : p ∉ O) :
    chartMap p '' chartDomain O p = O :=
  Set.image_preimage_eq_of_subset (domain_subset_range O p hp)

theorem chartDomain_pathConnected (O : Set SphereThree) (p : SphereThree) (hp : p ∉ O)
    (hConn : IsPathConnected O) : IsPathConnected (chartDomain O p) := by
  letI : PathConnectedSpace ↥O := isPathConnected_iff_pathConnectedSpace.mp hConn
  let e := domainHomeomorph O p hp
  letI : PathConnectedSpace ↥(chartDomain O p) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- Domain condition is topological, not a fixed-address PL certification. -/
structure ControlledDomain (O : Set SphereThree) : Prop where
  open_domain : IsOpen O
  path_connected : IsPathConnected O
  core_control : CoreControl ↥O
  finite_complement : Finite (ZerothHomotopy ↥(Oᶜ))

def complementRank (O : Set SphereThree) : ℕ := Nat.card (ZerothHomotopy ↥(Oᶜ))

/-- Every outside-point chart pays ALL its own ordinary polyhedron tests.
This includes charts introduced after an arbitrary number of cap steps. -/
theorem controlled_all_charts (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) : PolyhedralTucker (chartDomain O p) := by
  have hcore := coreControl_homeomorph (domainHomeomorph O p hp).symm hO.core_control
  exact core_to_polyhedralTucker _ (hO.open_domain.preimage (chartMap p).continuous)
    ((ambientCoreControl_iff _).mpr hcore)

/-- The frontier of the ACTUAL cap in the standard sphere stays in O. -/
theorem chart_cap_frontier (O : Set SphereThree) (p : SphereThree) (hp : p ∉ O)
    (B : Set stablePlane) (hB : IsCompact B) (hFr : frontier B ⊆ chartDomain O p) :
    frontier (chartMap p '' B) ⊆ O := by
  let f := chartMap p
  have hf := chartMap_openEmbedding p
  have hBc : IsClosed (f '' B) := (hB.image f.continuous).isClosed
  have he : f ⁻¹' frontier (f '' B) = frontier B := by
    rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage f.continuous,
      Set.preimage_image_eq _ hf.injective]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hBc.frontier_subset hy
  exact hFr (he ▸ hy)

theorem outside_cap_completion_eq (O : Set SphereThree) (p : SphereThree) (hp : p ∉ O)
    (B : Set stablePlane) :
    chartMap p '' (chartDomain O p ∪ Bᶜ) ∪ {p} = O ∪ (chartMap p '' B)ᶜ := by
  let f := chartMap p
  have hf := chartMap_openEmbedding p
  ext y
  constructor
  · rintro (hy | hyp)
    · obtain ⟨x,hx,rfl⟩ := hy
      rcases hx with hu | hnB
      · exact Or.inl hu
      · right
        rintro ⟨z,hz,he⟩
        exact hnB (hf.injective he ▸ hz)
    · right
      rintro ⟨z,hz,he⟩
      exact puncture_ne f p (chartMap_range p) z (he.trans hyp)
  · rintro (hy | hn)
    · obtain ⟨x,rfl⟩ := domain_subset_range O p hp hy
      exact Or.inl ⟨x,Or.inl hy,rfl⟩
    · by_cases hy : y = p
      · exact Or.inr hy
      · obtain ⟨x,rfl⟩ := (chartMap_range p).symm.subset hy
        exact Or.inl ⟨x,Or.inr (fun hb => hn ⟨x,hb,rfl⟩),rfl⟩

/-- CLOSED recursive class: both literal S3 caps retain intrinsic core control,
all their future-chart tests, and strict actual component-count descent. -/
theorem both_caps_controlled (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (B : Set stablePlane) (hB : IsCompact B)
    (hFr : frontier B ⊆ chartDomain O p)
    (hIn : IsPathConnected (chartDomain O p ∪ B))
    (hOut : IsPathConnected (chartDomain O p ∪ Bᶜ))
    (hMiss : (B \ chartDomain O p).Nonempty) :
    ControlledDomain (O ∪ chartMap p '' B) ∧
    ControlledDomain (O ∪ (chartMap p '' B)ᶜ) ∧
    complementRank (O ∪ chartMap p '' B) < complementRank O ∧
    complementRank (O ∪ (chartMap p '' B)ᶜ) < complementRank O := by
  let U := chartDomain O p
  let f := chartMap p
  let D := f '' B
  have hf := chartMap_openEmbedding p
  have hU : IsOpen U := hO.open_domain.preimage f.continuous
  have hT : PolyhedralTucker U := controlled_all_charts O hO p hp
  have hUnion : f '' (U ∪ B) = O ∪ D := by
    rw [Set.image_union,chartDomain_image O p hp]
  have hInT := compact_cap_preserves_polyhedralTucker U B hU hB hFr hIn hT
  have hInCore := (polyhedralTucker_iff_coreControl (U ∪ B)
    (union_cap_isOpen U B hU hFr) hIn).mp hInT
  have hInS : CoreControl ↥(O ∪ D) :=
    coreControl_homeomorph ((hf.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hUnion)) hInCore
  have hInConn : IsPathConnected (O ∪ D) := hUnion ▸ hIn.image f.continuous
  have hOutT := exterior_cap_test_without_precompactness U B hU hB hFr hOut hT
  have heOut := outside_cap_completion_eq O p hp B
  have hOutCore : CoreControl ↥(O ∪ Dᶜ) := by
    have hc := completion_coreControl f hf p (chartMap_range p) (U ∪ Bᶜ) B
      (hU.union hB.isClosed.isOpen_compl) hOut hB Set.subset_union_right hOutT
    rwa [heOut] at hc
  letI : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hOutConn : IsPathConnected (O ∪ Dᶜ) := by
    have hc := completion_pathConnected f hf (chartMap_dense p) p (chartMap_range p)
      (U ∪ Bᶜ) B (hU.union hB.isClosed.isOpen_compl) hOut hB Set.subset_union_right
    rwa [heOut] at hc
  have hFrD : frontier D ⊆ O := chart_cap_frontier O p hp B hB hFr
  letI := hO.finite_complement
  have hmissIn : (Oᶜ ∩ D).Nonempty := by
    obtain ⟨x,hx,hxU⟩ := hMiss
    exact ⟨f x,hxU,⟨x,hx,rfl⟩⟩
  have hmissOut : (Oᶜ \ D).Nonempty := by
    refine ⟨p,hp,?_⟩
    rintro ⟨x,hx,he⟩
    exact puncture_ne f p (chartMap_range p) x he
  obtain ⟨hFi,hFo,hri,hro⟩ := two_caps_strict_rank O D (hB.image f.continuous).isClosed
    hFrD hmissIn hmissOut
  refine ⟨⟨union_cap_isOpen O D hO.open_domain hFrD,hInConn,hInS,hFi⟩,
    ⟨hO.open_domain.union (hB.image f.continuous).isClosed.isOpen_compl,hOutConn,hOutCore,hFo⟩,
    hri,hro⟩

open GlobalPairEmbedding GlobalSafeRemainder ActualPLCoreTransfer

/-- Original object instantiation: the recursive class is not assumed for K4. -/
theorem actual_component_controlled (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ControlledDomain (planeToSphere '' pathComponentIn (interior (carrier A)) x) := by
  let U := pathComponentIn (interior (carrier A)) x
  have hU := GlobalFiniteComponents.global_open_component_isOpen A x
  have hC : IsPathConnected U := isPathConnected_pathComponentIn hx
  have hT : PolyhedralTucker U := actual_component_ordinary_polyhedron_complement_fg q A hA x
  refine ⟨planeToSphere_isOpenEmbedding.isOpenMap U hU,hC.image planeToSphere.continuous,?_,
    ActualSphereComplement.actual_component_S3_complement_finite q A hA x hx⟩
  exact coreControl_homeomorph (planeToSphere_isOpenEmbedding.isEmbedding.homeomorphImage U)
    ((polyhedralTucker_iff_coreControl U hU hC).mp hT)

end RauzyN4.SphericalCoreDomains
end
end IntrinsicUnit3

section IntrinsicUnit4

/-! Actual finite spherical-cap trees. Leaves satisfy the chartwise ordinary
PL-sphere filling condition. This is NOT Tucker compactification or cap
regluing: no compact manifold-at-infinity is asserted by this module. -/
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology
namespace RauzyN4.FiniteCapDecomposition
open R148ActualSphereCompactification SphericalCoreDomains
open IntrinsicCoreControl AuxiliarySphereCaps
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- A real compact ordinary ball in a genuine outside-point chart, not an
abstract adjacency move. The retained inside obstacle makes the cut essential. -/
structure CapCut (O : Set SphereThree) where
  pole : SphereThree
  pole_outside : pole ∉ O
  ball : Set stablePlane
  compact_ball : IsCompact ball
  ordinary_ball : IsPLBall 3 (planeEuclideanHomeomorph '' ball)
  frontier_in_domain : frontier ball ⊆ chartDomain O pole
  inside_connected : IsPathConnected (chartDomain O pole ∪ ball)
  outside_connected : IsPathConnected (chartDomain O pole ∪ ballᶜ)
  interior_obstacle : (ball \ chartDomain O pole).Nonempty

def CapCut.left {O : Set SphereThree} (c : CapCut O) : Set SphereThree :=
  O ∪ chartMap c.pole '' c.ball

def CapCut.right {O : Set SphereThree} (c : CapCut O) : Set SphereThree :=
  O ∪ (chartMap c.pole '' c.ball)ᶜ

theorem CapCut.children_controlled {O : Set SphereThree} (c : CapCut O)
    (hO : ControlledDomain O) :
    ControlledDomain c.left ∧ ControlledDomain c.right ∧
      complementRank c.left < complementRank O ∧ complementRank c.right < complementRank O :=
  both_caps_controlled O hO c.pole c.pole_outside c.ball c.compact_ball c.frontier_in_domain
    c.inside_connected c.outside_connected c.interior_obstacle

/-- The actual ordinary-sphere filling statement, explicitly quantified over
ALL omitted-point charts. It is not merely a terminal label of a search graph. -/
def ChartwiseSphereFilling (O : Set SphereThree) : Prop :=
  ∀ p : SphereThree, p ∉ O → ∀ S : Set stablePlane,
    IsPLSphere 2 (planeEuclideanHomeomorph '' S) → S ⊆ chartDomain O p →
      ∃ B : Set stablePlane, IsCompact B ∧ frontier B = S ∧
        IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧ B ⊆ chartDomain O p

theorem no_cut_implies_sphere_filling (O : Set SphereThree) (hO : ControlledDomain O)
    (hn : ¬ Nonempty (CapCut O)) : ChartwiseSphereFilling O := by
  intro p hp S hS hSU
  let U := chartDomain O p
  have hU : IsOpen U := hO.open_domain.preimage (chartMap p).continuous
  have hConn : IsPathConnected U := chartDomain_pathConnected O p hp hO.path_connected
  obtain ⟨B,hB,hFr,hIn,hOut,hPL⟩ := exists_actual_sphere_caps U S hU hConn hS hSU
  refine ⟨B,hB,hFr,hPL,?_⟩
  intro x hx
  by_contra hxU
  exact hn ⟨⟨p,hp,B,hB,hPL,hFr.subset.trans hSU,hIn,hOut,⟨x,hx,hxU⟩⟩⟩

/-- A finite tree stores its literal original subsets at every node. -/
inductive CapTree : Set SphereThree → Type
  | leaf (O : Set SphereThree) (valid : ControlledDomain O) (terminal : ¬ Nonempty (CapCut O)) : CapTree O
  | node {O : Set SphereThree} (valid : ControlledDomain O) (cut : CapCut O)
      (left : CapTree cut.left) (right : CapTree cut.right) : CapTree O

/-- Existence is unconditional for a controlled domain. Strict actual pi0-rank
pays both recursive calls; no recursive domain closure is supplied as a premise. -/
theorem exists_finite_cap_tree (O : Set SphereThree) (hO : ControlledDomain O) : Nonempty (CapTree O) := by
  have hmain : ∀ n : ℕ, ∀ U : Set SphereThree,
      complementRank U = n → ControlledDomain U → Nonempty (CapTree U) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hn hU
      by_cases hc : Nonempty (CapCut U)
      · obtain ⟨c⟩ := hc
        obtain ⟨hL,hR,hrL,hrR⟩ := c.children_controlled hU
        obtain ⟨l⟩ := ih (complementRank c.left) (hn ▸ hrL) c.left rfl hL
        obtain ⟨r⟩ := ih (complementRank c.right) (hn ▸ hrR) c.right rfl hR
        exact ⟨CapTree.node hU c l r⟩
      · exact ⟨CapTree.leaf U hU hc⟩
  exact hmain (complementRank O) O rfl hO

noncomputable def CapTree.depth {O : Set SphereThree} (t : CapTree O) : ℕ := by
  induction t with
  | leaf U hU hn => exact 0
  | node hU c l r hl hr => exact max hl hr + 1

noncomputable def CapTree.leaves {O : Set SphereThree} (t : CapTree O) : List (Set SphereThree) := by
  induction t with
  | leaf U hU hn => exact [U]
  | node hU c l r hl hr => exact hl ++ hr

theorem CapTree.depth_le_rank {O : Set SphereThree} (t : CapTree O) : t.depth ≤ complementRank O := by
  induction t with
  | leaf U hU hn => exact Nat.zero_le _
  | @node U hU c l r hl hr =>
    have h := c.children_controlled hU
    change max l.depth r.depth + 1 ≤ complementRank U
    exact Nat.succ_le_iff.mpr (max_lt (hl.trans_lt h.2.2.1) (hr.trans_lt h.2.2.2))

theorem CapTree.leaf_domains {O : Set SphereThree} (t : CapTree O) :
    ∀ U ∈ t.leaves, ControlledDomain U ∧ ChartwiseSphereFilling U := by
  induction t with
  | leaf U hU hn =>
    intro V hV
    have he : V = U := by simpa only [CapTree.leaves,List.mem_singleton] using hV
    subst V
    exact ⟨hU,no_cut_implies_sphere_filling U hU hn⟩
  | @node U hU c l r hl hr =>
    intro V hV
    rcases List.mem_append.mp hV with hV | hV
    · exact hl V hV
    · exact hr V hV

/-- Every descendant leaf recreates the whole ordinary test in every new chart. -/
theorem CapTree.leaf_all_chart_tests {O : Set SphereThree} (t : CapTree O)
    (U : Set SphereThree) (hU : U ∈ t.leaves) (p : SphereThree) (hp : p ∉ U) :
    TuckerCompactSurgery.PolyhedralTucker (chartDomain U p) :=
  controlled_all_charts U (t.leaf_domains U hU).1 p hp

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_component_finite_cap_decomposition
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∃ t : CapTree (planeToSphere '' pathComponentIn (interior (carrier A)) x),
      t.depth ≤ complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) x) ∧
      ∀ U ∈ t.leaves, ControlledDomain U ∧ ChartwiseSphereFilling U := by
  obtain ⟨t⟩ := exists_finite_cap_tree _ (actual_component_controlled q A hA x hx)
  exact ⟨t,t.depth_le_rank,t.leaf_domains⟩

theorem CapCut.children_proper {O : Set SphereThree} (c : CapCut O) :
    c.leftᶜ.Nonempty ∧ c.rightᶜ.Nonempty := by
  constructor
  · refine ⟨c.pole,?_⟩
    rintro (hp | hD)
    · exact c.pole_outside hp
    · obtain ⟨x,hx,he⟩ := hD
      exact PointCompletionCore.puncture_ne (chartMap c.pole) c.pole (chartMap_range c.pole) x he
  · obtain ⟨x,hx,hxO⟩ := c.interior_obstacle
    refine ⟨chartMap c.pole x,?_⟩
    rintro (hO | hnD)
    · exact hxO hO
    · exact hnD ⟨x,hx,rfl⟩

theorem CapTree.leaf_proper {O : Set SphereThree} (t : CapTree O) (hproper : Oᶜ.Nonempty) :
    ∀ U ∈ t.leaves, Uᶜ.Nonempty := by
  induction t with
  | leaf U hU hn =>
    intro V hV
    have he : V = U := by simpa only [CapTree.leaves,List.mem_singleton] using hV
    exact he.symm ▸ hproper
  | @node U hU c l r hl hr =>
    intro V hV
    rcases List.mem_append.mp hV with hV | hV
    · exact hl c.children_proper.1 V hV
    · exact hr c.children_proper.2 V hV

theorem CapTree.leaf_noncompact {O : Set SphereThree} (t : CapTree O)
    (hproper : Oᶜ.Nonempty) : ∀ U ∈ t.leaves, ¬ IsCompact U := by
  intro U hU hc
  have hv := (t.leaf_domains U hU).1
  have he : U = Set.univ := (show IsClopen U from ⟨hc.isClosed,hv.open_domain⟩).eq_univ
    hv.path_connected.nonempty
  obtain ⟨p,hp⟩ := t.leaf_proper hproper U hU
  exact hp (he.symm.subset (Set.mem_univ p))

open GlobalLocalCapture ActualConnectedCapture

/-- Every original boundary point, either original side, any target scale:
a single actual connected capture domain and a finite tree of its ordinary
sphere cuts, with noncompact sphere-filling controlled leaves. -/
theorem original_both_sides_finite_cap_decomposition
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧ a ∈ interior (carrier A) ∧
      side central inside ∩ Metric.ball p δ ⊆ pathComponentIn (interior (carrier A)) a ∧
      pathComponentIn (interior (carrier A)) a ⊆ side central inside ∩ Metric.ball p ε ∧
      ∃ t : CapTree (planeToSphere '' pathComponentIn (interior (carrier A)) a),
        t.depth ≤ complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) a) ∧
        ∀ U ∈ t.leaves, ControlledDomain U ∧ ChartwiseSphereFilling U ∧ ¬ IsCompact U := by
  obtain ⟨q,A,a,δ,hδ,hA,ha,_,_,hcap,hsmall,_,_⟩ :=
    both_sides_connected_polyhedral_test_domains central hc inside p hp ε hε
  obtain ⟨t,hdepth,hleaves⟩ := actual_component_finite_cap_decomposition q A hA a ha
  have hproper : (planeToSphere '' pathComponentIn (interior (carrier A)) a)ᶜ.Nonempty := by
    refine ⟨infinity,?_⟩
    rintro ⟨x,hx,he⟩
    exact planeToSphere_ne_infinity x he
  exact ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,t,hdepth,
    fun U hU => ⟨(hleaves U hU).1,(hleaves U hU).2,t.leaf_noncompact hproper U hU⟩⟩

end RauzyN4.FiniteCapDecomposition
end
end IntrinsicUnit4

section ExactOriginalConsumers
open Set Topology
open RauzyN4 IntrinsicCoreControl TuckerCompactSurgery
open GlobalPairEmbedding GlobalSafeRemainder R148ActualSphereCompactification
open SphericalCoreDomains FiniteCapDecomposition
set_option autoImplicit false
example (U V : Set stablePlane) (hU : IsOpen U) (hV : IsOpen V) (hConn : IsPathConnected U)
    (e : ↥U ≃ₜ ↥V) (hT : PolyhedralTucker U) : PolyhedralTucker V :=
  polyhedralTucker_homeomorph_transport U V hU hV hConn e hT

example (U B : Set stablePlane) (hU : IsOpen U) (hB : IsCompact B)
    (hFrB : frontier B ⊆ U) (hVConn : IsPathConnected (U ∪ Bᶜ))
    (hT : PolyhedralTucker U) : PolyhedralTucker (U ∪ Bᶜ) :=
  ExteriorCapClosure.exterior_cap_test_without_precompactness U B hU hB hFrB hVConn hT

example (U B : Set stablePlane) (hU : IsOpen U) (hConn : IsPathConnected U)
    (hB : IsCompact B) (hExt : Bᶜ ⊆ U) (hT : PolyhedralTucker U) :
    CoreControl ↥(planeToSphere '' U ∪ {infinity}) :=
  PointCompletionCore.completion_coreControl planeToSphere planeToSphere_isOpenEmbedding
    infinity planeToSphere_range U B hU hConn hB hExt hT

example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∃ t : CapTree (planeToSphere '' pathComponentIn (interior (carrier A)) x),
      t.depth ≤ complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) x) ∧
      ∀ U ∈ t.leaves, ControlledDomain U ∧ ChartwiseSphereFilling U :=
  actual_component_finite_cap_decomposition q A hA x hx
end ExactOriginalConsumers


set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [`RauzyN4.IntrinsicCoreControl.coreControl_homeomorph,
    `RauzyN4.IntrinsicCoreControl.ambientCoreControl_iff,
    `RauzyN4.IntrinsicCoreControl.polyhedralTucker_iff_coreControl,
    `RauzyN4.IntrinsicCoreControl.polyhedralTucker_homeomorph_transport,
    `RauzyN4.ExteriorCapClosure.inside_saturated,
    `RauzyN4.ExteriorCapClosure.fg_of_saturated_inclusion,
    `RauzyN4.ExteriorCapClosure.disjoint_open_union_fg,
    `RauzyN4.ExteriorCapClosure.envelope_cut_test,
    `RauzyN4.ExteriorCapClosure.exterior_cap_test_without_precompactness,
    `RauzyN4.PointCompletionCore.completion_isOpen,
    `RauzyN4.PointCompletionCore.completion_ambient_core,
    `RauzyN4.PointCompletionCore.completion_coreControl,
    `RauzyN4.PointCompletionCore.completion_pathConnected,
    `RauzyN4.SphericalCoreDomains.chartMap_openEmbedding,
    `RauzyN4.SphericalCoreDomains.chartMap_range,
    `RauzyN4.SphericalCoreDomains.chartMap_dense,
    `RauzyN4.SphericalCoreDomains.chartMap_infinity,
    `RauzyN4.SphericalCoreDomains.chartDomain_pathConnected,
    `RauzyN4.SphericalCoreDomains.controlled_all_charts,
    `RauzyN4.SphericalCoreDomains.chart_cap_frontier,
    `RauzyN4.SphericalCoreDomains.outside_cap_completion_eq,
    `RauzyN4.SphericalCoreDomains.both_caps_controlled,
    `RauzyN4.SphericalCoreDomains.actual_component_controlled,
    `RauzyN4.FiniteCapDecomposition.CapCut.children_controlled,
    `RauzyN4.FiniteCapDecomposition.no_cut_implies_sphere_filling,
    `RauzyN4.FiniteCapDecomposition.exists_finite_cap_tree,
    `RauzyN4.FiniteCapDecomposition.CapTree.depth_le_rank,
    `RauzyN4.FiniteCapDecomposition.CapTree.leaf_domains,
    `RauzyN4.FiniteCapDecomposition.CapTree.leaf_all_chart_tests,
    `RauzyN4.FiniteCapDecomposition.actual_component_finite_cap_decomposition,
    `RauzyN4.FiniteCapDecomposition.CapCut.children_proper,
    `RauzyN4.FiniteCapDecomposition.CapTree.leaf_proper,
    `RauzyN4.FiniteCapDecomposition.CapTree.leaf_noncompact,
    `RauzyN4.FiniteCapDecomposition.original_both_sides_finite_cap_decomposition]
  let env ← getEnv
  for target in targets do
    let some ci := env.find? target | throwError "MISSING_INTRINSIC_TARGET {target}"
    unless ci.isTheorem do throwError "TARGET_NOT_THEOREM {target}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_PARTIAL_TARGET {target}"
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_INTRINSIC_AXIOM {target}: {ax}"
    logInfo m!"INTRINSIC_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"INTRINSIC_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let prefixes : List String := ["RauzyN4.IntrinsicCoreControl.","RauzyN4.ExteriorCapClosure.",
    "RauzyN4.PointCompletionCore.","RauzyN4.SphericalCoreDomains.","RauzyN4.FiniteCapDecomposition."]
  let env ← getEnv
  let mut count : Nat := 0
  for (name,info) in Lean.SMap.foldStage2 (fun acc n i => (n,i)::acc)
      ([] : List (Name × ConstantInfo)) env.constants do
    if prefixes.any (fun p => p.isPrefixOf name.toString) then
      if info.isUnsafe || info.isPartial then throwError "UNSAFE_PARTIAL_INTRINSIC_MATH {name}"
      count := count + 1
  logInfo m!"INTRINSIC_CURRENT_DECLARATIONS {count}"
  logInfo "INTRINSIC_UNSAFE_PARTIAL_MATH 0"
