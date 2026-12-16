import RauzyN4.PLCoreTransferCertified
import Mathlib.SetTheory.Cardinal.Finite
import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement

section SurgeryUnit0

/-! Compactly supported enlargement of the actual ordinary-polyhedron
Tucker test. This is NOT a proof of Tucker's compactification theorem.
All nonabelian finite-generation and shell inputs are actual proved consumers.
No irreducibility, missing-boundary homeomorphism or local M1 is assumed. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.TuckerCompactSurgery
open GlobalPairEmbedding GlobalSafeRemainder GlobalComponentSaturation
open OrdinaryPLCore PolyhedralDomains ActualPLCoreTransfer
open OpenCoverFG DisconnectedCoverFG TwoOpenPiecesFG EscapingComponents
open DifferentialGeometry.Topology.PiecewiseLinear
open R148ActualFinitePairPathComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- An actual path avoiding a closed set's frontier cannot switch sides. -/
theorem outside_saturated {X : Type*} [TopologicalSpace X]
    (T C : Set X) (hC : IsClosed C) (x : X) (hx : x ∈ T \ C) :
    pathComponentIn (T \ frontier C) x ⊆ T \ C := by
  let Y := ↥(T \ frontier C)
  let F : Set Y := Subtype.val ⁻¹' C
  have hF : IsClopen F := by
    refine ⟨hC.preimage continuous_subtype_val,?_⟩
    have he : F = (Subtype.val ⁻¹' interior C : Set Y) := by
      ext z
      change z.val ∈ C ↔ z.val ∈ interior C
      exact ⟨fun hz => (mem_interior_iff_notMem_frontier hz).mpr z.property.2,
        fun hz => interior_subset hz⟩
    rw [he]
    exact isOpen_interior.preimage continuous_subtype_val
  let xx : Y := ⟨x,hx.1,fun hf => hx.2 (hC.frontier_subset hf)⟩
  intro y hy
  let yy : Y := ⟨y,pathComponentIn_subset hy⟩
  have hxy : Joined xx yy := (joinedIn_iff_joined xx.property yy.property).mp hy
  have hn : yy ∈ Fᶜ := hF.compl.connectedComponent_subset hx.2
    (pathComponent_subset_component xx hxy)
  exact ⟨yy.property.1,hn⟩

/-- Each component of the entire exterior meets an ordinary finite shell.
No local connectedness of the deleted compactum is assumed. -/
theorem exterior_components_finite_of_shell
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (V C L : Set X) (hV : IsOpen V) (hVC : IsPathConnected V)
    (hC : IsClosed C) (hCn : C.Nonempty)
    (hCL : C ⊆ interior L) (hLV : L ⊆ V)
    [Finite (ZerothHomotopy ↥(interior L \ C))] :
    Finite (ZerothHomotopy ↥(V \ C)) := by
  let S := interior L \ C
  let M := V \ C
  have hSM : S ⊆ M := fun z hz => ⟨hLV (interior_subset hz.1),hz.2⟩
  let inc : C(↥S,↥M) := ⟨fun z => ⟨z.val,hSM z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let f : ZerothHomotopy ↥S → ZerothHomotopy ↥M := ZerothHomotopy.lift
    (fun z => ZerothHomotopy.mk (inc z))
    (fun {z w} p => Quotient.sound ⟨p.map inc.continuous⟩)
  obtain ⟨a,ha⟩ := hCn
  have haV : a ∈ V := hLV (interior_subset (hCL ha))
  letI : LocallyPathConnectedSpace ↥V := hV.locallyPathConnectedSpace
  apply Finite.of_surjective f
  intro k
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective k
  let xx : ↥V := ⟨x.val,x.property.1⟩
  let aa : ↥V := ⟨a,haV⟩
  let O : Set ↥V := Subtype.val ⁻¹' Cᶜ
  let Q : Set ↥V := Subtype.val ⁻¹' (interior L)ᶜ
  have hQO : Q ⊆ O := fun z hz hc => hz (hCL hc)
  have hpath : Joined xx aa := (joinedIn_iff_joined xx.property aa.property).mp
    (hVC.joinedIn x.val x.property.1 a haV)
  obtain ⟨z,hz,hxz⟩ := escape_meets_shell O Q
    (hC.isOpen_compl.preimage continuous_subtype_val)
    (isOpen_interior.isClosed_compl.preimage continuous_subtype_val)
    hQO xx aa x.property.2 (fun h => h ha) hpath
  have hzL : z.val ∈ interior L := not_not.mp hz.2
  let zz : ↥S := ⟨z.val,hzL,hz.1⟩
  let p := hxz.somePath
  let pm : Path x (inc zz) := {
    toFun := fun t => ⟨(p t).val,(p t).property,hxz.somePath_mem t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun w : ↥V => w.val) p.source)
    target' := Subtype.ext (congrArg (fun w : ↥V => w.val) p.target) }
  exact ⟨ZerothHomotopy.mk zz,Quotient.sound ⟨pm.symm⟩⟩

/-- The fixed-chart ordinary finite compact-polyhedron test, not all wild
compact sets, and not the missing-boundary conclusion. -/
def PolyhedralTucker (U : Set stablePlane) : Prop :=
  ∀ K : Set stablePlane, IsPolyhedron (stableChart '' K) → K ⊆ U →
    ∀ b : ↥(U \ K), Group.FG (FundamentalGroup ↥(U \ K) b)

theorem plCarrier_frontier_polyhedral
    (N : Geometry.SimplicialComplex ℝ R3Coordinates) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    IsPolyhedron (stableChart '' frontier (plCarrier N)) := by
  have he : stableChart '' plCarrier N = N.space := by
    ext y
    constructor
    · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
      simpa only [stableChart.apply_symm_apply] using hz
    · intro hy
      exact ⟨stableChart.symm y,⟨y,hy,rfl⟩,stableChart.apply_symm_apply y⟩
  rw [stableChart.image_frontier,he]
  have hd : Module.finrank ℝ R3Coordinates = 2+1 := by simp [R3Coordinates]
  rw [frontier_space_eq_boundaryComplex_space_of_finrank hd N hN]
  letI : Finite (boundaryComplex 3 N).faces := (boundaryComplex_faces_finite 3 N).to_subtype
  exact isPolyhedron_space _

/-- Compact support, not shape of the cap, is the relevant invariant.
The new domain is connected; the original domain need not be.
D is a literal compact set containing all newly filled points, inside V. -/
theorem compact_enlargement_preserves_polyhedralTucker
    (U V D : Set stablePlane) (hU : IsOpen U) (hV : IsOpen V)
    (hConn : IsPathConnected V) (hUV : U ⊆ V)
    (hD : IsCompact D) (hDV : D ⊆ V) (hnew : V \ U ⊆ D)
    (hOld : PolyhedralTucker U) : PolyhedralTucker V := by
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  intro K hK hKV b
  have hKc := polyhedral_compact K hK
  obtain ⟨a,ha⟩ := hConn.nonempty
  let B := (K ∪ D) ∪ {a}
  have hBc : IsCompact B := (hKc.union hD).union isCompact_singleton
  have hBV : B ⊆ V := Set.union_subset (Set.union_subset hKV hDV)
    (Set.singleton_subset_iff.mpr ha)
  obtain ⟨N,hNfin,hN,hCc,hBint,hCV⟩ := actual_compact_PL_neighborhood B V hBc hV hBV
  letI : Finite N.faces := hNfin.to_subtype
  let C0 := plCarrier N
  have hKC : K ⊆ C0 := fun x hx => interior_subset (hBint (Or.inl (Or.inl hx)))
  have hDint : D ⊆ interior C0 := fun x hx => hBint (Or.inl (Or.inr hx))
  have hCn : C0.Nonempty := ⟨a,interior_subset (hBint (Or.inr rfl))⟩
  have hFrU : frontier C0 ⊆ U := by
    intro x hx
    by_contra hxU
    have hxV := hCV (hCc.isClosed.frontier_subset hx)
    have hxi := hDint (hnew ⟨hxV,hxU⟩)
    exact hx.2 hxi
  have hExtU : V \ C0 ⊆ U := by
    intro x hx
    by_contra hxU
    exact hx.2 (interior_subset (hDint (hnew ⟨hx.1,hxU⟩)))
  let M := V \ C0
  let T := U \ frontier C0
  have hMT : M ⊆ T := fun x hx =>
    ⟨hExtU hx,fun hf => hx.2 (hCc.isClosed.frontier_subset hf)⟩
  have hsat : ∀ x ∈ M, pathComponentIn T x ⊆ M := by
    intro x hx y hy
    have hh := outside_saturated U C0 hCc.isClosed x ⟨hExtU hx,hx.2⟩ hy
    exact ⟨hUV hh.1,hh.2⟩
  have hMFG (z : ↥M) : Group.FG (FundamentalGroup ↥M z) := by
    letI := hOld (frontier C0) (plCarrier_frontier_polyhedral N hN) hFrU
      ⟨z.val,hMT z.property⟩
    exact saturated_subset_group_fg M T (hU.sdiff isClosed_frontier) hMT hsat z
  obtain ⟨NL,hNLfin,hNL,hLc,hCL,hLV⟩ := actual_compact_PL_neighborhood C0 V hCc hV hCV
  letI : Finite NL.faces := hNLfin.to_subtype
  let L := plCarrier NL
  have hKL : K ⊆ L := hKC.trans (hCL.trans interior_subset)
  obtain ⟨hUfin,hUFG⟩ := actual_PL_open_shell_finite NL hNL K hK hKL
  obtain ⟨hSfin,_⟩ := actual_PL_open_shell_finite NL hNL C0 (plCarrier_polyhedral N)
    (hCL.trans interior_subset)
  letI := hSfin
  have hMfin : Finite (ZerothHomotopy ↥M) :=
    exterior_components_finite_of_shell V C0 L hV hConn hCc.isClosed hCn hCL hLV
  letI := hMfin
  letI := hUfin
  letI := hMFG
  letI := hUFG
  have hi : (interior L \ K) ∩ M = interior L \ C0 := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1,hx.2.2⟩
    · exact fun hx => ⟨⟨hx.1,fun hk => hx.2 (hKC hk)⟩,hLV (interior_subset hx.1),hx.2⟩
  letI : Finite (ZerothHomotopy ↥((interior L \ K) ∩ M)) := hi.symm ▸ hSfin
  have hc : (interior L \ K) ∪ M = V \ K := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hLV (interior_subset hx.1),hx.2⟩
      · exact ⟨hx.1,fun hk => hx.2 (hKC hk)⟩
    · intro hx
      by_cases hxc : x ∈ C0
      · exact Or.inl ⟨hCL hxc,hx.2⟩
      · exact Or.inr ⟨hx.1,hxc⟩
  have hall := two_open_sets_fg (interior L \ K) M
    (isOpen_interior.sdiff hKc.isClosed) (hV.sdiff hCc.isClosed)
  rw [hc] at hall
  exact hall b

/-- A compact cap is attached through its entire frontier. The frontier may
be ordinary; the filled compact material itself need not be a polyhedron. -/
theorem union_cap_isOpen {X : Type*} [TopologicalSpace X]
    (U B : Set X) (hU : IsOpen U) (hfr : frontier B ⊆ U) : IsOpen (U ∪ B) := by
  have he : U ∪ B = U ∪ interior B := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · by_cases hu : x ∈ U
        · exact Or.inl hu
        · exact Or.inr ((mem_interior_iff_notMem_frontier hx).mpr (fun hf => hu (hfr hf)))
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (interior_subset hx)
  rw [he]
  exact hU.union isOpen_interior

theorem compact_cap_preserves_polyhedralTucker
    (U B : Set stablePlane) (hU : IsOpen U) (hB : IsCompact B)
    (hfr : frontier B ⊆ U) (hConn : IsPathConnected (U ∪ B))
    (hOld : PolyhedralTucker U) : PolyhedralTucker (U ∪ B) := by
  have hD : IsCompact (B \ U) := hB.inter_right hU.isClosed_compl
  apply compact_enlargement_preserves_polyhedralTucker U (U ∪ B) (B \ U)
    hU (union_cap_isOpen U B hU hfr) hConn Set.subset_union_left hD
    (fun x hx => Or.inr hx.1) ?_ hOld
  intro x hx
  exact ⟨hx.1.resolve_left hx.2,hx.2⟩

/-- Original-object consumer. The old Tucker test is discharged by the
accepted n4 proof, not passed back to the user as an assumption. -/
theorem actual_component_compact_cap_test
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (B : Set stablePlane) (hB : IsCompact B)
    (hfr : frontier B ⊆ pathComponentIn (interior (carrier A)) x)
    (hConn : IsPathConnected (pathComponentIn (interior (carrier A)) x ∪ B)) :
    PolyhedralTucker (pathComponentIn (interior (carrier A)) x ∪ B) := by
  apply compact_cap_preserves_polyhedralTucker _ B
    (GlobalFiniteComponents.global_open_component_isOpen A x) hB hfr hConn
  exact actual_component_ordinary_polyhedron_complement_fg q A hA x

end RauzyN4.TuckerCompactSurgery
end
end SurgeryUnit0

section SurgeryUnit1

noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.ComplementRank
open TuckerCompactSurgery R148ActualFinitePairPathComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

def componentInclusion {X : Type*} [TopologicalSpace X]
    {S T : Set X} (hST : S ⊆ T) : ZerothHomotopy ↥S → ZerothHomotopy ↥T := by
  let inc : C(↥S,↥T) := ⟨fun x => ⟨x.val,hST x.property⟩,
    continuous_subtype_val.subtype_mk (fun x => hST x.property)⟩
  exact ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (inc x))
    (fun {x y} p => Quotient.sound ⟨p.map inc.continuous⟩)

theorem componentInclusion_injective {X : Type*} [TopologicalSpace X]
    {S T : Set X} (hST : S ⊆ T)
    (hsat : ∀ x ∈ S, pathComponentIn T x ⊆ S) :
    Function.Injective (componentInclusion hST) := by
  intro u v huv
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective u
  obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective v
  obtain ⟨p⟩ := (zerothHomotopy_mk_eq_iff_joined
    (⟨x.val,hST x.property⟩ : ↥T) ⟨y.val,hST y.property⟩).mp huv
  have hp (t : I) : (p t).val ∈ S := by
    apply hsat x.val x.property
    apply (joinedIn_iff_joined (hST x.property) (p t).property).mpr
    exact ⟨(p.subpath 0 t).cast p.source.symm rfl⟩
  let q : Path x y := {
    toFun := fun t => ⟨(p t).val,hp t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : ↥T => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : ↥T => z.val) p.target) }
  exact Quotient.sound ⟨q⟩

theorem saturated_component_rank_strict {X : Type*} [TopologicalSpace X]
    {S T : Set X} (hST : S ⊆ T)
    (hsat : ∀ x ∈ S, pathComponentIn T x ⊆ S)
    (hmissing : (T \ S).Nonempty) [Finite (ZerothHomotopy ↥T)] :
    Finite (ZerothHomotopy ↥S) ∧
      Nat.card (ZerothHomotopy ↥S) < Nat.card (ZerothHomotopy ↥T) := by
  let f := componentInclusion hST
  have hf : Function.Injective f := componentInclusion_injective hST hsat
  letI := Finite.of_injective f hf
  have hn : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨y,hyT,hyS⟩ := hmissing
    obtain ⟨u,hu⟩ := hsurj (ZerothHomotopy.mk (⟨y,hyT⟩ : ↥T))
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective u
    have hxy : Joined (⟨x.val,hST x.property⟩ : ↥T) ⟨y,hyT⟩ :=
      (zerothHomotopy_mk_eq_iff_joined _ _).mp hu
    exact hyS (hsat x.val x.property ((joinedIn_iff_joined (hST x.property) hyT).mpr hxy))
  refine ⟨inferInstance,?_⟩
  have hle := Nat.card_le_card_of_injective f hf
  have hne : Nat.card (ZerothHomotopy ↥S) ≠ Nat.card (ZerothHomotopy ↥T) := by
    intro he
    exact hn ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,he⟩).2
  exact lt_of_le_of_ne hle hne

theorem two_caps_strict_rank {X : Type*} [TopologicalSpace X]
    (O B : Set X) (hB : IsClosed B) (hfr : frontier B ⊆ O)
    (hin : (Oᶜ ∩ B).Nonempty) (hout : (Oᶜ \ B).Nonempty)
    [Finite (ZerothHomotopy ↥(Oᶜ))] :
    Finite (ZerothHomotopy ↥((O ∪ B)ᶜ)) ∧
    Finite (ZerothHomotopy ↥((O ∪ Bᶜ)ᶜ)) ∧
    Nat.card (ZerothHomotopy ↥((O ∪ B)ᶜ)) < Nat.card (ZerothHomotopy ↥(Oᶜ)) ∧
    Nat.card (ZerothHomotopy ↥((O ∪ Bᶜ)ᶜ)) < Nat.card (ZerothHomotopy ↥(Oᶜ)) := by
  let T := Oᶜ
  let A := T \ B
  let D := T ∩ B
  have havoid : T ⊆ T \ frontier B := fun x hx => ⟨hx,fun hf => hx (hfr hf)⟩
  have hAsat : ∀ x ∈ A, pathComponentIn T x ⊆ A := by
    intro x hx y hy
    exact outside_saturated T B hB x hx (hy.mono havoid)
  have hDsat : ∀ x ∈ D, pathComponentIn T x ⊆ D := by
    intro x hx y hy
    refine ⟨pathComponentIn_subset hy,?_⟩
    by_contra hyB
    have h := outside_saturated T B hB y ⟨pathComponentIn_subset hy,hyB⟩
      (hy.symm.mono havoid)
    exact h.2 hx.2
  obtain ⟨hAf,hAr⟩ := saturated_component_rank_strict
    (show A ⊆ T from Set.sdiff_subset) hAsat (by
      obtain ⟨y,hyT,hyB⟩ := hin
      exact ⟨y,hyT,fun h => h.2 hyB⟩)
  obtain ⟨hDf,hDr⟩ := saturated_component_rank_strict
    (show D ⊆ T from Set.inter_subset_left) hDsat (by
      obtain ⟨y,hyT,hyB⟩ := hout
      exact ⟨y,hyT,fun h => hyB h.2⟩)
  have hAeq : (O ∪ B)ᶜ = A := by ext x; simp only [A,T,Set.mem_compl_iff,Set.mem_union,Set.mem_sdiff]; tauto
  have hDeq : (O ∪ Bᶜ)ᶜ = D := by ext x; simp only [D,T,Set.mem_compl_iff,Set.mem_union,Set.mem_inter_iff]; tauto
  rw [hAeq,hDeq]
  exact ⟨hAf,hDf,hAr,hDr⟩

end RauzyN4.ComplementRank
end
end SurgeryUnit1

section SurgeryUnit2

noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.FullSpacePolyhedralFG
open DifferentialGeometry.Topology.PiecewiseLinear
open OpenCoverFG DisconnectedCoverFG TuckerCompactSurgery
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem polyhedral_complement_convex_cover (P : Set E) (hP : IsPolyhedron P) :
    ∃ (J : Type) (_ : Finite J) (V : J → Set E),
      (∀ j, IsOpen (V j)) ∧ (∀ j, Convex ℝ (V j)) ∧ Pᶜ = ⋃ j, V j := by
  classical
  obtain ⟨ι,hι,C,hC,hPC⟩ := hP
  letI := hι
  choose κ hκ l c he using fun i => (hC i).2
  letI (i : ι) : Finite (κ i) := hκ i
  let V : (∀ i : ι, κ i) → Set E := fun f => ⋂ i, {x | c i (f i) < l i (f i) x}
  refine ⟨(∀ i : ι, κ i),inferInstance,V,?_,?_,?_⟩
  · intro f
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
      (l i (f i)).continuous_of_finiteDimensional)
  · intro f
    exact convex_iInter (fun i => convex_halfSpace_gt (l i (f i)).isLinear (c i (f i)))
  · ext x
    constructor
    · intro hx
      have hv (i : ι) : ∃ k, c i k < l i k x := by
        have hn : ¬ ∀ k, l i k x ≤ c i k := by
          intro hall
          exact hx (hPC.symm ▸ Set.mem_iUnion.mpr ⟨i,he i |>.symm ▸ hall⟩)
        push_neg at hn
        exact hn
      choose f hf using hv
      exact Set.mem_iUnion.mpr ⟨f,Set.mem_iInter.mpr hf⟩
    · intro hx
      obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hx
      intro hp
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hPC ▸ hp)
      have hi' : x ∈ {z | ∀ k, l i k z ≤ c i k} := (he i).subset hi
      exact (not_lt_of_ge (hi' (f i))) (Set.mem_iInter.mp hf i)

theorem finite_convex_open_union (J : Type) [Finite J] (V : J → Set E)
    (ho : ∀ j, IsOpen (V j)) (hc : ∀ j, Convex ℝ (V j)) :
    Finite (ZerothHomotopy ↥(⋃ j, V j)) ∧
      ∀ x : ↥(⋃ j, V j), Group.FG (FundamentalGroup ↥(⋃ j, V j) x) := by
  classical
  let I := {j : J // (V j).Nonempty}
  let W : I → Set E := fun i => V i.val
  let center (i : I) : ↥(W i) := ⟨Classical.choose i.property,Classical.choose_spec i.property⟩
  letI (i : I) : ContractibleSpace ↥(W i) := (hc i.val).contractibleSpace i.property
  letI (i : I) : PathConnectedSpace ↥(W i) := inferInstance
  letI (i : I) (x : ↥(W i)) : Group.FG (FundamentalGroup ↥(W i) x) := by
    letI : Subsingleton (FundamentalGroup ↥(W i) x) := inferInstance
    infer_instance
  letI (i j : I) : Finite (ZerothHomotopy ↥(W i ∩ W j)) := by
    by_cases h : (W i ∩ W j).Nonempty
    · let z : ↥(W i ∩ W j) := ⟨Classical.choose h,Classical.choose_spec h⟩
      letI := ((hc i.val).inter (hc j.val)).contractibleSpace h
      infer_instance
    · have he : W i ∩ W j = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      rw [he]
      exact Finite.of_surjective ZerothHomotopy.mk ZerothHomotopy.mk_surjective
  have he : (⋃ i : I, W i) = ⋃ j, V j := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i.val,hi⟩
    · intro hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨j,⟨x,hj⟩⟩,hj⟩
  have hf : Finite (ZerothHomotopy ↥(⋃ i : I, W i)) := by
    let inc (i : I) : C(↥(W i),↥(⋃ i : I, W i)) :=
      ⟨fun x => ⟨x.val,Set.mem_iUnion.mpr ⟨i,x.property⟩⟩,continuous_subtype_val.subtype_mk _⟩
    let f : I → ZerothHomotopy ↥(⋃ i : I, W i) := fun i => ZerothHomotopy.mk (inc i (center i))
    apply Finite.of_surjective f
    intro k
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective k
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.property
    have hp := PathConnectedSpace.somePath (center i) (⟨x.val,hi⟩ : ↥(W i))
    exact ⟨i,Quotient.sound ⟨hp.map (inc i).continuous⟩⟩
  have hg := finite_connected_open_cover_fg W (fun i => ho i.val)
  rw [he] at hf hg
  exact ⟨hf,hg⟩

theorem polyhedral_complement_finite (P : Set E) (hP : IsPolyhedron P) :
    Finite (ZerothHomotopy ↥(Pᶜ)) ∧
      ∀ x : ↥(Pᶜ), Group.FG (FundamentalGroup ↥(Pᶜ) x) := by
  obtain ⟨J,hJ,V,ho,hc,he⟩ := polyhedral_complement_convex_cover P hP
  letI := hJ
  have h := finite_convex_open_union J V ho hc
  rwa [← he] at h

private theorem finite_pi0_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [Finite (ZerothHomotopy Y)] : Finite (ZerothHomotopy X) := by
  let f : ZerothHomotopy Y → ZerothHomotopy X := ZerothHomotopy.lift
    (fun y => ZerothHomotopy.mk (e.symm y)) (fun {y z} p => Quotient.sound ⟨p.map e.symm.continuous⟩)
  apply Finite.of_surjective f
  intro k
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective k
  exact ⟨ZerothHomotopy.mk (e x),by change ZerothHomotopy.mk (e.symm (e x)) = _; rw [e.symm_apply_apply]⟩

theorem actual_polyhedral_complement_finite (P : Set stablePlane)
    (hP : IsPolyhedron (stableChart '' P)) :
    Finite (ZerothHomotopy ↥(Pᶜ)) ∧
      ∀ x : ↥(Pᶜ), Group.FG (FundamentalGroup ↥(Pᶜ) x) := by
  have he : stableChart '' Pᶜ = (stableChart '' P)ᶜ := stableChart.image_compl P
  let e := (stableChart.image Pᶜ).trans (Homeomorph.setCongr he)
  obtain ⟨hf,hg⟩ := polyhedral_complement_finite (stableChart '' P) hP
  letI := hf
  refine ⟨finite_pi0_transport e,?_⟩
  intro x
  letI := hg (e x)
  let r : C(↥((stableChart '' P)ᶜ),↥(Pᶜ)) := ⟨e.symm,e.symm.continuous⟩
  let i : C(↥(Pᶜ),↥((stableChart '' P)ᶜ)) := ⟨e,e.continuous⟩
  exact fg_of_retraction r i (fun y => e.symm_apply_apply y) x

end RauzyN4.FullSpacePolyhedralFG
end
end SurgeryUnit2

section SurgeryUnit3
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.ExteriorCapping
open DifferentialGeometry.Topology.PiecewiseLinear
open TuckerCompactSurgery FullSpacePolyhedralFG OrdinaryPLCore ActualPLCoreTransfer
open PolyhedralDomains TwoOpenPiecesFG GlobalPairEmbedding GlobalSafeRemainder
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem ordinary_test_components_finite (U K : Set stablePlane)
    (hU : IsOpen U) (hConn : IsPathConnected U)
    (hK : IsPolyhedron (stableChart '' K)) (hKU : K ⊆ U) :
    Finite (ZerothHomotopy ↥(U \ K)) := by
  classical
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  by_cases hn : K.Nonempty
  · have hKc := polyhedral_compact K hK
    obtain ⟨N,hNfin,hN,hNc,hKN,hNU⟩ := actual_compact_PL_neighborhood K U hKc hU hKU
    letI : Finite N.faces := hNfin.to_subtype
    obtain ⟨hf,_⟩ := actual_PL_open_shell_finite N hN K hK (hKN.trans interior_subset)
    letI := hf
    exact exterior_components_finite_of_shell U K (plCarrier N) hU hConn hKc.isClosed hn hKN hNU
  · have he : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he,Set.sdiff_empty]
    letI : PathConnectedSpace ↥U := isPathConnected_iff_pathConnectedSpace.mp hConn
    infer_instance

theorem separated_exterior_tail_test (U L : Set stablePlane)
    (hU : IsOpen U) (hConn : IsPathConnected U)
    (hL : IsPolyhedron (stableChart '' L)) (hUL : U ⊆ L)
    (hOld : PolyhedralTucker U) : PolyhedralTucker (U ∪ Lᶜ) := by
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  intro K hK hKW b
  let K0 := K ∩ L
  have hK0 : IsPolyhedron (stableChart '' K0) := by
    change IsPolyhedron (stableChart '' (K ∩ L))
    rw [Set.image_inter stableChart.injective]
    exact hK.inter hL
  have hK0U : K0 ⊆ U := by
    intro x hx
    exact (hKW hx.1).resolve_right (fun hn => hn hx.2)
  have hK0c := polyhedral_compact K0 hK0
  have hUF := ordinary_test_components_finite U K0 hU hConn hK0 hK0U
  have hUG := hOld K0 hK0 hK0U
  have hLK : IsPolyhedron (stableChart '' (L ∪ K)) := by
    rw [Set.image_union]
    exact hL.union hK
  obtain ⟨hVF,hVG⟩ := actual_polyhedral_complement_finite (L ∪ K) hLK
  letI := hUF
  letI := hUG
  letI := hVF
  letI := hVG
  have hi : (U \ K0) ∩ (L ∪ K)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hn⟩
    exact hn (Or.inl (hUL hx.1))
  letI : Finite (ZerothHomotopy ↥((U \ K0) ∩ (L ∪ K)ᶜ)) := by
    rw [hi]
    exact Finite.of_surjective ZerothHomotopy.mk ZerothHomotopy.mk_surjective
  have he : (U \ K0) ∪ (L ∪ K)ᶜ = (U ∪ Lᶜ) \ K := by
    ext x
    constructor
    · rintro (hx | hn)
      · exact ⟨Or.inl hx.1,fun hk => hx.2 ⟨hk,hUL hx.1⟩⟩
      · exact ⟨Or.inr (fun hl => hn (Or.inl hl)),fun hk => hn (Or.inr hk)⟩
    · intro hx
      rcases hx.1 with hu | hl
      · exact Or.inl ⟨hu,fun hk => hx.2 hk.1⟩
      · exact Or.inr (fun h => h.elim hl hx.2)
  have hall := two_open_sets_fg (U \ K0) (L ∪ K)ᶜ
    (hU.sdiff hK0c.isClosed) (polyhedral_compact (L ∪ K) hLK).isClosed.isOpen_compl
  rw [he] at hall
  exact hall b

theorem exterior_cap_preserves_polyhedralTucker (U B : Set stablePlane)
    (hU : IsOpen U) (hConn : IsPathConnected U) (hUc : IsCompact (closure U))
    (hB : IsCompact B) (hFr : frontier B ⊆ U)
    (hVconn : IsPathConnected (U ∪ Bᶜ)) (hOld : PolyhedralTucker U) :
    PolyhedralTucker (U ∪ Bᶜ) := by
  obtain ⟨N,hNfin,hN,hLc,hPL,_⟩ := actual_compact_PL_neighborhood
    (closure U ∪ B) Set.univ (hUc.union hB) isOpen_univ (Set.subset_univ _)
  letI : Finite N.faces := hNfin.to_subtype
  let L := plCarrier N
  have hUL : U ⊆ L := fun x hx => interior_subset (hPL (Or.inl (subset_closure hx)))
  have hBL : B ⊆ L := fun x hx => interior_subset (hPL (Or.inr hx))
  let W := U ∪ Lᶜ
  let V := U ∪ Bᶜ
  let D := L \ (U ∪ B)
  have hWo : IsOpen W := hU.union hLc.isClosed.isOpen_compl
  have hVo : IsOpen V := hU.union hB.isClosed.isOpen_compl
  have hWtest := separated_exterior_tail_test U L hU hConn (plCarrier_polyhedral N) hUL hOld
  have hDc : IsCompact D := hLc.inter_right (union_cap_isOpen U B hU hFr).isClosed_compl
  have hDV : D ⊆ V := fun x hx => Or.inr (fun hb => hx.2 (Or.inr hb))
  have hWV : W ⊆ V := Set.union_subset Set.subset_union_left
    (fun x hx => Or.inr (fun hb => hx (hBL hb)))
  have hnew : V \ W ⊆ D := by
    intro x hx
    have hnU : x ∉ U := fun hu => hx.2 (Or.inl hu)
    have hxL : x ∈ L := by by_contra hnL; exact hx.2 (Or.inr hnL)
    have hnB : x ∉ B := hx.1.resolve_left hnU
    exact ⟨hxL,fun h => h.elim hnU hnB⟩
  exact compact_enlargement_preserves_polyhedralTucker W V D hWo hVo hVconn hWV hDc hDV hnew hWtest

theorem actual_component_two_caps_test
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A))
    (B : Set stablePlane) (hB : IsCompact B)
    (hFr : frontier B ⊆ pathComponentIn (interior (carrier A)) x)
    (hIn : IsPathConnected (pathComponentIn (interior (carrier A)) x ∪ B))
    (hOut : IsPathConnected (pathComponentIn (interior (carrier A)) x ∪ Bᶜ)) :
    PolyhedralTucker (pathComponentIn (interior (carrier A)) x ∪ B) ∧
    PolyhedralTucker (pathComponentIn (interior (carrier A)) x ∪ Bᶜ) := by
  let U := pathComponentIn (interior (carrier A)) x
  have hU := GlobalFiniteComponents.global_open_component_isOpen A x
  have hConn : IsPathConnected U := isPathConnected_pathComponentIn hx
  have hUc : IsCompact (closure U) := (carrier_compact A).of_isClosed_subset isClosed_closure
    (closure_minimal (pathComponentIn_subset.trans interior_subset) (carrier_closed A))
  have hOld : PolyhedralTucker U := actual_component_ordinary_polyhedron_complement_fg q A hA x
  exact ⟨compact_cap_preserves_polyhedralTucker U B hU hB hFr hIn hOld,
    exterior_cap_preserves_polyhedralTucker U B hU hConn hUc hB hFr hOut hOld⟩

end RauzyN4.ExteriorCapping
end
end SurgeryUnit3

section SurgeryUnit4
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology
namespace RauzyN4.ActualCapRank
open R148ActualSphereCompactification GlobalPairEmbedding GlobalSafeRemainder
open ComplementRank ActualSphereComplement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem sphere_cap_frontier_subset (U B : Set stablePlane)
    (hB : IsCompact B) (hFr : frontier B ⊆ U) :
    frontier (planeToSphere '' B) ⊆ planeToSphere '' U := by
  have hBc : IsClosed (planeToSphere '' B) := (hB.image planeToSphere.continuous).isClosed
  have he : planeToSphere ⁻¹' frontier (planeToSphere '' B) = frontier B := by
    rw [planeToSphere_isOpenEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
      planeToSphere.continuous,Set.preimage_image_eq _ planeToSphere_injective]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hBc.frontier_subset hy
  have hxf : x ∈ frontier B := he ▸ hy
  exact Set.mem_image_of_mem planeToSphere (hFr hxf)

theorem actual_component_two_caps_strict_rank
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A))
    (B : Set stablePlane) (hB : IsCompact B)
    (hFr : frontier B ⊆ pathComponentIn (interior (carrier A)) x)
    (hMiss : (B \ pathComponentIn (interior (carrier A)) x).Nonempty) :
    let O := planeToSphere '' pathComponentIn (interior (carrier A)) x
    let D := planeToSphere '' B
    Finite (ZerothHomotopy ↥((O ∪ D)ᶜ)) ∧
    Finite (ZerothHomotopy ↥((O ∪ Dᶜ)ᶜ)) ∧
    Nat.card (ZerothHomotopy ↥((O ∪ D)ᶜ)) < Nat.card (ZerothHomotopy ↥(Oᶜ)) ∧
    Nat.card (ZerothHomotopy ↥((O ∪ Dᶜ)ᶜ)) < Nat.card (ZerothHomotopy ↥(Oᶜ)) := by
  dsimp only
  let U := pathComponentIn (interior (carrier A)) x
  let O := planeToSphere '' U
  let D := planeToSphere '' B
  letI : Finite (ZerothHomotopy ↥(Oᶜ)) := actual_component_S3_complement_finite q A hA x hx
  have hIn : (Oᶜ ∩ D).Nonempty := by
    obtain ⟨b,hb,hn⟩ := hMiss
    refine ⟨planeToSphere b,?_,Set.mem_image_of_mem planeToSphere hb⟩
    rintro ⟨z,hz,he⟩
    exact hn (planeToSphere_injective he ▸ hz)
  have hOut : (Oᶜ \ D).Nonempty := by
    refine ⟨infinity,?_,?_⟩
    · rintro ⟨z,hz,he⟩
      exact planeToSphere_ne_infinity z he
    · rintro ⟨z,hz,he⟩
      exact planeToSphere_ne_infinity z he
  exact two_caps_strict_rank O D (hB.image planeToSphere.continuous).isClosed
    (sphere_cap_frontier_subset U B hB hFr) hIn hOut

end RauzyN4.ActualCapRank
end
end SurgeryUnit4

section SurgeryUnit5
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/

noncomputable section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLSphere.exists_isPLBall_complement_components
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsPLSphere 2 B) :
    ∃ D : Set (EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 D ∧ frontier D = B ∧ Bornology.IsBounded D ∧
      Bᶜ = interior D ∪ Dᶜ ∧ Disjoint (interior D) Dᶜ ∧
      IsConnected (interior D) ∧ IsConnected Dᶜ ∧ ¬ Bornology.IsBounded Dᶜ := by
  classical
  obtain ⟨D, hD, hfront, hbounded⟩ := hB.exists_isPLBall_frontier_eq
  have hDclosed : IsClosed D := hD.isPolyhedron.isCompact.isClosed
  have hunion : Bᶜ = interior D ∪ Dᶜ := by
    rw [← hfront, hDclosed.frontier_eq]
    ext x
    constructor
    · intro hx
      by_cases hxD : x ∈ D
      · exact Or.inl (by by_contra hni; exact hx ⟨hxD, hni⟩)
      · exact Or.inr hxD
    · rintro (hx | hx) h
      · exact h.2 hx
      · exact hx h.1
  have hdisj : Disjoint (interior D) Dᶜ := disjoint_compl_right.mono_left interior_subset
  have hintOpen : IsOpen (interior D) := isOpen_interior
  have hcompOpen : IsOpen Dᶜ := hDclosed.isOpen_compl
  have hintNe : (interior D).Nonempty := hD.interior_nonempty
  have hunb : ¬ Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
    NormedSpace.unbounded_univ ℝ _
  have hcompNe : (Dᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact hunb (h ▸ hbounded)
  obtain ⟨L, hfin, hspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hfin.to_subtype
  have hLsphere : IsPLSphere 2 L.space := by rw [hspace]; exact hB
  have hLman : IsCombinatorialManifold 2 L := IsPLSphere.isCombinatorialManifold (n := 1) hLsphere
  have hconnL : IsConnected L.space := by rw [hspace]; exact hB.isConnected
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨a, ha, b, hb, hdisjAB, hcoverAB, -, -, -, -⟩ :=
    IsCombinatorialManifold.exists_connectedComponentIn_pair_compl L hLman hdim hconnL
  rw [hspace] at ha hb hdisjAB hcoverAB
  set A := connectedComponentIn Bᶜ a with hA
  set A' := connectedComponentIn Bᶜ b with hA'
  have hAconn : IsConnected A := isConnected_connectedComponentIn_iff.mpr ha
  have hA'conn : IsConnected A' := isConnected_connectedComponentIn_iff.mpr hb
  have hAsub : A ⊆ interior D ∪ Dᶜ := by
    rw [← hunion]; exact hA ▸ connectedComponentIn_subset _ _
  have hA'sub : A' ⊆ interior D ∪ Dᶜ := by
    rw [← hunion]; exact hA' ▸ connectedComponentIn_subset _ _
  have hAcase := hAconn.isPreconnected.subset_or_subset hintOpen hcompOpen hdisj hAsub
  have hA'case := hA'conn.isPreconnected.subset_or_subset hintOpen hcompOpen hdisj hA'sub
  have hmem : ∀ x, x ∈ interior D ∪ Dᶜ ↔ x ∈ A ∪ A' := by
    intro x; rw [← hunion, ← hcoverAB]
  have key : interior D = A ∧ Dᶜ = A' ∨ interior D = A' ∧ Dᶜ = A := by
    rcases hAcase with hA1 | hA1 <;> rcases hA'case with hA2 | hA2
    · obtain ⟨x, hx⟩ := hcompNe
      rcases (hmem x).mp (Or.inr hx) with h | h
      · exact absurd (interior_subset (hA1 h)) hx
      · exact absurd (interior_subset (hA2 h)) hx
    · left
      refine ⟨subset_antisymm (fun x hx => ?_) hA1, subset_antisymm (fun x hx => ?_) hA2⟩
      · rcases (hmem x).mp (Or.inl hx) with h | h
        · exact h
        · exact absurd (interior_subset hx) (hA2 h)
      · rcases (hmem x).mp (Or.inr hx) with h | h
        · exact absurd (interior_subset (hA1 h)) hx
        · exact h
    · right
      refine ⟨subset_antisymm (fun x hx => ?_) hA2, subset_antisymm (fun x hx => ?_) hA1⟩
      · rcases (hmem x).mp (Or.inl hx) with h | h
        · exact absurd (interior_subset hx) (hA1 h)
        · exact h
      · rcases (hmem x).mp (Or.inr hx) with h | h
        · exact h
        · exact absurd (interior_subset (hA2 h)) hx
    · obtain ⟨x, hx⟩ := hintNe
      rcases (hmem x).mp (Or.inl hx) with h | h
      · exact absurd (interior_subset hx) (hA1 h)
      · exact absurd (interior_subset hx) (hA2 h)
  have hcompUnbounded : ¬ Bornology.IsBounded Dᶜ := by
    intro h
    exact hunb (by simpa using hbounded.union h)
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨D, hD, hfront, hbounded, hunion, hdisj, h1 ▸ hAconn, h2 ▸ hA'conn, hcompUnbounded⟩
  · exact ⟨D, hD, hfront, hbounded, hunion, hdisj, h1 ▸ hA'conn, h2 ▸ hAconn, hcompUnbounded⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
end SurgeryUnit5

section SurgeryUnit6
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.AuxiliarySphereCaps
open DifferentialGeometry.Topology.PiecewiseLinear
open GlobalPairEmbedding GlobalSafeRemainder R148ActualSphereCompactification
open ExteriorCapping TuckerCompactSurgery ActualCapRank
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private theorem ordinary_ball_contractible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {D : Set E}
    (hD : IsPLBall n D) : ContractibleSpace D := by
  obtain ⟨r,hr⟩ := hD
  let _ : ContractibleSpace (stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨_,single_mem_stdSimplex ℝ (0 : Fin (n+1))⟩
  exact hr.homeomorph.symm.contractibleSpace

theorem exists_actual_sphere_caps (U S : Set stablePlane)
    (hU : IsOpen U) (hConn : IsPathConnected U)
    (hS : IsPLSphere 2 (planeEuclideanHomeomorph '' S)) (hSU : S ⊆ U) :
    ∃ B : Set stablePlane, IsCompact B ∧ frontier B = S ∧
      IsPathConnected (U ∪ B) ∧ IsPathConnected (U ∪ Bᶜ) ∧
      IsPLBall 3 (planeEuclideanHomeomorph '' B) := by
  let e := planeEuclideanHomeomorph
  obtain ⟨D,hD,hFr,_,_,_,_,hOut,_⟩ := hS.exists_isPLBall_complement_components
  let B := e.symm '' D
  have hBc : IsCompact B := hD.isPolyhedron.isCompact.image e.symm.continuous
  have hBF : frontier B = S := by
    rw [show B = e.symm '' D from rfl,← e.symm.image_frontier,hFr]
    exact e.symm_image_image S
  have hBP : IsPathConnected B := by
    letI := ordinary_ball_contractible hD
    have hDp : IsPathConnected D := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    exact hDp.image e.symm.continuous
  have hBcp : IsPathConnected Bᶜ := by
    have hDp : IsPathConnected Dᶜ :=
      hD.isPolyhedron.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp hOut
    have h := hDp.image e.symm.continuous
    rwa [e.symm.image_compl] at h
  obtain ⟨y,hy⟩ := hS.nonempty
  obtain ⟨p,hpS,_⟩ := hy
  have hpF : p ∈ frontier B := hBF.symm ▸ hpS
  have hpU : p ∈ U := hSU hpS
  have hIn : (U ∩ B).Nonempty := ⟨p,hpU,hBc.isClosed.frontier_subset hpF⟩
  have hpCl : p ∈ closure Bᶜ := by
    rw [frontier_eq_closure_inter_closure] at hpF
    exact hpF.2
  obtain ⟨z,hzU,hzB⟩ := mem_closure_iff.mp hpCl U hU hpU
  refine ⟨B,hBc,hBF,hConn.union hBP hIn,hConn.union hBcp ⟨z,hzU,hzB⟩,?_⟩
  have he : e '' B = D := e.image_symm_image D
  rwa [he]

theorem actual_auxiliary_sphere_caps_test_and_rank
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A))
    (S : Set stablePlane) (hS : IsPLSphere 2 (planeEuclideanHomeomorph '' S))
    (hSU : S ⊆ pathComponentIn (interior (carrier A)) x) :
    ∃ B : Set stablePlane, IsCompact B ∧ frontier B = S ∧
      IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧
      PolyhedralTucker (pathComponentIn (interior (carrier A)) x ∪ B) ∧
      PolyhedralTucker (pathComponentIn (interior (carrier A)) x ∪ Bᶜ) ∧
      ((B \ pathComponentIn (interior (carrier A)) x).Nonempty →
        let O := planeToSphere '' pathComponentIn (interior (carrier A)) x
        let D := planeToSphere '' B
        Finite (ZerothHomotopy ↥((O ∪ D)ᶜ)) ∧
        Finite (ZerothHomotopy ↥((O ∪ Dᶜ)ᶜ)) ∧
        Nat.card (ZerothHomotopy ↥((O ∪ D)ᶜ)) < Nat.card (ZerothHomotopy ↥(Oᶜ)) ∧
        Nat.card (ZerothHomotopy ↥((O ∪ Dᶜ)ᶜ)) < Nat.card (ZerothHomotopy ↥(Oᶜ))) := by
  let U := pathComponentIn (interior (carrier A)) x
  obtain ⟨B,hB,hFr,hIn,hOut,hPL⟩ := exists_actual_sphere_caps U S
    (GlobalFiniteComponents.global_open_component_isOpen A x)
    (isPathConnected_pathComponentIn hx) hS hSU
  have hFrU : frontier B ⊆ U := hFr.subset.trans hSU
  obtain ⟨hTIn,hTOut⟩ := actual_component_two_caps_test q A hA x hx B hB hFrU hIn hOut
  exact ⟨B,hB,hFr,hPL,hTIn,hTOut,
    fun hMiss => actual_component_two_caps_strict_rank q A hA x hx B hB hFrU hMiss⟩

end RauzyN4.AuxiliarySphereCaps
end
end SurgeryUnit6

section ExactOriginalConsumers
open Set Topology
open RauzyN4 GlobalPairEmbedding GlobalSafeRemainder
open TuckerCompactSurgery ExteriorCapping ActualCapRank
open R148ActualSphereCompactification
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (B : Set stablePlane) (hB : IsCompact B)
    (hFr : frontier B ⊆ pathComponentIn (interior (carrier A)) x)
    (hConn : IsPathConnected (pathComponentIn (interior (carrier A)) x ∪ B))
    (K : Set stablePlane) (hK : IsPolyhedron (stableChart '' K))
    (hKU : K ⊆ pathComponentIn (interior (carrier A)) x ∪ B)
    (b : ↥((pathComponentIn (interior (carrier A)) x ∪ B) \ K)) :
    Group.FG (FundamentalGroup ↥((pathComponentIn (interior (carrier A)) x ∪ B) \ K) b) :=
  actual_component_compact_cap_test q A hA x B hB hFr hConn K hK hKU b

example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A))
    (B : Set stablePlane) (hB : IsCompact B)
    (hFr : frontier B ⊆ pathComponentIn (interior (carrier A)) x)
    (hIn : IsPathConnected (pathComponentIn (interior (carrier A)) x ∪ B))
    (hOut : IsPathConnected (pathComponentIn (interior (carrier A)) x ∪ Bᶜ))
    (K : Set stablePlane) (hK : IsPolyhedron (stableChart '' K))
    (hKU : K ⊆ pathComponentIn (interior (carrier A)) x ∪ Bᶜ)
    (b : ↥((pathComponentIn (interior (carrier A)) x ∪ Bᶜ) \ K)) :
    Group.FG (FundamentalGroup ↥((pathComponentIn (interior (carrier A)) x ∪ Bᶜ) \ K) b) :=
  (actual_component_two_caps_test q A hA x hx B hB hFr hIn hOut).2 K hK hKU b

example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A))
    (B : Set stablePlane) (hB : IsCompact B)
    (hFr : frontier B ⊆ pathComponentIn (interior (carrier A)) x)
    (hMiss : (B \ pathComponentIn (interior (carrier A)) x).Nonempty) :
    Nat.card (ZerothHomotopy ↥((planeToSphere '' pathComponentIn (interior (carrier A)) x ∪
      (planeToSphere '' B)ᶜ)ᶜ)) <
    Nat.card (ZerothHomotopy ↥((planeToSphere '' pathComponentIn (interior (carrier A)) x)ᶜ)) :=
  (actual_component_two_caps_strict_rank q A hA x hx B hB hFr hMiss).2.2.2
end ExactOriginalConsumers


set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [`RauzyN4.TuckerCompactSurgery.outside_saturated,
    `RauzyN4.TuckerCompactSurgery.exterior_components_finite_of_shell,
    `RauzyN4.TuckerCompactSurgery.plCarrier_frontier_polyhedral,
    `RauzyN4.TuckerCompactSurgery.compact_enlargement_preserves_polyhedralTucker,
    `RauzyN4.TuckerCompactSurgery.union_cap_isOpen,
    `RauzyN4.TuckerCompactSurgery.compact_cap_preserves_polyhedralTucker,
    `RauzyN4.TuckerCompactSurgery.actual_component_compact_cap_test,
    `RauzyN4.ComplementRank.componentInclusion_injective,
    `RauzyN4.ComplementRank.saturated_component_rank_strict,
    `RauzyN4.ComplementRank.two_caps_strict_rank,
    `RauzyN4.FullSpacePolyhedralFG.polyhedral_complement_convex_cover,
    `RauzyN4.FullSpacePolyhedralFG.finite_convex_open_union,
    `RauzyN4.FullSpacePolyhedralFG.polyhedral_complement_finite,
    `RauzyN4.FullSpacePolyhedralFG.actual_polyhedral_complement_finite,
    `RauzyN4.ExteriorCapping.ordinary_test_components_finite,
    `RauzyN4.ExteriorCapping.separated_exterior_tail_test,
    `RauzyN4.ExteriorCapping.exterior_cap_preserves_polyhedralTucker,
    `RauzyN4.ExteriorCapping.actual_component_two_caps_test,
    `RauzyN4.ActualCapRank.sphere_cap_frontier_subset,
    `RauzyN4.ActualCapRank.actual_component_two_caps_strict_rank,
    `RauzyN4.AuxiliarySphereCaps.exists_actual_sphere_caps,
    `RauzyN4.AuxiliarySphereCaps.actual_auxiliary_sphere_caps_test_and_rank,
    `DifferentialGeometry.Topology.PiecewiseLinear.IsPLSphere.exists_isPLBall_complement_components]
  for target in targets do
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_SURGERY_AXIOM {target}: {ax}"
    logInfo m!"SURGERY_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"SURGERY_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let prefixes : List String := ["RauzyN4.TuckerCompactSurgery.","RauzyN4.ComplementRank.",
    "RauzyN4.FullSpacePolyhedralFG.","RauzyN4.ExteriorCapping.","RauzyN4.ActualCapRank.",
    "RauzyN4.AuxiliarySphereCaps."]
  let env ← getEnv
  let mut count : Nat := 0
  for (name,info) in Lean.SMap.foldStage2 (fun acc n i => (n,i)::acc)
      ([] : List (Name × ConstantInfo)) env.constants do
    if prefixes.any (fun p => p.isPrefixOf name.toString) then
      if info.isUnsafe || info.isPartial then throwError "UNSAFE_PARTIAL_SURGERY_MATH {name}"
      count := count + 1
  logInfo m!"SURGERY_PUBLIC_MATH_DECLARATIONS {count}"
  logInfo "SURGERY_PUBLIC_UNSAFE_PARTIAL_MATH 0"
