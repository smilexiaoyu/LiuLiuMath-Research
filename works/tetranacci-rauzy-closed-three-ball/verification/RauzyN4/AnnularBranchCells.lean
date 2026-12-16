import RauzyN4.ProjectedPLAnnulus

/-!
Actual source-sheet monodromy on a finite cyclic family of cells.
The source is an arbitrary compact carrier.  No singular disk adapter,
source simple connectivity, or preassigned seam permutation is used.
The final permutation is forced by connectedness of the actual
two-sheeted branch cover.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularBranchCells

local instance : DecidableEq (ℝ × ℝ) := fun a b => Classical.propDecidable (a = b)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open RauzyN4.ProjectedPLAnnulus

section ActualSections

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]
  [T2Space S] [T2Space E]

/-- The two local sections are actual inverses of the two compact
injective source sheets.  They retain their membership in those sheets.
This is a construction on the original branch preimage. -/
theorem exists_sections_of_actual_compact_sheets
    {P : Set S} {f : S → E} (hf : ContinuousOn f P) {Γ : Set E}
    (a₀ : ↥(P ∩ f ⁻¹' Γ)) {I : Type*}
    (A : I → Bool → Set S) (W : I → Set E)
    (hAc : ∀ i b, IsCompact (A i b)) (hAP : ∀ i b, A i b ⊆ P)
    (hAi : ∀ i b, InjOn f (A i b))
    (hAA : ∀ i, Disjoint (A i false) (A i true))
    (hpre : ∀ i, ∀ x ∈ P, f x ∈ W i → x ∈ A i false ∪ A i true)
    (hcore : ∀ i b, ∀ y ∈ Γ, y ∈ W i → y ∈ f '' (A i b ∩ (P ∩ f ⁻¹' Γ))) :
    ∃ s : I → Bool → Γ → ↥(P ∩ f ⁻¹' Γ),
      (∀ i b, ContinuousOn (s i b) {y : Γ | (y : E) ∈ W i}) ∧
      (∀ i b (y : Γ), (y : E) ∈ W i →
        (s i b y : S) ∈ A i b ∧ branchProjection f P Γ (s i b y) = y) ∧
      (∀ i (y : Γ), (y : E) ∈ W i → s i false y ≠ s i true y) ∧
      ∀ i (y : Γ), (y : E) ∈ W i →
        ∀ x : ↥(P ∩ f ⁻¹' Γ), branchProjection f P Γ x = y →
          x = s i false y ∨ x = s i true y := by
  letI : Nonempty S := ⟨a₀.val⟩
  have hsurj : ∀ i b (y : Γ), (y : E) ∈ W i → (y : E) ∈ f '' A i b := by
    intro i b y hy
    obtain ⟨x, hx, hxy⟩ := hcore i b y y.property hy
    exact ⟨x, hx.1, hxy⟩
  have hinvmem : ∀ i b (y : Γ), (y : E) ∈ W i →
      Function.invFunOn f (A i b) (y : E) ∈ P ∩ f ⁻¹' Γ := by
    intro i b y hy
    obtain ⟨x, hx, hxy⟩ := hcore i b y y.property hy
    have hinv : Function.invFunOn f (A i b) (y : E) = x := by
      rw [← hxy]
      exact (hAi i b).leftInvOn_invFunOn hx.1
    rw [hinv]
    exact hx.2
  let s : I → Bool → Γ → ↥(P ∩ f ⁻¹' Γ) :=
    fun i b y => if hy : (y : E) ∈ W i then
      ⟨Function.invFunOn f (A i b) (y : E), hinvmem i b y hy⟩ else a₀
  have hsval : ∀ i b (y : Γ), (y : E) ∈ W i →
      (s i b y : S) = Function.invFunOn f (A i b) (y : E) :=
    fun i b y hy => by simp only [s, dif_pos hy]
  have hsA : ∀ i b (y : Γ), (y : E) ∈ W i → (s i b y : S) ∈ A i b := by
    intro i b y hy
    rw [hsval i b y hy]
    exact Function.invFunOn_mem (hsurj i b y hy)
  have hsf : ∀ i b (y : Γ), (y : E) ∈ W i → f (s i b y : S) = y := by
    intro i b y hy
    rw [hsval i b y hy]
    exact Function.invFunOn_eq (hsurj i b y hy)
  refine ⟨s, ?_, fun i b y hy => ⟨hsA i b y hy, Subtype.ext (hsf i b y hy)⟩, ?_, ?_⟩
  · intro i b
    have hinvc : ContinuousOn (Function.invFunOn f (A i b)) (f '' A i b) :=
      continuousOn_invFunOn_of_isCompact_of_forall_eq (hAc i b) (hf.mono (hAP i b))
        (Subset.refl _) (fun x hx y hy hxy _ => hAi i b hx hy hxy)
    have hvalc : ContinuousOn (fun y : Γ => (s i b y : S))
        {y : Γ | (y : E) ∈ W i} :=
      (hinvc.comp continuous_subtype_val.continuousOn (fun y hy => hsurj i b y hy)).congr
        (fun y hy => hsval i b y hy)
    exact continuousOn_iff_continuous_domRestrict.mpr (hvalc.domRestrict.subtype_mk _)
  · intro i y hy heq
    exact disjoint_left.mp (hAA i) (hsA i false y hy)
      (congrArg Subtype.val heq ▸ hsA i true y hy)
  · intro i y hy x hxy
    have hfx : f (x : S) = (y : E) := congrArg Subtype.val hxy
    have hxW : f (x : S) ∈ W i := by rw [hfx]; exact hy
    rcases hpre i x x.property.1 hxW with hx | hx
    · exact Or.inl (Subtype.ext (hAi i false hx (hsA i false y hy)
        (hfx.trans (hsf i false y hy).symm)))
    · exact Or.inr (Subtype.ext (hAi i true hx (hsA i true y hy)
        (hfx.trans (hsf i true y hy).symm)))

/-- A connected actual two-cover forces sheet exchange after one trip
around the cyclic cells.  The adjacent and terminal common source
points are produced, rather than supplied as a monodromy assumption. -/
theorem exists_cyclic_actual_source_labels
    {P : Set S} (hP : IsCompact P) {f : S → E} (hf : ContinuousOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set E} (hΓ : Γ ⊆ doublePointSet f P) (hΓne : Γ.Nonempty)
    (hconn : ConnectedSpace ↥(P ∩ f ⁻¹' Γ))
    {m : ℕ} (H : ℕ → Set E) (A : ℕ → Bool → Set S)
    (hH : ∀ k ≤ m, IsClosed (H k)) (hcover : Γ ⊆ ⋃ k ≤ m, H k)
    (hAc : ∀ k b, IsCompact (A k b)) (hAP : ∀ k b, A k b ⊆ P)
    (hAi : ∀ k b, InjOn f (A k b))
    (hAA : ∀ k, Disjoint (A k false) (A k true))
    (hpre : ∀ k, ∀ x ∈ P, f x ∈ H k → x ∈ A k false ∪ A k true)
    (hcore : ∀ k b, ∀ y ∈ Γ, y ∈ H k → y ∈ f '' (A k b ∩ (P ∩ f ⁻¹' Γ)))
    (y : ℕ → E) (hy : ∀ k < m, y k ∈ Γ)
    (hadj : ∀ k < m, Γ ∩ (H k ∩ H (k + 1)) = {y k})
    {z : E} (hz : z ∈ Γ) (hseam : Γ ∩ (H 0 ∩ H m) = {z})
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (H j) (H k))
    (b₀ : Bool) :
    ∃ b : ℕ → Bool, b 0 = b₀ ∧
      (∀ k < m, ∀ u : Bool, ∃ a ∈ P ∩ f ⁻¹' Γ,
        a ∈ A k (Bool.xor u (b k)) ∧ a ∈ A (k + 1) (Bool.xor u (b (k + 1))) ∧
          f a = y k) ∧
      ∀ u : Bool, ∃ a ∈ P ∩ f ⁻¹' Γ,
        a ∈ A m (Bool.xor u (b m)) ∧ a ∈ A 0 (Bool.xor (!u) (b 0)) ∧ f a = z := by
  letI : ConnectedSpace ↥(P ∩ f ⁻¹' Γ) := hconn
  letI : Nonempty Γ := hΓne.to_subtype
  have hp : IsCoveringMap (branchProjection f P Γ) :=
    isCoveringMap_branchProjection hP hf hloc hcard hΓ
  have htwo : ∀ w : Γ, ((branchProjection f P Γ) ⁻¹' {w}).encard = 2 :=
    encard_fiber_branchProjection hcard hΓ
  have hnosec : ¬∃ s : C(Γ, ↥(P ∩ f ⁻¹' Γ)), Function.RightInverse s (branchProjection f P Γ) :=
    Covering.not_exists_continuous_section_of_fiber_card_two hp htwo
  let z' : Γ := ⟨z, hz⟩
  obtain ⟨a₀, -, -, -⟩ := encard_eq_two.mp (htwo z')
  obtain ⟨s, hsc, hss, hsne, hsfib⟩ := exists_sections_of_actual_compact_sheets
    hf a₀ A H hAc hAP hAi hAA hpre hcore
  let q : ℕ → Γ := fun k => if hk : k < m then ⟨y k, hy k hk⟩ else z'
  have hqval : ∀ k < m, (q k : E) = y k := fun k hk => by simp only [q, dif_pos hk]
  let C : ℕ → Set Γ := fun k => {w : Γ | (w : E) ∈ H k}
  have hCcover : ⋃ k ≤ m, C k = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨k, hk, hw⟩ := mem_iUnion₂.mp (hcover w.property)
    exact mem_iUnion₂.mpr ⟨k, hk, hw⟩
  have hqmem : ∀ k < m, q k ∈ C k ∩ C (k + 1) := by
    intro k hk
    have h := (hadj k hk).symm.subset (mem_singleton (y k))
    change (q k : E) ∈ H k ∩ H (k + 1)
    rw [hqval k hk]
    exact h.2
  have hCadj : ∀ k < m, C k ∩ C (k + 1) ⊆ {q k} := by
    intro k hk w hw
    apply Subtype.ext
    exact ((hadj k hk).subset ⟨w.property, hw⟩).trans (hqval k hk).symm
  have hzC : z' ∈ C 0 ∩ C m := (hseam.symm.subset (mem_singleton z)).2
  have hCseam : C 0 ∩ C m ⊆ {z'} := by
    intro w hw
    exact Subtype.ext (hseam.subset ⟨w.property, hw⟩)
  have hCfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (C j) (C k) :=
    fun j k hjk hk hjm => disjoint_left.mpr fun w hwj hwk =>
      disjoint_left.mp (hfar j k hjk hk hjm) hwj hwk
  obtain ⟨b, hb0, hb, hbc⟩ := Covering.exists_cyclic_two_section_labels hnosec C s
    (fun k hk => (hH k hk).preimage continuous_subtype_val) hCcover
    (fun k _ u => hsc k u) (fun k _ u w hw => (hss k u w hw).2)
    (fun k _ w hw => hsne k w hw) (fun k _ w hw => hsfib k w hw)
    q hqmem hCadj hCfar hzC hCseam b₀
  refine ⟨b, hb0, ?_, ?_⟩
  · intro k hk u
    let a := s k (Bool.xor u (b k)) (q k)
    have hae := hb k hk u (hqmem k hk)
    refine ⟨a, a.property, (hss k _ _ (hqmem k hk).1).1, ?_, ?_⟩
    · rw [show a = s (k + 1) (Bool.xor u (b (k + 1))) (q k) from hae]
      exact (hss (k + 1) _ _ (hqmem k hk).2).1
    · exact (congrArg Subtype.val (hss k _ _ (hqmem k hk).1).2).trans (hqval k hk)
  · intro u
    let a := s m (Bool.xor u (b m)) z'
    refine ⟨a, a.property, (hss m _ _ hzC.2).1, ?_, ?_⟩
    · rw [show a = s 0 (Bool.xor (!u) (b 0)) z' from hbc u]
      exact (hss 0 _ _ hzC.1).1
    · exact congrArg Subtype.val (hss m _ _ hzC.2).2

end ActualSections

section SourceSides

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]
  [T2Space S] [T2Space E]

/-- On a connected cap trace, the same source point and the same
source side identify the actual trace.  The side is any fixed subset
of the source, so this applies to either half of the actual bicollar. -/
theorem actual_source_quarter_cap_eq
    {P : Set S} {f : S → E} (hf : ContinuousOn f P)
    {A B : Bool → Set S} {K : Set E} {side : Set S}
    (hAc : ∀ b, IsCompact (A b)) (hBc : ∀ b, IsCompact (B b))
    (hAP : ∀ b, A b ⊆ P) (hBP : ∀ b, B b ⊆ P)
    (hAi : ∀ b, InjOn f (A b)) (hBi : ∀ b, InjOn f (B b))
    (hAA : Disjoint (A false) (A true)) (hBB : Disjoint (B false) (B true))
    (hpreA : ∀ x ∈ P, f x ∈ K → x ∈ A false ∪ A true)
    (hpreB : ∀ x ∈ P, f x ∈ K → x ∈ B false ∪ B true)
    (b d : Bool)
    (hconnA : IsPreconnected (K ∩ f '' (A b ∩ side)))
    (hconnB : IsPreconnected (K ∩ f '' (B d ∩ side)))
    {a : S} (ha : a ∈ side) (haA : a ∈ A b) (haB : a ∈ B d) (hfa : f a ∈ K) :
    K ∩ f '' (A b ∩ side) = K ∩ f '' (B d ∩ side) := by
  have hAB : Disjoint (A b) (A (!b)) := by cases b <;> first | exact hAA | exact hAA.symm
  have hBD : Disjoint (B d) (B (!d)) := by cases d <;> first | exact hBB | exact hBB.symm
  have hcoverA : ∀ x ∈ A b, f x ∈ K → x ∈ B d ∪ B (!d) := by
    intro x hx hfx
    have h := hpreB x (hAP b hx) hfx
    cases d
    · exact h
    · exact h.symm
  have hcoverB : ∀ x ∈ B d, f x ∈ K → x ∈ A b ∪ A (!b) := by
    intro x hx hfx
    have h := hpreA x (hBP d hx) hfx
    cases b
    · exact h
    · exact h.symm
  exact Covering.inter_image_source_side_eq_of_preconnected (hAc b) (hBc d)
    (hf.mono (hAP b)) (hf.mono (hBP d)) (hAi b) (hBi d)
    (hAc b).isClosed (hAc (!b)).isClosed (hBc d).isClosed (hBc (!d)).isClosed
    hAB hBD hcoverA hcoverB hconnA hconnB haA haB ha hfa

end SourceSides

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual marked cylinder with a sheet-flip seam contradicts
ambient orientability.  The transverse square and its circle
parameterization are constructed internally. -/
theorem not_flip_cylinder_in_orientable_manifold
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hor : IsOrientable 3 N)
    {φ : (ℝ × ℝ) × ℝ → E} (hφ : IsCylindricalDiagram φ spliceSquare N.space)
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (hseam : ∀ x ∈ spliceSquare, φ (x, 0) = φ (u x, 1))
    (hflip : ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf (fourSpokeFlipPerm i)) : False := by
  obtain ⟨Pc, hPcfin, hPc⟩ := isHPolytope_spliceSquare.isPolyhedron.exists_simplicialComplex
  letI : Finite Pc.faces := hPcfin.to_subtype
  have hPcball : IsPLBall 2 Pc.space := hPc.symm ▸ isPLBall_spliceSquare
  obtain ⟨g, v, hgc, hgb, h01, h12, h23, h30, hgv⟩ := exists_spliceSquare_cyclic
  have hconf : IsSheetExchange u g (v 0) (v 1) (v 2) (v 3) := by
    refine ⟨h01, h12, h23, h30, Or.inl ?_, Or.inl ?_, Or.inr ?_, Or.inr ?_, ?_, ?_⟩
    · rw [← hgv 0, hflip, fourSpokeFlipPerm_zero, hgv 1]
    · rw [← hgv 1, hflip, fourSpokeFlipPerm_one, hgv 0]
    · rw [← hgv 2, hflip, fourSpokeFlipPerm_two, hgv 3]
    · rw [← hgv 3, hflip, fourSpokeFlipPerm_three, hgv 2]
    · rw [← hgv 0, ← hgv 2, hflip, hflip, fourSpokeFlipPerm_zero, fourSpokeFlipPerm_two]
      exact fun heq => (by decide : (1 : Fin 4) ≠ 3) (fourSpokeModelLeaf_injective heq)
    · rw [← hgv 1, ← hgv 3, hflip, hflip, fourSpokeFlipPerm_one, fourSpokeFlipPerm_three]
      exact fun heq => (by decide : (0 : Fin 4) ≠ 2) (fourSpokeModelLeaf_injective heq)
  have hsq : u (u (g ((v 0 : ℝ) : loopCircle))) = g ((v 0 : ℝ) : loopCircle) := by
    rw [← hgv 0, hflip, hflip, fourSpokeFlipPerm_flip]
  have hgbPc : BijOn g univ (boundaryComplex 2 Pc).space := by
    convert hgb using 2
    convert boundaryComplex_space_of_space_eq_spliceSquare Pc hPc using 3 <;>
      exact Subsingleton.elim _ _
  exact IsCylindricalDiagram.not_closedBranchCase1 Pc N hPcball hN hor
    (hPc.symm ▸ hφ) (hPc.symm ▸ hu) (hPc.symm ▸ hseam) hgc hgbPc hconf hsq

end Orientation

end RauzyN4.AnnularBranchCells
