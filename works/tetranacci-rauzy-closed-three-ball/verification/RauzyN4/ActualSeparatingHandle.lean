import RauzyN4.ActualSeparatingHandleCover
import DifferentialGeometry.Topology.VanKampen.ConnectorFreeProductCover

/-! Source-preserving free-product reconstruction for an actual separating
one-handle. Connectors are paths inside the two constructed open windows.
The final target basepoint is the original arbitrary left-component point;
the left factor map is its literal inclusion, and the right factor map is
its literal inclusion with the two recorded basepoint transports. -/

noncomputable section
open Set Topology CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.SeparatingHandle
open ExteriorHandlePi1 SeparatingHandleCover
set_option autoImplicit false
set_option Elab.async false

universe u
variable {Y : Type u} [TopologicalSpace Y]
variable {L R B N U : Set Y}

set_option backward.isDefEq.respectTransparency false in
/-- The paths are constructed in the actual two windows. In particular this
does not assert generation for arbitrary cross-component paths in N. -/
theorem exists_source_preserving_freeProduct_of_actual_cover
    (c : ActualSeparatingCover L R N) (hLN : L ⊆ N) (hRN : R ⊆ N)
    [PathConnectedSpace L] [PathConnectedSpace R] (l₀ : L) (r₀ : R) :
    ∃ (x₀ : N)
      (αL : Path x₀ ((ContinuousMap.inclusion hLN) l₀))
      (αR : Path x₀ ((ContinuousMap.inclusion hRN) r₀)),
      Set.range αL ⊆ c.leftWindow ∧ Set.range αR ⊆ c.rightWindow ∧
      ∃ Φ : fundamentalGroupSourceFreeProduct l₀ r₀ ≃*
        FundamentalGroup N ((ContinuousMap.inclusion hLN) l₀),
        Φ.toMonoidHom.comp
            (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := false)) =
          FundamentalGroup.map (ContinuousMap.inclusion hLN) l₀ ∧
        Φ.toMonoidHom.comp
            (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := true)) =
          (fundamentalGroupChangeBasepoint αL).symm.toMonoidHom.comp
            ((fundamentalGroupChangeBasepoint αR).toMonoidHom.comp
              (FundamentalGroup.map (ContinuousMap.inclusion hRN) r₀)) := by
  classical
  let jL : C(c.leftWindow, N) := subsetToAmbient c.leftWindow
  let jR : C(c.rightWindow, N) := subsetToAmbient c.rightWindow
  let iL : C(L, N) := jL.comp c.leftEquiv.toFun
  let iR : C(R, N) := jR.comp c.rightEquiv.toFun
  have hiL : iL = ContinuousMap.inclusion hLN := by
    ext x
    exact c.leftPoint x
  have hiR : iR = ContinuousMap.inclusion hRN := by
    ext x
    exact c.rightPoint x
  rw [← hiL, ← hiR]
  letI : PathConnectedSpace c.leftWindow := pathConnectedSpace_of_homotopyEquiv c.leftEquiv
  letI : PathConnectedSpace c.rightWindow := pathConnectedSpace_of_homotopyEquiv c.rightEquiv
  letI : ContractibleSpace (↑(c.leftWindow ∩ c.rightWindow)) := c.contractibleOverlap
  letI : SimplyConnectedSpace (↑(c.leftWindow ∩ c.rightWindow)) :=
    SimplyConnectedSpace.ofContractible _
  let z : ↑(c.leftWindow ∩ c.rightWindow) := Classical.choice inferInstance
  let x₀ : N := z.val
  have hx₀ : x₀ ∈ c.leftWindow ∩ c.rightWindow := z.property
  let βL : Path (leftBasepoint c.leftWindow x₀ hx₀.1) (c.leftEquiv l₀) :=
    PathConnectedSpace.somePath _ _
  let βR : Path (rightBasepoint c.rightWindow x₀ hx₀.2) (c.rightEquiv r₀) :=
    PathConnectedSpace.somePath _ _
  let αL : Path x₀ (iL l₀) := βL.map jL.continuous
  let αR : Path x₀ (iR r₀) := βR.map jR.continuous
  let Ψ : fundamentalGroupSourceFreeProduct l₀ r₀ ≃* FundamentalGroup N x₀ :=
    fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
      c.leftWindow c.rightWindow c.leftOpen c.rightOpen c.cover
      x₀ hx₀ l₀ r₀ c.leftEquiv βL c.rightEquiv βR
  have hleft (g : FundamentalGroup L l₀) :
      Ψ (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := false) g) =
        fundamentalGroupChangeBasepoint αL (FundamentalGroup.map iL l₀ g) := by
    have h := DFunLike.congr_fun
      (fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_left
        c.leftWindow c.rightWindow c.leftOpen c.rightOpen c.cover
        x₀ hx₀ l₀ r₀ c.leftEquiv βL c.rightEquiv βR) g
    have hmap : (fundamentalGroupLeftToAmbient c.leftWindow x₀ hx₀.1).hom =
        FundamentalGroup.map jL (leftBasepoint c.leftWindow x₀ hx₀.1) := by
      ext a
      exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map jL
        (leftBasepoint c.leftWindow x₀ hx₀.1) x₀
        (leftBasepoint_toAmbient c.leftWindow x₀ hx₀.1) a)
    have hsource (a : FundamentalGroup L l₀) :
        FundamentalGroup.mapOfEq c.leftEquiv.toFun rfl a =
          FundamentalGroup.map c.leftEquiv.toFun l₀ a :=
      eq_of_heq (fundamentalGroup_mapOfEq_heq_map c.leftEquiv.toFun l₀ _ rfl a)
    have h' : Ψ (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor l₀ r₀) (i := false) g) =
        FundamentalGroup.map jL (leftBasepoint c.leftWindow x₀ hx₀.1)
          (fundamentalGroupChangeBasepoint βL
            (FundamentalGroup.map c.leftEquiv.toFun l₀ g)) := by
      simp only [Ψ, hmap, MonoidHom.comp_apply, MonoidHom.coe_coe,
        MulEquiv.coe_toMonoidHom, hsource] at h
      exact h
    rw [h']
    rw [← fundamentalGroupChangeBasepoint_map jL βL]
    apply congrArg (fundamentalGroupChangeBasepoint αL)
    exact Path.Homotopic.Quotient.map_comp.symm
  have hright (g : FundamentalGroup R r₀) :
      Ψ (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := true) g) =
        fundamentalGroupChangeBasepoint αR (FundamentalGroup.map iR r₀ g) := by
    have h := DFunLike.congr_fun
      (fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_right
        c.leftWindow c.rightWindow c.leftOpen c.rightOpen c.cover
        x₀ hx₀ l₀ r₀ c.leftEquiv βL c.rightEquiv βR) g
    have hmap : (fundamentalGroupRightToAmbient c.rightWindow x₀ hx₀.2).hom =
        FundamentalGroup.map jR (rightBasepoint c.rightWindow x₀ hx₀.2) := by
      ext a
      exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map jR
        (rightBasepoint c.rightWindow x₀ hx₀.2) x₀
        (rightBasepoint_toAmbient c.rightWindow x₀ hx₀.2) a)
    have hsource (a : FundamentalGroup R r₀) :
        FundamentalGroup.mapOfEq c.rightEquiv.toFun rfl a =
          FundamentalGroup.map c.rightEquiv.toFun r₀ a :=
      eq_of_heq (fundamentalGroup_mapOfEq_heq_map c.rightEquiv.toFun r₀ _ rfl a)
    have h' : Ψ (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor l₀ r₀) (i := true) g) =
        FundamentalGroup.map jR (rightBasepoint c.rightWindow x₀ hx₀.2)
          (fundamentalGroupChangeBasepoint βR
            (FundamentalGroup.map c.rightEquiv.toFun r₀ g)) := by
      simp only [Ψ, hmap, MonoidHom.comp_apply, MonoidHom.coe_coe,
        MulEquiv.coe_toMonoidHom, hsource] at h
      exact h
    rw [h']
    rw [← fundamentalGroupChangeBasepoint_map jR βR]
    apply congrArg (fundamentalGroupChangeBasepoint αR)
    exact Path.Homotopic.Quotient.map_comp.symm
  let Φ := Ψ.trans (fundamentalGroupChangeBasepoint αL).symm
  refine ⟨x₀, αL, αR, ?_, ?_, Φ, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (βL t).property
  · rintro _ ⟨t, rfl⟩
    exact (βR t).property
  · ext g
    change (fundamentalGroupChangeBasepoint αL).symm (Ψ (Monoid.CoprodI.of g)) = _
    rw [hleft]
    exact (fundamentalGroupChangeBasepoint αL).symm_apply_apply _
  · ext g
    change (fundamentalGroupChangeBasepoint αL).symm (Ψ (Monoid.CoprodI.of g)) = _
    rw [hright]
    rfl

/-- Complete actual separating-handle reconstruction: open covers, overlap
contractibility, and forward inclusion equivalences are proved internally. -/
theorem exists_source_preserving_freeProduct_of_actual_separating_handle [T2Space Y]
    (e : HandlePrism ≃ₜ B) (hLclosed : IsClosed L) (hRclosed : IsClosed R)
    (hBclosed : IsClosed B) (hdis : Disjoint L R)
    (hcover : (L ∪ R) ∪ B = N)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1)
    [PathConnectedSpace L] [PathConnectedSpace R]
    (l₀ : L) (r₀ : R) :
    ∃ (hLN : L ⊆ N) (hRN : R ⊆ N) (x₀ : N)
      (αL : Path x₀ ((ContinuousMap.inclusion hLN) l₀))
      (αR : Path x₀ ((ContinuousMap.inclusion hRN) r₀)),
      Set.range αL ⊆ window N (InitialPrismRetraction.initialPrismExtension L e (2/3)) ∧
      Set.range αR ⊆ window N (InitialPrismRetraction.initialPrismExtension R
        (reversedPrism e) (2/3)) ∧
      ∃ Φ : fundamentalGroupSourceFreeProduct l₀ r₀ ≃*
        FundamentalGroup N ((ContinuousMap.inclusion hLN) l₀),
        Φ.toMonoidHom.comp
            (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := false)) =
          FundamentalGroup.map (ContinuousMap.inclusion hLN) l₀ ∧
        Φ.toMonoidHom.comp
            (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := true)) =
          (fundamentalGroupChangeBasepoint αL).symm.toMonoidHom.comp
            ((fundamentalGroupChangeBasepoint αR).toMonoidHom.comp
              (FundamentalGroup.map (ContinuousMap.inclusion hRN) r₀)) := by
  have hLN : L ⊆ N := (subset_union_left.trans subset_union_left).trans hcover.subset
  have hRN : R ⊆ N := (subset_union_right.trans subset_union_left).trans hcover.subset
  let c := actualSeparatingCover e hLclosed hRclosed hBclosed hdis hcover hL hR
  obtain ⟨x₀, αL, αR, hαL, hαR, Φ, hΦL, hΦR⟩ :=
    exists_source_preserving_freeProduct_of_actual_cover c hLN hRN l₀ r₀
  exact ⟨hLN, hRN, x₀, αL, αR, hαL, hαR, Φ, hΦL, hΦR⟩

theorem actual_component_inclusion_comp (hLN : L ⊆ N) (hNU : N ⊆ U) (b : L) :
    (FundamentalGroup.map (ContinuousMap.inclusion hNU)
      ((ContinuousMap.inclusion hLN) b)).comp
        (FundamentalGroup.map (ContinuousMap.inclusion hLN) b) =
      FundamentalGroup.map (ContinuousMap.inclusion (hLN.trans hNU)) b := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- Two recorded window connectors give their actual concatenated connector.
The equality is a groupoid identity, without choosing a new group isomorphism. -/
theorem fundamentalGroupChangeBasepoint_pair
    {x₀ xL xR : Y} (αL : Path x₀ xL) (αR : Path x₀ xR)
    (g : FundamentalGroup Y xR) :
    (fundamentalGroupChangeBasepoint αL).symm
        (fundamentalGroupChangeBasepoint αR g) =
      fundamentalGroupChangeBasepoint (αL.symm.trans αR) g := by
  let a : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk xL :=
    Path.Homotopic.Quotient.mk αL
  let b : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk xR :=
    Path.Homotopic.Quotient.mk αR
  change (Groupoid.inv a ≫ ((b ≫ g) ≫ Groupoid.inv b)) ≫ a =
    ((Groupoid.inv a ≫ b) ≫ g) ≫ Groupoid.inv (Groupoid.inv a ≫ b)
  simp [Category.assoc]

/-- A single genuine connector, built from the two window paths, gives the
exact original factor maps of the separating free-product reconstruction. -/
theorem exists_freeProduct_with_actual_connector [T2Space Y]
    (e : HandlePrism ≃ₜ B) (hLclosed : IsClosed L) (hRclosed : IsClosed R)
    (hBclosed : IsClosed B) (hdis : Disjoint L R)
    (hcover : (L ∪ R) ∪ B = N)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1)
    [PathConnectedSpace L] [PathConnectedSpace R]
    (l₀ : L) (r₀ : R) :
    ∃ (hLN : L ⊆ N) (hRN : R ⊆ N)
      (q : Path ((ContinuousMap.inclusion hLN) l₀) ((ContinuousMap.inclusion hRN) r₀)),
      ∃ Φ : fundamentalGroupSourceFreeProduct l₀ r₀ ≃*
        FundamentalGroup N ((ContinuousMap.inclusion hLN) l₀),
        Φ.toMonoidHom.comp
            (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := false)) =
          FundamentalGroup.map (ContinuousMap.inclusion hLN) l₀ ∧
        Φ.toMonoidHom.comp
            (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor l₀ r₀) (i := true)) =
          (fundamentalGroupChangeBasepoint q).toMonoidHom.comp
            (FundamentalGroup.map (ContinuousMap.inclusion hRN) r₀) := by
  obtain ⟨hLN, hRN, x₀, αL, αR, _, _, Φ, hΦL, hΦR⟩ :=
    exists_source_preserving_freeProduct_of_actual_separating_handle
      e hLclosed hRclosed hBclosed hdis hcover hL hR l₀ r₀
  refine ⟨hLN, hRN, αL.symm.trans αR, Φ, hΦL, ?_⟩
  rw [hΦR]
  ext g
  exact fundamentalGroupChangeBasepoint_pair αL αR _

end RauzyN4.SeparatingHandle
