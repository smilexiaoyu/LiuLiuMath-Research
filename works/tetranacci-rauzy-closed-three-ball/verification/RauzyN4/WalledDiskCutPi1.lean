import RauzyN4.WalledDiskCutTopology
import RauzyN4.SimplyConnectedPrismCutPi1
import RauzyN4.LiteralCutPi1Transfer

/-!
Fundamental-group invariants of the same actual spanning-disk cut.
Both horizontal cuts are already the actual connected finite cuts
between distinct boundary components.  Their actual products and the
whole original inclusion supply HNN descent; interval fibers pay the
seam injections internally.  The conclusion uses literal inclusions
between the original finite cut carriers.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.WalledDiskCutPi1

open WalledSurfaceCobordism WalledDiskPrism WalledDiskPrismTopology
open WalledDiskCutTopology WalledDiskCutTopology.Data AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local instance : DecidableEq E3 := Classical.decEq _

private theorem map_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

private theorem homeomorph_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e.toHomotopyEquiv x (e x) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(X, Y)) rfl) at h
  have hm : FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(X, Y)) rfl =
      FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x := by
    apply MonoidHom.ext
    intro p
    simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [hm] at h

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}
  {P : WalledDiskPrism.Data Q}

structure Invariants (G : WalledDiskQuarterCut.Data P) : Prop where
  carrier_connected : IsConnected G.cut.remainder.space
  early_bijective : ∀ x : G.earlyCut.remainder.space,
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion G.early_subset) x)
  late_injective : ∀ x : G.lateCut.remainder.space,
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion G.late_subset) x)

/-- No group comparison or connectedness is an input.  All are
manufactured for the same actual geometric quarter cut. -/
theorem actual_invariants (G : WalledDiskQuarterCut.Data P) : Invariants G := by
  letI : Finite G.earlyCut.remainder.faces := G.earlyCut.finite_remainder.to_subtype
  letI : Finite G.lateCut.remainder.faces := G.lateCut.finite_remainder.to_subtype
  letI : Finite G.cut.remainder.faces := G.cut.finite_remainder.to_subtype
  letI : SimplyConnectedSpace unitInterval := SimplyConnectedPrismCutPi1.interval_simplyConnectedSpace
  let κ := squareHomeomorph Q
  let es := earlyProduct P
  let el := lateProduct P
  let et := normalProduct P
  let inc : C(D.early.space, D.carrier.space) := ContinuousMap.inclusion D.early_subset
  have hRconn := (WalledDiskCutTopology.Data.carrier_connected G)
  have hEpath := SimplicialComplex.isPathConnected_geometricSpace G.earlyCut.remainder G.earlyCut.connected
  have hLpath := SimplicialComplex.isPathConnected_geometricSpace G.lateCut.remainder G.lateCut.connected
  have hRpath := SimplicialComplex.isPathConnected_geometricSpace G.cut.remainder hRconn
  letI : PathConnectedSpace G.earlyCut.remainder.space := isPathConnected_iff_pathConnectedSpace.mp hEpath
  letI : PathConnectedSpace G.lateCut.remainder.space := isPathConnected_iff_pathConnectedSpace.mp hLpath
  letI : PathConnectedSpace G.cut.remainder.space := isPathConnected_iff_pathConnectedSpace.mp hRpath
  letI : PathConnectedSpace ↥((band es (1 / 4) (3 / 4))ᶜ) :=
    (WalledDiskCutTopology.Data.earlyRemainderHomeomorph G).surjective.pathConnectedSpace (WalledDiskCutTopology.Data.earlyRemainderHomeomorph G).continuous
  letI : PathConnectedSpace ↥((band el (1 / 4) (3 / 4))ᶜ) :=
    (WalledDiskCutTopology.Data.lateRemainderHomeomorph G).surjective.pathConnectedSpace (WalledDiskCutTopology.Data.lateRemainderHomeomorph G).continuous
  letI : PathConnectedSpace ↥((band et (1 / 4) (3 / 4))ᶜ) :=
    (WalledDiskCutTopology.Data.remainderHomeomorph G).surjective.pathConnectedSpace (WalledDiskCutTopology.Data.remainderHomeomorph G).continuous
  have hEcut : IsPathConnected (band es (1 / 4) (3 / 4))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hLcut : IsPathConnected (band el (1 / 4) (3 / 4))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hRcut : IsPathConnected (band et (1 / 4) (3 / 4))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have htrace := early_product_trace P (outer_early_trace P)
  have hcomm := early_product_commutes P
  have hraw := SimplyConnectedPrismCutPi1.cut_map_bijective κ 0 es et (0 : unitInterval) inc
    (early_complement_closed P) hEcut (early_complement_cover P (outer_early_trace P))
    (early_complement_ends P) (normal_complement_closed P) hRcut
    (normal_complement_cover P) (normal_complement_ends P) htrace hcomm (D.early_bijective _)
  let j := AnnularPrismFiberHomotopy.markedLevel κ (0 : unitInterval)
  let hm := AnnularPrismMapGeometry.mapsTo_cut es et inc j htrace hcomm (1 / 4) (3 / 4)
  have hliteral := LiteralCutPi1Transfer.actual_restriction_bijective inc
    G.earlyCut.remainder_subset G.cut.remainder_subset
    (WalledDiskCutTopology.Data.early_remainder_preimage G) (WalledDiskCutTopology.Data.remainder_preimage G) hm hraw
  have hearly : ∀ x : G.earlyCut.remainder.space,
      Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion G.early_subset) x) := by
    have he : LiteralCutPi1Transfer.actualRestriction inc G.earlyCut.remainder_subset
        (LiteralCutPi1Transfer.mapsTo_actual inc G.earlyCut.remainder_subset
          (WalledDiskCutTopology.Data.early_remainder_preimage G) (WalledDiskCutTopology.Data.remainder_preimage G) hm) =
        ContinuousMap.inclusion G.early_subset := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      rfl
    exact Eq.mp (congrArg (fun k : C(G.earlyCut.remainder.space, G.cut.remainder.space) =>
      ∀ x : G.earlyCut.remainder.space, Function.Bijective (FundamentalGroup.map k x)) he)
      hliteral
  have hLrel := SimplyConnectedPrismCutPi1.cut_inclusion_injective el (0 : unitInterval)
    (late_complement_closed P) hLcut (late_complement_cover P (outer_late_trace P))
    (late_complement_ends P)
  have hlateOld : ∀ x : G.lateCut.remainder.space,
      Function.Injective (FundamentalGroup.map
        (ContinuousMap.inclusion G.lateCut.remainder_subset) x) := by
    let er := (WalledDiskCutTopology.Data.lateRemainderHomeomorph G)
    let erC : C(G.lateCut.remainder.space, ↥((band el (1 / 4) (3 / 4))ᶜ)) := ⟨er, er.continuous⟩
    have he : (subsetToAmbient ((band el (1 / 4) (3 / 4))ᶜ)).comp erC =
        ContinuousMap.inclusion G.lateCut.remainder_subset := by
      apply ContinuousMap.ext
      intro x
      rfl
    intro x
    have h := (hLrel (er x)).comp (homeomorph_bijective er x).1
    change Function.Injective
      ((FundamentalGroup.map (subsetToAmbient ((band el (1 / 4) (3 / 4))ᶜ)) (erC x)).comp
        (FundamentalGroup.map erC x)) at h
    rw [map_comp] at h
    exact Eq.mp (congrArg (fun k : C(G.lateCut.remainder.space, D.late.space) =>
      Function.Injective (FundamentalGroup.map k x)) he) h
  have hlate : ∀ x : G.lateCut.remainder.space,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion G.late_subset) x) := by
    intro x a b hab
    let old : C(G.lateCut.remainder.space, D.late.space) :=
      ContinuousMap.inclusion G.lateCut.remainder_subset
    let oldN : C(D.late.space, D.carrier.space) := ContinuousMap.inclusion D.late_subset
    let newN : C(G.cut.remainder.space, D.carrier.space) := ContinuousMap.inclusion G.cut.remainder_subset
    let new : C(G.lateCut.remainder.space, G.cut.remainder.space) := ContinuousMap.inclusion G.late_subset
    have hcomp : Function.Injective (FundamentalGroup.map (oldN.comp old) x) := by
      rw [← map_comp]
      exact (D.late_injective (old x)).comp (hlateOld x)
    have he : oldN.comp old = newN.comp new := by
      apply ContinuousMap.ext
      intro y
      rfl
    have hnewcomp := Eq.mp (congrArg (fun k : C(G.lateCut.remainder.space, D.carrier.space) =>
      Function.Injective (FundamentalGroup.map k x)) he) hcomp
    rw [← map_comp] at hnewcomp
    exact hnewcomp (congrArg (FundamentalGroup.map newN (new x)) hab)
  exact ⟨hRconn, hearly, hlate⟩

end RauzyN4.WalledDiskCutPi1
