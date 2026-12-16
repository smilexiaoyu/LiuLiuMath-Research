import RauzyN4.OriginalPLBallCell
import RauzyN4.BrownCofinalCells

/-! Apply the produced cell-gluing theorem to every actual original
PL-ball exhaustion. All compact cofinality, charts and ambient identifications
are paid from the old original data; no compatible parametrization input. -/
noncomputable section
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBallUnion
open SphericalCoreDomains GeometricEngulfingGoal R148ActualSphereCompactification
open BrownLocalEngulfing OriginalBallExterior
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
abbrev E:=EuclideanSpace ℝ (Fin 3)

def cellOfHomeomorph {X:Type*}[TopologicalSpace X][T2Space X]
    (U:Set X)(hU:IsOpen U)(e:U≃ₜE):Cell (X:=X) (E:=E) where
  coord:=((hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding).toOpenPartialHomeomorph
    (Subtype.val ∘ e.symm)).symm
  full:=rfl

theorem cellOfHomeomorph_region {X:Type*}[TopologicalSpace X][T2Space X]
    (U:Set X)(hU:IsOpen U)(e:U≃ₜE):(cellOfHomeomorph U hU e).region=U:=by
  simp only [cellOfHomeomorph,Cell.region,OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,image_univ]
  rw [range_comp,e.symm.surjective.range_eq,image_univ,Subtype.range_val]

variable {O:Set SphereThree}{p:SphereThree}(e:OriginalBallExhaustion O p)

def region (n:ℕ):Set O:=(Subtype.val:O→SphereThree) ⁻¹' interior (chartMap p '' e.ball n)

theorem region_open (n:ℕ):IsOpen (region e n):=isOpen_interior.preimage continuous_subtype_val

theorem region_chart (n:ℕ):Nonempty (region e n≃ₜE):=by
  let P:Set E:=planeEuclideanHomeomorph '' e.ball n
  obtain ⟨f⟩:=OriginalPLBallCell.exists_interior_chart P (e.pl n)
  have him:chart p '' interior P=interior (chartMap p '' e.ball n):=
    (EmbeddedPLCoreCollar.image_interior (chart p) (chart_open p) P).trans
      (congrArg interior (chart_ball_image p (e.ball n)))
  let g:interior P≃ₜinterior (chartMap p '' e.ball n):=
    ((chart_open p).isEmbedding.homeomorphImage (interior P)).trans (Homeomorph.setCongr him)
  let a:region e n≃ₜinterior (chartMap p '' e.ball n):=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_val]
      exact interior_subset.trans (e.inside n))
  exact ⟨a.trans (g.symm.trans f)⟩

def cell (n:ℕ):Cell (X:=O) (E:=E):=
  cellOfHomeomorph (region e n) (region_open e n) (Classical.choice (region_chart e n))

theorem cell_region (n:ℕ):(cell e n).region=region e n:=
  cellOfHomeomorph_region _ _ _

include e in
theorem compact_cofinal_cells (K:Set O)(hK:IsCompact K):
    ∃c:Cell (X:=O) (E:=E),K⊆c.region:=by
  obtain ⟨n,hn⟩:=e.cofinal (Subtype.val '' K) (hK.image continuous_subtype_val)
    (by rintro x ⟨y,_,rfl⟩;exact y.property)
  refine ⟨cell e n,?_⟩
  rw [cell_region]
  intro x hx
  exact hn ⟨x,hx,rfl⟩

include e in
theorem original_homeomorph (hO:ControlledDomain O):Nonempty (O≃ₜE):=by
  let C:Set O:=(Subtype.val:O→SphereThree) ⁻¹' (chartMap p '' e.ball 0)
  have hC:IsCompact C:=Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((e.compact 0).image (chartMap p).continuous) (by rw [Subtype.range_val];exact e.inside 0)
  have hSC:(cell e 0).region⊆C:=by
    rw [cell_region]
    exact preimage_mono interior_subset
  letI:LocallyCompactSpace O:=hO.open_domain.locallyCompactSpace
  letI:LocallyCompactSpace (cell e 0).region:=(cell e 0).coord.open_source.locallyCompactSpace
  exact BrownCofinalCells.exists_homeomorph (cell e 0) C hC hSC
    (compact_cofinal_cells e) (CompactExhaustion.choice O) (CompactExhaustion.choice (cell e 0).region)

theorem original_frozen_homeomorph_goal:OriginalBallUnionGoal.FrozenOriginalBallUnionHomeomorph:=by
  intro O hO p _ e
  exact original_homeomorph e hO

end RauzyN4.OriginalBallUnion
