import RauzyN4.OriginalEndLayerRelations

/-! Exact kernels of the SAME original finite-layer source. All original
null relations are eventually visible in later literal layers. This does
not assert a uniformly finite normal generating set or injectivity. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalEndLayerKernel
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalLayerExhaustion OriginalLayerMaps OriginalEndLayerRelations
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
variable (m n:ℕ)(i:Index O)(b:layer O hO p hp m n i)

def branchMap : FundamentalGroup (layer O hO p hp m n i) b →*
    FundamentalGroup (closedEndBranch (core O hO p hp m) i)
      (layerToBranch (core O hO p hp m) (core O hO p hp n) i b) :=
  FundamentalGroup.map (layerToBranch (core O hO p hp m) (core O hO p hp n) i) b

def transitionMap (k:ℕ)(hnk:n≤k) :
    FundamentalGroup (layer O hO p hp m n i) b →*
      FundamentalGroup (layer O hO p hp m k i) (laterLayerInclusion O hO p hp m hnk i b) :=
  FundamentalGroup.map (laterLayerInclusion O hO p hp m hnk i) b

theorem actual_map_naturality (k:ℕ)(hnk:n≤k)
    (g:FundamentalGroup (layer O hO p hp m n i) b) :
    FundamentalGroup.map (layerToBranch (core O hO p hp m) (core O hO p hp k) i)
      (laterLayerInclusion O hO p hp m hnk i b) (transitionMap O hO p hp m n i b k hnk g)=
        branchMap O hO p hp m n i b g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk q=>rfl

theorem finite_kernel_batch
    (S:Set (FundamentalGroup (layer O hO p hp m n i) b))
    (hS:S.Finite)(hSK:S⊆(branchMap O hO p hp m n i b).ker) :
    ∃k:ℕ,∃hnk:n≤k,∀g∈S,transitionMap O hO p hp m n i b k hnk g=1 := by
  letI:Finite ↥S:=hS.to_subtype
  have hrep (g:↥S):∃q:Path b b,Path.Homotopic.Quotient.mk q=g.val:=
    Path.Homotopic.Quotient.mk_surjective g.val
  choose q hq using hrep
  have hnull (g:↥S) :
      ((q g).map (layerToBranch (core O hO p hp m) (core O hO p hp n) i).continuous).Homotopic
        ((Path.refl b).map (layerToBranch (core O hO p hp m) (core O hO p hp n) i).continuous) := by
    apply Path.Homotopic.Quotient.eq.mp
    have hh:branchMap O hO p hp m n i b (Path.Homotopic.Quotient.mk (q g))=1:=by
      rw [hq g];exact hSK g.property
    exact hh
  obtain ⟨k,hnk,hk⟩:=finite_relations_in_one_later_layer O hO p hp m n b q
    (fun _=>Path.refl b) hnull
  refine ⟨k,hnk,?_⟩
  intro g hg
  have hh:=Path.Homotopic.Quotient.eq.mpr (hk ⟨g,hg⟩)
  change transitionMap O hO p hp m n i b k hnk (Path.Homotopic.Quotient.mk (q ⟨g,hg⟩))=1 at hh
  rwa [hq ⟨g,hg⟩] at hh

theorem original_kernel_iff_eventually (g:FundamentalGroup (layer O hO p hp m n i) b) :
    g∈(branchMap O hO p hp m n i b).ker ↔
      ∃k:ℕ,∃hnk:n≤k,g∈(transitionMap O hO p hp m n i b k hnk).ker := by
  constructor
  · intro hg
    obtain ⟨k,hnk,hk⟩:=finite_kernel_batch O hO p hp m n i b {g} (finite_singleton g)
      (singleton_subset_iff.mpr hg)
    exact ⟨k,hnk,hk g (mem_singleton g)⟩
  · rintro ⟨k,hnk,hg⟩
    change branchMap O hO p hp m n i b g=1
    rw [←actual_map_naturality O hO p hp m n i b k hnk g,
      show transitionMap O hO p hp m n i b k hnk g=1 from hg,map_one]

theorem exact_fixed_source_kernel :
    (branchMap O hO p hp m n i b).ker=
      ⨆k:{k:ℕ // n≤k},(transitionMap O hO p hp m n i b k.val k.property).ker := by
  apply le_antisymm
  · intro g hg
    obtain ⟨k,hnk,hk⟩:=(original_kernel_iff_eventually O hO p hp m n i b g).mp hg
    exact (le_iSup (fun k:{k:ℕ // n≤k}=>
      (transitionMap O hO p hp m n i b k.val k.property).ker) ⟨k,hnk⟩) hk
  · apply iSup_le
    intro k g hg
    exact (original_kernel_iff_eventually O hO p hp m n i b g).mpr ⟨k.val,k.property,hg⟩

end RauzyN4.OriginalEndLayerKernel
