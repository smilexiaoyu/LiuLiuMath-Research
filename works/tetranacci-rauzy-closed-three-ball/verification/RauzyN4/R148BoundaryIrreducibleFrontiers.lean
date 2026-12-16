import RauzyN4.R148CompactConnectedHull
import RauzyN4.R148MinimalSeparatorFrontiers
import RauzyN4.R148BoundarySingleLoopDomains
import RauzyN4.OriginalBoundaryHomotopySphere
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/-! Unconditional irreducible common frontiers in every actual boundary
neighborhood. The exterior compact hull keeps ALL of the prescribed exterior
on the same side. Minimality is geometric, using all actual continuous paths.
There is no Jordan-curve, two-component-complement, or planar-chart claim. -/
noncomputable section
open Set Topology Filter
namespace RauzyN4.R148BoundaryIrreducibleFrontiers
open DifferentialGeometry.Topology R148CompactMinimalSeparator
open R148BoundarySingleLoopDomains R148BoundaryOpenPunctureH0
open R148ActualBoundaryLocalLower
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- This uses the accepted ACTUAL homotopy equivalence, not H1=0. -/
theorem actualBoundary_simplyConnectedSpace : SimplyConnectedSpace BoundarySpace :=
  BoundaryHomotopySphere.boundarySphereHomotopyEquiv.simplyConnectedSpace

local instance : CompactSpace BoundarySpace := boundarySpace_compactSpace
local instance : LocallyPathConnectedSpace BoundarySpace := boundarySpace_locallyPathConnectedSpace
local instance : SimplyConnectedSpace BoundarySpace := actualBoundary_simplyConnectedSpace

/-- A compact connected outer carrier contains the whole prescribed exterior
and still misses the specified original point. -/
theorem exists_outer_carrier (p : BoundarySpace) (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ Q : Set BoundarySpace, IsCompact Q ∧ IsConnected Q ∧ Oᶜ ⊆ Q ∧ p ∉ Q := by
  obtain ⟨N,hNO,hN,hpN⟩ := mem_nhds_iff.mp hO
  obtain ⟨q,hq⟩ := (actualBoundaryPuncture_isConnected p).nonempty
  have hNP : Nᶜ ⊆ ({p}ᶜ : Set BoundarySpace) := by
    intro x hx he
    change x = p at he
    exact hx (he ▸ hpN)
  obtain ⟨Q,hQ,hQc,hNQ,_,hQP⟩ := R148CompactConnectedHull.exists_connected_hull
    isClosed_singleton.isOpen_compl (actualBoundaryPuncture_isPathConnected p)
    hN.isClosed_compl.isCompact hNP hq
  refine ⟨Q,hQ,hQc,(compl_subset_compl.mpr hNO).trans hNQ,?_⟩
  intro hpQ
  exact hQP hpQ (mem_singleton p)

structure FrontierData (p : BoundarySpace) (O : Set BoundarySpace) where
  outerCarrier : Set BoundarySpace
  outer_compact : IsCompact outerCarrier
  outer_connected : IsConnected outerCarrier
  contains_exterior : Oᶜ ⊆ outerCarrier
  center_avoids_outer : p ∉ outerCarrier
  anchor : BoundarySpace
  anchor_mem : anchor ∈ outerCarrier
  basepoint : BoundarySpace
  loop : Path basepoint basepoint
  loop_in : range loop ⊆ O \ {p}
  separator : Set BoundarySpace
  separator_in_loop : separator ⊆ range loop
  minimal : MinimalSeparator separator p outerCarrier
  disjoint_outer : Disjoint separator outerCarrier

/-- All geometric data are constructed from AQ and compactness, not assumed. -/
theorem frontierData_nonempty (p : BoundarySpace) (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    Nonempty (FrontierData p O) := by
  obtain ⟨Q,hQ,hQc,hOQ,hpQ⟩ := exists_outer_carrier p O hO
  have hhole : O ∩ Qᶜ ∈ 𝓝 p := inter_mem hO (hQ.isClosed.isOpen_compl.mem_nhds hpQ)
  obtain ⟨a,γ,_,hγ,hγk,_,_,_,_,_,_,_,_,hblock⟩ :=
    exists_small_single_loop_enclosed_domain p (O ∩ Qᶜ) hhole
  have hb : Blocks (range γ) p Q := by
    intro q hq β
    exact hblock q (fun h => h.2 hq) β
  obtain ⟨F,hFγ,hF⟩ := exists_minimal_separator hγk hb
  obtain ⟨q,hq⟩ := hQc.nonempty
  refine ⟨⟨Q,hQ,hQc,hOQ,hpQ,q,hq,a,γ,?_,F,hFγ,hF,?_⟩⟩
  · exact fun x hx => ⟨(hγ hx).1.1,(hγ hx).2⟩
  · exact disjoint_left.mpr (fun x hx hq => (hγ (hFγ hx)).1.2 hq)

namespace FrontierData
variable {p : BoundarySpace} {O : Set BoundarySpace} (D : FrontierData p O)

def inside : Set BoundarySpace := connectedComponentIn D.separatorᶜ p
def outside : Set BoundarySpace := connectedComponentIn D.separatorᶜ D.anchor

theorem separator_in : D.separator ⊆ O \ {p} := D.separator_in_loop.trans D.loop_in

theorem center_avoids_separator : p ∉ D.separator := by
  intro hp
  exact (D.separator_in hp).2 (mem_singleton p)

theorem anchor_avoids_separator : D.anchor ∉ D.separator :=
  fun h => disjoint_left.mp D.disjoint_outer h D.anchor_mem

theorem inside_open : IsOpen D.inside := D.minimal.compact.isClosed.isOpen_compl.connectedComponentIn

theorem outside_open : IsOpen D.outside := D.minimal.compact.isClosed.isOpen_compl.connectedComponentIn

theorem center_inside : p ∈ D.inside := mem_connectedComponentIn D.center_avoids_separator

theorem inside_pathConnected : IsPathConnected D.inside :=
  D.inside_open.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr D.center_avoids_separator)

theorem outside_pathConnected : IsPathConnected D.outside :=
  D.outside_open.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr D.anchor_avoids_separator)

theorem outer_in_outside : D.outerCarrier ⊆ D.outside :=
  R148MinimalSeparatorFrontiers.MinimalSeparator.outer_subset_component
    D.disjoint_outer D.outer_connected.isPreconnected D.anchor_mem

theorem exterior_in_outside : Oᶜ ⊆ D.outside := D.contains_exterior.trans D.outer_in_outside

theorem inside_closure_subset : closure D.inside ⊆ O :=
  R148MinimalSeparatorFrontiers.MinimalSeparator.inner_closure_subset
    D.minimal D.center_avoids_separator D.disjoint_outer D.contains_exterior

theorem inside_frontier : frontier D.inside = D.separator :=
  R148MinimalSeparatorFrontiers.MinimalSeparator.inner_frontier
    D.minimal D.center_avoids_separator D.disjoint_outer

theorem outside_frontier : frontier D.outside = D.separator :=
  R148MinimalSeparatorFrontiers.MinimalSeparator.outer_frontier
    D.minimal D.center_avoids_separator D.disjoint_outer D.outer_connected.isPreconnected D.anchor_mem

theorem separator_connected : IsConnected D.separator :=
  R148MinimalSeparatorFrontiers.MinimalSeparator.isConnected
    D.minimal D.center_avoids_separator D.disjoint_outer D.outer_connected

theorem sides_disjoint : Disjoint D.inside D.outside := by
  apply disjoint_left.mpr
  intro x hx hy
  have he : D.inside = D.outside :=
    (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm
  have hanchor : D.anchor ∈ D.inside := he.symm ▸ mem_connectedComponentIn D.anchor_avoids_separator
  exact (D.minimal.blocks.separates D.minimal.compact.isClosed D.center_avoids_separator
    D.disjoint_outer).not_mem_connectedComponentIn (mem_singleton p) D.anchor_mem hanchor

/-- Finite-point avoidance is used on the actual full boundary. -/
theorem separator_infinite : D.separator.Infinite := by
  intro hfin
  have hp : p ∈ univ \ (hfin.toFinset : Set BoundarySpace) :=
    ⟨mem_univ _,by simpa only [Set.Finite.coe_toFinset] using D.center_avoids_separator⟩
  have hq : D.anchor ∈ univ \ (hfin.toFinset : Set BoundarySpace) :=
    ⟨mem_univ _,by simpa only [Set.Finite.coe_toFinset] using D.anchor_avoids_separator⟩
  obtain ⟨γ,hγ⟩ := openDomain_avoiding_finite_paths univ isOpen_univ
    boundarySpace_univ_isPathConnected.isConnected hfin.toFinset p D.anchor hp hq
  obtain ⟨t,ht⟩ := D.minimal.blocks D.anchor D.anchor_mem γ
  exact (hγ t).2 (by simpa only [Set.Finite.coe_toFinset] using ht)

theorem bypass_every_patch {N : Set BoundarySpace} (hN : IsOpen N)
    {x : BoundarySpace} (hx : x ∈ D.separator) (hxN : x ∈ N) :
    ∃ q ∈ D.outside, ∃ γ : Path p q, ∀ t : unitInterval, γ t ∈ D.separator → γ t ∈ N := by
  obtain ⟨q,hq,γ,hγ⟩ := R148MinimalSeparatorFrontiers.MinimalSeparator.bypass_patch
    D.minimal hN hx hxN
  exact ⟨q,D.outer_in_outside hq,γ,hγ⟩

end FrontierData

/-- The explicit original-space endpoint. The two displayed open sets are
distinguished complementary components; their union is NOT asserted to be
the whole complement. Their common frontier is NOT asserted to be a circle. -/
theorem exists_small_common_irreducible_frontier (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (F V W : Set BoundarySpace) (a : BoundarySpace) (γ : Path a a),
      IsCompact F ∧ IsConnected F ∧ F.Infinite ∧ F ⊆ range γ ∧ range γ ⊆ O \ {p} ∧
      IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ IsPathConnected V ∧ IsPathConnected W ∧
      Disjoint V W ∧ Oᶜ ⊆ W ∧ IsCompact (closure V) ∧ closure V ⊆ O ∧
      frontier V = F ∧ frontier W = F ∧
      ∀ (N : Set BoundarySpace), IsOpen N → ∀ x ∈ F, x ∈ N →
        ∃ q ∈ W, ∃ β : Path p q, ∀ t : unitInterval, β t ∈ F → β t ∈ N := by
  obtain ⟨D⟩ := frontierData_nonempty p O hO
  exact ⟨D.separator,D.inside,D.outside,D.basepoint,D.loop,D.minimal.compact,
    D.separator_connected,D.separator_infinite,D.separator_in_loop,D.loop_in,
    D.inside_open,D.outside_open,D.center_inside,D.inside_pathConnected,D.outside_pathConnected,
    D.sides_disjoint,D.exterior_in_outside,isClosed_closure.isCompact,D.inside_closure_subset,
    D.inside_frontier,D.outside_frontier,
    fun N hN x hx hxN => D.bypass_every_patch hN hx hxN⟩

end RauzyN4.R148BoundaryIrreducibleFrontiers
