import RauzyN4.R148LoopOscillationEnergy
import RauzyN4.R148BoundaryLocalWindingNaturality
import DifferentialGeometry.Topology.Homology.HurewiczOne

/-! Non-vacuous original-space instances of protected variational loop selection.
The initial class is obtained from the SAME accepted local orientation via
its genuine connecting map. No essential-loop or minimizer existence is an
additional premise of the final point-and-neighborhood theorem. -/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryProtectedMinimizer
open R148ProtectedFreeLoops R148ProtectedLoopCompactness R148LoopOscillationEnergy
open R148BoundaryOpenPunctureH0 R148BoundaryOpenPunctureWinding
open R148BoundaryLocalWindingNaturality R148BoundaryAbsoluteHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The two literal presentations of the same deleted original open domain. -/
def punctureHomeomorph (U : Set BoundarySpace) (p : U) :
    ({p}ᶜ : Set U) ≃ₜ (U \ {p.val} : Set BoundarySpace) where
  toFun x := ⟨x.val.val,x.val.property,fun he => x.property (Subtype.ext he)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,fun he => x.property.2 (congrArg Subtype.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A real closed path in the actual puncture realizes the accepted positive
winding class after only explicit coefficient and subtype isomorphisms. -/
theorem exists_original_winding_loop (U : Set BoundarySpace) (hU : IsOpen U)
    (hUc : _root_.IsConnected U) (hproper : U ≠ univ) (p : U) :
    ∃ a : (U \ {p.val} : Set BoundarySpace), ∃ γ : Path a a,
      integralLoopHomologyClass γ =
        integralSingularHomologyHomotopyEquiv 1 (punctureHomeomorph U p).toHomotopyEquiv
          ((integerCoefficientIso 1 ({p}ᶜ : Set U)).inv (windingClass U hU p)) ∧
      integralLoopHomologyClass γ ≠ 0 := by
  let A : Set U := {p}ᶜ
  let B : Set BoundarySpace := U \ {p.val}
  letI : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp
    (openDomain_delete_point U hU hUc p.val)
  let x : B := Classical.arbitrary B
  let wA := (integerCoefficientIso 1 A).inv (windingClass U hU p)
  have hwA : wA ≠ 0 := by
    intro hz
    have he := Iso.inv_hom_id_apply (integerCoefficientIso 1 A) (windingClass U hU p)
    change (integerCoefficientIso 1 A).hom wA = windingClass U hU p at he
    rw [hz,map_zero] at he
    exact windingClass_ne_zero U hU hproper p he.symm
  let L := integralSingularHomologyHomotopyEquiv 1 (punctureHomeomorph U p).toHomotopyEquiv
  let w := L wA
  have hw : w ≠ 0 := fun hz => hwA (L.injective (hz.trans (map_zero L).symm))
  obtain ⟨b,hb⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd w)
  let γ : Path x x := Quotient.out b
  have hγ : integralLoopHomologyClass γ = w := by
    have hq : Path.Homotopic.Quotient.mk γ = b := Quotient.out_eq b
    have he := congrArg Multiplicative.toAdd hb
    rw [← hq] at he
    exact he
  exact ⟨x,γ,hγ,fun hz => hw (hγ.symm.trans hz)⟩

/-- The whole candidate family lies in one compact subset of the SAME deleted
domain. The designated initial loop is essential there. -/
structure ProtectedSeed (p : BoundarySpace) (O : Set BoundarySpace) where
  region : Set BoundarySpace
  region_open : IsOpen region
  center_mem : p ∈ region
  region_subset : region ⊆ O
  region_proper : region ≠ univ
  carrier : Set BoundarySpace
  carrier_compact : IsCompact carrier
  carrier_in : carrier ⊆ region \ {p}
  initial : ClosedLoop carrier
  nonzero : realizedClass carrier_in initial ≠ 0

/-- Every original point and every neighborhood supplies the protected seed;
the nonzero condition is proved, not entrusted to a caller. -/
theorem protectedSeed_nonempty (p : BoundarySpace) (O : Set BoundarySpace)
    (hO : O ∈ 𝓝 p) : Nonempty (ProtectedSeed p O) := by
  obtain ⟨U,hU,hp,hUc,hUO,hproper,_,_⟩ := exists_small_nonseparating_winding_domain p O hO
  obtain ⟨a,γ,_,hγ⟩ := exists_original_winding_loop U hU hUc.isConnected hproper ⟨p,hp⟩
  let f : C(I,BoundarySpace) := (singularSubspaceInclusion (U \ {p})).comp γ.toContinuousMap
  let K := range f
  have hK : IsCompact K := isCompact_range f.continuous
  have hKU : K ⊆ U \ {p} := by rintro _ ⟨t,rfl⟩; exact (γ t).property
  let l : ClosedLoop K := ⟨{
    toFun t := ⟨f t,⟨t,rfl⟩⟩
    continuous_toFun := f.continuous.subtype_mk _ },
    by
      apply Subtype.ext
      change (γ 0).val = (γ 1).val
      exact congrArg (fun x : (U \ {p} : Set BoundarySpace) => x.val)
        (γ.source.trans γ.target.symm)⟩
  have he : map (carrierInclusion hKU) l = ofPath γ := by
    apply Subtype.ext
    ext t
    rfl
  have hn : realizedClass hKU l ≠ 0 := by
    change loopClass (map (carrierInclusion hKU) l) ≠ 0
    rw [he,loopClass_ofPath]
    exact hγ
  exact ⟨⟨U,hU,hp,hUO,hproper,K,hK,hKU,l,hn⟩⟩

/-- Original-space minimum with a completely specified continuous objective.
The center, carrier, original integer class, common modulus, and exact energy
are all bound here. Simplicity and planar charts are NOT asserted. -/
theorem exists_original_protected_minimizer (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (D : ProtectedSeed p O) (M : Modulus) (g : ClosedLoop D.carrier),
      M.Matches D.initial.val ∧ M.Matches g.val ∧ realizedClass D.carrier_in g ≠ 0 ∧
      ∀ h : ClosedLoop D.carrier, M.Matches h.val → realizedClass D.carrier_in h ≠ 0 →
        energy g.val ≤ energy h.val := by
  obtain ⟨D⟩ := protectedSeed_nonempty p O hO
  obtain ⟨M,g,hi,hg,hn,hmin⟩ := exists_least_oscillation_loop D.carrier_compact
    (D.region_open.sdiff isClosed_singleton) D.carrier_in D.initial D.nonzero
  exact ⟨D,M,g,hi,hg,hn,hmin⟩

end RauzyN4.R148BoundaryProtectedMinimizer
