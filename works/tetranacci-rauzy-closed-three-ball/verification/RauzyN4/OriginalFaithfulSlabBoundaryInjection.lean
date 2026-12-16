import RauzyN4.OriginalFaithfulSlabEquivalence
import RauzyN4.RootEpiInnerIncompressible

/-! The SAME actual compact slab has incompressible whole boundary.
Its early boundary is already an actual fundamental-group isomorphism;
the root-epimorphism compression obstruction therefore excludes every
other essential compression disk.  The late conclusion is transferred
back to the literal original-sphere inclusion at every basepoint. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar
open MixedCoreGoal GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local instance slabBoundaryInjectionDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {d : System O hO p hp} {j k : ℕ} {i : Index O}

/-- A record for exactly the triangulated slab, with the ambient carrier
equal to itself.  This changes neither its polyhedron nor its boundary. -/
def SlabTriangulation.toCore (N : SlabTriangulation d j k i) :
    MultiCoreIn N.complex.space where
  complex := N.complex
  finite_faces := N.finite_faces
  manifold := N.manifold
  inside := Set.Subset.rfl

def SlabTriangulation.carrierHomeomorph (N : SlabTriangulation d j k i) :
    N.complex.space ≃ₜ d.slab j k i :=
  ((coordinateChart_open p).isEmbedding.homeomorphImage N.complex.space).trans
    (Homeomorph.setCongr N.original_image)

def SlabTriangulation.earlyBoundaryHomeomorph (N : SlabTriangulation d j k i) :
    (connectedComponentComplex (boundaryComplex 3 N.complex) (N.boundaryEquiv false)).space ≃ₜ
      d.newSurface j i :=
  ((coordinateChart_open p).isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (by rw [N.boundary_eq false]; rfl))

def SlabTriangulation.lateBoundaryHomeomorph (N : SlabTriangulation d j k i) :
    (connectedComponentComplex (boundaryComplex 3 N.complex) (N.boundaryEquiv true)).space ≃ₜ
      d.newSurface k i :=
  ((coordinateChart_open p).isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (by rw [N.boundary_eq true]; rfl))

/-- The isomorphism already proved on the original early face is
transported along actual chart homeomorphisms to the same triangulation. -/
theorem SlabTriangulation.early_boundary_bijective
    (N : SlabTriangulation d j k i) (hjk : j < k)
    (x : (connectedComponentComplex (boundaryComplex 3 N.complex)
      (N.boundaryEquiv false)).space) :
    Function.Bijective (FundamentalGroup.map
      (EssentialDiskGoal.boundaryComponentInclusion N.complex (N.boundaryEquiv false)) x) := by
  let eS := N.earlyBoundaryHomeomorph
  let eN := N.carrierHomeomorph
  let aMap : C((connectedComponentComplex (boundaryComplex 3 N.complex)
      (N.boundaryEquiv false)).space, d.newSurface j i) := ⟨eS, eS.continuous⟩
  let nMap : C(N.complex.space, d.slab j k i) := ⟨eN, eN.continuous⟩
  let c := EssentialDiskGoal.boundaryComponentInclusion N.complex (N.boundaryEquiv false)
  let a := FundamentalGroup.map aMap x
  let g := FundamentalGroup.map c x
  let t := FundamentalGroup.map nMap (c x)
  let f := FundamentalGroup.map (d.earlyBoundaryToSlab hjk i) (aMap x)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eS.symm.toHomotopyEquiv aMap (fun z => eS.symm_apply_apply z) x
  have ht : Function.Bijective t :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eN.symm.toHomotopyEquiv nMap (fun z => eN.symm_apply_apply z) (c x)
  have hf : Function.Bijective f := d.early_boundary_to_slab_bijective hjk i (aMap x)
  have triangle : t.comp g = f.comp a := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  constructor
  · intro u v huv
    apply ha.1
    apply hf.1
    exact (DFunLike.congr_fun triangle u).symm.trans
      ((congrArg t huv).trans (DFunLike.congr_fun triangle v))
  · intro v
    obtain ⟨w, hw⟩ := hf.2 (t v)
    obtain ⟨u, hu⟩ := ha.2 w
    refine ⟨u, ht.1 ?_⟩
    exact (DFunLike.congr_fun triangle u).trans ((congrArg f hu).trans hw)

/-- Genuine inward incompressibility of the whole SAME slab.  The
actual early-boundary isomorphism pays the root-epimorphism hypothesis. -/
theorem SlabTriangulation.innerIncompressible
    (N : SlabTriangulation d j k i) (hjk : j < k) :
    InnerIncompressible N.toCore :=
  RootEpiInnerIncompressible.innerIncompressible_of_boundary_bijective
    (by simp [R3Coordinates]) N.toCore N.connected (N.boundaryEquiv false)
    (N.early_boundary_bijective hjk)

def System.lateNewSurfaceInsideSlab (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.newSurface k i ⊆ d.slab j k i :=
  fun _ hx => (d.slab_compact j k i).isClosed.frontier_subset
    ((d.slab_frontier hjk i).symm.subset (Or.inr hx))

def System.lateBoundaryToSlab (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    C(d.newSurface k i, d.slab j k i) :=
  ContinuousMap.inclusion (d.lateNewSurfaceInsideSlab hjk i)

/-- The new result is the literal original late-face inclusion into the
same original compact slab.  It holds at every late-face basepoint. -/
theorem System.late_boundary_to_slab_injective (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) (x : d.newSurface k i) :
    Function.Injective (FundamentalGroup.map (d.lateBoundaryToSlab hjk i) x) := by
  obtain ⟨N⟩ := d.exists_slabTriangulation hjk i
  let eS := N.lateBoundaryHomeomorph
  let eN := N.carrierHomeomorph
  obtain ⟨y, rfl⟩ := eS.surjective x
  let aMap : C((connectedComponentComplex (boundaryComplex 3 N.complex)
      (N.boundaryEquiv true)).space, d.newSurface k i) := ⟨eS, eS.continuous⟩
  let nMap : C(N.complex.space, d.slab j k i) := ⟨eN, eN.continuous⟩
  let c := EssentialDiskGoal.boundaryComponentInclusion N.complex (N.boundaryEquiv true)
  let a := FundamentalGroup.map aMap y
  let g := FundamentalGroup.map c y
  let t := FundamentalGroup.map nMap (c y)
  let f := FundamentalGroup.map (d.lateBoundaryToSlab hjk i) (aMap y)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eS.symm.toHomotopyEquiv aMap (fun z => eS.symm_apply_apply z) y
  have ht : Function.Bijective t :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eN.symm.toHomotopyEquiv nMap (fun z => eN.symm_apply_apply z) (c y)
  have hg : Function.Injective g := N.innerIncompressible hjk (N.boundaryEquiv true) y
  have triangle : f.comp a = t.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  intro u v huv
  obtain ⟨u', rfl⟩ := ha.2 u
  obtain ⟨v', rfl⟩ := ha.2 v
  apply congrArg a
  apply hg
  apply ht.1
  exact (DFunLike.congr_fun triangle u').symm.trans
    (huv.trans (DFunLike.congr_fun triangle v'))

/-- Full original-input production, with no caller-supplied system,
compression data, subgroup, or homology input. -/
theorem original_terminal_slab_boundary_injections
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ d : System O hO p hp, ∀ j k : ℕ, ∀ hjk : j < k, ∀ i : Index O,
      Nonempty (SlabTriangulation d j k i) ∧
      (∀ x : d.slab j k i,
        Function.Bijective (FundamentalGroup.map (d.slabInclusion j k i) x)) ∧
      (∀ x : d.newSurface j i,
        Function.Bijective (FundamentalGroup.map (d.earlyBoundaryToSlab hjk i) x)) ∧
      (∀ x : d.newSurface k i,
        Function.Injective (FundamentalGroup.map (d.lateBoundaryToSlab hjk i) x)) := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  exact ⟨d, fun _ _ hjk i => ⟨d.exists_slabTriangulation hjk i,
    d.slab_inclusion_bijective hjk i, d.early_boundary_to_slab_bijective hjk i,
    d.late_boundary_to_slab_injective hjk i⟩⟩

end RauzyN4.OriginalFaithfulEndSystem
