import RauzyN4.PinnedLoopCompatible

/-!
The orientation obstruction for a connected double-circle preimage,
with no disk hypothesis on the original source.  The disk in the tube
theorem is the transverse meridian disk.  Source ray transport is
constructed from actual collar values and actual tube end values.

The normal-tube producer must still supply its geometric ray tracks;
this module does not assume the desired two-component conclusion and
does not manufacture a singular disk by filling an essential annulus.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularBranchOrientation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {S E V : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Finite orientable surface geometry produces a clean two-sided
collar of an isolated actual double-preimage circle, including when
that circle is essential in an annulus. -/
theorem exists_clean_bicollar_of_isolated_double_circle
    (K : Geometry.SimplicialComplex ℝ S) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (f : S → E) {J : Set S} (hJ : IsPLSphere 1 J)
    (hJP : J ⊆ doublePointPreimage f K.space)
    (hJbd : Disjoint J (boundaryComplex 2 K).space)
    (hrest : IsClosed (doublePointPreimage f K.space \ J)) :
    ∃ (W : Set S) (ρ : S × ℝ → S), IsPolyhedron W ∧
      W ⊆ K.space \ (boundaryComplex 2 K).space ∧ W ∈ 𝓝ˢ[K.space] J ∧
      IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧
      (∀ x ∈ J, ρ (x, 0) = x) ∧
      doublePointPreimage f K.space ∩ W = J := by
  let U : Set S := (doublePointPreimage f K.space \ J)ᶜ
  have hJU : J ⊆ U := fun x hx hbad => hbad.2 hx
  have hUnhds : U ∈ 𝓝ˢ[K.space] J :=
    mem_nhdsSetWithin.mpr ⟨U, hrest.isOpen_compl, hJU, inter_subset_left⟩
  have hJK : J ⊆ K.space := fun x hx => (hJP hx).1
  obtain ⟨W, ρ, hW, hWint, hWU, hWnhds, hρ, hρ0⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hJ hJK hJbd hUnhds
  refine ⟨W, ρ, hW, hWint, hWnhds, hρ, hρ0, ?_⟩
  apply Subset.antisymm
  · intro x hx
    by_contra hxJ
    exact hWU hx.2 ⟨hx.1, hxJ⟩
  · intro x hx
    refine ⟨hJP hx, ?_⟩
    have hxW : ρ (x, (0 : ℝ)) ∈ W :=
      hρ.bijOn.mapsTo ⟨hx, by constructor <;> norm_num⟩
    rwa [hρ0 x hx] at hxW

/-- A nonzero point of a clean collar cannot share its image with
another point of that collar.  Both base point and collar height agree. -/
theorem collar_coordinates_eq_of_image_eq
    {P J W : Set S} {f : S → E} {ρ : S × ℝ → S}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hWP : W ⊆ P) (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    (hclean : doublePointPreimage f P ∩ W = J)
    {w w' : S} {v v' : ℝ}
    (hw : w ∈ J) (hv : v ∈ Icc (-1 : ℝ) 1) (hv0 : v ≠ 0)
    (hw' : w' ∈ J) (hv' : v' ∈ Icc (-1 : ℝ) 1)
    (heq : f (ρ (w, v)) = f (ρ (w', v'))) : w = w' ∧ v = v' := by
  have hxW : ρ (w, v) ∈ W := hρ.bijOn.mapsTo ⟨hw, hv⟩
  have hyW : ρ (w', v') ∈ W := hρ.bijOn.mapsTo ⟨hw', hv'⟩
  have hxP : ρ (w, v) ∈ P := hWP hxW
  have hyP : ρ (w', v') ∈ P := hWP hyW
  have hsame : ρ (w, v) = ρ (w', v') := by
    by_contra hne
    have hdouble : ρ (w, v) ∈ doublePointPreimage f P :=
      ⟨hxP, ρ (w, v), hxP, ρ (w', v'), hyP, hne, rfl, heq.symm⟩
    have hxJ : ρ (w, v) ∈ J := hclean.subset ⟨hdouble, hxW⟩
    have hcoords : (ρ (w, v), (0 : ℝ)) = (w, v) :=
      hρ.bijOn.injOn ⟨hxJ, by constructor <;> norm_num⟩ ⟨hw, hv⟩ (hρ0 _ hxJ)
    exact hv0 (congrArg Prod.snd hcoords).symm
  have hcoords : (w, v) = (w', v') :=
    hρ.bijOn.injOn ⟨hw, hv⟩ ⟨hw', hv'⟩ hsame
  exact ⟨congrArg Prod.fst hcoords, congrArg Prod.snd hcoords⟩

/-- Construct the paid ray-transport datum from actual paths in the
source collar and their exact endpoint images in the ambient tube.
Neither the source type nor its carrier is required to be a disk. -/
theorem exists_sourceRayTransport_of_actual_collar_tracks
    {P J W : Set S} {f : S → E} {ρ : S × ℝ → S}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hWP : W ⊆ P) (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    (hclean : doublePointPreimage f P ∩ W = J)
    {D : Set V} {φ : V × ℝ → E} {u : V → V} {r : Fin 4 → V}
    (hseam : ∀ x ∈ D, φ (x, 0) = φ (u x, 1)) (hrD : ∀ i, r i ∈ D)
    (p : J → loopCircle)
    (a : Fin 4 → C(unitInterval, S)) (s : Fin 4 → C(unitInterval, ℝ))
    (ha : ∀ i t, a i t ∈ J) (hs : ∀ i t, s i t ∈ Icc (-1 : ℝ) 1)
    (hs0 : ∀ i t, s i t ≠ 0)
    (hbase : ∀ i t, p ⟨a i t, ha i t⟩ = ((t : ℝ) : loopCircle))
    (hreal : ∀ (i : Fin 4) (t : unitInterval), t = 0 ∨ t = 1 →
      φ (r i, (t : ℝ)) = f (ρ (a i t, s i t)))
    (hlab : ∀ i j, a i 0 = a j 0 → (0 < s i 0 ↔ 0 < s j 0) → i = j)
    (h02 : a 0 0 = a 2 0) (h13 : a 1 0 = a 3 0) :
    ∃ T : SourceRayTransport p u r,
      T.lift 0 0 = T.lift 2 0 ∧ T.lift 1 0 = T.lift 3 0 := by
  refine ⟨⟨fun i => ⟨fun t => ⟨a i t, ha i t⟩, (a i).continuous.subtype_mk (ha i)⟩,
    fun i => 0 < s i 0, hbase, ?_, ?_⟩, Subtype.ext h02, Subtype.ext h13⟩
  · intro i j hij
    have hpoint : a i 0 = a j 0 := congrArg Subtype.val (congrArg Prod.fst hij)
    have hside : (0 < s i 0) = (0 < s j 0) := congrArg Prod.snd hij
    exact hlab i j hpoint (by rw [hside])
  · intro i j hij
    have hfi := hreal i 0 (Or.inl rfl)
    have hfj := hreal j 1 (Or.inr rfl)
    have hφ : φ (r i, (0 : ℝ)) = φ (r j, (1 : ℝ)) := by
      rw [hseam (r i) (hrD i), hij]
    have hfeq : f (ρ (a i 0, s i 0)) = f (ρ (a j 1, s j 1)) := by
      rw [← hfi, ← hfj]
      exact hφ
    obtain ⟨hpoint, hheight⟩ := collar_coordinates_eq_of_image_eq hρ hWP hρ0 hclean
      (ha i 0) (hs i 0) (hs0 i 0) (ha j 1) (hs j 1) hfeq
    refine ⟨Subtype.ext hpoint, ?_⟩
    rw [hheight]
    exact propext (pos_iff_pos_of_forall_ne_zero (f := s j) (hs0 j) 1 0)

/-- Orientability rules out a connected two-sheeted branch preimage.
The actual meridian disk belongs to the ambient tube, not the annular
source.  Sheet exchange and its square are consequences of the actual
ray tracks and two-point fibers, not added hypotheses. -/
theorem not_connected_of_actual_orientable_tube
    {P J W : Set S} {f : S → E} {ρ : S × ℝ → S}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hWP : W ⊆ P) (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    (hclean : doublePointPreimage f P ∩ W = J)
    (Pc : Geometry.SimplicialComplex ℝ V) [Finite Pc.faces]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hPc : IsPLBall 2 Pc.space) (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hor : IsOrientable 3 N) {φ : V × ℝ → E}
    (hφ : IsCylindricalDiagram φ Pc.space N.space)
    {u : V → V} (hu : IsPLHomeomorphOn u Pc.space Pc.space)
    (hseam : ∀ x ∈ Pc.space, φ (x, 0) = φ (u x, 1))
    {r : Fin 4 → V} (hperm : MapsTo u (range r) (range r))
    {g : loopCircle → V} (hgc : Continuous g)
    (hgb : BijOn g univ (boundaryComplex 2 Pc).space)
    {v : Fin 4 → ℝ} (hr : ∀ i, r i = g ((v i : ℝ) : loopCircle))
    (hv01 : v 0 < v 1) (hv12 : v 1 < v 2) (hv23 : v 2 < v 3)
    (hv30 : v 3 < v 0 + 1)
    (p : J → loopCircle) (hp : IsCoveringMap p)
    (hcard : ∀ θ, (p ⁻¹' {θ}).encard = 2)
    (a : Fin 4 → C(unitInterval, S)) (s : Fin 4 → C(unitInterval, ℝ))
    (ha : ∀ i t, a i t ∈ J) (hs : ∀ i t, s i t ∈ Icc (-1 : ℝ) 1)
    (hs0 : ∀ i t, s i t ≠ 0)
    (hbase : ∀ i t, p ⟨a i t, ha i t⟩ = ((t : ℝ) : loopCircle))
    (hreal : ∀ (i : Fin 4) (t : unitInterval), t = 0 ∨ t = 1 →
      φ (r i, (t : ℝ)) = f (ρ (a i t, s i t)))
    (hlab : ∀ i j, a i 0 = a j 0 → (0 < s i 0 ↔ 0 < s j 0) → i = j)
    (h02 : a 0 0 = a 2 0) (h13 : a 1 0 = a 3 0) :
    ¬ ConnectedSpace J := by
  intro hconn
  letI : ConnectedSpace J := hconn
  have hrPc (i : Fin 4) : r i ∈ Pc.space := by
    rw [hr i]
    exact boundaryComplex_space_subset 2 Pc (hgb.mapsTo (mem_univ _))
  obtain ⟨T, hT02, hT13⟩ := exists_sourceRayTransport_of_actual_collar_tracks
    hρ hWP hρ0 hclean hseam hrPc p a s ha hs hs0 hbase hreal hlab h02 h13
  have hconf : IsSheetExchange u g (v 0) (v 1) (v 2) (v 3) :=
    T.isSheetExchange hp hcard hperm hT02 hT13 hr hv01 hv12 hv23 hv30
  have hsq : u (u (g ((v 0 : ℝ) : loopCircle))) = g ((v 0 : ℝ) : loopCircle) := by
    rw [← hr 0]
    exact T.square_fixes_rays hp hcard hperm 0
  exact IsCylindricalDiagram.not_closedBranchCase1 Pc N hPc hN hor hφ hu hseam
    hgc hgb hconf hsq

/-- Once the connected case is excluded, the two actual restrictions
of the branch projection are homeomorphisms; each has degree one in
the covering sense.  No mere point-count partition is substituted. -/
theorem exists_two_degree_one_components
    {J : Set S} (hJ : IsCompact J) (p : J → loopCircle)
    (hp : IsCoveringMap p) (hcard : ∀ θ, (p ⁻¹' {θ}).encard = 2)
    (hnot : ¬ ConnectedSpace J) :
    ∃ x y : J,
      Disjoint (connectedComponent x) (connectedComponent y) ∧
      connectedComponent x ∪ connectedComponent y = univ ∧
      (∃ e : connectedComponent x ≃ₜ loopCircle,
        ∀ z : connectedComponent x, e z = p z) ∧
      ∃ e : connectedComponent y ≃ₜ loopCircle,
        ∀ z : connectedComponent y, e z = p z := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  obtain ⟨x, y, _, hxy⟩ := encard_eq_two.mp (hcard 0)
  letI : Nonempty J := ⟨x⟩
  exact (DifferentialGeometry.Topology.Covering.connectedSpace_or_exists_exactly_two_components
    hp hp.continuous.isClosedMap hcard).resolve_left hnot

end RauzyN4.AnnularBranchOrientation
