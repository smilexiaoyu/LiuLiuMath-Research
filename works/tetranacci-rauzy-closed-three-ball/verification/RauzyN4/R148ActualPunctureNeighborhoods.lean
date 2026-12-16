import RauzyN4.OriginalBoundaryPunctureExhaustion

/-!
  The open boundary-puncture stages are used as actual subspaces of an open
  ambient stage in `stablePlane`.  The only closedness used below is relative
  closedness of the boundary frontier inside that open ambient stage.  In
  particular, no claim that `On p n` is closed (or compact) in `stablePlane`
  is made.
-/
noncomputable section
open Set Filter Topology
namespace RauzyN4.R148ActualPunctureNeighborhoods
open RauzyN4.BoundaryPunctureExhaustion
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

universe u

/- The genuine ambient open buffer.  The distance is computed in the actual
   stable plane; `p.val` is the underlying stable-plane point of the boundary
   subtype `p : BoundarySpace`. -/
def G (p : BoundarySpace) (n : ℕ) : Set stablePlane :=
  {x | εn (n + 1) < dist x p.val}

theorem isOpen_G (p : BoundarySpace) (n : ℕ) : IsOpen (G p n) := by
  change IsOpen {x : stablePlane | εn (n + 1) < dist x p.val}
  exact isOpen_lt continuous_const (continuous_id.dist continuous_const)

/- The boundary frontier viewed as a subset of the open ambient stage. -/
def boundaryInG (p : BoundarySpace) (n : ℕ) : Set (G p n) :=
  {y | (y.val : stablePlane) ∈ frontier (planeTranslate 0)}

theorem boundaryInG_isClosed (p : BoundarySpace) (n : ℕ) :
    IsClosed (boundaryInG p n) := by
  change IsClosed {y : G p n |
    (y.val : stablePlane) ∈ frontier (planeTranslate 0)}
  exact isClosed_frontier.preimage continuous_subtype_val

/- The actual inclusion of the boundary stage into the ambient stable plane. -/
def onAmbientInclusion (p : BoundarySpace) (n : ℕ) :
    C(On p n, stablePlane) where
  toFun x := x.val.val
  continuous_toFun := continuous_subtype_val.comp continuous_subtype_val

/- The two nested subtype changes are explicit: `On p n` is a subtype of
   `BoundarySpace`, while `boundaryInG p n` is a subtype of `G p n`. -/
def boundaryInGHomeomorph (p : BoundarySpace) (n : ℕ) :
    On p n ≃ₜ boundaryInG p n where
  toFun x :=
    ⟨⟨x.val.val, by
        change εn (n + 1) < dist (x.val : stablePlane) (p : stablePlane)
        have hx := x.property
        change εn (n + 1) < dist (x.val : stablePlane) (p : stablePlane) at hx
        exact hx⟩, by
      change (x.val : stablePlane) ∈ frontier (planeTranslate 0)
      exact x.val.property⟩
  invFun y :=
    ⟨⟨y.val.val, by
        change (y.val.val : stablePlane) ∈ frontier (planeTranslate 0)
        exact y.property⟩, by
      change εn (n + 1) < dist (y.val.val : stablePlane) (p : stablePlane)
      exact y.val.property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def boundaryInGMap (p : BoundarySpace) (n : ℕ) :
    C(On p n, boundaryInG p n) :=
  { toFun := boundaryInGHomeomorph p n
    continuous_toFun := (boundaryInGHomeomorph p n).continuous }

def naturalEmbedding (p : BoundarySpace) (n : ℕ) :
    C(On p n, G p n) :=
  (⟨Subtype.val, continuous_subtype_val⟩ :
      C(boundaryInG p n, G p n)).comp (boundaryInGMap p n)

theorem naturalEmbedding_val (p : BoundarySpace) (n : ℕ) (x : On p n) :
    (naturalEmbedding p n x : stablePlane) = onAmbientInclusion p n x := rfl

theorem naturalEmbedding_range (p : BoundarySpace) (n : ℕ) :
    Set.range (naturalEmbedding p n) = boundaryInG p n := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (boundaryInGHomeomorph p n x).property
  · intro hy
    refine ⟨(boundaryInGHomeomorph p n).symm ⟨y, hy⟩, ?_⟩
    change (boundaryInGHomeomorph p n
      ((boundaryInGHomeomorph p n).symm ⟨y, hy⟩)).val = y
    exact congrArg Subtype.val
      ((boundaryInGHomeomorph p n).apply_symm_apply ⟨y, hy⟩)

theorem naturalEmbedding_range_isClosed (p : BoundarySpace) (n : ℕ) :
    IsClosed (Set.range (naturalEmbedding p n)) := by
  rw [naturalEmbedding_range]
  exact boundaryInG_isClosed p n

theorem naturalEmbedding_isClosedEmbedding (p : BoundarySpace) (n : ℕ) :
    Topology.IsClosedEmbedding (naturalEmbedding p n) := by
  have hsub : Topology.IsClosedEmbedding
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(boundaryInG p n, G p n)) :=
    Topology.IsClosedEmbedding.subtypeVal (boundaryInG_isClosed p n)
  have hhomeo : Topology.IsClosedEmbedding (boundaryInGMap p n) := by
    change Topology.IsClosedEmbedding (boundaryInGHomeomorph p n)
    exact (boundaryInGHomeomorph p n).isClosedEmbedding
  exact hsub.comp hhomeo

/- The existing open-stage ANR is now consumed at the actual embedding, rather
   than merely asserted for an abstract copy of the frontier. -/
theorem on_neighborhood_retraction (p : BoundarySpace) (n : ℕ) :
    ANR.NeighborhoodRetraction (naturalEmbedding p n) := by
  exact (On_metricANR p n) (G p n) inferInstance (naturalEmbedding p n)
    (naturalEmbedding_isClosedEmbedding p n)

/- Move the ANR neighborhood from the open subspace `G` back to a genuinely
   open set of `stablePlane`.  The map `toU` is the unique inverse of the
   subtype-value image on this particular image; no compactness of `On` is
   used. -/
theorem exists_ambient_neighborhood_retraction (p : BoundarySpace) (n : ℕ) :
    ∃ N : Set stablePlane, IsOpen N ∧
      ∃ (j : C(On p n, N)) (r : C(N, On p n)),
        (∀ x, (j x).val = onAmbientInclusion p n x) ∧
          r.comp j = ContinuousMap.id (On p n) := by
  obtain ⟨U, hU, hUe, r, hr⟩ := on_neighborhood_retraction p n
  let N : Set stablePlane := Subtype.val '' U
  have hN : IsOpen N := by
    dsimp [N]
    exact (isOpen_G p n).isOpenEmbedding_subtypeVal.isOpenMap U hU
  have hNG : N ⊆ G p n := by
    intro y hy
    change y ∈ Subtype.val '' U at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact z.property
  have htoU (y : N) :
      (⟨y.val, hNG y.property⟩ : G p n) ∈ U := by
    have hy := y.property
    change y.val ∈ Subtype.val '' U at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have heq : (⟨y.val, hNG y.property⟩ : G p n) = z :=
      Subtype.ext hzy.symm
    rw [heq]
    exact hz
  let rN : C(N, On p n) :=
    { toFun := fun y =>
        r ⟨⟨y.val, hNG y.property⟩, htoU y⟩
      continuous_toFun := r.continuous.comp
        ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
  have hOnN (x : On p n) : onAmbientInclusion p n x ∈ N := by
    change onAmbientInclusion p n x ∈ Subtype.val '' U
    refine ⟨naturalEmbedding p n x, hUe x, ?_⟩
    rfl
  let j : C(On p n, N) :=
    { toFun := fun x => ⟨onAmbientInclusion p n x, hOnN x⟩
      continuous_toFun := (onAmbientInclusion p n).continuous.subtype_mk _ }
  have hcomp : rN.comp j = ContinuousMap.id (On p n) := by
    apply ContinuousMap.ext
    intro x
    have hpoint :
        (⟨⟨(j x).val, hNG (j x).property⟩, htoU (j x)⟩ : U) =
          ⟨naturalEmbedding p n x, hUe x⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    change r ⟨⟨(j x).val, hNG (j x).property⟩, htoU (j x)⟩ = x
    rw [hpoint]
    exact hr x
  refine ⟨N, hN, j, rN, ?_, hcomp⟩
  intro x
  rfl

end RauzyN4.R148ActualPunctureNeighborhoods
