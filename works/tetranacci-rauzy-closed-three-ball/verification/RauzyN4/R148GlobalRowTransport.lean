import RauzyN4.R148TypedLabelCells
import RauzyN4.BingLiteralPLFrameRealization

/-! Transport a complete literal row and its *whole* lower trace at an
arbitrarily distant absolute root. The same row is used at both depths. -/
noncomputable section
open Set
namespace RauzyN4.R148GlobalRowTransport
open R148SteppedSurfaceProjection R148SteppedSurfaceHomeomorph R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148AmbientMacroCover R148LiteralFrameRealization
open R148CompleteMacroContexts R148MarkedNeighbourParents R148GlobalLabelContext R148ActualLabelBinding
open R148CompleteLabelData R148TypedLabelCells R148CubicalAtomPaths
open BingActualCubicalCells R148ActualSphereCompactification BingLiteralPLFrameRealization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def place (b : Bool) (z : Z4) (a : R4) : E3 :=
  physicalProjection (a+latticeVec (linearIter z (level b)))

theorem place_eq (b : Bool) (z : Z4) (a : R4) :
    place b z a = physicalProjection a + physicalProjection (latticeVec (linearIter z (level b))) :=
  map_add physicalProjection _ _

private theorem Q_lift (b : Bool) (z : Z4) (y : stablePlane) :
    place b z (relativeLift (level b) z y) = planeEuclideanHomeomorph y := by
  unfold place relativeLift
  rw [sub_add_cancel,physicalProjection_eq]
  exact congrArg planeEuclideanHomeomorph (projectionHomeomorph.apply_symm_apply y)

private theorem root_at (b : Bool) (c : Context) (z : Z4) (hz : InInterval c (height z))
    (a : R4) (ha : a ∈ macroCarrier (0,sourceColour c) (level b)) :
    let y := planeEuclideanHomeomorph.symm (place b z a)
    y ∈ body (level b) (z,sourceColour c) ∧ relativeLift (level b) z y = a := by
  let t := latticeVec (linearIter z (level b))
  have hv : ValidFacet z (sourceColour c) := interval_in_source c _ hz
  have zero : translateRoot z ((0 : Z4),sourceColour c) = (z,sourceColour c) := by simp [translateRoot]
  have he : a+t-t=a := by abel
  have raw : a+t ∈ macroCarrier (z,sourceColour c) (level b) := by
    rw [← zero,macroCarrier_translate_mem]
    exact he.symm ▸ ha
  let w : surface := ⟨a+t,macroCarrier_subset_surface hv _ raw⟩
  have hy : planeEuclideanHomeomorph.symm (place b z a) = projectionHomeomorph w := by
    apply planeEuclideanHomeomorph.injective
    rw [planeEuclideanHomeomorph.apply_symm_apply]
    rfl
  dsimp only
  rw [hy]
  refine ⟨(mem_body_iff _ _ _).mpr ⟨hv,_,raw,rfl⟩,?_⟩
  unfold relativeLift
  rw [projectionHomeomorph.symm_apply_apply]
  exact he

private theorem model_in_root (b : Bool) (c : Context) (r : Entry) (k : Kind) (hr : r ∈ entries c)
    (hp : (r,k) ∈ placed c) : model b c r k ⊆ macroCarrier (0,sourceColour c) (level b) := by
  have hk := (evidence b c r k hp).2.1
  cases k with
  | vertex =>
    intro a ha
    rw [show a = centre (sample b r) from ha]
    exact (sample_at b c r hr).1
  | edge e =>
    have he : R148ActualWholeMacroEdges.colour e = sourceColour c ∧ _ := of_decide_eq_true hk
    intro a ha
    simpa only [he.1, R148ActualWholeMacroEdges.stage, R148GlobalLabelContext.level]
      using (R148ActualWholeMacroEdges.root_mem ha)
  | face f =>
    have he : R148FaceBoundaryWitnessData.IsFaceAt c f ∧ _ := of_decide_eq_true hk
    have eqn := he.1.1
    intro a ha
    cases b <;> exact eqn.symm ▸ ha.1
  | solid => exact Subset.rfl

private theorem on_root (b : Bool) (c : Context) (z : Z4) (hz : InInterval c (height z))
    (r : Entry) (k : Kind) (hr : r ∈ entries c) (hp : (r,k) ∈ placed c) (y : stablePlane)
    (hy : y ∈ body (level b) (z,sourceColour c)) :
    (absolute z r ⊆ name (level b) y ↔ relativeLift (level b) z y ∈ model b c r k) ∧
    (name (level b) y = absolute z r ↔ relativeLift (level b) z y ∈ model b c r k ∧
        relativeLift (level b) z y ∉ rim b c k) := by
  let a := relativeLift (level b) z y
  have zero : translateRoot z ((0 : Z4),sourceColour c) = (z,sourceColour c) := by simp [translateRoot]
  have ha := ((rebased_body (level b) z (0,sourceColour c) y).mp (zero.symm ▸ hy)).2
  have he := physical_binding b c r k hr hp a ha
  have act (p : Neighbour) (h : p ∈ r.slots) : R148MarkedNeighbourParents.active c p = true := by
    have h' := (sample_at b c r hr).2
    exact (show p ∈ localLabel b c (centre (sample b r)) from h'.symm ▸ (mem_tags _ _).mpr h).1
  rw [global_label b c z hz y hy,absolute]
  constructor
  · rw [Set.image_subset_image_iff (placement_injective z),← he.1]
    exact ⟨fun h p hp' => (h ((mem_tags _ _).mpr hp')).2,
      fun h p hp' => ⟨act p ((mem_tags _ _).mp hp'),h p ((mem_tags _ _).mp hp')⟩⟩
  · refine Iff.trans ?_ he.2
    constructor
    · intro eqn
      exact Subset.antisymm ((Set.image_subset_image_iff (placement_injective z)).mp eqn.subset)
        ((Set.image_subset_image_iff (placement_injective z)).mp eqn.symm.subset)
    · exact congrArg (wPlacement z '' ·)

private theorem below_iff_different (b : Bool) (d : ℕ) (i : Row d) (y : stablePlane)
    (hi : i.val ⊆ name (level b) y) :
    rank (name (level b) y) < d ↔ name (level b) y ≠ i.val := by
  have hc := Set.ncard_le_ncard hi (name_finite (level b) y)
  have hr := i.property.2
  have hle : rank (name (level b) y) ≤ d := by unfold rank at hr ⊢; omega
  exact ⟨fun h e => (Nat.ne_of_lt h) ((congrArg rank e).trans hr),
    fun h => lt_of_le_of_ne hle (fun e => h (sameRank b d i y e hi))⟩

/-- Producer for an arbitrary global row: the original cloud geometry can
be translated affinely using place_eq. No face or edge correspondence is supplied. -/
theorem global_row (d : ℕ) (i : Row d) :
    ∃ (c : Context) (z : Z4) (r : Entry) (k : Kind),
      InInterval c (height z) ∧ r ∈ entries c ∧ (r,k) ∈ placed c ∧ dim k = d ∧
      i.val = absolute z r ∧ ∀ b : Bool,
       physicalCommon (level b) i.val = place b z '' model b c r k ∧
       physicalCommon (level b) i.val ∩ physicalSkeleton (level b) d =
         place b z '' (model b c r k ∩ rim b c k) := by
  obtain ⟨x,hx⟩ := i.property.1
  have cover : x ∈ ⋃ s, body 3 s := by rw [iUnion_body]; trivial
  obtain ⟨⟨z,j⟩,hs⟩ := mem_iUnion.mp cover
  obtain ⟨c,hc,hz⟩ := intervals_cover j (height z) ((mem_body_iff _ _ _).mp hs).1
  obtain ⟨r,hr,er⟩ := named_entry false c z hz x (hc.symm ▸ hs)
  obtain ⟨k,hp⟩ := binding c r hr
  have ei : i.val = absolute z r := hx.symm.trans er
  have hd : dim k = d := ((evidence false c r k hp).1.trans (absolute_rank z r).symm).trans
    ((congrArg rank ei).symm.trans i.property.2)
  have central : (z,sourceColour c) ∈ i.val := by
    rw [hc,← hx]
    exact hs
  refine ⟨c,z,r,k,hz,hr,hp,hd,ei,?_⟩
  intro b
  have eqC : physicalCommon (level b) i.val = place b z '' model b c r k := by
    ext X
    let y := planeEuclideanHomeomorph.symm X
    constructor
    · intro mem
      have sub : i.val ⊆ name (level b) y := mem
      have hh := (on_root b c z hz r k hr hp y (sub central)).1.mp (ei ▸ sub)
      exact ⟨_,hh,(Q_lift b z y).trans (planeEuclideanHomeomorph.apply_symm_apply X)⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨hy,rel⟩ := root_at b c z hz a (model_in_root b c r k hr hp ha)
      change i.val ⊆ name (level b) _
      rw [ei]
      exact (on_root b c z hz r k hr hp _ hy).1.mpr (rel.symm ▸ ha)
  refine ⟨eqC,?_⟩
  ext X
  constructor
  · rintro ⟨whole,low⟩
    let y := planeEuclideanHomeomorph.symm X
    have sub : i.val ⊆ name (level b) y := whole
    have test := on_root b c z hz r k hr hp y (sub central)
    have hm := test.1.mp (ei ▸ sub)
    have ne := (below_iff_different b d i y sub).mp low
    refine ⟨_,⟨hm,?_⟩,(Q_lift b z y).trans (planeEuclideanHomeomorph.apply_symm_apply X)⟩
    by_contra h
    exact ne ((test.2.mpr ⟨hm,h⟩).trans ei.symm)
  · rintro ⟨a,⟨hm,hR⟩,rfl⟩
    have whole : place b z a ∈ physicalCommon (level b) i.val := eqC.symm ▸ mem_image_of_mem _ hm
    refine ⟨whole,?_⟩
    obtain ⟨hy,rel⟩ := root_at b c z hz a (model_in_root b c r k hr hp hm)
    apply (below_iff_different b d i _ whole).mpr
    intro e
    have out := ((on_root b c z hz r k hr hp _ hy).2.mp (e.trans ei)).2
    exact out (rel.symm ▸ hR)

end RauzyN4.R148GlobalRowTransport
