import RauzyN4.MarkedNullBoundaryDisk

/-!
Two actual simple PL arcs with the same endpoints and disjoint
interiors form an actual PL circle.  If they are homotopic relative to
their endpoints in the actual target, that circle is nullhomotopic.
The final consumer constructs a proper embedded disk in the same
finite orientable PL three-manifold.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoArcNullBoundaryDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def pathValue {M : Set E} {x y : M} (p : Path x y) : ℝ → E :=
  fun t => (p.extend t : E)

def pathArc {M : Set E} {x y : M} (p : Path x y) : Set E :=
  pathValue p '' Icc (0 : ℝ) 1

theorem pathArc_subset {M : Set E} {x y : M} (p : Path x y) : pathArc p ⊆ M := by
  rintro z ⟨t, _, rfl⟩
  exact (p.extend t).property

private theorem pathArc_eq_image_range {M : Set E} {x y : M} (p : Path x y) :
    pathArc p = ((↑) : M → E) '' range p := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨p ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, ?_⟩
    exact (congrArg Subtype.val (p.extend_extends' ⟨t, ht⟩)).symm
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, t.property, congrArg Subtype.val (p.extend_extends' t)⟩

/-- The entire actual circle is nullhomotopic, not merely an
unspecified parametrized loop with image in that circle. -/
theorem isPLSphere_and_null_of_homotopic_arcs
    {M : Set E} {x y : M} (p q : Path x y)
    (hp : IsPLHomeomorphOn (pathValue p) (Icc (0 : ℝ) 1) (pathArc p))
    (hq : IsPLHomeomorphOn (pathValue q) (Icc (0 : ℝ) 1) (pathArc q))
    (hinter : pathArc p ∩ pathArc q = {(x : E), (y : E)})
    (hhom : p.Homotopic q) :
    IsPLSphere 1 (pathArc p ∪ pathArc q) ∧
      (ContinuousMap.inclusion (union_subset (pathArc_subset p) (pathArc_subset q))).Nullhomotopic := by
  let a := pathValue p
  let b := pathValue q
  let J := pathArc p ∪ pathArc q
  have ha0 : a 0 = (x : E) := congrArg Subtype.val p.extend_zero
  have ha1 : a 1 = (y : E) := congrArg Subtype.val p.extend_one
  have hb0 : b 0 = (x : E) := congrArg Subtype.val q.extend_zero
  have hb1 : b 1 = (y : E) := congrArg Subtype.val q.extend_one
  have hJ : IsPLSphere 1 J :=
    isPLSphere_one_union_of_isPLHomeomorphOn_Icc hp hq
      (hb0.trans ha0.symm) (hb1.trans ha1.symm)
      (by
        change pathArc p ∩ pathArc q = {a 0, a 1}
        rw [ha0, ha1]
        exact hinter)
  let ℓ := p.trans q.symm
  let F := pathValue ℓ
  have hFleft (t : ℝ) (ht : t ≤ 1 / 2) : F t = a (2 * t) :=
    congrArg Subtype.val (Path.extend_trans_of_le_half p q.symm ht)
  have hFright (t : ℝ) (ht : 1 / 2 ≤ t) : F t = b (2 - 2 * t) := by
    have h := congrArg Subtype.val (Path.extend_trans_of_half_le p q.symm ht)
    change F t = (q.symm.extend (2 * t - 1) : E) at h
    rw [q.extend_symm_apply, show 1 - (2 * t - 1) = 2 - 2 * t by ring] at h
    exact h
  have hcross {t s : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
      (hs : s ∈ Ico (0 : ℝ) 1) (htmid : t ≤ 1 / 2) (hsmid : 1 / 2 < s)
      (he : F t = F s) : False := by
    have htI : 2 * t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1]
    have hsI : 2 - 2 * s ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hs.2]
    rw [hFleft t htmid, hFright s hsmid.le] at he
    have hm : a (2 * t) ∈ pathArc p ∩ pathArc q :=
      ⟨⟨2 * t, htI, rfl⟩, ⟨2 - 2 * s, hsI, he.symm⟩⟩
    rw [hinter] at hm
    rcases hm with hmx | hmy
    · have hbx : b (2 - 2 * s) = b 0 := he.symm.trans (hmx.trans hb0.symm)
      have hs0 := hq.bijOn.injOn hsI ⟨le_rfl, zero_le_one⟩ hbx
      linarith [hs.2]
    · have hby : b (2 - 2 * s) = b 1 := he.symm.trans (hmy.trans hb1.symm)
      have hs1 := hq.bijOn.injOn hsI ⟨zero_le_one, le_rfl⟩ hby
      linarith
  have hFinj : InjOn F (Ico (0 : ℝ) 1) := by
    intro t ht s hs he
    by_cases htmid : t ≤ 1 / 2
    · by_cases hsmid : s ≤ 1 / 2
      · rw [hFleft t htmid, hFleft s hsmid] at he
        have htI : 2 * t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1]
        have hsI : 2 * s ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hs.1]
        have hts := hp.bijOn.injOn htI hsI he
        linarith
      · exact (hcross ht hs htmid (not_le.mp hsmid) he).elim
    · by_cases hsmid : s ≤ 1 / 2
      · exact (hcross hs ht hsmid (not_le.mp htmid) he.symm).elim
      · rw [hFright t (not_le.mp htmid).le, hFright s (not_le.mp hsmid).le] at he
        have htI : 2 - 2 * t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.2]
        have hsI : 2 - 2 * s ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hs.2]
        have hts := hq.bijOn.injOn htI hsI he
        linarith
  have hFimg : F '' Icc (0 : ℝ) 1 = J := by
    change pathArc ℓ = pathArc p ∪ pathArc q
    rw [pathArc_eq_image_range]
    change ((↑) : M → E) '' range (p.trans q.symm) = pathArc p ∪ pathArc q
    rw [Path.trans_range, image_union, Path.symm_range,
      ← pathArc_eq_image_range p, ← pathArc_eq_image_range q]
  have hFcont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (continuous_subtype_val.comp ℓ.continuous_extend).continuousOn
  have hF01 : F 0 = F 1 :=
    (congrArg Subtype.val ℓ.extend_zero).trans (congrArg Subtype.val ℓ.extend_one).symm
  obtain ⟨e, he⟩ := exists_loopCircle_homeomorph_of_loop hJ.isPolyhedron.isCompact
    (m := id) continuous_id.continuousOn (injOn_id J) hFcont
    (by rw [image_id]; exact hFimg) hFinj hF01
  let j : C(J, M) := ContinuousMap.inclusion
    (union_subset (pathArc_subset p) (pathArc_subset q))
  let eC : C(loopCircle, J) := ⟨e, e.continuous⟩
  let eiC : C(J, loopCircle) := ⟨e.symm, e.symm.continuous⟩
  have heq : j.comp eC = pathToCircle ℓ := by
    apply ContinuousMap.ext
    intro θ
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective θ
    apply Subtype.ext
    change (e (((t : ℝ) : loopCircle)) : E) =
      (pathToCircle ℓ (((t : ℝ) : loopCircle)) : E)
    rw [pathToCircle_coe]
    exact (he (t : ℝ) t.property).trans (congrArg Subtype.val (ℓ.extend_extends' t))
  have hℓnull : (pathToCircle ℓ).Nullhomotopic :=
    (pathToCircle_nullhomotopic_iff ℓ).mpr
      ((hhom.hcomp (Path.Homotopic.refl q.symm)).trans (Path.Homotopic.trans_symm q))
  have heNull : (j.comp eC).Nullhomotopic := by
    rw [heq]
    exact hℓnull
  have hjNull := heNull.comp_left eiC
  have hcomp : (j.comp eC).comp eiC = j := by
    apply ContinuousMap.ext
    intro z
    change j (e (e.symm z)) = j z
    rw [e.apply_symm_apply]
  rw [hcomp] at hjNull
  exact ⟨hJ, hjNull⟩

/-- An actual disk is constructed inside the same target from the
two actual boundary arcs.  The entire disk meets the intrinsic
boundary exactly in their prescribed union. -/
theorem exists_proper_disk_of_homotopic_pl_arcs
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    {x y : K.space} (p q : Path x y)
    (hp : IsPLHomeomorphOn (pathValue p) (Icc (0 : ℝ) 1) (pathArc p))
    (hq : IsPLHomeomorphOn (pathValue q) (Icc (0 : ℝ) 1) (pathArc q))
    (hinter : pathArc p ∩ pathArc q = {(x : E), (y : E)})
    (hhom : p.Homotopic q)
    (hboundary : pathArc p ∪ pathArc q ⊆ (boundaryComplex 3 K).space) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ K.space ∧ D ∩ (boundaryComplex 3 K).space = pathArc p ∪ pathArc q ∧
      r '' stdSimplexBoundary 2 = pathArc p ∪ pathArc q := by
  obtain ⟨hJ, hJnull⟩ := isPLSphere_and_null_of_homotopic_arcs p q hp hq hinter hhom
  obtain ⟨γ, hγ⟩ := hJ
  obtain ⟨D, r, hr, hDK, hDB, heq⟩ :=
    MarkedNullBoundaryDisk.exists_proper_disk_of_null_boundary_circle K hK hor hγ
      hboundary hJnull
  exact ⟨D, r, hr, hDK, hDB, heq.image_eq.trans hγ.bijOn.image_eq⟩

end RauzyN4.TwoArcNullBoundaryDisk
