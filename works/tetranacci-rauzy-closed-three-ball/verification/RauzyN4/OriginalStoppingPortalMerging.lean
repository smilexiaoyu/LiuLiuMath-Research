import RauzyN4.OriginalStoppingPortalPaths

/-! A conditional finite-cell bridge for the actual original interior.

The edge relation below is deliberately geometric: an edge is witnessed by a
real point in the closed intersection of two complete source cells which also
lies in the original interior.  It is not a graph-count or finite-automaton
predicate.  A `ReflTransGen` route of such edges is then converted to a path in
`interior (planeTranslate 0) ∩ Metric.ball x ε` by the accepted portal-path
lemmas.  The final M0 theorem is only a sufficient criterion: it does not
assert that the frozen certificate supplies its hypotheses.
-/
noncomputable section
open Set Filter Topology Relation
open scoped Classical
namespace RauzyN4.OriginalStopping
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/- A real portal is a point of the complete closed-cell overlap and of the
   original open interior.  The ball is supplied separately by the finite
   family enclosure, so this definition does not silently turn a closed
   overlap into an interior point. -/
def realInteriorPortal (a b : Blocks) : Prop :=
  ∃ p : stablePlane,
    p ∈ (planeCell a ∩ planeCell b) ∩ interior (planeTranslate 0)

theorem realInteriorPortal_symm {a b : Blocks} :
    realInteriorPortal a b → realInteriorPortal b a := by
  rintro ⟨p, hp⟩
  exact ⟨p, ⟨hp.1.2, hp.1.1⟩, hp.2⟩

/- The relation remembers the finite candidate family at both endpoints.  A
   spanning tree certificate can therefore be consumed directly as a
   `Relation.ReflTransGen` proof without making any global graph assertion. -/
def portalRelation (C : Finset Blocks) (a b : Blocks) : Prop :=
  a ∈ C ∧ b ∈ C ∧ realInteriorPortal a b

theorem portalRelation_symm (C : Finset Blocks) {a b : Blocks} :
    portalRelation C a b → portalRelation C b a := by
  rintro ⟨ha, hb, hp⟩
  exact ⟨hb, ha, realInteriorPortal_symm hp⟩

/- One edge gives the required path for arbitrary interior endpoints in the
   two endpoint cells, provided every candidate cell is already inside the
   prescribed metric ball. -/
theorem realInteriorPortal_joinedIn
    (x : stablePlane) (ε : ℝ) (a b : Blocks)
    (ha : planeCell a ⊆ Metric.ball x ε)
    (hb : planeCell b ⊆ Metric.ball x ε)
    (hportal : realInteriorPortal a b)
    {y z : stablePlane}
    (hy : y ∈ planeCell a ∩ interior (planeTranslate 0))
    (hz : z ∈ planeCell b ∩ interior (planeTranslate 0)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  rcases hportal with ⟨p, hp⟩
  exact planeCells_portal_all_points_joinedIn ε x a b ha hb hp hy hz

/- A finite route is converted edge by edge.  The reflexive case uses the
   path-connected interior of one complete source cell; the tail case uses
   the actual portal witness at the new edge as the intermediate point. -/
theorem portal_route_joinedIn
    (x : stablePlane) (ε : ℝ) (C : Finset Blocks)
    (hball : ∀ c ∈ C, planeCell c ⊆ Metric.ball x ε)
    {a b : Blocks} (ha : a ∈ C)
    (hroute : Relation.ReflTransGen (portalRelation C) a b)
    {y z : stablePlane}
    (hy : y ∈ planeCell a ∩ interior (planeTranslate 0))
    (hz : z ∈ planeCell b ∩ interior (planeTranslate 0)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  have go : ∀ {u v : Blocks}, u ∈ C →
      Relation.ReflTransGen (portalRelation C) u v →
      ∀ {s t : stablePlane},
        s ∈ planeCell u ∩ interior (planeTranslate 0) →
        t ∈ planeCell v ∩ interior (planeTranslate 0) →
        JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) s t := by
    intro u v hu huv
    induction huv with
    | refl =>
        intro s t hs ht
        exact planeCell_open_part_joinedIn ε x u (hball u hu) hs ht
    | @tail v w huv hvw ih =>
        intro s t hs ht
        rcases hvw with ⟨hv, hw, hportal⟩
        rcases hportal with ⟨p, hp⟩
        have hpv : p ∈ planeCell v ∩ interior (planeTranslate 0) :=
          ⟨hp.1.1, hp.2⟩
        exact (ih hs hpv).trans
          (realInteriorPortal_joinedIn x ε v w (hball v hv) (hball w hw)
            ⟨p, hp⟩ hpv ht)
  exact go ha hroute hy hz

/- The accepted all-alias star theorem, restricted to original-interior points,
   supplies the positive non-hit radius needed by M0. -/
theorem hitStar_originalInterior_cover_radius (n : ℕ) (x : stablePlane) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : stablePlane, y ∈ interior (planeTranslate 0) →
        dist y x < δ →
          ∃ a : Blocks, a ∈ hitStar n x ∧ y ∈ planeCell a := by
  obtain ⟨δ, hδ, hcover⟩ := hitStar_covers_nearby_original_points n x
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  have hy0 : y ∈ planeTranslate 0 := interior_subset hy
  obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp (hcover ⟨hy0, hdist⟩)
  exact ⟨a, ha, hya⟩

/- The accepted stopping-layer enclosure gives the special-case ball bound for
   the un-enlarged all-alias star.  An enlarged candidate family must provide
   its own `hball` field; it cannot be inferred from graph connectivity. -/
theorem hitStar_cells_subset_ball
    (n : ℕ) (x : stablePlane) (ε : ℝ)
    (hε : (1 / 9 : ℝ)^n * 18 < ε) :
    ∀ a ∈ hitStar (16*n) x,
      planeCell a ⊆ Metric.ball x ε := by
  intro a ha
  have hclosed : planeCell a ⊆
      Metric.closedBall x ((1 / 9 : ℝ)^n * 18) := by
    intro y hy
    apply hitStar_union_subset_closedBall n x
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩
  exact hclosed.trans (Metric.closedBall_subset_ball hε)

theorem hitStar_mem_stopsAt
    (n : ℕ) (x : stablePlane) {a : Blocks}
    (ha : a ∈ hitStar n x) : StopsAt n a := by
  exact (mem_stoppingWords n a).mp ((mem_hitStar n x a).mp ha).1

/- A finite-family version with a separate endpoint family M and routing family
   C.  Taking M=C gives the direct tree criterion; taking M=hitStar and C a
   larger finite family is the optional enlargement used by the M0 statement. -/
theorem finite_portal_cover_merges
    (x : stablePlane) (ε δ : ℝ) (M C : Finset Blocks)
    (hMsub : ∀ a ∈ M, a ∈ C)
    (hcover : ∀ y : stablePlane,
      y ∈ interior (planeTranslate 0) → dist y x < δ →
        ∃ a : Blocks, a ∈ M ∧ y ∈ planeCell a)
    (hball : ∀ c ∈ C, planeCell c ⊆ Metric.ball x ε)
    (hroute : ∀ a, a ∈ C → ∀ b, b ∈ C →
      Relation.ReflTransGen (portalRelation C) a b)
    {y z : stablePlane}
    (hy : y ∈ interior (planeTranslate 0))
    (hz : z ∈ interior (planeTranslate 0))
    (hyd : dist y x < δ) (hzd : dist z x < δ) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  obtain ⟨a, haM, hya⟩ := hcover y hy hyd
  obtain ⟨b, hbM, hzb⟩ := hcover z hz hzd
  exact portal_route_joinedIn x ε C hball (hMsub a haM)
    (hroute a (hMsub a haM) b (hMsub b hbM)) ⟨hya, hy⟩ ⟨hzb, hz⟩

/- Exact target requested by the M0 bridge.  The criterion below is
   conditional: it asks for a positive-radius finite endpoint cover M, an
   optional enlarged routing family C of complete stopping cells, a genuine
   ball enclosure, and a real-portal route for every pair in C. -/
def originalInteriorM0 : Prop :=
  ∀ x : stablePlane, x ∈ planeTranslate 0 →
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y z : stablePlane,
      y ∈ interior (planeTranslate 0) →
      z ∈ interior (planeTranslate 0) →
      dist y x < δ → dist z x < δ →
      JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z

theorem originalInteriorM0_of_finite_portal_cover
    (hcriterion :
      ∀ x : stablePlane, x ∈ planeTranslate 0 →
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, ∃ M C : Finset Blocks,
          (∀ c ∈ C, StopsAt (16*n) c) ∧
          (∀ a ∈ M, a ∈ C) ∧
          (∀ c ∈ C, planeCell c ⊆ Metric.ball x ε) ∧
          (∀ y : stablePlane,
            y ∈ interior (planeTranslate 0) → dist y x < δ →
              ∃ a : Blocks, a ∈ M ∧ y ∈ planeCell a) ∧
          (∀ a, a ∈ C → ∀ b, b ∈ C →
            Relation.ReflTransGen (portalRelation C) a b)) :
    originalInteriorM0 := by
  intro x hx ε hε
  obtain ⟨δ, hδ, n, M, C, hcomplete, hMsub, hball, hcover, hroute⟩ :=
    hcriterion x hx ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y z hy hz hyd hzd
  exact finite_portal_cover_merges x ε δ M C hMsub hcover hball hroute
    hy hz hyd hzd

/- The accepted all-alias star supplies M and the positive δ.  The certificate
   is only for the optional enlarged C: it explicitly carries completeness,
   ball containment, and the real-portal route.  No existence of such C is
   asserted here. -/
structure HitStarPortalCertificate
    (x : stablePlane) (ε : ℝ) (n : ℕ) (C : Finset Blocks) : Prop where
  contains_hitStar : ∀ a, a ∈ hitStar (16*n) x → a ∈ C
  complete : ∀ c, c ∈ C → StopsAt (16*n) c
  inside_ball : ∀ c, c ∈ C → planeCell c ⊆ Metric.ball x ε
  portal_route : ∀ a, a ∈ C → ∀ b, b ∈ C →
    Relation.ReflTransGen (portalRelation C) a b

theorem local_originalInteriorM0_of_hitStar_portal_certificate
    (x : stablePlane) (hx : x ∈ planeTranslate 0)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) (C : Finset Blocks)
    (hC : HitStarPortalCertificate x ε n C) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y z : stablePlane,
        y ∈ interior (planeTranslate 0) →
        z ∈ interior (planeTranslate 0) →
        dist y x < δ → dist z x < δ →
        JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  obtain ⟨δ, hδ, hcover⟩ := hitStar_originalInterior_cover_radius (16*n) x
  refine ⟨δ, hδ, ?_⟩
  intro y z hy hz hyd hzd
  exact finite_portal_cover_merges x ε δ (hitStar (16*n) x) C
    (fun a ha => hC.contains_hitStar a ha)
    (fun w hw hwd => by
      obtain ⟨a, ha, hwa⟩ := hcover w hw hwd
      exact ⟨a, ha, hwa⟩)
    hC.inside_ball hC.portal_route hy hz hyd hzd

/- Global conditional criterion.  It is the exact place where a frozen finite
   certificate would have to instantiate all actual source cells and every
   real portal tree; this theorem deliberately does not claim that it does. -/
theorem originalInteriorM0_of_hitStar_portal_certificates
    (hcertificate :
      ∀ x : stablePlane, x ∈ planeTranslate 0 →
      ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, ∃ C : Finset Blocks,
          HitStarPortalCertificate x ε n C) :
    originalInteriorM0 := by
  apply originalInteriorM0_of_finite_portal_cover
  intro x hx ε hε
  obtain ⟨n, C, hC⟩ := hcertificate x hx ε hε
  obtain ⟨δ, hδ, hcover⟩ := hitStar_originalInterior_cover_radius (16*n) x
  refine ⟨δ, hδ, n, hitStar (16*n) x, C, hC.complete, ?_,
    hC.inside_ball, ?_, hC.portal_route⟩
  · intro a ha
    exact hC.contains_hitStar a ha
  · intro y hy hyd
    obtain ⟨a, ha, hya⟩ := hcover y hy hyd
    exact ⟨a, ha, hya⟩

end RauzyN4.OriginalStopping
