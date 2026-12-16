import RauzyN4.BingPrepaidRayHistory

/-! The actual inside terminals bound strictly nested PL balls.  Any finite
interval can be simultaneously straightened to nested solid tetrahedra by
one ambient PL chart. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingNestedTerminalFlags
open BingTerminalHistory BingTerminalCollarSelection BingFirstRayLimit
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

def SolidTetrahedron (V : Set E) : Prop :=
  ∃ t : Finset E, AffineIndependent ℝ ((↑) : t → E) ∧ t.card = 4 ∧
    V = convexHull ℝ (t : Set E)

theorem SolidTetrahedron.convex {V : Set E} (h : SolidTetrahedron V) : Convex ℝ V := by
  obtain ⟨t,_,_,rfl⟩ := h
  exact convex_convexHull ℝ _

/-- Relative PL Schoenflies also straightens the entire solid. -/
theorem straighten_solid {D W : Set E} (hD : IsPLBall 3 D)
    (hW : Convex ℝ W) (ho : IsOpen W) (hDW : D ⊆ W) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id Wᶜ ∧
      SolidTetrahedron (g '' D) := by
  obtain ⟨t,g,ht,hcard,hg,hs,hfix⟩ :=
    hD.isPLSphere_frontier.isSimplyEmbedded.2 W hW ho
      (hD.isPolyhedron.isCompact.isClosed.frontier_subset.trans hDW)
  refine ⟨g,hg,hfix,t,ht,hcard,?_⟩
  have hi : (interior (g '' D)).Nonempty := by
    rw [← g.image_interior]
    exact hD.interior_nonempty.image g
  apply DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hD.isPolyhedron.isCompact.image g.continuous) hi
    (convex_convexHull ℝ _) (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  rwa [← g.image_frontier]

/-- A compact solid whose boundary lies inside a PL ball is contained
in its interior. -/
theorem subset_interior_of_frontier_subset {K D : Set E} (hK : IsCompact K)
    (hD : IsPLBall 3 D) (hi : frontier K ⊆ interior D) : K ⊆ interior D := by
  obtain ⟨g,_,_,hV⟩ := straighten_solid hD convex_univ isOpen_univ (subset_univ _)
  have hb : frontier (g '' K) ⊆ interior (g '' D) := by
    rw [← g.image_frontier, ← g.image_interior]
    exact image_mono hi
  have hk := DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_open
    (hK.image g.continuous) hV.convex.interior isOpen_interior hb
  rw [← g.image_interior] at hk
  exact (Set.image_subset_image_iff g.injective).mp hk

theorem actual_inside_filled_terminals {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) :
    ∃ D : ℕ → Set E, (∀ n, IsPLBall 3 (D n)) ∧
      (∀ n, frontier (D n) = (s n).selected.chosen.stage.terminal) ∧
      (∀ n, D n ⊆ euclideanInside) ∧ ∀ k m, k < m → D k ⊆ interior (D m) := by
  classical
  let T (n : ℕ) := (s n).selected.chosen.stage.terminal
  have ord := BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s
  choose D hD front _ split dis _ extConn _ using
    fun n : ℕ => (s n).selected.chosen.stage.isPLSphere.exists_isPLBall_complement_components
  have out (n : ℕ) : closure euclideanOutside ⊆ (D n)ᶜ := by
    have sub : closure euclideanOutside ⊆ (T n)ᶜ := by
      rw [closureOutside]
      exact compl_subset_compl.mpr (ord.inside n)
    rcases euclideanOutside_isConnected.closure.isPreconnected.subset_or_subset isOpen_interior
      (hD n).isPolyhedron.isClosed.isOpen_compl (dis n) (sub.trans (split n).subset) with hi | he
    · exact (closureOutside_not_isCompact ((hD n).isPolyhedron.isCompact.of_isClosed_subset
        isClosed_closure (hi.trans interior_subset))).elim
    · exact he
  have inBody (n : ℕ) : D n ⊆ euclideanInside := by
    have h := out n
    rw [closureOutside] at h
    exact compl_subset_compl.mp h
  refine ⟨D,hD,front,inBody,?_⟩
  intro k m hkm
  apply subset_interior_of_frontier_subset (hD k).isPolyhedron.isCompact (hD m)
  rw [front k]
  intro x hx
  have hp := ord.earlier_in_protection k m hkm hx
  have hx' := (ord.separates m).right_subset_compl hp
  rcases (split m).subset hx' with h | he
  · exact h
  · let y := boundaryEmbedding (BingOriginalDenseMarks.sphereParameter 0)
    have hy : y ∈ range boundaryEmbedding := mem_range_self _
    have hyE := out m (boundary_subset_closureOutside (boundaryEmbedding_range ▸ hy))
    have hE : (D m)ᶜ ⊆ (T m)ᶜ := subset_union_right.trans (split m).symm.subset
    exact ((ord.separates m).not_mem_connectedComponentIn hy hp
      ((extConn m).isPreconnected.subset_connectedComponentIn hyE hE he)).elim

/-- One chart realizes a whole finite flag. The induction works from the
outer terminal inward, using the interior of the next tetrahedron for support. -/
theorem simultaneous_tetrahedra (D : ℕ → Set E) (hD : ∀ n, IsPLBall 3 (D n))
    (nested : ∀ k m, k < m → D k ⊆ interior (D m)) (len k : ℕ) :
    ∃ H : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧
      ∀ i, k ≤ i → i ≤ k+len → SolidTetrahedron (H '' D i) := by
  induction len generalizing k with
  | zero =>
    obtain ⟨H,hH,_,hT⟩ := straighten_solid (hD k) convex_univ isOpen_univ (subset_univ _)
    refine ⟨H,hH,?_⟩
    intro i hki hik
    have : i = k := by omega
    simpa only [this] using hT
  | succ len ih =>
    obtain ⟨H,hH,hT⟩ := ih (k+1)
    let W := interior (H '' D (k+1))
    have hW : Convex ℝ W := (hT (k+1) le_rfl (by omega)).convex.interior
    have hDW : H '' D k ⊆ W := by
      dsimp only [W]
      rw [← H.image_interior]
      exact image_mono (nested k (k+1) (by omega))
    have hd : IsPLBall 3 (H '' D k) :=
      (hD k).of_isPLHomeomorphOn (hH.restrict (hD k).isPolyhedron (subset_univ _))
    obtain ⟨g,hg,fix,tet⟩ := straighten_solid hd hW isOpen_interior hDW
    refine ⟨H.trans g,hH.trans hg,?_⟩
    intro i hki hil
    change SolidTetrahedron ((g ∘ H) '' D i)
    rw [image_comp]
    rcases eq_or_lt_of_le hki with rfl | h
    · exact tet
    · have hi : k+1 ≤ i := by omega
      have contain : W ⊆ H '' D i := by
        apply interior_subset.trans
        apply image_mono
        rcases eq_or_lt_of_le hi with rfl | h'
        · exact Subset.rfl
        · exact (nested _ _ h').trans interior_subset
      have fixed : EqOn g id (H '' D i)ᶜ := fix.mono (compl_subset_compl.mpr contain)
      have heq := fixed.image_eq_self
      rw [g.image_compl] at heq
      rw [compl_inj_iff.mp heq]
      exact hT i hi (by omega)

/-- The simultaneous tetrahedral chart is on the actual paid inside
history, with the original terminal spheres as its prescribed interfaces. -/
theorem actual_finite_terminal_chart {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (k len : ℕ) :
    ∃ (H : E ≃ₜ E) (V : ℕ → Set E), IsPLHomeomorphOn H univ univ ∧
      (∀ i, k ≤ i → i ≤ k+len → SolidTetrahedron (V i)) ∧
      (∀ i, H '' (s i).selected.chosen.stage.terminal = frontier (V i)) ∧
      ∀ i j, i < j → V i ⊆ interior (V j) := by
  obtain ⟨D,hD,hfr,_,nest⟩ := actual_inside_filled_terminals ha s
  obtain ⟨H,hH,hV⟩ := simultaneous_tetrahedra D hD nest len k
  refine ⟨H,fun i => H '' D i,hH,hV,?_,?_⟩
  · intro i
    rw [← hfr, H.image_frontier]
  · intro i j hij
    rw [← H.image_interior]
    exact image_mono (nest i j hij)

end RauzyN4.BingNestedTerminalFlags
