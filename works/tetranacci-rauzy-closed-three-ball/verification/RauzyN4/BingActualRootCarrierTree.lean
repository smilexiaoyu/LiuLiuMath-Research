import RauzyN4.BingNestedLabelCarriers
import RauzyN4.BingLabelledInverseHistory
import RauzyN4.BingParameterRootDisks

/-! On each actual separating PL sphere the twelve original root disks have
connected carriers fixed before all their descendants are selected. -/
noncomputable section
open Set Filter Metric Topology DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingActualRootCarrierTree
open BingSphereLabelBarrier (S2 E)
open BingActualFixedWordThreeColor BingEssentialStageLabels R148ActualEuclideanBoundarySphere
open BingNestedLabelCarriers
open BingParameterRootDisks (rootDisk rootEdge)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
local notation "B" => fixedWordBoundary

private theorem cast_points {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)} {D D' : Set Y} (h : D = D') (c : Carrier f D) :
    (h ▸ c : Carrier f D').points = c.points := by cases h; rfl

/-- All descendants of a root use the same preselected connected parent.
Every vertex along a branch is compatible with its entire earlier history. -/
theorem exists_actual_root_carrier_tree (a : E) (ha : a ∈ Bᶜ)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (L : ∀ n, C(T n,S2)),
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, H n '' sphere (0 : E) 1 = T n) ∧
      (∀ n, IsPLSphere 2 (T n) ∧ T n ⊆ connectedComponentIn Bᶜ a) ∧
      (∀ n (x : T n), dist (x : E) (boundaryEmbedding (L n x)) < b n ∧
        ∀ i < n, dist ((H i).symm x) ((H i).symm (boundaryEmbedding (L n x))) < b n) ∧
      ∀ n, ∃ M : (r : Fin 12) → Carrier (L n) (rootDisk r),
        (∀ r, (L n) '' (M r).points = rootDisk r) ∧
        (∀ r (j : Fin 4), ∃ c : Carrier (L n) (rootEdge r j), c.points ⊆ (M r).points) ∧
        ∀ (r : Fin 12) (I : Type) (D : List I → Set S2) (_hroot : D [] = rootDisk r),
          (∀ p, IsClosed (D p)) → (∀ p, ContractibleSpace ↥(D p)) →
          (∀ i p, D (i::p) ⊆ D p) →
          ∃ C : (p : List I) → Carrier (L n) (D p),
            (C []).points = (M r).points ∧ (∀ p, (L n) '' (C p).points = D p) ∧
            (∀ i p, (C (i::p)).points ⊆ (C p).points) ∧
            ∀ (path : ℕ → List I) (_step : ∀ j, ∃ i, path (j+1) = i::path j)
              (y : S2), (∀ j, y ∈ D (path j)) →
              ∃ x : T n, (∀ j, x ∈ (C (path j)).points) ∧ L n x = y := by
  obtain ⟨W,_,_,R,T,H,hin,v,_,dis,himg,pl,sec,_,control⟩ :=
    BingLabelledInverseHistory.exists_fixed_word_labelled_inverse_history a ha b hb
  let L (n : ℕ) := restrictedLabel R (hin n)
  refine ⟨T,H,L,dis,himg,pl,control,?_⟩
  intro n
  let : CompactSpace ↥(T n) := isCompact_iff_compactSpace.mp (pl n).1.isPolyhedron.isCompact
  let M (r : Fin 12) := Classical.choice
    (has_sphere_carrier (L n) (v n) (sec n) (rootDisk r) (BingParameterRootDisks.rootDisk_closed r))
  refine ⟨M,fun r => (M r).image_eq,?_,?_⟩
  · intro r j
    obtain ⟨s,_,_,_,hedge⟩ := BingParameterRootDisks.rootEdge_shared r j
    exact (M r).child (BingParameterRootDisks.rootEdge_closed r j) (hedge ▸ inter_subset_left)
  · intro r I D hroot hc hd hsub
    let start : Carrier (L n) (D []) := hroot.symm ▸ M r
    have hstart : start.points = (M r).points := cast_points hroot.symm (M r)
    obtain ⟨C,h₀,hn⟩ := Carrier.refine_tree (L n) D hc hd hsub start
    refine ⟨C,(congrArg Carrier.points h₀).trans hstart,fun p => (C p).image_eq,hn,?_⟩
    intro path step y hy
    apply branch_fiber (L n) (D ∘ path) (fun j => C (path j)) _ hy
    intro j
    obtain ⟨i,he⟩ := step j
    change (C (path (j+1))).points ⊆ (C (path j)).points
    rw [he]
    exact hn i (path j)
end RauzyN4.BingActualRootCarrierTree
