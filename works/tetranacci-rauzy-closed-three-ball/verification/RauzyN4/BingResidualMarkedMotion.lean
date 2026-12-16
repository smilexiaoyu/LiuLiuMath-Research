import RauzyN4.BingCalibratedDenseCarriers
import Mathlib.Topology.GDelta.Basic

/-! Residual block recurrence for the same calibrated ambient maps and their
own inverses. The length of a successful block can be prescribed as a
function of its starting time. Each residual point chooses its own times. -/
noncomputable section
open Set Metric Filter Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingResidualMarkedMotion
open BingSphereLabelBarrier (E S2)
open BingOriginalDenseMarks R148ActualEuclideanBoundarySphere BingActualFixedWordThreeColor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The block includes both stages n and n+length n. -/
def blockSet {X : Type*} (W : ℕ → Set X) (length : ℕ → ℕ) : Set X :=
  ⋂ N : ℕ, ⋃ n : {n : ℕ // N ≤ n}, ⋂ j : Fin (length n.val + 1), W (n.val + j.val)

theorem mem_blockSet {X : Type*} {W : ℕ → Set X} {length : ℕ → ℕ} {x : X} :
    x ∈ blockSet W length ↔ ∀ N : ℕ, ∃ n ≥ N, ∀ j ≤ length n, x ∈ W (n+j) := by
  constructor
  · intro hx N
    obtain ⟨n,h⟩ := mem_iUnion.mp (mem_iInter.mp hx N)
    exact ⟨n.val,n.property,fun j hj => mem_iInter.mp h ⟨j,Nat.lt_succ_of_le hj⟩⟩
  · intro h
    apply mem_iInter.mpr
    intro N
    obtain ⟨n,hn,hit⟩ := h N
    exact mem_iUnion.mpr ⟨⟨n,hn⟩,mem_iInter.mpr (fun j => hit j.val (Nat.le_of_lt_succ j.isLt))⟩

theorem residual_of_eventual_on_dense {X : Type*} [TopologicalSpace X]
    {D : Set X} (hd : Dense D) (W : ℕ → Set X) (ho : ∀ n, IsOpen (W n))
    (he : ∀ x ∈ D, ∀ᶠ n in atTop, x ∈ W n) (length : ℕ → ℕ) :
    IsGδ (blockSet W length) ∧ Dense (blockSet W length) ∧ D ⊆ blockSet W length := by
  have inc : D ⊆ blockSet W length := by
    intro x hx
    obtain ⟨M,hM⟩ := eventually_atTop.mp (he x hx)
    exact mem_blockSet.mpr fun N => ⟨max N M,le_max_left _ _,
      fun j _ => hM _ ((le_max_right N M).trans (Nat.le_add_right _ _))⟩
  refine ⟨IsGδ.iInter_of_isOpen (fun N => isOpen_iUnion (fun n : {n : ℕ // N ≤ n} =>
    isOpen_iInter_of_finite (fun j : Fin (length n.val+1) => ho (n.val+j.val)))),hd.mono inc,inc⟩

/-- The selected intervals share neither a stage nor an endpoint. -/
theorem exists_disjoint_good_blocks {X : Type*} {W : ℕ → Set X} {length : ℕ → ℕ} {x : X}
    (hx : x ∈ blockSet W length) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, k i + length (k i) < k (i+1)) ∧
      ∀ i j, j ≤ length (k i) → x ∈ W (k i + j) := by
  choose start after good using mem_blockSet.mp hx
  let k : ℕ → ℕ := Nat.rec (start 0) (fun _ n => start (n + length n + 1))
  have gap (i : ℕ) : k i + length (k i) < k (i+1) := after _
  have hits (i : ℕ) : ∀ j ≤ length (k i), x ∈ W (k i+j) := by
    cases i with
    | zero => exact good 0
    | succ i => exact good (k i + length (k i) + 1)
  exact ⟨k,strictMono_nat_of_lt_succ (fun i => (Nat.le_add_right _ _).trans_lt (gap i)),gap,hits⟩

def TwoWay (G : ℕ → E ≃ₜ E) (n : ℕ) (p : S2) (r : ℝ) : Prop :=
  dist (G n (p:E)) (boundaryEmbedding p) < r ∧
    dist ((G n).symm (boundaryEmbedding p)) (p:E) < r

theorem twoWay_mono {G : ℕ → E ≃ₜ E} {n : ℕ} {p : S2} {r s : ℝ}
    (h : TwoWay G n p r) (h' : r ≤ s) : TwoWay G n p s :=
  ⟨h.1.trans_le h',h.2.trans_le h'⟩

private theorem twoWay_open (G : ℕ → E ≃ₜ E) (n : ℕ) (r : ℝ) :
    IsOpen {p : S2 | TwoWay G n p r} := by
  exact (isOpen_lt (((G n).continuous.comp continuous_subtype_val).dist boundaryEmbedding.continuous)
    continuous_const).inter (isOpen_lt (((G n).symm.continuous.comp boundaryEmbedding.continuous).dist
      continuous_subtype_val) continuous_const)

/-- This consumes an already chosen history without extracting or changing
its ambient maps, the marked source points or the error budget. -/
theorem residual_for_history (G : ℕ → E ≃ₜ E) (b : ℕ → ℝ) (length : ℕ → ℕ)
    (marks : ∀ i, ∀ᶠ n in atTop, TwoWay G n (sphereParameter i) (b n)) :
    ∃ R : Set S2, IsGδ R ∧ Dense R ∧ range sphereParameter ⊆ R ∧
      (∀ p ∈ R, ∀ N, ∃ n ≥ N, ∀ j ≤ length n, TwoWay G (n+j) p (b (n+j))) ∧
      ∀ p ∈ R, ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, k i + length (k i) < k (i+1)) ∧
        ∀ i j, j ≤ length (k i) → TwoWay G (k i+j) p (b (k i+j)) := by
  let W (n : ℕ) : Set S2 := {p | TwoWay G n p (b n)}
  obtain ⟨hg,hd,hi⟩ := residual_of_eventual_on_dense denseRange_sphereParameter W
    (fun n => twoWay_open G n (b n)) (by rintro _ ⟨i,rfl⟩; exact marks i) length
  exact ⟨blockSet W length,hg,hd,hi,fun _ h => mem_blockSet.mp h,
    fun _ h => exists_disjoint_good_blocks h⟩

theorem tolerance_blocks {G : ℕ → E ≃ₜ E} {b : ℕ → ℝ} {length : ℕ → ℕ} {p : S2}
    (hz : Tendsto b atTop (𝓝 0))
    (recurs : ∀ N, ∃ n ≥ N, ∀ j ≤ length n, TwoWay G (n+j) p (b (n+j))) :
    ∀ ε > 0, ∀ N, ∃ n ≥ N, ∀ j ≤ length n, TwoWay G (n+j) p ε := by
  intro ε hε N
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hz.eventually_lt_const hε)
  obtain ⟨n,hn,good⟩ := recurs (max N M)
  exact ⟨n,(le_max_left _ _).trans hn,fun j hj => twoWay_mono (good j hj)
    (hM _ (((le_max_right N M).trans hn).trans (Nat.le_add_right n j))).le⟩

/-- This version accepts qualitative limits at the original marks. The
residual set is chosen before the precision sequence requested on its
disjoint blocks. -/
theorem residual_for_mark_limits (G : ℕ → E ≃ₜ E) (length : ℕ → ℕ)
    (marks : ∀ i ε, 0 < ε → ∀ᶠ n in atTop, TwoWay G n (sphereParameter i) ε) :
    ∃ R : Set S2, IsGδ R ∧ Dense R ∧ range sphereParameter ⊆ R ∧
      (∀ p ∈ R, ∀ ε > 0, ∀ N, ∃ n ≥ N, ∀ j ≤ length n, TwoWay G (n+j) p ε) ∧
      ∀ p ∈ R, ∀ c : ℕ → ℝ, (∀ i, 0 < c i) →
        ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, k i + length (k i) < k (i+1)) ∧
          ∀ i j, j ≤ length (k i) → TwoWay G (k i+j) p (c i) := by
  have one (m : ℕ) := residual_for_history G (fun _ => 1 / ((m : ℝ)+1)) length
    (fun i => marks i _ (by positivity))
  choose V hg _ hi hits _ using one
  let R : Set S2 := ⋂ m, V m
  have inc : range sphereParameter ⊆ R := fun _ h => mem_iInter.mpr (fun m => hi m h)
  have allHits (p : S2) (hp : p ∈ R) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
      ∃ n ≥ N, ∀ j ≤ length n, TwoWay G (n+j) p ε := by
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n,hn,hit⟩ := hits m p (mem_iInter.mp hp m) N
    exact ⟨n,hn,fun j hj => twoWay_mono (hit j hj) hm.le⟩
  refine ⟨R,IsGδ.iInter hg,Dense.mono inc denseRange_sphereParameter,inc,allHits,?_⟩
  intro p hp c hc
  choose start after good using fun i N => allHits p hp (c i) (hc i) N
  let k : ℕ → ℕ := Nat.rec (start 0 0) (fun i n => start (i+1) (n+length n+1))
  have gap (i : ℕ) : k i + length (k i) < k (i+1) := after (i+1) _
  have fit (i : ℕ) : ∀ j ≤ length (k i), TwoWay G (k i+j) p (c i) := by
    cases i with
    | zero => exact good 0 0
    | succ i => exact good (i+1) (k i+length (k i)+1)
  exact ⟨k,strictMono_nat_of_lt_succ (fun i => (Nat.le_add_right _ _).trans_lt (gap i)),gap,fit⟩

/-- On the actual fixed-word boundary, each residual point admits its own
disjoint sequence of intervals. At every single time in each such interval
both errors obey the original time-dependent budget. -/
theorem exists_fixed_word_residual_motion (a : E) (ha : a ∈ fixedWordBoundaryᶜ)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) (L : ℕ → ℕ) :
    ∃ (G : ℕ → E ≃ₜ E) (R : Set S2),
      Pairwise (fun i j => Disjoint (G i '' sphere (0:E) 1) (G j '' sphere (0:E) 1)) ∧
      (∀ n, IsPLSphere 2 (G n '' sphere (0:E) 1) ∧
        G n '' sphere (0:E) 1 ⊆ connectedComponentIn fixedWordBoundaryᶜ a) ∧
      IsGδ R ∧ Dense R ∧ range sphereParameter ⊆ R ∧
      (∀ i ε, 0 < ε → ∀ᶠ n in atTop, TwoWay G n (sphereParameter i) ε) ∧
      (∀ n i, i ≤ n → TwoWay G n (sphereParameter i) (b n)) ∧
      (∀ p ∈ R, ∀ ε > 0, ∀ N, ∃ n ≥ N, ∀ j ≤ max (n*n) (L n), TwoWay G (n+j) p ε) ∧
      ∀ p ∈ R, ∃ k : ℕ → ℕ, StrictMono k ∧
        (∀ i, k i + max (k i*k i) (L (k i)) < k (i+1)) ∧
        ∀ i j, j ≤ max (k i*k i) (L (k i)) → TwoWay G (k i+j) p (b (k i+j)) := by
  obtain ⟨G,dis,side,_,step,tail⟩ :=
    BingCalibratedDenseCarriers.exists_summable_fixed_mark_motion a ha b hb hs
  have bounds (n i : ℕ) (hi : i ≤ n) : TwoWay G n (sphereParameter i) (b n) :=
    ⟨(step n i hi).1,(step n i hi).2.1⟩
  obtain ⟨R,hg,hd,hi,recurs,blocks⟩ := residual_for_history G b
    (fun n => max (n*n) (L n)) (fun i => (eventually_ge_atTop i).mono fun n hn => bounds n i hn)
  exact ⟨G,R,dis,side,hg,hd,hi,tail,bounds,fun p hp =>
    tolerance_blocks hs.tendsto_atTop_zero (recurs p hp),blocks⟩

end RauzyN4.BingResidualMarkedMotion
