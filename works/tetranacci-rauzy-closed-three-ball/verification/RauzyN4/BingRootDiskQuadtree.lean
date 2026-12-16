import RauzyN4.BingParameterRootDisks
import RauzyN4.R148PlanarDiskModel

/-! A single four-child refinement of each genuine root disk. Coordinates
are transported once through an entire square and the original disk chart. -/
noncomputable section
open Set Metric Filter Topology DifferentialGeometry.Topology
namespace RauzyN4.BingRootDiskQuadtree
open BingParameterRootDisks
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
abbrev Square := Schoenflies.Plane.closedSquare (0 : P2) 1
abbrev Q := ↥Square
abbrev Letter := Fin 2 → Bool
private def diskChart : Q ≃ₜ D2 := by
  let h := R148PlanarDiskModel.exists_square_disk_ambient
  exact (h.choose.image Square).trans (Homeomorph.setCongr h.choose_spec.1)
private theorem inSquare (x : P2) : x ∈ Square ↔ ∀ j : Fin 2, |x j| ≤ 1 := by
  rw [Schoenflies.mem_closedSquare_zero_one]
  change max |x 0| |x 1| ≤ 1 ↔ _
  rw [max_le_iff]
  constructor
  · intro h j
    fin_cases j <;> first | exact h.1 | exact h.2
  · exact fun h => ⟨h 0,h 1⟩
private def corner (a : Letter) : P2 := WithLp.toLp 2 (fun j => if a j then (1 : ℝ) else -1)
private def part (a : Letter) (x : P2) : P2 := (1/2 : ℝ) • (x + corner a)
private theorem part_val (a : Letter) (x : P2) (j : Fin 2) :
    part a x j = (x j + (if a j then 1 else -1))/2 := by
  change (1/2 : ℝ) * (x j + (if a j then 1 else -1)) = _
  ring
private def halfMap (a : Letter) : C(Q,Q) where
  toFun x := ⟨part a x.val,(inSquare _).mpr (by
    intro j
    have hb := abs_le.mp ((inSquare _).mp x.property j)
    rw [part_val,abs_le]
    cases a j <;> simp only [Bool.false_eq_true, if_false,if_true] <;> constructor <;> linarith)⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold part; fun_prop
private theorem half_cover (x : Q) : ∃ a : Letter, ∃ z : Q, halfMap a z = x := by
  let a : Letter := fun j => if 0 ≤ x.val j then true else false
  let v : P2 := (2 : ℝ) • x.val - corner a
  have coord (j : Fin 2) : v j = 2 * x.val j - (if a j then 1 else -1) := rfl
  have hv : v ∈ Square := (inSquare _).mpr (by
    intro j
    have hb := abs_le.mp ((inSquare _).mp x.property j)
    rw [coord,abs_le]
    by_cases hj : 0 ≤ x.val j <;> constructor <;> simp [a,hj] <;> linarith [hb.1,hb.2])
  refine ⟨a,⟨v,hv⟩,Subtype.ext ?_⟩
  apply PiLp.ext
  intro j
  change part a v j = x.val j
  rw [part_val,coord]
  ring
private local instance : CompactSpace Q := by
  let : CompactSpace D2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact diskChart.symm.compactSpace
private theorem half_dist (a : Letter) (x y : Q) :
    dist (halfMap a x) (halfMap a y) = (1/2 : ℝ) * dist x y := by
  change dist (part a x.val) (part a y.val) = (1/2 : ℝ) * dist x.val y.val
  simp only [part,dist_smul₀,dist_add_right]
  norm_num
private def word (w : List Letter) : C(Q,Q) :=
  List.rec (ContinuousMap.id Q) (fun a _ (previous : C(Q,Q)) => previous.comp (halfMap a)) w
private theorem word_dist (w : List Letter) : ∀ x y : Q,
    dist (word w x) (word w y) = (1/2 : ℝ)^w.length * dist x y := by
  induction w with
  | nil => intro x y; simp [word]
  | cons a w ih =>
    intro x y
    change dist (word w (halfMap a x)) (word w (halfMap a y)) = _
    rw [ih,half_dist,List.length_cons,pow_succ]
    ring
private def plot (r : Fin 12) : C(Q,S2) :=
  ⟨fun x => ((diskChart.trans (rootDiskChart r)) x : S2),
    continuous_subtype_val.comp (diskChart.trans (rootDiskChart r)).continuous⟩
private theorem plot_emb (r : Fin 12) : IsEmbedding (plot r) :=
  IsEmbedding.subtypeVal.comp (diskChart.trans (rootDiskChart r)).isEmbedding
def node (r : Fin 12) (w : List Letter) : Set S2 := range ((plot r).comp (word w))
def nodeChart (r : Fin 12) (w : List Letter) : D2 ≃ₜ ↥(node r w) := by
  have inj : Function.Injective (word w) := by
    intro x y h
    have hd := word_dist w x y
    rw [h,dist_self] at hd
    exact dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (by positivity))
  have en := (plot_emb r).comp ((word w).continuous.isClosedEmbedding inj).isEmbedding
  exact diskChart.symm.trans en.toHomeomorph
theorem node_closed (r : Fin 12) (w : List Letter) : IsClosed (node r w) :=
  (isCompact_range ((plot r).comp (word w)).continuous).isClosed
instance node_contractible (r : Fin 12) (w : List Letter) : ContractibleSpace ↥(node r w) := by
  let : ContractibleSpace D2 := (convex_closedBall (0 : P2) 1).contractibleSpace
    ⟨0,mem_closedBall_self (by norm_num)⟩
  exact (nodeChart r w).symm.contractibleSpace
theorem node_nil (r : Fin 12) : node r [] = rootDisk r := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ((diskChart.trans (rootDiskChart r)) x).property
  · intro hy
    obtain ⟨x,hx⟩ := (diskChart.trans (rootDiskChart r)).surjective ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩
theorem node_sub (r : Fin 12) (a : Letter) (w : List Letter) : node r (a::w) ⊆ node r w := by
  rintro _ ⟨z,rfl⟩
  exact ⟨halfMap a z,rfl⟩
theorem node_children (r : Fin 12) (w : List Letter) (q : S2) (hq : q ∈ node r w) :
    ∃ a : Letter, q ∈ node r (a::w) := by
  obtain ⟨x,rfl⟩ := hq
  obtain ⟨a,z,hz⟩ := half_cover x
  exact ⟨a,z,congrArg (fun v : Q => plot r (word w v)) hz⟩
private theorem mesh_one {Y : Type*} [PseudoMetricSpace Y] (g : C(S2,Y)) (r : Fin 12)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ w : List Letter, N ≤ w.length →
      ∀ x ∈ node r w, ∀ y ∈ node r w, dist (g x) (g y) < ε := by
  obtain ⟨δ,hδ,modulus⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (g.comp (plot r)).continuous) ε hε
  let d := diam (univ : Set Q)
  have lim : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * d) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ)<1)).mul_const d
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const hδ)
  refine ⟨N,?_⟩
  rintro w hw _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  apply modulus
  rw [word_dist]
  have hxy : dist x y ≤ d := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans_lt (hN w.length hw)

theorem all_roots_mesh {Y : Type*} [PseudoMetricSpace Y] (g : C(S2,Y)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r (w : List Letter), N ≤ w.length →
      ∀ x ∈ node r w, ∀ y ∈ node r w, dist (g x) (g y) < ε := by
  choose N hN using fun r => mesh_one g r ε hε
  refine ⟨Finset.univ.sup N,?_⟩
  intro r w hw
  exact hN r w ((Finset.le_sup (f := N) (Finset.mem_univ r)).trans hw)

theorem exists_address (r : Fin 12) {q : S2} (hq : q ∈ rootDisk r) :
    ∃ w : ℕ → List Letter, w 0 = [] ∧ (∀ n, q ∈ node r (w n)) ∧
      (∀ n, ∃ a, w (n+1) = a :: w n) ∧ ∀ n, (w n).length = n := by
  let W := {w : List Letter // q ∈ node r w}
  let step (p : W) : W := ⟨(node_children r p.val q p.property).choose :: p.val,
    (node_children r p.val q p.property).choose_spec⟩
  let z : W := ⟨[],(node_nil r).symm ▸ hq⟩
  let p : ℕ → W := Nat.rec z (fun _ u => step u)
  refine ⟨fun n => (p n).val,rfl,fun n => (p n).property,fun n => ⟨_,rfl⟩,?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih => change (p n).val.length + 1 = n+1; rw [ih]
theorem address_iInter (r : Fin 12) (w : ℕ → List Letter) (q : S2)
    (hl : ∀ n, (w n).length = n) (hq : ∀ n, q ∈ node r (w n)) :
    (⋂ n, node r (w n)) = {q} := by
  ext y
  constructor
  · intro hy
    change y = q
    by_contra h
    obtain ⟨N,hN⟩ := all_roots_mesh (ContinuousMap.id S2) _ (dist_pos.mpr h)
    exact (lt_irrefl (dist y q)) (hN r (w N) (hl N).symm.le y (mem_iInter.mp hy N) q (hq N))
  · intro hy
    rcases mem_singleton_iff.mp hy with rfl
    exact mem_iInter.mpr hq
end RauzyN4.BingRootDiskQuadtree
