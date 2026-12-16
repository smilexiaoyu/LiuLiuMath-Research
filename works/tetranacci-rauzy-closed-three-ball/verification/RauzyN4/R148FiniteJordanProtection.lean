import RauzyN4.R148BoundaryJordanTwoSides

/-! Finite simultaneous small Jordan enclosures in the ORIGINAL metric.
The data retain actual two-sided regions, not presumed topological disks.
Pairwise disjoint whole closures protect neighborhoods, not only sample points. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148FiniteJordanProtection
open R148BoundaryJordanTwoSides
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Existing actual Jordan-region data, with no disk/chart field. -/
structure Cell where
  circle : C(loopCircle,BoundarySpace)
  embedded : IsClosedEmbedding circle
  inside : Set BoundarySpace
  outside : Set BoundarySpace
  inside_open : IsOpen inside
  outside_open : IsOpen outside
  inside_pathConnected : IsPathConnected inside
  outside_pathConnected : IsPathConnected outside
  sides_disjoint : Disjoint inside outside
  sides_cover : inside ∪ outside = (range circle)ᶜ
  inside_frontier : frontier inside = range circle
  outside_frontier : frontier outside = range circle
  inside_closure : closure inside = outsideᶜ
  outside_closure : closure outside = insideᶜ

namespace Cell

def closed (D : Cell) : Set BoundarySpace := closure D.inside

theorem closed_isClosed (D : Cell) : IsClosed D.closed := isClosed_closure

theorem closed_isCompact (D : Cell) : IsCompact D.closed := by
  letI := boundarySpace_compactSpace
  exact isClosed_closure.isCompact

theorem closed_preconnected (D : Cell) : _root_.IsPreconnected D.closed :=
  D.inside_pathConnected.isConnected.isPreconnected.closure

theorem closed_nonempty (D : Cell) : D.closed.Nonempty :=
  D.inside_pathConnected.nonempty.mono subset_closure

theorem closed_compl_pathConnected (D : Cell) : IsPathConnected D.closedᶜ := by
  rw [closed,D.inside_closure,compl_compl]
  exact D.outside_pathConnected

end Cell

/-- The actual point-neighborhood theorem constructs all cell fields. -/
theorem exists_small_cell (p : BoundarySpace) (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ D : Cell, p ∈ D.inside ∧ D.closed ⊆ O := by
  obtain ⟨U,j,V,W,q,hU,hp,hUO,hpr,hJ,hJO,hn,hh,hdefV,hdefW,hV,hW,hpV,hqW,
    hVc,hWc,hd,hcov,hFV,hFW,hVk,hVU,hOW,hclV,hclW,hint,hun⟩ :=
    exists_original_jordan_two_sided_domain p O hO
  let J := (singularSubspaceInclusion (U \ {p})).comp j
  exact ⟨⟨J,hJ,V,W,hV,hW,hVc,hWc,hd,hcov,hFV,hFW,hclV,hclW⟩,hpV,hVU.trans hUO⟩

/-- Arbitrarily many prescribed distinct actual points receive pairwise
DISJOINT complete compact Jordan enclosures, each smaller than epsilon.
No existing cells, dimension bound, or geometric templates are inputs. -/
theorem exists_finite_small_cells {ι : Type} [Fintype ι]
    (x : ι → BoundarySpace) (hx : Function.Injective x)
    (O : Set BoundarySpace) (hO : IsOpen O) (hxO : ∀ i, x i ∈ O)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ι → Cell,
      (∀ i, x i ∈ (D i).inside ∧ (D i).closed ⊆ O ∧
        ∀ a ∈ (D i).closed, ∀ b ∈ (D i).closed, dist a b < ε) ∧
      ∀ i j, i ≠ j → Disjoint (D i).closed (D j).closed := by
  classical
  let R (i j : ι) : Set BoundarySpace :=
    if i = j then univ else Metric.ball (x i) (dist (x i) (x j) / 3)
  let P (i : ι) := (O ∩ Metric.ball (x i) (ε/2)) ∩ ⋂ j, R i j
  have hP (i : ι) : IsOpen (P i) :=
    (hO.inter Metric.isOpen_ball).inter (isOpen_iInter_of_finite (fun j => by
      by_cases hij : i = j
      · simp only [R,if_pos hij]; exact isOpen_univ
      · simp only [R,if_neg hij]; exact Metric.isOpen_ball))
  have hxP (i : ι) : x i ∈ P i := by
    refine ⟨⟨hxO i,?_⟩,mem_iInter.mpr ?_⟩
    · simpa only [Metric.mem_ball,dist_self] using half_pos hε
    · intro j
      by_cases hij : i = j
      · simp only [R,if_pos hij,mem_univ]
      · have hp : 0 < dist (x i) (x j) := dist_pos.mpr (fun he => hij (hx he))
        simp only [R,if_neg hij,Metric.mem_ball,dist_self]
        linarith
  choose D hd hdP using (fun i => exists_small_cell (x i) (P i) ((hP i).mem_nhds (hxP i)))
  refine ⟨D,?_,?_⟩
  · intro i
    refine ⟨hd i,fun a ha => (hdP i ha).1.1,?_⟩
    intro a ha b hb
    have ha' : dist a (x i) < ε/2 := (hdP i ha).1.2
    have hb' : dist b (x i) < ε/2 := (hdP i hb).1.2
    have ht := dist_triangle a (x i) b
    rw [dist_comm (x i) b] at ht
    linarith
  · intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    have hi : z ∈ R i j := mem_iInter.mp (hdP i hzi).2 j
    have hj : z ∈ R j i := mem_iInter.mp (hdP j hzj).2 i
    simp only [R,if_neg hij,Metric.mem_ball] at hi
    simp only [R,if_neg hij.symm,Metric.mem_ball] at hj
    rw [dist_comm (x j) (x i)] at hj
    have hp : 0 < dist (x i) (x j) := dist_pos.mpr (fun he => hij (hx he))
    have ht := dist_triangle (x i) z (x j)
    rw [dist_comm (x i) z] at ht
    linarith

end RauzyN4.R148FiniteJordanProtection
