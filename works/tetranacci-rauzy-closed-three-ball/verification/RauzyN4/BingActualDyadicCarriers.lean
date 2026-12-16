import RauzyN4.BingActualRootCarrierTree
import RauzyN4.BingRootDiskQuadtree

/-! Actual four-child subdivisions and their simultaneous connected lifts on
a single history of ambient spheres, with an address fixed before all stages. -/
noncomputable section
open Set Metric Topology DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingActualDyadicCarriers
open BingSphereLabelBarrier (E S2)
open BingActualFixedWordThreeColor BingNestedLabelCarriers R148ActualEuclideanBoundarySphere
open BingParameterRootDisks (rootDisk)
open BingRootDiskQuadtree (Letter node)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
local notation "B" => fixedWordBoundary

theorem exists_fixed_word_dyadic_carriers (a : E) (ha : a ∈ Bᶜ) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (L : ∀ n, C(T n,S2))
      (C : ∀ (n : ℕ) (r : Fin 12) (w : List Letter), Carrier (L n) (node r w)),
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, H n '' sphere (0 : E) 1 = T n) ∧
      (∀ n, IsPLSphere 2 (T n) ∧ T n ⊆ connectedComponentIn Bᶜ a) ∧
      (∀ n (x : T n), dist (x : E) (boundaryEmbedding (L n x)) < b n) ∧
      (∀ n r w, (L n) '' (C n r w).points = node r w) ∧
      (∀ n r u w, (C n r (u::w)).points ⊆ (C n r w).points) ∧
      (∀ (p : S2) (r : Fin 12), p ∈ rootDisk r →
        ∃ w : ℕ → List Letter, w 0 = [] ∧ (∀ j, (w j).length = j) ∧
          (∀ j, ∃ u, w (j+1) = u::w j) ∧
          ∀ n, ∃ x : T n, (∀ j, x ∈ (C n r (w j)).points) ∧ L n x = p ∧
            dist (x : E) (boundaryEmbedding p) < b n ∧
            ∀ i < n, dist ((H i).symm x) ((H i).symm (boundaryEmbedding p)) < b n) ∧
      ∀ k ε, 0 < ε → ∃ N : ℕ, ∀ n ≥ k, ∀ r (w : List Letter), N ≤ w.length →
        ∀ x ∈ (C n r w).points, ∀ y ∈ (C n r w).points,
          dist (x : E) (y : E) < 2 * b n + ε ∧
          ∀ i < k, dist ((H i).symm x) ((H i).symm y) < 2 * b n + ε := by
  obtain ⟨T,H,L,dis,himg,pl,control,roots⟩ :=
    BingActualRootCarrierTree.exists_actual_root_carrier_tree a ha b hb
  choose M _ _ refineTree using roots
  have build (n : ℕ) (r : Fin 12) := refineTree n r Letter (node r) (BingRootDiskQuadtree.node_nil r)
    (BingRootDiskQuadtree.node_closed r) (BingRootDiskQuadtree.node_contractible r)
    (BingRootDiskQuadtree.node_sub r)
  choose C _ imageC children branch using build
  refine ⟨T,H,L,C,dis,himg,pl,fun n x => (control n x).1,imageC,children,?_,?_⟩
  · intro p r hr
    obtain ⟨w,h₀,hp,hstep,hlen⟩ := BingRootDiskQuadtree.exists_address r hr
    refine ⟨w,h₀,hlen,hstep,?_⟩
    intro n
    obtain ⟨x,hx,he⟩ := branch n r w hstep p hp
    exact ⟨x,hx,he,he ▸ (control n x).1,he ▸ (control n x).2⟩
  · intro k ε hε
    have one (g : C(E,E)) : ∃ N : ℕ, ∀ n,
        (∀ x : T n, dist (g x) (g (boundaryEmbedding (L n x))) < b n) →
        ∀ r (w : List Letter), N ≤ w.length → ∀ x ∈ (C n r w).points,
          ∀ y ∈ (C n r w).points, dist (g x) (g y) < 2 * b n + ε := by
      obtain ⟨N,hN⟩ := BingRootDiskQuadtree.all_roots_mesh (g.comp boundaryEmbedding) ε hε
      refine ⟨N,?_⟩
      intro n hg r w hw x hx y hy
      have hdist := hN r w hw _ ((C n r w).maps hx) _ ((C n r w).maps hy)
      change dist (g (boundaryEmbedding (L n x))) (g (boundaryEmbedding (L n y))) < ε at hdist
      have hr := (dist_comm _ _).trans_lt (hg y)
      exact (dist_triangle4 (g x) (g (boundaryEmbedding (L n x)))
        (g (boundaryEmbedding (L n y))) (g y)).trans_lt (by linarith [hg x])
    obtain ⟨N,hN⟩ := one (ContinuousMap.id E)
    choose m hm using fun i : Fin k => one ((H i.val).symm : C(E,E))
    refine ⟨max N (Finset.univ.sup m),?_⟩
    intro n hkn r w hw x hx y hy
    refine ⟨hN n (fun x => (control n x).1) r w ((le_max_left _ _).trans hw) x hx y hy,?_⟩
    intro i hi
    exact hm ⟨i,hi⟩ n (fun x => (control n x).2 i (hi.trans_le hkn)) r w
      ((Finset.le_sup (f := m) (Finset.mem_univ (⟨i,hi⟩ : Fin k))).trans
      ((le_max_right _ _).trans hw)) x hx y hy
/-- Marked tracks may be chosen at once for the entire parameter sphere. Their
source parameters can vary with the stage. Both track estimates hold uniformly
in the mark, the second one in every strict earlier inverse chart. -/
theorem exists_summable_label_tracks (a : E) (ha : a ∈ Bᶜ) (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (H : ℕ → E ≃ₜ E) (z : ℕ → S2 → S2),
      Pairwise (fun i j => Disjoint (H i '' sphere (0 : E) 1) (H j '' sphere (0 : E) 1)) ∧
      (∀ n, IsPLSphere 2 (H n '' sphere (0 : E) 1) ∧
        H n '' sphere (0 : E) 1 ⊆ connectedComponentIn Bᶜ a) ∧
      Summable (fun n => b n + b (n+1)) ∧
      ∀ n p, dist (H n (z n p)) (boundaryEmbedding p) < b n ∧
        dist (H n (z n p)) (H (n+1) (z (n+1) p)) < b n + b (n+1) ∧
        ∀ i < n, dist ((H i).symm (H n (z n p))) ((H i).symm (boundaryEmbedding p)) < b n ∧
          dist ((H i).symm (H n (z n p))) ((H i).symm (H (n+1) (z (n+1) p))) <
            b n + b (n+1) := by
  obtain ⟨T,H,L,C,dis,himg,pl,_,_,_,path,_⟩ := exists_fixed_word_dyadic_carriers a ha b hb
  have lift (p : S2) (n : ℕ) : ∃ x : T n, dist (x : E) (boundaryEmbedding p) < b n ∧
      ∀ i < n, dist ((H i).symm x) ((H i).symm (boundaryEmbedding p)) < b n := by
    obtain ⟨r,hr⟩ := BingParameterRootDisks.rootDisk_cover p
    obtain ⟨_,_,_,_,hx⟩ := path p r hr
    obtain ⟨x,_,_,hd,hi⟩ := hx n
    exact ⟨x,hd,hi⟩
  choose X hX hI using lift
  have source (n : ℕ) (p : S2) : ∃ z : S2, H n z = (X p n : E) := by
    have hx : (X p n : E) ∈ H n '' sphere (0 : E) 1 := (himg n).symm ▸ (X p n).property
    obtain ⟨z,hz,he⟩ := hx
    exact ⟨⟨z,hz⟩,he⟩
  choose z hz using source
  have triangle {x y t : E} {c d : ℝ} (h : dist x t < c) (h' : dist y t < d) :
      dist x y < c + d :=
    (dist_triangle x t y).trans_lt (add_lt_add h ((dist_comm t y).trans_lt h'))
  refine ⟨H,z,?_,?_,hs.add (hs.comp_injective Nat.succ_injective),?_⟩
  · intro i j hij
    rw [himg i,himg j]
    exact dis hij
  · intro n
    rw [himg n]
    exact pl n
  · intro n p
    rw [hz n p,hz (n+1) p]
    refine ⟨hX p n,triangle (hX p n) (hX p (n+1)),?_⟩
    intro i hi
    exact ⟨hI p n i hi,triangle (hI p n i hi) (hI p (n+1) i (Nat.lt_succ_of_lt hi))⟩
end RauzyN4.BingActualDyadicCarriers
