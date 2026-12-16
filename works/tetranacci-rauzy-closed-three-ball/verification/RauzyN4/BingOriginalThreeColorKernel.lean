import RauzyN4.BingOriginalUniformLocalKernelSphere
import RauzyN4.BingOriginalSphereThreeColorCover
import RauzyN4.BingPolyhedralWorkDomains

/-!
Fix an original compact cover and three working colors before any precision.
The same protected map and the same three successive PL compression outputs
retain a uniform local ambient filling radius in the specified thin side.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalThreeColorKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) := ⟨Set.inclusion h, continuous_inclusion h⟩
private abbrev thin (e F : C(S2,E)) (a : E) (η : ℝ) :=
  connectedComponentIn (range e)ᶜ a ∩ (thickening η (range e) \ range F)

/-- The local filling is in the actual thin side minus the protected image,
intersected with the spatial target ball. Terminality at a color is in
the literal working domain for that color. -/
theorem exists_original_three_color_spheres_with_uniform_fillings
    (e : C(S2,E)) (he : IsEmbedding e) (a : E) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (h : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (hδε : δ ≤ ε / 8) (n : ℕ) (c : Fin n → Fin 3) (C W : Fin n → Set E),
      0 < δ ∧ range e = ⋃ i, C i ∧
      (∀ i, IsCompact (C i) ∧ C i ⊆ W i ∧ IsOpen (W i) ∧ IsCompact (closure (W i)) ∧
        (∀ x ∈ closure (W i), ∀ y ∈ closure (W i),
          dist x y < ε / 8 ∧ dist (h.symm x) (h.symm y) < ε / 8) ∧
        ∀ O X : Set E, IsPLSphere 2 X → X ⊆ O → IsPolyhedron (X \ (W i ∩ O))) ∧
      (∀ i j, i ≠ j → c i = c j → Disjoint (closure (W i)) (closure (W j))) ∧
      (∀ p ∈ range e, ∃ i, ball p δ ⊆ W i) ∧
      ∀ η : ℝ, 0 < η → ∃ (F : C(S2,E)) (T : ℕ → Set E)
        (hT : ∀ m ≤ 3, T m ⊆ thin e F a η),
        range F ⊆ connectedComponentIn (range e)ᶜ a ∧ (∀ q, dist (F q) (e q) < η) ∧
        (∀ m ≤ 3, IsPLSphere 2 (T m) ∧ Separates (T m) (range e) (range F) ∧
          (∀ x ∈ T m, ∃ q, dist x (e q) < η) ∧ (∀ q, ∃ x ∈ T m, dist (e q) x < η)) ∧
        (∀ i, ∀ γ : C(loopCircle, ↥(T ((c i).val+1) ∩ (W i ∩ thin e F a η))),
          ((inc (show T ((c i).val+1) ∩ (W i ∩ thin e F a η) ⊆ W i ∩ thin e F a η
              from inter_subset_right)).comp γ).Nullhomotopic → γ.Nullhomotopic) ∧
        ∀ m (hm : m ≤ 3) p (_ : p ∈ range e) (γ : C(loopCircle, ↥(T m ∩ ball p δ))),
          ((inc (show T m ∩ ball p δ ⊆ thin e F a η ∩ ball p ε from
            fun _ hx => ⟨hT m hm hx.1, ball_subset_ball (by linarith : δ ≤ ε) hx.2⟩)).comp γ).Nullhomotopic := by
  classical
  letI : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  obtain ⟨d, hdε, hd, produce⟩ :=
    BingOriginalUniformLocalKernelSphere.exists_original_side_sphere_with_uniform_local_kernel e he a ha hfill hε
  let w := d/8
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨n, c, C, V, hV, hcover, hdis⟩ :=
    BingOriginalSphereThreeColorCover.exists_original_three_color_compact_open_cover e he h hw
  let cores (j : Fin 3) (i : Fin n) := if c i = j then C i else ∅
  let wins (j : Fin 3) (i : Fin n) := if c i = j then V i else ∅
  have hc (j : Fin 3) (i : Fin n) : IsCompact (cores j i) := by
    by_cases hci : c i = j <;> simp [cores, hci, (hV i).1]
  have ho (j : Fin 3) (i : Fin n) : IsOpen (wins j i) := by
    by_cases hci : c i = j <;> simp [wins, hci, (hV i).2.2.2.1]
  have hcv (j : Fin 3) (i : Fin n) : cores j i ⊆ wins j i := by
    by_cases hci : c i = j <;> simp [cores, wins, hci, (hV i).2.2.1]
  have hww (j : Fin 3) : Pairwise fun i l => Disjoint (wins j i) (wins j l) := by
    intro i l hil
    by_cases hci : c i = j
    · by_cases hcl : c l = j
      · simpa only [wins, if_pos hci, if_pos hcl] using hdis i l hil (hci.trans hcl.symm)
      · simp [wins, hcl]
    · simp [wins, hci]
  have win_sub (j : Fin 3) (i : Fin n) : wins j i ⊆ V i := by
    by_cases hci : c i = j <;> simp [wins, hci]
  have small (j : Fin 3) (i : Fin n) : ∀ x ∈ wins j i, ∀ y ∈ wins j i, dist x y < w := by
    intro x hx y hy
    exact ((hV i).2.2.2.2.2.2 x (win_sub j i hx) y (win_sub j i hy)).1
  obtain ⟨W', data, run⟩ := BingPolyhedralWorkDomains.exists_fixed_buffered_colored_terminal_spheres
    cores wins hc ho hcv hww hw small
  let W (i : Fin n) := W' (c i) i
  have hCW (i : Fin n) : C i ⊆ W i := by simpa only [cores, if_pos rfl, W] using (data (c i) i).2.1
  have hWo (i : Fin n) : IsOpen (W i) := (data (c i) i).1
  have hcl (i : Fin n) : closure (W i) ⊆ V i := ((data (c i) i).2.2.2.1).trans (win_sub _ _)
  have hEW : range e ⊆ ⋃ i, W i := hcover.le.trans (iUnion_mono hCW)
  obtain ⟨radius, hradius, hLeb⟩ := lebesgue_number_lemma_of_metric (isCompact_range e.continuous) hWo hEW
  let δ := min radius (min (d/2) (ε/8))
  have hδ : 0 < δ := lt_min hradius (lt_min (half_pos hd) (by positivity))
  have hδε : δ ≤ ε/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hδd : δ ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ, hδε, n, c, C, W, hδ, hcover, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hV i).1, hCW i, hWo i, (data (c i) i).2.2.1, ?_, (data (c i) i).2.2.2.2⟩
    intro x hx y hy
    have hxy := (hV i).2.2.2.2.2.2 x (hcl i hx) y (hcl i hy)
    have hbound : w ≤ ε/8 := by dsimp [w]; linarith
    exact ⟨hxy.1.trans_le hbound, hxy.2.trans_le hbound⟩
  · intro i j hij hcolor
    exact (hdis i j hij hcolor).mono (hcl i) (hcl j)
  · intro p hp
    obtain ⟨i, hi⟩ := hLeb p hp
    exact ⟨i, (ball_subset_ball (min_le_left _ _)).trans hi⟩
  · intro η hη
    obtain ⟨F,P,hfin,hPO,hF,hnear,_,_,_,_,hP,hsep,_,_,hloop⟩ := produce η hη
    letI := hfin.to_subtype
    let O := thin e F a η
    have hOo : IsOpen O := (isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn.inter
      (isOpen_thickening.sdiff (isCompact_range F.continuous).isClosed)
    have hE := isConnected_range e.continuous
    have hFconn := isConnected_range F.continuous
    obtain ⟨x₀,hx₀⟩ := hE.nonempty
    obtain ⟨y₀,hy₀⟩ := hFconn.nonempty
    have hpoints : Separates P.space {x₀} {y₀} := by
      obtain ⟨A,B,hA,hB,hab,heq,hEA,hFB⟩ := hsep
      exact ⟨A,B,hA,hB,hab,heq,singleton_subset_iff.mpr (hEA hx₀),singleton_subset_iff.mpr (hFB hy₀)⟩
    have houtE : ∀ x ∈ range e, x ∉ O :=
      fun x hx hxO => connectedComponentIn_subset (range e)ᶜ a hxO.1 hx
    have houtF : ∀ x ∈ range F, x ∉ O := fun x hx hxO => hxO.2.2 hx
    obtain ⟨T, _, hgood, hterm, hamb, _⟩ := run O P.space hOo hP hPO x₀ y₀ hpoints
      (houtE x₀ hx₀) (houtF y₀ hy₀)
    have hTO (m : ℕ) (hm : m ≤ 3) : T m ⊆ O := (hgood m hm).2.1
    refine ⟨F,T,hTO,hF,hnear,?_, fun i => hterm (c i) i, ?_⟩
    · intro m hm
      obtain ⟨hPL,hsub,hs⟩ := hgood m hm
      have hET : range e ⊆ (T m)ᶜ := fun x hx ht => houtE x hx (hsub ht)
      have hFT : range F ⊆ (T m)ᶜ := fun x hx ht => houtF x hx (hsub ht)
      have hsep' : Separates (T m) (range e) (range F) :=
        (separates_iff_not_mem_connectedComponentIn hPL.isPolyhedron.isClosed
          hE.isPreconnected hFconn.isPreconnected hET hFT hx₀ hy₀).mpr
          (hs.not_mem_connectedComponentIn (mem_singleton _) (mem_singleton _))
      refine ⟨hPL,hsep',?_,?_⟩
      · intro x hx
        obtain ⟨_,⟨q,rfl⟩,hn⟩ := mem_thickening_iff.mp (hsub hx).2.1
        exact ⟨q,hn⟩
      · intro q
        obtain ⟨x,hx,hseg⟩ := hsep'.inter_nonempty_of_isPreconnected
          (convex_segment (𝕜 := ℝ) (e q) (F q)).isPreconnected
          ⟨_, ⟨q,rfl⟩,left_mem_segment ℝ _ _⟩ ⟨_,⟨q,rfl⟩,right_mem_segment ℝ _ _⟩
        have hdist : dist (e q) x ≤ dist (e q) (F q) := by
          rw [dist_comm (e q) x]
          exact mem_closedBall.mp (segment_subset_closedBall_left (e q) (F q) hseg)
        exact ⟨x,hx,hdist.trans_lt (by simpa only [dist_comm] using hnear q)⟩
    · intro m hm p hp γ
      have hmr : (m : ℝ) ≤ 3 := by exact_mod_cast hm
      have hbudget : δ+(m:ℝ)*w ≤ d := by
        have hcost := mul_le_mul_of_nonneg_right hmr hw.le
        dsimp [w] at hcost ⊢
        linarith
      let M := O ∩ ball p ε
      have hbig : O ∩ ball p (δ+(m:ℝ)*w) ⊆ M :=
        fun _ hx => ⟨hx.1, ball_subset_ball (hbudget.trans hdε) hx.2⟩
      have hsmallM : O ∩ ball p δ ⊆ M := fun _ hx => ⟨hx.1, ball_subset_ball (by linarith : δ ≤ ε) hx.2⟩
      have old : ∀ β : C(loopCircle, ↥(P.space ∩ (O ∩ ball p (δ+(m:ℝ)*w)))),
          ((inc (show P.space ∩ (O ∩ ball p (δ+(m:ℝ)*w)) ⊆ M from
            fun _ hx => hbig hx.2)).comp β).Nullhomotopic := by
        intro β
        exact hloop p hp ((inc (show P.space ∩ (O ∩ ball p (δ+(m:ℝ)*w)) ⊆ P.space ∩ ball p d
          from fun _ hx => ⟨hx.1,ball_subset_ball hbudget hx.2.2⟩)).comp β)
      exact hamb m hm p δ M hbig hsmallM old ((inc (show T m ∩ ball p δ ⊆ T m ∩ (O ∩ ball p δ)
        from fun _ hx => ⟨hx.1,hTO m hm hx.1,hx.2⟩)).comp γ)

end RauzyN4.BingOriginalThreeColorKernel
