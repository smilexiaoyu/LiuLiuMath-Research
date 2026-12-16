import RauzyN4.AnnularSourceCellOrientation

/-!
The normal-neighborhood construction from actual marked local charts.
The source is an arbitrary compact carrier.  A finite chart subcover,
compatible subdivision, derived cone-cell chain, cap traces, and the
orientation contradiction are all constructed internally.

The ambient hypothesis here is a closed finite PL three-manifold.
Application to a manifold with boundary may use its actual double, or
a version of the derived-cell chain restricted to interior faces.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularMarkedChartsOrientation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {S E I : Type*} [TopologicalSpace S] [T2Space S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem not_connected_of_actual_marked_charts
    {P : Set S} (hP : IsCompact P) {f : S → E} (hf : ContinuousOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set E} (hΓ : IsPLSphere 1 Γ) (hΓD : Γ ⊆ doublePointSet f P)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) (hor : IsOrientable 3 L) (hΓL : Γ ⊆ L.space)
    (ψ : I → (ℝ × ℝ) × ℝ → E) (V : I → Set ((ℝ × ℝ) × ℝ))
    (Ω W : I → Set E) (A : I → Bool → Set S)
    (Q : I → Fin 4 → Set E) (q : I → Fin 4 → (Fin 3 → ℝ) → E)
    (side : Bool → Set S) (hside : ∀ b, P ∩ f ⁻¹' Γ ⊆ side b)
    (hW : ∀ i, IsOpen (W i)) (hWΩ : ∀ i, W i ⊆ Ω i)
    (hcover : Γ ⊆ ⋃ i, W i)
    (hψ : ∀ i, IsPLHomeomorphOn (ψ i) (V i) (L.space ∩ Ω i))
    (hΓchart : ∀ i, ∀ p ∈ V i, ψ i p ∈ Γ ↔ p.1 = 0)
    (hA : ∀ i b, IsCompact (A i b) ∧ A i b ⊆ P ∧ InjOn f (A i b))
    (hAA : ∀ i, Disjoint (A i false) (A i true))
    (hpre : ∀ i, ∀ x ∈ P, f x ∈ W i → x ∈ A i false ∪ A i true)
    (hAc : ∀ i b, ∀ y ∈ Γ, y ∈ W i → y ∈ f '' (A i b ∩ (P ∩ f ⁻¹' Γ)))
    (hq : ∀ i j, IsPLHomeomorphOn (q i j) (stdSimplex ℝ (Fin 3)) (Q i j))
    (hQL : ∀ i j, Q i j ⊆ L.space)
    (hread : ∀ i, ∀ x ∈ L.space ∩ W i, ∀ j,
      (x ∈ Q i j ↔ Function.invFunOn (ψ i) (V i) x ∈ crossHalfPlane j) ∧
      (x ∈ Q i j ↔ x ∈ f '' (A i (fourSpokeLabel j).1 ∩ side (fourSpokeLabel j).2)) ∧
      (x ∈ q i j '' stdSimplexBoundary 2 ↔ x ∈ Γ)) :
    ¬ ConnectedSpace ↥(P ∩ f ⁻¹' Γ) := by
  obtain ⟨t, ht⟩ := hΓ.isPolyhedron.isCompact.elim_finite_subcover W hW hcover
  have hcover' : ∀ x ∈ Γ, ∃ i : t, x ∈ W i.val := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨⟨i, hi⟩, hxi⟩
  have hQpoly : ∀ i : t × Fin 4, IsPolyhedron (Q i.1.val i.2) :=
    fun i => (show IsPLBall 2 (Q i.1.val i.2) from ⟨q i.1.val i.2, hq _ _⟩).isPolyhedron
  obtain ⟨R, hRL, hRfin, hΓsp, hQR, hcells⟩ :=
    exists_isSubdivision_derivedCells_subset_cover L hΓ.isPolyhedron hΓL
      (fun i : t × Fin 4 => Q i.1.val i.2) hQpoly (fun i => hQL _ _)
      (fun i : t => W i.val) (fun i => hW i.val) hcover'
  letI : Finite R.faces := hRfin.to_subtype
  have hR : IsCombinatorialManifold 3 R := hL.of_isSubdivision hRL
  let Γc := PiecewiseLinear.restrict R Γ
  letI : Finite Γc.faces := (restrict_faces_finite R Γ).to_subtype
  have hΓR : Γc.faces ⊆ R.faces := restrict_faces_subset R Γ
  have hΓsphere : IsPLSphere 1 Γc.space := hΓsp.symm ▸ hΓ
  obtain ⟨x₀, hx₀⟩ := hΓsphere.isConnected.nonempty
  obtain ⟨s₀, hs₀, -⟩ := Γc.mem_space_iff.mp hx₀
  obtain ⟨m, s, D₀, D₁, q₀, q₁, y₀, y₁, hm, -, hsΓ, hKfin, hK, hS,
    hq₀, hq₁, hD₀S, hD₁S, hdis, hcap, hcapc, hadj, hadjc, hfar, hNunion,
    hy₀, hy₁, hpoles, -⟩ := exists_derivedCellChain R Γc hR hΓR
      (IsPLSphere.isCombinatorialManifold (n := 0) hΓsphere) hΓsphere.isConnected hs₀
  let K : ℕ → Geometry.SimplicialComplex ℝ E := fun k => derivedNeighborhoodCellBase R (s k)
  let H : ℕ → Set E := fun k => (derivedNeighborhoodCell R (s k)).space
  have hH : ∀ k, H k = coneSet ((s k).centroid ℝ id) (K k).space :=
    fun k => derivedNeighborhoodCell_space_eq_coneSet R (hΓR (hsΓ k))
  have hHraw : ∀ k, H k = coneSet ((s k).centroid ℝ id)
      (upperLink (barycentricSubdivision R) {(s k).centroid ℝ id}).space := hH
  choose j hstar hcell using (fun k => hcells (s k) (hsΓ k))
  let A' : ℕ → Bool → Set S := fun k => A (j k).val
  let T : ℕ → Fin 4 → Set E := fun k i => (K k).space ∩ Q (j k).val i
  have hpre' : ∀ k, ∀ x ∈ P, f x ∈ H k → x ∈ A' k false ∪ A' k true :=
    fun k x hx hxH => hpre (j k).val x hx (hcell k hxH)
  have hAc' : ∀ k b, ∀ y ∈ Γ, y ∈ H k → y ∈ f '' (A' k b ∩ (P ∩ f ⁻¹' Γ)) :=
    fun k b y hy hyH => hAc (j k).val b y hy (hcell k hyH)
  have hbaseH : ∀ k, (K k).space ⊆ H k := by
    intro k
    rw [hH]
    exact subset_coneSet _ _
  have hread' : ∀ k i, T k i = (K k).space ∩
      f '' (A' k (fourSpokeLabel i).1 ∩ side (fourSpokeLabel i).2) := by
    intro k i
    ext x
    have hlocal : x ∈ (K k).space →
        (x ∈ Q (j k).val i ↔ x ∈ f ''
          (A' k (fourSpokeLabel i).1 ∩ side (fourSpokeLabel i).2)) := by
      intro hxK
      exact (hread (j k).val x
        ⟨hRL.space_eq ▸ derivedNeighborhoodCell_space_subset R (s k) (hbaseH k hxK),
          hcell k (hbaseH k hxK)⟩ i).2.1
    exact ⟨fun h => ⟨h.1, (hlocal h.1).mp h.2⟩,
      fun h => ⟨h.1, (hlocal h.1).mpr h.2⟩⟩
  have harcs : ∀ k, ∃ γ : Fin 4 → ℝ → E,
      (∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (T k i)) ∧
      (∀ i, γ i 0 = y₀ k) ∧ (∀ i, γ i 1 = y₁ k) ∧
      (∀ i l, i ≠ l → T k i ∩ T k l = {y₀ k, y₁ k}) ∧
      (∀ i : Fin 4, ∀ U ⊆ (K k).space \ (T k i ∪ T k (i + 2)), IsPreconnected U →
        (U ∩ T k (i + 1)).Nonempty → (U ∩ T k (i + 3)).Nonempty → False) ∧
      ∀ z ∈ Γc.faces, s k ≠ z → (s k ⊆ z ∨ z ⊆ s k) →
        ∀ r : (Fin 3 → ℝ) → E, IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3))
          (H k ∩ (derivedNeighborhoodCell R z).space) →
          ∀ i, ∃ x, r '' stdSimplexBoundary 2 ∩ T k i = {x} ∧
            T k i ∩ (H k ∩ (derivedNeighborhoodCell R z).space) =
              segment ℝ (({(s k).centroid ℝ id, z.centroid ℝ id} : Finset E).centroid ℝ id) x ∧
            ({(s k).centroid ℝ id, z.centroid ℝ id} : Finset E).centroid ℝ id ≠ x := by
    intro k
    apply exists_derived_surface_arcs_and_caps R Γc hR hΓR (hsΓ k)
      (hRL.space_eq.symm ▸ hψ (j k).val) (hWΩ (j k).val)
      (by rw [hΓsp]; exact hΓchart (j k).val) (fun i => hq (j k).val i)
      (fun i => hQR (j k, i))
      (fun x hx i => (hread (j k).val x (hRL.space_eq ▸ hx) i).1)
      (fun x hx i => by rw [hΓsp]; exact (hread (j k).val x (hRL.space_eq ▸ hx) i).2.2)
      (hstar k) (hcell k) (hpoles k)
  choose γ hγ hγ0 hγ1 hTT hsep htrace using harcs
  have hbottom : ∀ k ≤ m, ∃ z ∈ Γc.faces, s k ≠ z ∧
      (s k ⊆ z ∨ z ⊆ s k) ∧ H k ∩ (derivedNeighborhoodCell R z).space = D₀ k ∧
      ({(s k).centroid ℝ id, z.centroid ℝ id} : Finset E).centroid ℝ id = y₀ k := by
    intro k hk
    have hp : Γc.space ∩ (K k).space = {y₁ k, y₀ k} := (hpoles k).trans (pair_comm _ _)
    by_cases hk0 : k = 0
    · subst k
      have hcap0 : H 0 ∩ H m = D₀ 0 := (inter_comm _ _).trans hadjc
      obtain ⟨hne, hcomp, hcenter⟩ := derived_cap_neighbor_data R Γc hΓR (hsΓ 0) (hsΓ m)
        hp hcap0 (hD₀S 0) (hdis 0).symm (hy₁ 0) (hy₀ 0)
      exact ⟨s m, hsΓ m, hne, hcomp, hcap0, hcenter⟩
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      have hl : l < m := by omega
      have hcap0 : H (l + 1) ∩ H l = D₀ (l + 1) :=
        (inter_comm _ _).trans ((hadj l hl).trans (hcap l hl))
      obtain ⟨hne, hcomp, hcenter⟩ := derived_cap_neighbor_data R Γc hΓR
        (hsΓ (l + 1)) (hsΓ l) hp hcap0 (hD₀S (l + 1)) (hdis (l + 1)).symm
        (hy₁ (l + 1)) (hy₀ (l + 1))
      exact ⟨s l, hsΓ l, hne, hcomp, hcap0, hcenter⟩
  have htop : ∀ k ≤ m, ∃ z ∈ Γc.faces, s k ≠ z ∧
      (s k ⊆ z ∨ z ⊆ s k) ∧ H k ∩ (derivedNeighborhoodCell R z).space = D₁ k ∧
      ({(s k).centroid ℝ id, z.centroid ℝ id} : Finset E).centroid ℝ id = y₁ k := by
    intro k hk
    rcases eq_or_lt_of_le hk with heq | hk
    · subst k
      have hcap1 : H m ∩ H 0 = D₁ m := hadjc.trans hcapc.symm
      obtain ⟨hne, hcomp, hcenter⟩ := derived_cap_neighbor_data R Γc hΓR (hsΓ m) (hsΓ 0)
        (hpoles m) hcap1 (hD₁S m) (hdis m) (hy₀ m) (hy₁ m)
      exact ⟨s 0, hsΓ 0, hne, hcomp, hcap1, hcenter⟩
    · obtain ⟨hne, hcomp, hcenter⟩ := derived_cap_neighbor_data R Γc hΓR
        (hsΓ k) (hsΓ (k + 1)) (hpoles k) (hadj k hk) (hD₁S k) (hdis k) (hy₀ k) (hy₁ k)
      exact ⟨s (k + 1), hsΓ (k + 1), hne, hcomp, hadj k hk, hcenter⟩
  have htrace₀ : ∀ k ≤ m, ∀ i, ∃ x, q₀ k '' stdSimplexBoundary 2 ∩ T k i = {x} ∧
      T k i ∩ D₀ k = segment ℝ (y₀ k) x ∧ y₀ k ≠ x := by
    intro k hk i
    obtain ⟨z, hz, hne, hcomp, hcap0, hcenter⟩ := hbottom k hk
    obtain ⟨x, hx⟩ := htrace k z hz hne hcomp (q₀ k) (hcap0.symm ▸ hq₀ k) i
    rw [hcap0, hcenter] at hx
    exact ⟨x, hx⟩
  have htrace₁ : ∀ k ≤ m, ∀ i, ∃ x, q₁ k '' stdSimplexBoundary 2 ∩ T k i = {x} ∧
      T k i ∩ D₁ k = segment ℝ (y₁ k) x ∧ y₁ k ≠ x := by
    intro k hk i
    obtain ⟨z, hz, hne, hcomp, hcap1, hcenter⟩ := htop k hk
    obtain ⟨x, hx⟩ := htrace k z hz hne hcomp (q₁ k) (hcap1.symm ▸ hq₁ k) i
    rw [hcap1, hcenter] at hx
    exact ⟨x, hx⟩
  let ν : ℕ → ℕ := fun k => if k ≤ m then k else 0
  have hν : ∀ k ≤ m, ν k = k := fun k hk => if_pos hk
  have hνle : ∀ k, ν k ≤ m := by
    intro k
    dsimp only [ν]
    split_ifs with hk
    · exact hk
    · exact Nat.zero_le m
  have hν0 := hν 0 (Nat.zero_le m)
  have hνm := hν m le_rfl
  let N := derivedNeighborhood R Γc
  letI : Finite N.faces := (derivedNeighborhood_faces_finite R Γc).to_subtype
  have hN : IsCombinatorialManifoldWithBoundary 3 N :=
    hR.isCombinatorialManifoldWithBoundary.derivedNeighborhood Γc
  have hNor : IsOrientable 3 N := (isOrientable_derivedNeighborhood_of_isSubdivision hL hor hRL Γc).1
  have hΓN : Γ ⊆ N.space := by
    rw [← hΓsp]
    exact subcomplex_space_subset_derivedNeighborhood hΓR
  have hN' : (⋃ k ≤ m, coneSet ((s (ν k)).centroid ℝ id) (K (ν k)).space) = N.space := by
    calc
      _ = ⋃ k ≤ m, H k := by
        apply iUnion_congr
        intro k
        apply iUnion_congr
        intro hk
        rw [hν k hk, hH]
      _ = _ := hNunion
  exact AnnularSourceCellOrientation.not_connected_of_actual_source_cells hP hf hloc hcard hΓD
    N hN hNor hΓN hm
    (fun k => hKfin (ν k)) (fun k => hK (ν k)) (fun k => hS (ν k))
    (fun k => hγ (ν k)) (fun k => hγ0 (ν k)) (fun k => hγ1 (ν k))
    (fun k => hTT (ν k)) (fun k => hsep (ν k))
    (fun k => hq₀ (ν k)) (fun k => hq₁ (ν k)) (fun k => hD₀S (ν k)) (fun k => hD₁S (ν k))
    (fun k => hdis (ν k)) (fun k => hy₀ (ν k)) (fun k => hy₁ (ν k))
    (fun k hk => by rw [hν k (by omega), hν (k + 1) (by omega)]; exact hcap k hk)
    (by rw [hνm, hν0]; exact hcapc)
    (fun k hk => by
      rw [hν k (by omega), hν (k + 1) (by omega), ← hHraw, ← hHraw]
      exact hadj k hk)
    (by rw [hνm, hν0, ← hHraw, ← hHraw]; exact hadjc)
    (fun j k hjk hkm hjk' => by
      rw [hν j (by omega), hν k hkm, ← hHraw, ← hHraw]
      exact hfar j k hjk hkm hjk') hN'
    (fun k => by rw [← hΓsp]; exact hpoles (ν k)) hside
    (fun k => hA (j (ν k)).val) (fun k => hAA (j (ν k)).val)
    (fun k x hx hxH => hpre' (ν k) x hx ((hH (ν k)).symm ▸ hxH))
    (fun k b y hy hyH => hAc' (ν k) b y hy ((hH (ν k)).symm ▸ hyH))
    (fun k => hread' (ν k)) (fun k => htrace₀ (ν k) (hνle k)) (fun k => htrace₁ (ν k) (hνle k))

end RauzyN4.AnnularMarkedChartsOrientation
