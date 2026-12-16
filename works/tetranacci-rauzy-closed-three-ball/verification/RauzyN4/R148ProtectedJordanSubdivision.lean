import RauzyN4.R148ClosedObstacleCrosscuts
import RauzyN4.R148FiniteJordanProtection
import RauzyN4.R148BoundaryCrosscutPartition

/-! Complete original Jordan cells are preserved by a newly constructed
binary subdivision. Child cells retain all two-sided input data, making the
operation reusable without silently assuming a disk or a shrinking mesh. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148ProtectedJordanSubdivision
open R148FiniteJordanProtection R148FiniteClosedObstacleRouting
open R148ClosedObstacleCrosscuts R148BoundaryCrosscutPartition
open R148BoundaryJordanTwoSides R148CircleTwoArcCover
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- An actual side is the literal complement component of each of its points. -/
theorem cell_inside_component (D : Cell) (p : BoundarySpace) (hp : p ∈ D.inside) :
    D.inside = connectedComponentIn (range D.circle)ᶜ p := by
  have hsafe : D.inside ⊆ (range D.circle)ᶜ := subset_union_left.trans D.sides_cover.subset
  apply Subset.antisymm
    (D.inside_pathConnected.isConnected.isPreconnected.subset_connectedComponentIn hp hsafe)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    D.inside_open D.outside_open D.sides_disjoint
    ((connectedComponentIn_subset _ _).trans D.sides_cover.symm.subset)
    ⟨p,mem_connectedComponentIn (hsafe hp),hp⟩

/-- Rebuild all two-side data for an actual child without assuming it is a disk. -/
theorem cell_of_open_side (J : C(loopCircle,BoundarySpace)) (hJ : IsClosedEmbedding J)
    (V : Set BoundarySpace) (hV : IsOpen V) (hVc : IsPathConnected V)
    (hF : frontier V = range J) (q : BoundarySpace) (hq : q ∉ closure V) :
    ∃ D : Cell, D.inside = V ∧ D.circle = J := by
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨p,hp⟩ := hVc.nonempty
  have hsafe : V ⊆ (range J)ᶜ := by
    rw [←hF,frontier,hV.interior_eq]
    exact fun x hx h => h.2 hx
  have hcov : V ∪ (closure V)ᶜ = (range J)ᶜ := by
    rw [←hF,frontier,hV.interior_eq]
    ext x
    simp only [mem_union,mem_compl_iff,Set.mem_sdiff]
    tauto
  have hd : Disjoint V (closure V)ᶜ :=
    disjoint_left.mpr (fun x hx hn => hn (subset_closure hx))
  have he : V = connectedComponentIn (range J)ᶜ p := by
    apply Subset.antisymm (hVc.isConnected.isPreconnected.subset_connectedComponentIn hp hsafe)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hV isClosed_closure.isOpen_compl hd
      ((connectedComponentIn_subset _ _).trans hcov.symm.subset)
      ⟨p,mem_connectedComponentIn (hsafe hp),hp⟩
  have hqC : q ∉ range J := fun h => hq (frontier_subset_closure (hF.symm ▸ h))
  have hqp : q ∉ connectedComponentIn (range J)ᶜ p := by
    rw [←he]
    exact fun h => hq (subset_closure h)
  have hs := two_sides J hJ p q (hsafe hp) hqC hqp
  change IsOpen (connectedComponentIn (range J)ᶜ p) ∧ _ at hs
  rw [←he] at hs
  obtain ⟨_,hW,_,hqW,_,hWc,hdis,hcover,hFV,hFW,hclV,hclW,_,_⟩ := hs
  exact ⟨⟨J,hJ,V,connectedComponentIn (range J)ᶜ q,hV,hW,hVc,hWc,
    hdis,hcover,hFV,hFW,hclV,hclW⟩,rfl,rfl⟩

/-- Constructed finite subdivision data. There is deliberately no disk,
mesh-decay, or arbitrary-template field. -/
structure BinarySplit (P : Cell) where
  left : Cell
  right : Cell
  a : BoundarySpace
  b : BoundarySpace
  distinct : a ≠ b
  cut : Path a b
  embedded : IsClosedEmbedding cut
  carrier_in : range cut ⊆ P.closed
  interior_in : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → cut t ∈ P.inside
  parent_meet : range cut ∩ range P.circle = {a,b}
  child_disjoint : Disjoint left.inside right.inside
  left_in : left.inside ⊆ P.inside
  right_in : right.inside ⊆ P.inside
  residual : P.inside \ range cut = left.inside ∪ right.inside
  closure_union : left.closed ∪ right.closed = P.closed
  closure_meet : left.closed ∩ right.closed = range cut
  circle_union : range left.circle ∪ range right.circle = range P.circle ∪ range cut
  circle_meet : range left.circle ∩ range right.circle = range cut

/-- Every connected protected whole cell belongs to exactly one actual child. -/
theorem BinarySplit.retains_cell {P : Cell} (S : BinarySplit P) (D : Cell)
    (hDP : D.closed ⊆ P.inside) (havoid : Disjoint D.closed (range S.cut)) :
    (D.closed ⊆ S.left.inside ∨ D.closed ⊆ S.right.inside) ∧
      ¬ (D.closed ⊆ S.left.inside ∧ D.closed ⊆ S.right.inside) := by
  have hsub : D.closed ⊆ S.left.inside ∪ S.right.inside := by
    intro x hx
    exact S.residual.subset ⟨hDP hx,fun he => disjoint_left.mp havoid hx he⟩
  refine ⟨D.closed_preconnected.subset_or_subset S.left.inside_open S.right.inside_open
    S.child_disjoint hsub,?_⟩
  rintro ⟨hl,hr⟩
  obtain ⟨x,hx⟩ := D.closed_nonempty
  exact disjoint_left.mp S.child_disjoint (hl hx) (hr hx)

/-- No paths, cut, or child cells are assumed. They are built from the original
finite closed-obstacle routing and the accepted exact AY child partition. -/
theorem protected_split_between_patches {ι : Type*}
    (P : Cell) (D : ι → Cell) (s : Finset ι)
    (hDP : ∀ i ∈ s, (D i).closed ⊆ P.inside)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i).closed (D j).closed)
    (N M : Set BoundarySpace) (hN : IsOpen N) (hM : IsOpen M) (hNM : Disjoint N M)
    (hCN : (range P.circle ∩ N).Nonempty) (hCM : (range P.circle ∩ M).Nonempty) :
    ∃ S : BinarySplit P,
      S.a ∈ N ∧ S.b ∈ M ∧ Disjoint (range S.cut) (obstacles (fun i => (D i).closed) s) ∧
      ∀ i ∈ s, (D i).closed ⊆ S.left.inside ∨ (D i).closed ⊆ S.right.inside := by
  classical
  obtain ⟨p,hp⟩ := P.inside_pathConnected.nonempty
  obtain ⟨q,hq⟩ := P.outside_pathConnected.nonempty
  have hpC : p ∉ range P.circle := P.sides_cover.subset (Or.inl hp)
  have he := cell_inside_component P p hp
  have hF : frontier (connectedComponentIn (range P.circle)ᶜ p) = range P.circle :=
    he ▸ P.inside_frontier
  obtain ⟨a,b,η,ha,hb,hab,hη,him,hint,hmeet⟩ := original_finite_cell_crosscut
    (range P.circle) (isCompact_range P.circle.continuous).isClosed p hpC hF
    (fun i => (D i).closed) s (fun i _ => (D i).closed_isClosed)
    (fun i hi => he ▸ hDP i hi) hdis (fun i _ => (D i).closed_compl_pathConnected)
    ∅ N M hN hM hNM (by simpa using hCN) (by simpa using hCM)
  rw [←he] at him hint
  have hηP : range η ⊆ P.closed := him.trans sdiff_subset
  have hηavoid : Disjoint (range η) (obstacles (fun i => (D i).closed) s) :=
    disjoint_left.mpr (fun x hx he => (him hx).2 (Or.inl he))
  obtain ⟨J₀,J₁,V₀,V₁,hJ₀,hJ₁,hun,hin,hV₀,hV₁,hVc₀,hVc₁,hd,h0P,h1P,
    hpart,hF₀,hF₁,hclun,hclin⟩ := crosscut_partitions_side
      P.circle P.embedded P.inside P.outside P.inside_pathConnected P.outside_pathConnected
      P.sides_cover P.inside_frontier P.outside_frontier P.inside_closure P.outside_closure
      q hq a b ha.1.1 hb.1.1 hab η hη hηP hmeet
  have hqP : q ∉ P.closed := by rw [Cell.closed,P.inside_closure]; exact not_not.mpr hq
  obtain ⟨L,hLV,hLJ⟩ := cell_of_open_side J₀ hJ₀ V₀ hV₀ hVc₀ hF₀ q
    (fun h => hqP (closure_mono h0P h))
  obtain ⟨R,hRV,hRJ⟩ := cell_of_open_side J₁ hJ₁ V₁ hV₁ hVc₁ hF₁ q
    (fun h => hqP (closure_mono h1P h))
  have hLclosed : L.closed = closure V₀ := congrArg closure hLV
  have hRclosed : R.closed = closure V₁ := congrArg closure hRV
  let S : BinarySplit P := {
    left := L, right := R, a := a, b := b, distinct := hab, cut := η, embedded := hη
    carrier_in := hηP
    interior_in := fun t h0 h1 => (hint t h0 h1).1
    parent_meet := hmeet
    child_disjoint := by rwa [hLV,hRV]
    left_in := hLV ▸ h0P
    right_in := hRV ▸ h1P
    residual := by rwa [hLV,hRV]
    closure_union := by rwa [hLclosed,hRclosed]
    closure_meet := by rwa [hLclosed,hRclosed]
    circle_union := by rwa [hLJ,hRJ]
    circle_meet := by rwa [hLJ,hRJ] }
  refine ⟨S,ha.1.2,hb.1.2,hηavoid,?_⟩
  intro i hi
  apply (S.retains_cell (D i) (hDP i hi) ?_).1
  exact disjoint_left.mpr (fun x hx hcut => disjoint_left.mp hηavoid hcut
    (mem_iUnion₂.mpr ⟨i,hi,hx⟩))

/-- Endpoint patches can always be chosen on the same actual parent circle. -/
theorem exists_protected_split {ι : Type*} (P : Cell) (D : ι → Cell) (s : Finset ι)
    (hDP : ∀ i ∈ s, (D i).closed ⊆ P.inside)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i).closed (D j).closed) :
    ∃ S : BinarySplit P,
      Disjoint (range S.cut) (obstacles (fun i => (D i).closed) s) ∧
      ∀ i ∈ s, (D i).closed ⊆ S.left.inside ∨ (D i).closed ⊆ S.right.inside := by
  obtain ⟨A,E,a,b,hab,_,_,hcov,hmeet,_,_⟩ :=
    exists_two_proper_compact_arcs P.circle P.embedded.injective
  have he : ({a,b} : Set BoundarySpace) ⊆ range P.circle :=
    hmeet.symm.subset.trans (inter_subset_left.trans (subset_union_left.trans hcov.subset))
  obtain ⟨N,M,hN,hM,ha,hb,hd⟩ := t2_separation hab
  obtain ⟨S,_,_,hs,hr⟩ := protected_split_between_patches P D s hDP hdis N M hN hM hd
    ⟨a,he (Or.inl rfl),ha⟩ ⟨b,he (Or.inr rfl),hb⟩
  exact ⟨S,hs,hr⟩

/-- Full neighborhoods of every prescribed finite interior configuration are
protected. The epsilon bound is on these protected cells, NOT yet on all children. -/
theorem exists_split_preserving_finite_neighborhoods {ι : Type} [Fintype ι]
    (P : Cell) (x : ι → BoundarySpace) (hx : Function.Injective x)
    (hxP : ∀ i, x i ∈ P.inside) (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ι → Cell) (S : BinarySplit P),
      (∀ i, x i ∈ (D i).inside ∧ (D i).closed ⊆ P.inside ∧
        (∀ a ∈ (D i).closed, ∀ b ∈ (D i).closed, dist a b < ε)) ∧
      (∀ i j, i ≠ j → Disjoint (D i).closed (D j).closed) ∧
      Disjoint (range S.cut) (⋃ i, (D i).closed) ∧
      ∀ i, ((D i).closed ⊆ S.left.inside ∨ (D i).closed ⊆ S.right.inside) ∧
        ¬ ((D i).closed ⊆ S.left.inside ∧ (D i).closed ⊆ S.right.inside) := by
  classical
  obtain ⟨D,hd,hdis⟩ := exists_finite_small_cells x hx P.inside P.inside_open hxP ε hε
  obtain ⟨S,havoid,hretain⟩ := exists_protected_split P D Finset.univ
    (fun i _ => (hd i).2.1) (fun i _ j _ hij => hdis i j hij)
  refine ⟨D,S,hd,hdis,?_,?_⟩
  · simpa only [obstacles,Finset.mem_univ,iUnion_true] using havoid
  · intro i
    exact S.retains_cell (D i) (hd i).2.1
      (disjoint_left.mpr (fun a ha hcut => disjoint_left.mp havoid hcut
        (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,ha⟩)))


/-- An unchanged original point and arbitrary neighborhood suffice. The
entire protected neighborhood, not only its center, survives the new cut. -/
theorem exists_original_neighborhood_protected_split (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) (ε : ℝ) (hε : 0 < ε) :
    ∃ (P D : Cell) (S : BinarySplit P),
      p ∈ D.inside ∧ D.closed ⊆ P.inside ∧ P.closed ⊆ O ∧
      (∀ a ∈ D.closed, ∀ b ∈ D.closed, dist a b < ε) ∧
      Disjoint D.closed (range S.cut) ∧
      (D.closed ⊆ S.left.inside ∨ D.closed ⊆ S.right.inside) ∧
      ¬ (D.closed ⊆ S.left.inside ∧ D.closed ⊆ S.right.inside) := by
  obtain ⟨P,hp,hPO⟩ := exists_small_cell p O hO
  let x : Fin 1 → BoundarySpace := fun _ => p
  have hx : Function.Injective x := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨D,S,hd,hdis,havoid,hretain⟩ :=
    exists_split_preserving_finite_neighborhoods P x hx (fun _ => hp) ε hε
  refine ⟨P,D 0,S,(hd 0).1,(hd 0).2.1,hPO,(hd 0).2.2,?_,(hretain 0).1,(hretain 0).2⟩
  exact disjoint_left.mpr (fun a ha hcut => disjoint_left.mp havoid hcut
    (mem_iUnion.mpr ⟨0,ha⟩))

end RauzyN4.R148ProtectedJordanSubdivision
