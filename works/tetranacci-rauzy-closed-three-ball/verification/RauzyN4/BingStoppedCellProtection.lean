import RauzyN4.BingNonseparatingTraceDisk
import RauzyN4.BingPLBallCubeCapChart
import Mathlib
import Mathlib.Data.Set.UnionLift
set_option Elab.async false

/- BEGIN BingRelativeCompactProtection -/
section OriginBingRelativeCompactProtection

/-!
Open windows for compressing all subsequently specified compacts in a three-cell.
The two disk charts are obtained from the connected trace and its connected
complement. An ordinary homeomorphism can transport the complete operation.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingRelativeCompactProtection

set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Delta := stdSimplex ℝ (Fin 3)

/-- In a possibly nonpolyhedral cell, `B` denotes the marked entire boundary. -/
def Protects {X : Type*} [TopologicalSpace X] (B K N : Set X) : Prop :=
  ∀ U : Set X, IsCompact U → U ∩ B ⊆ N →
    ∃ H : X ≃ₜ X, EqOn H id B ∧ Disjoint (H '' U) K

/-- Both charts and the window are chosen before the moving compact. The window
contains one whole disk, while the outer disk's rim is excluded from the window. -/
theorem exists_two_disks_and_protection {C A : Set E3} (hC : IsPLBall 3 C)
    (hA : IsCompact A) (hcA : IsConnected A) (hAS : A ⊆ frontier C)
    (hcomp : IsConnected (frontier C \ A)) (K : Set C) (hK : IsCompact K)
    (hsep : Disjoint A ((Subtype.val : C → E3) '' K)) :
    ∃ (N D₁ D₂ : Set E3) (q₁ q₂ : (Fin 3 → ℝ) → E3),
      IsOpen N ∧ A ⊆ D₁ \ q₁ '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn q₁ Delta D₁ ∧ D₁ ⊆ frontier C ∩ N ∧
      frontier C ∩ N ⊆ D₂ \ q₂ '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn q₂ Delta D₂ ∧ D₂ ⊆ frontier C ∧
      Disjoint D₂ ((Subtype.val : C → E3) '' K) ∧
      Disjoint N ((Subtype.val : C → E3) '' K) ∧
      Protects ((Subtype.val : C → E3) ⁻¹' frontier C) K (Subtype.val ⁻¹' N) := by
  let S := frontier C
  let K₀ := (Subtype.val : C → E3) '' K
  have hS : IsPLSphere 2 S := hC.isPLSphere_frontier
  have hopen : IsOpen K₀ᶜ := (hK.image continuous_subtype_val).isClosed.isOpen_compl
  have hAK : A ⊆ K₀ᶜ := fun _ hx => Set.disjoint_left.mp hsep hx
  obtain ⟨D,q,hq,hD,hAin,_⟩ :=
    BingNonseparatingTraceDisk.exists_nonseparating_trace_disk hS hA hcA hAS hcomp hopen hAK
  have hDS : D ⊆ S := hD.trans inter_subset_left
  let N := (closure (S \ D))ᶜ ∩ K₀ᶜ
  have hN : IsOpen N := isClosed_closure.isOpen_compl.inter hopen
  have hrim : closure (S \ D) = S \ (D \ q '' stdSimplexBoundary 2) :=
    hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hq hDS
  have hAN : A ⊆ N := by
    intro x hx
    exact ⟨fun h => (hrim.subset h).2 (hAin hx), hAK hx⟩
  have hwindow : S ∩ N ⊆ D \ q '' stdSimplexBoundary 2 := by
    intro x hx
    by_contra h
    exact hx.2.1 (hrim.symm.subset ⟨hx.1,h⟩)
  obtain ⟨D',q',hq',hD',hAin',_⟩ :=
    BingNonseparatingTraceDisk.exists_nonseparating_trace_disk hS hA hcA hAS hcomp hN hAN
  refine ⟨N,D',D,q',q,hN,hAin',hq',hD',hwindow,hq,hDS,
    Set.disjoint_left.mpr (fun _ hx => (hD hx).2),
    Set.disjoint_left.mpr (fun _ hx => hx.2),?_⟩
  intro U hU hu
  exact BingPLBallCubeCapChart.exists_boundary_fixed_compression hC hq hDS U K hU hK
    (fun x hx hxs => hwindow ⟨hxs,hu ⟨hx,hxs⟩⟩)
    (fun x hx hd => (hD hd).2 ⟨x,hx,rfl⟩)

/-- Conjugating the operation requires only the ordinary topology of the new cell.
The moving compact is pulled back after it is specified. -/
theorem Protects.transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {B K N : Set X} (p : Protects B K N) (e : X ≃ₜ Y) :
    Protects (e '' B) (e '' K) (e '' N) := by
  intro U hU hu
  let V := e.symm '' U
  have hV : IsCompact V := hU.image e.symm.continuous
  have hv : V ∩ B ⊆ N := by
    rintro x ⟨⟨y,hy,rfl⟩,hb⟩
    have mem : y ∈ e '' B := ⟨e.symm y,hb,e.apply_symm_apply y⟩
    obtain ⟨z,hz,eq⟩ := hu ⟨hy,mem⟩
    simpa only [← eq,e.symm_apply_apply] using hz
  obtain ⟨H,fixed,off⟩ := p V hV hv
  let G := (e.symm.trans H).trans e
  refine ⟨G,?_,Set.disjoint_left.mpr ?_⟩
  · rintro y ⟨x,hx,rfl⟩
    change e (H (e.symm (e x))) = e x
    rw [e.symm_apply_apply]
    exact congrArg e (show H x = x from fixed hx)
  · rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
    have ez : z = H (e.symm y) := e.injective eq
    exact Set.disjoint_left.mp off ⟨e.symm y,⟨y,hy,rfl⟩,rfl⟩ (ez ▸ hz)

/-- A future cell is allowed to have any ordinary chart from the original PL
ball. The protected compact is given *on the future cell*. The single chosen
neighborhood works for all its later moving compacts. -/
theorem exists_protection_in_chart {Y : Type*} [TopologicalSpace Y]
    {C A : Set E3} (hC : IsPLBall 3 C) (e : C ≃ₜ Y)
    (hA : IsCompact A) (hcA : IsConnected A) (hAS : A ⊆ frontier C)
    (hcomp : IsConnected (frontier C \ A)) (K : Set Y) (hK : IsCompact K)
    (hsep : Disjoint (e '' ((Subtype.val : C → E3) ⁻¹' A)) K) :
    ∃ N : Set Y, IsOpen N ∧ e '' ((Subtype.val : C → E3) ⁻¹' A) ⊆ N ∧
      Disjoint N K ∧ Protects (e '' ((Subtype.val : C → E3) ⁻¹' frontier C)) K N := by
  let K' := e.symm '' K
  have hk' : IsCompact K' := hK.image e.symm.continuous
  have imageK : e '' K' = K := by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.apply_symm_apply] using hz
    · intro hy
      exact ⟨e.symm y,⟨y,hy,rfl⟩,e.apply_symm_apply y⟩
  have hsep' : Disjoint A ((Subtype.val : C → E3) '' K') := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨w,hw,rfl⟩
    exact Set.disjoint_left.mp hsep ⟨w,hx,rfl⟩ (imageK.subset ⟨w,hw,rfl⟩)
  obtain ⟨O,D₁,_,q₁,_,ho,hAi,_,hD,_,_,_,_,hOk,prot⟩ :=
    exists_two_disks_and_protection hC hA hcA hAS hcomp K' hk' hsep'
  let N := e '' ((Subtype.val : C → E3) ⁻¹' O)
  refine ⟨N,e.isOpenMap _ (ho.preimage continuous_subtype_val),
    image_mono (fun x hx => (hD (hAi hx).1).2),Set.disjoint_left.mpr ?_,?_⟩
  · rintro y ⟨x,hx,rfl⟩ hy
    have hkx : x ∈ K' := ⟨e x,hy,e.symm_apply_apply x⟩
    exact Set.disjoint_left.mp hOk hx ⟨x,hkx,rfl⟩
  · rw [← imageK]
    exact prot.transport e

end RauzyN4.BingRelativeCompactProtection
end
end OriginBingRelativeCompactProtection
/- END BingRelativeCompactProtection -/

/- BEGIN BingFiniteTraceWindow -/
section OriginBingFiniteTraceWindow

/-! Quantitative capture of the entire boundary trace of a stopped descendant. -/

noncomputable section
open Set Metric

namespace RauzyN4.BingFiniteTraceWindow

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X : Type*} [PseudoMetricSpace X]

/-- The pieces need only be closed and have the stated diameter bound.
A connected union of at most `n` pieces cannot cross a length greater than
`n * δ`, including when some pieces are empty. -/
theorem dist_le_card_mul_of_preconnected_union {ι : Type*} [Fintype ι]
    (P : ι → Set X) (closed : ∀ i, IsClosed (P i)) {δ : ℝ} (hδ : 0 ≤ δ)
    (small : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist x y ≤ δ)
    (conn : IsPreconnected (⋃ i, P i)) {x y : X}
    (hx : x ∈ ⋃ i, P i) (hy : y ∈ ⋃ i, P i) :
    dist x y ≤ (Fintype.card ι : ℝ) * δ := by
  classical
  obtain ⟨i₀,h₀⟩ := mem_iUnion.mp hx
  let Good (J : Finset ι) := i₀ ∈ J ∧
    ∀ i ∈ J, ∀ b ∈ P i, dist x b ≤ (J.card : ℝ) * δ
  have start : Good {i₀} := by
    refine ⟨Finset.mem_singleton_self _,?_⟩
    intro i hi b hb
    have eq := Finset.mem_singleton.mp hi
    subst i
    simpa using small i₀ x h₀ b hb
  let admissible := Finset.univ.filter Good
  obtain ⟨J,hJ,maximal⟩ := admissible.exists_max_image Finset.card
    (show admissible.Nonempty from ⟨{i₀},Finset.mem_filter.mpr ⟨Finset.mem_univ _,start⟩⟩)
  have good : Good J := (Finset.mem_filter.mp hJ).2
  let L := ⋃ i ∈ J, P i
  let R := ⋃ i ∈ Jᶜ, P i
  have lclosed : IsClosed L := isClosed_biUnion_finset (fun i _ => closed i)
  have rclosed : IsClosed R := isClosed_biUnion_finset (fun i _ => closed i)
  have sep : Disjoint L R := by
    apply Set.disjoint_left.mpr
    rintro b hbl hbr
    obtain ⟨i,hi,bi⟩ := mem_iUnion₂.mp hbl
    obtain ⟨j,hj,bj⟩ := mem_iUnion₂.mp hbr
    have hj' : j ∉ J := Finset.mem_compl.mp hj
    have extend : Good (insert j J) := by
      refine ⟨Finset.mem_insert_of_mem good.1,?_⟩
      intro k hk z hz
      rw [Finset.card_insert_of_notMem hj',Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rcases Finset.mem_insert.mp hk with eq | hk
      · subst k
        exact (dist_triangle x b z).trans (add_le_add (good.2 i hi b bi) (small j b bj z hz))
      · exact (good.2 k hk z hz).trans (le_add_of_nonneg_right hδ)
    have bad := maximal (insert j J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,extend⟩)
    rw [Finset.card_insert_of_notMem hj'] at bad
    omega
  have cover : (⋃ i, P i) ⊆ L ∪ R := by
    intro t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    by_cases hs : i ∈ J
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,hs,hi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_compl.mpr hs,hi⟩)
  have xL : x ∈ L := mem_iUnion₂.mpr ⟨i₀,good.1,h₀⟩
  have onLeft : (⋃ i, P i) ⊆ L := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp conn L R lclosed rclosed cover
      (eq_empty_iff_forall_notMem.mpr (fun _ h => Set.disjoint_left.mp sep h.2.1 h.2.2)) with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp sep xL (h hx))
  obtain ⟨i,hi,yi⟩ := mem_iUnion₂.mp (onLeft hy)
  exact (good.2 i hi y yi).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast J.card_le_univ) hδ)

/-- One positive mesh threshold works for every later family with at most `m`
pieces, provided the whole trace is preconnected and touches the fixed compact.
The ambient open window and the compact are chosen first. -/
theorem exists_mesh_capturing_connected_traces {A N : Set X}
    (hA : IsCompact A) (hN : IsOpen N) (hAN : A ⊆ N) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), n ≤ m → ∀ P : Fin n → Set X,
      (∀ i, IsClosed (P i)) →
      (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist x y ≤ δ) →
      IsPreconnected (⋃ i, P i) → (A ∩ ⋃ i, P i).Nonempty → (⋃ i, P i) ⊆ N := by
  obtain ⟨d,hd,thick⟩ := hA.exists_thickening_subset_open hN hAN
  let δ := d / ((m : ℝ) + 1)
  have denom : 0 < (m : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hd denom
  have budget : (m : ℝ) * δ < d := by
    have eq : ((m : ℝ) + 1) * δ = d := by
      dsimp [δ]
      field_simp [denom.ne']
    linarith [show ((m : ℝ) + 1) * δ = (m : ℝ) * δ + δ by ring]
  refine ⟨δ,hδ,?_⟩
  intro n hn P closed small conn touch b hb
  obtain ⟨a,ha,haP⟩ := touch
  have near := dist_le_card_mul_of_preconnected_union P closed hδ.le small conn hb haP
  rw [Fintype.card_fin] at near
  refine thick (Metric.mem_thickening_iff.mpr ⟨a,ha,?_⟩)
  exact (near.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hδ.le)).trans_lt budget

/-- Each fine cell that meets `A` lies in one of the intermediate stopped
bodies. Its *entire* trace is included in that body's connected trace.
The union contains every such fine cell including all their boundaries. -/
theorem captured_union_of_descendants {ι σ : Type*} (W : ι → Set X) (V : σ → Set X)
    (parent : ι → σ) (nest : ∀ i, W i ⊆ V (parent i))
    {A S N : Set X}
    (captured : ∀ j, (A ∩ V j).Nonempty → V j ∩ S ⊆ N) :
    (⋃ i ∈ {i | (A ∩ W i).Nonempty}, W i) ∩ S ⊆ N := by
  rintro x ⟨hxs,hS⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hxs
  obtain ⟨a,ha,hW⟩ := hi
  have hit : (A ∩ V (parent i)).Nonempty := ⟨a,ha,nest i hW⟩
  exact captured (parent i) hit ⟨nest i hx,hS⟩

/-- From a stopped body's explicit boundary pieces and their source-coordinate
mesh, pass directly to the union of all the deepest boundary-touching bodies. -/
theorem exists_mesh_capturing_descendants {A S N : Set X}
    (hA : IsCompact A) (hN : IsOpen N) (hAN : A ⊆ N) (hAS : A ⊆ S) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι σ : Type*} (W : ι → Set X) (V : σ → Set X) (parent : ι → σ),
      (∀ i, W i ⊆ V (parent i)) →
      (∀ j, (A ∩ V j).Nonempty → ∃ (n : ℕ) (P : Fin n → Set X),
        n ≤ m ∧ V j ∩ S = ⋃ i, P i ∧ (∀ i, IsClosed (P i)) ∧
        (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist x y ≤ δ) ∧ IsPreconnected (V j ∩ S)) →
      (⋃ i ∈ {i | (A ∩ W i).Nonempty}, W i) ∩ S ⊆ N := by
  obtain ⟨δ,hδ,capture⟩ := exists_mesh_capturing_connected_traces hA hN hAN m
  refine ⟨δ,hδ,?_⟩
  intro ι σ W V parent nest frame
  apply captured_union_of_descendants W V parent nest
  intro j hit
  obtain ⟨n,P,hn,eq,closed,small,conn⟩ := frame j hit
  rw [eq] at conn ⊢
  apply capture n hn P closed small conn
  obtain ⟨a,ha,hV⟩ := hit
  exact ⟨a,ha,eq.subset ⟨hV,hAS ha⟩⟩

end RauzyN4.BingFiniteTraceWindow
end
end OriginBingFiniteTraceWindow
/- END BingFiniteTraceWindow -/

/- BEGIN BingClosedCellCompactProtection -/
section OriginBingClosedCellCompactProtection

/-!
Glue homeomorphisms of a finite closed cell cover along their pointwise
fixed intersections. This also handles cells at different stopping depths.
-/

noncomputable section
open Set

namespace RauzyN4.BingClosedCellCompactProtection

open BingRelativeCompactProtection

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]

private theorem exists_map_on_closed_cells
    (C : ι → Set X) (closed : ∀ i, IsClosed (C i)) (cover : ⋃ i, C i = univ)
    (f : ∀ i, C i → X) (cont : ∀ i, Continuous (f i))
    (agree : ∀ i j (x : X) (hi : x ∈ C i) (hj : x ∈ C j),
      f i ⟨x,hi⟩ = f j ⟨x,hj⟩) :
    ∃ g : X → X, Continuous g ∧ ∀ i (x : C i), g x.val = f i x := by
  refine ⟨Set.liftCover C f agree cover,continuous_iff_isClosed.mpr ?_,
    fun _ x => Set.liftCover_coe x⟩
  intro t ht
  rw [Set.preimage_liftCover]
  exact isClosed_iUnion_of_finite (fun i => (closed i).isClosedMap_subtype_val _ (ht.preimage (cont i)))

/-- Build the homeomorphism, including its continuous inverse, from the actual
closed cover; every old stopped cell is preserved individually. -/
theorem exists_homeomorph_glued_on_cells
    (C : ι → Set X) (closed : ∀ i, IsClosed (C i)) (cover : ⋃ i, C i = univ)
    (B : ∀ i, Set (C i))
    (meet : ∀ i j, i ≠ j → ∀ (x : X) (hi : x ∈ C i), x ∈ C j → (⟨x,hi⟩ : C i) ∈ B i)
    (H : ∀ i, C i ≃ₜ C i) (fixed : ∀ i, EqOn (H i) id (B i)) :
    ∃ G : X ≃ₜ X, (∀ i (x : C i), G x.val = (H i x).val) ∧
      (∀ i, G '' C i = C i) ∧ ∀ s : Set ι, G '' (⋃ i ∈ s, C i) = ⋃ i ∈ s, C i := by
  classical
  have chooseMap (h : ∀ i, C i ≃ₜ C i) (fix : ∀ i, EqOn (h i) id (B i)) :
      ∃ g : X → X, Continuous g ∧ ∀ i (x : C i), g x.val = (h i x).val := by
    apply exists_map_on_closed_cells C closed cover (fun i x => (h i x).val)
      (fun i => continuous_subtype_val.comp (h i).continuous)
    intro i j x hi hj
    by_cases eq : i = j
    · subst j
      rfl
    · rw [fix i (meet i j eq x hi hj),fix j (meet j i (Ne.symm eq) x hj hi)] <;> rfl
  have inverseFix (i : ι) : EqOn (H i).symm id (B i) := by
    intro x hx
    have f := fixed i hx
    apply (H i).injective
    exact ((H i).apply_symm_apply x).trans f.symm
  obtain ⟨f,hf,hf'⟩ := chooseMap H fixed
  obtain ⟨g,hg,hg'⟩ := chooseMap (fun i => (H i).symm) inverseFix
  have joint (x : X) : ∃ i, x ∈ C i := iUnion_eq_univ_iff.mp cover x
  let G : X ≃ₜ X := {
    toFun := f
    invFun := g
    left_inv := by
      intro x
      obtain ⟨i,hi⟩ := joint x
      rw [hf' i ⟨x,hi⟩,hg' i (H i ⟨x,hi⟩),(H i).symm_apply_apply]
    right_inv := by
      intro x
      obtain ⟨i,hi⟩ := joint x
      rw [hg' i ⟨x,hi⟩,hf' i ((H i).symm ⟨x,hi⟩),(H i).apply_symm_apply]
    continuous_toFun := hf
    continuous_invFun := hg }
  have parents (i : ι) : G '' C i = C i := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change f x ∈ C i
      rw [hf' i ⟨x,hx⟩]
      exact (H i ⟨x,hx⟩).property
    · intro hy
      let z := (H i).symm ⟨y,hy⟩
      refine ⟨z.val,z.property,?_⟩
      change f z.val = y
      rw [hf' i z]
      exact congrArg Subtype.val ((H i).apply_symm_apply ⟨y,hy⟩)
  refine ⟨G,hf',parents,?_⟩
  intro s
  simp only [Set.image_iUnion,parents]

/-- On unmarked cells the identity suffices. The protected set `K` is global,
so it may cross any number of old faces. Its restrictions, in subtype coordinates,
are used by the local operations. The fixed set `R` can be the root boundary. -/
theorem exists_protection_on_whole_cover
    (C : ι → Set X) (closed : ∀ i, IsClosed (C i)) (cover : ⋃ i, C i = univ)
    (B : ∀ i, Set (C i))
    (meet : ∀ i j, i ≠ j → ∀ (x : X) (hi : x ∈ C i), x ∈ C j → (⟨x,hi⟩ : C i) ∈ B i)
    (R K : Set X) (root : ∀ i (x : C i), x.val ∈ R → x ∈ B i)
    (N U : ∀ i, Set (C i)) (compact : ∀ i, IsCompact (U i))
    (trace : ∀ i, U i ∩ B i ⊆ N i)
    (active : ∀ i, U i = ∅ ∨ Protects (B i) (Subtype.val ⁻¹' K) (N i)) :
    ∃ G : X ≃ₜ X, EqOn G id R ∧ (∀ i, G '' C i = C i) ∧
      (∀ s : Set ι, G '' (⋃ i ∈ s, C i) = ⋃ i ∈ s, C i) ∧
      Disjoint (G '' (⋃ i, (Subtype.val : C i → X) '' U i)) K := by
  classical
  have localCap (i : ι) : ∃ H : C i ≃ₜ C i,
      EqOn H id (B i) ∧ Disjoint (H '' U i) (Subtype.val ⁻¹' K) := by
    rcases active i with h | h
    · refine ⟨Homeomorph.refl _,fun _ _ => rfl,?_⟩
      simpa only [h,Set.image_empty] using (Set.empty_disjoint (Subtype.val ⁻¹' K : Set (C i)))
    · exact h (U i) (compact i) (trace i)
  choose H hfixed hD using localCap
  obtain ⟨G,eq,each,parents⟩ := exists_homeomorph_glued_on_cells C closed cover B meet H hfixed
  refine ⟨G,?_,each,parents,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp cover x
    exact (eq i ⟨x,hi⟩).trans (congrArg Subtype.val (hfixed i (root i ⟨x,hi⟩ hx)))
  · rintro _ ⟨x,hx,rfl⟩ hk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := hi
    apply Set.disjoint_left.mp (hD i) ⟨z,hz,rfl⟩
    change (H i z).val ∈ K
    rw [← eq i z]
    exact hk

end RauzyN4.BingClosedCellCompactProtection
end
end OriginBingClosedCellCompactProtection
/- END BingClosedCellCompactProtection -/

/- BEGIN BingStoppedCellProtection -/
section OriginBingStoppedCellProtection

/-! One compact-protection step on an arbitrary previously transported root. -/

noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingStoppedCellProtection

open BingRelativeCompactProtection

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The two marked subsets of the current cell are actual images in the
ordinary chart. Piecewise linearity is required on the source ball alone. -/
structure TraceChart (Y : Type*) [TopologicalSpace Y] (B A : Set Y) where
  model : Set E3
  ball : IsPLBall 3 model
  trace : Set E3
  chart : model ≃ₜ Y
  compact : IsCompact trace
  connected : IsConnected trace
  inWall : trace ⊆ frontier model
  complement : IsConnected (frontier model \ trace)
  wall_eq : chart '' ((Subtype.val : model → E3) ⁻¹' frontier model) = B
  trace_eq : chart '' ((Subtype.val : model → E3) ⁻¹' trace) = A

theorem TraceChart.window {Y : Type*} [TopologicalSpace Y] {B A K : Set Y}
    (t : TraceChart Y B A) (hK : IsCompact K) (sep : Disjoint A K) :
    ∃ N : Set Y, IsOpen N ∧ A ⊆ N ∧ Disjoint N K ∧ Protects B K N := by
  have sep' : Disjoint (t.chart '' ((Subtype.val : t.model → E3) ⁻¹' t.trace)) K :=
    t.trace_eq.symm ▸ sep
  simpa only [t.wall_eq,t.trace_eq] using
    exists_protection_in_chart t.ball t.chart t.compact t.connected t.inWall t.complement K hK sep'

/-- The common mesh is positive even when the index type is empty. -/
private theorem common_mesh {ι : Type*} [Finite ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ d i := by
  classical
  letI := Fintype.ofFinite ι
  let budget : Finset ℝ := insert 1 (Finset.univ.image d)
  have nonempty : budget.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := budget.min' nonempty
  have hδ : δ ∈ budget := budget.min'_mem _
  have pos : 0 < δ := by
    rcases Finset.mem_insert.mp hδ with h | h
    · simpa only [h] using (zero_lt_one : (0:ℝ) < 1)
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
      exact eq ▸ hd i
  exact ⟨δ,pos,fun i => budget.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ i)))⟩

/-- The union of all whole descendants meeting the root boundary, inside a
single old stopped cell. The inherited root boundary is recorded by `A`. -/
def touchingUnion {Y : Type*} {n : ℕ} (A : Set Y) (W : Fin n → Set Y) : Set Y :=
  ⋃ i ∈ {i | (A ∩ W i).Nonempty}, W i

theorem touchingUnion_isCompact {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (A : Set Y) (W : Fin n → Set Y) (hc : ∀ i, IsCompact (W i)) :
    IsCompact (touchingUnion A W) :=
  isCompact_iUnion (fun i => isCompact_iUnion (fun _ => hc i))

private theorem touchingUnion_empty {Y : Type*} {n : ℕ} (W : Fin n → Set Y) :
    touchingUnion ∅ W = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp hx
  obtain ⟨a,ha,_⟩ := hi
  exact ha

/-- Choose every window and one common positive mesh before any deeper stops
or deepest uniform descendants are supplied. On an active cell only the true
whole-boundary frame, its connectedness and its mesh are needed at the second
stopping level. At the first level inactive cells may be entirely inside the
protected compact. They require no local motion.

The quantity `m` is the bound on the number of closed pieces of a single
intermediate trace. In the verified integer frame table it has value 82. -/
theorem exists_stopped_cell_protection {X : Type*} [MetricSpace X]
    {ι : Type*} [Finite ι] (C : ι → Set X) (closed : ∀ i, IsClosed (C i))
    (cover : ⋃ i, C i = univ) (B : ∀ i, Set (C i))
    (meet : ∀ i j, i ≠ j → ∀ (x : X) (hi : x ∈ C i), x ∈ C j → (⟨x,hi⟩ : C i) ∈ B i)
    (R K : Set X) (hR : IsCompact R) (hK : IsCompact K) (sep : Disjoint R K)
    (traces : ∀ i, (Subtype.val : C i → X) ⁻¹' R ⊆ B i)
    (charts : ∀ i, (Subtype.val : C i → X) ⁻¹' R = ∅ ∨
      Nonempty (TraceChart (C i) (B i) ((Subtype.val : C i → X) ⁻¹' R))) (m : ℕ) :
    ∃ (N : ∀ i, Set (C i)) (δ : ℝ), 0 < δ ∧
      (∀ i, IsOpen (N i) ∧ (Subtype.val : C i → X) ⁻¹' R ⊆ N i ∧
        Disjoint (N i) (Subtype.val ⁻¹' K)) ∧
      ∀ (a b : ι → ℕ) (W : ∀ i, Fin (a i) → Set (C i)) (V : ∀ i, Fin (b i) → Set (C i))
        (parent : ∀ i, Fin (a i) → Fin (b i)),
        (∀ i w, IsCompact (W i w)) → (∀ i w, W i w ⊆ V i (parent i w)) →
        (∀ i v, (((Subtype.val : C i → X) ⁻¹' R) ∩ V i v).Nonempty →
          ∃ (n : ℕ) (P : Fin n → Set (C i)), n ≤ m ∧ V i v ∩ B i = ⋃ k, P k ∧
            (∀ k, IsClosed (P k)) ∧
            (∀ k, ∀ x ∈ P k, ∀ y ∈ P k, dist x y ≤ δ) ∧ IsPreconnected (V i v ∩ B i)) →
        ∃ G : X ≃ₜ X, EqOn G id R ∧ (∀ i, G '' C i = C i) ∧
          (∀ s : Set ι, G '' (⋃ i ∈ s, C i) = ⋃ i ∈ s, C i) ∧
          Disjoint (G '' (⋃ i, (Subtype.val : C i → X) ''
            touchingUnion (Subtype.val ⁻¹' R) (W i))) K := by
  classical
  let A (i : ι) : Set (C i) := Subtype.val ⁻¹' R
  let K' (i : ι) : Set (C i) := Subtype.val ⁻¹' K
  have pick (i : ι) : ∃ N : Set (C i), IsOpen N ∧ A i ⊆ N ∧ Disjoint N (K' i) ∧
      (A i = ∅ ∨ Protects (B i) (K' i) N) := by
    rcases charts i with empty | hchart
    · exact ⟨∅,isOpen_empty,empty.subset,Set.empty_disjoint _,Or.inl empty⟩
    · let t := Classical.choice hchart
      obtain ⟨N,hn,ha,off,hp⟩ := t.window ((closed i).isClosedEmbedding_subtypeVal.isCompact_preimage hK)
        (Set.disjoint_left.mpr (fun _ h => Set.disjoint_left.mp sep h))
      exact ⟨N,hn,ha,off,Or.inr hp⟩
  choose N hN hAN hNK op using pick
  have thresholds (i : ι) := BingFiniteTraceWindow.exists_mesh_capturing_descendants
    ((closed i).isClosedEmbedding_subtypeVal.isCompact_preimage hR) (hN i) (hAN i) (traces i) m
  choose d hd capture using thresholds
  obtain ⟨δ,hδ,less⟩ := common_mesh d hd
  refine ⟨N,δ,hδ,fun i => ⟨hN i,hAN i,hNK i⟩,?_⟩
  intro a b W V parent compact nest frame
  let U (i : ι) := touchingUnion (A i) (W i)
  have inside (i : ι) : U i ∩ B i ⊆ N i := by
    apply capture i (W i) (V i) (parent i) (nest i)
    intro j hit
    obtain ⟨n,P,hn,eq,hc,small,conn⟩ := frame i j hit
    exact ⟨n,P,hn,eq,hc,fun k x hx y hy => (small k x hx y hy).trans (less i),conn⟩
  have active (i : ι) : U i = ∅ ∨ Protects (B i) (K' i) (N i) := by
    rcases op i with empty | p
    · exact Or.inl (show touchingUnion (A i) (W i) = ∅ by rw [empty,touchingUnion_empty])
    · exact Or.inr p
  exact BingClosedCellCompactProtection.exists_protection_on_whole_cover C closed cover B meet R K
    (fun i x hx => traces i hx) N U (fun i => touchingUnion_isCompact _ _ (compact i)) inside active

end RauzyN4.BingStoppedCellProtection
end
end OriginBingStoppedCellProtection
/- END BingStoppedCellProtection -/
