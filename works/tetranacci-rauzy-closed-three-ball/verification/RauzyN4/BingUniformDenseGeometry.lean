import RauzyN4.BingSeparatedAmbientApproximants
import DifferentialGeometry.Topology.Connected.PhragmenBrouwer
import DifferentialGeometry.Topology.Connected.SeparatorLocation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! Connected lifts through the terminal spheres on a specified side of the original
boundary. The protected maps and the separating property are used together. -/

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingUniformDenseGeometry

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3800000

/-- Every closed separator contains a preconnected closed separator when the ambient
space is simply connected and locally path connected. Compactness of an individual
competing path suffices to pass to the intersection of a chain of separators. -/
theorem exists_closed_preconnected_separator
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    {C A B : Set X} (hC : IsClosed C) (hAB : Separates C A B)
    (hA : IsPreconnected A) (hB : IsPreconnected B) :
    ∃ M ⊆ C, IsClosed M ∧ IsPreconnected M ∧ Separates M A B := by
  classical
  let S : Set (Set X) := {D | IsClosed D ∧ Separates D A B}
  obtain ⟨M, hMC, hM⟩ := zorn_superset_nonempty S (x := C) (hx := ⟨hC, hAB⟩) (by
    intro c hc hchain hne
    let _ : Nonempty c := hne.to_subtype
    let D (i : c) : Set X := i.val
    let K : Set X := ⋂ i : c, D i
    have hclosed (i : c) : IsClosed (D i) := (hc i.property).1
    have hsep (i : c) : Separates (D i) A B := (hc i.property).2
    have hsub (i : c) : K ⊆ D i := iInter_subset _ i
    have hdir : Directed (· ⊇ ·) D := by
      intro i j
      rcases hchain.total i.property j.property with hij | hji
      · exact ⟨i, Subset.rfl, hij⟩
      · exact ⟨j, hji, Subset.rfl⟩
    have hK : IsClosed K := isClosed_iInter hclosed
    let i₀ : c := Classical.choice inferInstance
    have ha := (hsep i₀).left_subset_compl.trans (compl_subset_compl.mpr (hsub i₀))
    have hb := (hsep i₀).right_subset_compl.trans (compl_subset_compl.mpr (hsub i₀))
    refine ⟨K, ⟨hK, separates_of_not_joinedIn hK ha hb ?_⟩, fun d hd => hsub ⟨d, hd⟩⟩
    intro a aA b bB hab
    let p := hab.somePath
    have havoid (t : unitInterval) : p t ∉ K := hab.somePath_mem t
    have empty_inter : range p ∩ K = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨t, rfl⟩, ht⟩
      exact havoid t ht
    obtain ⟨i, hi⟩ := (isCompact_range p.continuous).elim_directed_family_closed
      D hclosed empty_inter hdir
    have haP : (A ∩ range p).Nonempty := ⟨a, aA, 0, p.source⟩
    have hbP : (B ∩ range p).Nonempty := ⟨b, bB, 1, p.target⟩
    obtain ⟨z, hzD, hzP⟩ := (hsep i).inter_nonempty_of_isPreconnected
      (isConnected_range p.continuous).isPreconnected haP hbP
    have hz : z ∈ range p ∩ D i := ⟨hzP, hzD⟩
    rw [hi] at hz
    exact hz)
  have hm : IsClosed M ∧ Separates M A B := hM.prop
  refine ⟨M, hMC, hm.1, ?_, hm.2⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hm.1).mpr
  intro U V hU hV hcov hdis
  have hUV : (M ∩ U) ∪ (M ∩ V) = M := by
    ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      rcases hcov hz with hu | hv
      · exact Or.inl ⟨hz, hu⟩
      · exact Or.inr ⟨hz, hv⟩
  have hdis' : Disjoint (M ∩ U) (M ∩ V) := hdis.mono inter_subset_right inter_subset_right
  rcases phragmen_brouwer (hm.1.inter hU) (hm.1.inter hV) hdis' hA hB
      (hUV.symm ▸ hm.2) with hu | hv
  · have heq := hM.eq_of_le (y := M ∩ U) ⟨hm.1.inter hU, hu⟩ inter_subset_left
    exact Or.inl (heq ▸ (inter_subset_right : M ∩ U ⊆ U))
  · have heq := hM.eq_of_le (y := M ∩ V) ⟨hm.1.inter hV, hv⟩ inter_subset_left
    exact Or.inr (heq ▸ (inter_subset_right : M ∩ V ⊆ V))

private local instance : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
private local instance : LocallyPathConnectedSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

/-- A single compact connected subset of the pullback spans every parameter fibre.
It continues to separate the bottom of the parameter cylinder from its top. -/
theorem exists_compact_connected_spanning_lift
    {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace Z]
    (f : C(Y × unitInterval, Z)) {T A B : Set Z} (hT : IsClosed T)
    (hsep : Separates T A B) (f₀ : ∀ q, f (q, 0) ∈ A) (f₁ : ∀ q, f (q, 1) ∈ B) :
    ∃ M : Set (Y × unitInterval), IsCompact M ∧ IsConnected M ∧
      M ⊆ f ⁻¹' T ∧ (∀ q : Y, ∃ t : unitInterval, (q,t) ∈ M) ∧
      Separates M (range (fun q : Y => (q, (0 : unitInterval))))
        (range (fun q : Y => (q, (1 : unitInterval)))) := by
  let _ : SimplyConnectedSpace (Y × unitInterval) := by
    let e : Y × unitInterval ≃ₕ Y :=
      ((ContinuousMap.HomotopyEquiv.refl Y).prodCongr
        (ContractibleSpace.hequiv_unit unitInterval).some).trans
          (Homeomorph.prodUnique Y Unit).toHomotopyEquiv
    exact e.simplyConnectedSpace
  let level (t : unitInterval) : Set (Y × unitInterval) := range (fun q : Y => (q,t))
  have hlevel (t : unitInterval) : IsPreconnected (level t) :=
    (isConnected_range (continuous_id.prodMk (continuous_const (y := t)))).isPreconnected
  have pull : Separates (f ⁻¹' T) (level 0) (level 1) := by
    obtain ⟨U,V,hU,hV,hd,huv,hA,hB⟩ := hsep
    refine ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage f.continuous, hV.preimage f.continuous,
      hd.preimage f, ?_, ?_, ?_⟩
    · rw [← preimage_union, huv, preimage_compl]
    · rintro _ ⟨q,rfl⟩
      exact hA (f₀ q)
    · rintro _ ⟨q,rfl⟩
      exact hB (f₁ q)
  obtain ⟨M,hm,hclosed,hconn,hwall⟩ :=
    exists_closed_preconnected_separator (hT.preimage f.continuous) pull (hlevel 0) (hlevel 1)
  have hits (q : Y) : ∃ t : unitInterval, (q,t) ∈ M := by
    let column : Set (Y × unitInterval) := range (fun t : unitInterval => (q,t))
    have hc : IsPreconnected column :=
      (isConnected_range ((continuous_const (y := q)).prodMk continuous_id)).isPreconnected
    obtain ⟨_, hz, t, rfl⟩ := hwall.inter_nonempty_of_isPreconnected hc
      ⟨(q,0), ⟨q,rfl⟩, ⟨0,rfl⟩⟩ ⟨(q,1), ⟨q,rfl⟩, ⟨1,rfl⟩⟩
    exact ⟨t,hz⟩
  let q : Y := Classical.choice inferInstance
  obtain ⟨t,ht⟩ := hits q
  exact ⟨M, hclosed.isCompact, ⟨⟨(q,t),ht⟩, hconn⟩, hm, hits, hwall⟩

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S2 := ↥(sphere (0 : E) 1)

open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere BingPLSphereAmbientApproximants

/-- For every continuously parametrized arc, disk, or sphere, the same terminal stage
contains a connected lift. The entire lift stays in a thin tube of the boundary patch,
and every input label has a hit on its own straight segment. -/
theorem terminal_stage_spans_parameter_patch
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (p : C(Y,S2))
    {a : E} {ε δ η : ℝ} {hle : δ ≤ ε} {F : C(S2,E)} {T : Set E} {H : E ≃ₜ E}
    (s : AmbientSphereStage boundaryEmbedding fixedWordBoundary a ε δ η hle F T H) :
    ∃ K : Set E, IsCompact K ∧ IsConnected K ∧ K ⊆ T ∧
      K ⊆ thickening η (range (fun q : Y => boundaryEmbedding (p q))) ∧
      ∀ q : Y, ∃ t : unitInterval,
        AffineMap.lineMap (boundaryEmbedding (p q)) (F (p q)) (t : ℝ) ∈ K := by
  let f : C(Y × unitInterval,E) := {
    toFun z := AffineMap.lineMap (boundaryEmbedding (p z.1)) (F (p z.1)) (z.2 : ℝ)
    continuous_toFun := by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop }
  have f₀ (q : Y) : f (q,0) ∈ fixedWordBoundary := by
    rw [fixedWordBoundary_eq_embedding_range]
    simp [f]
  have f₁ (q : Y) : f (q,1) ∈ range F := by
    simp [f]
  obtain ⟨M,hM,hMc,hsub,hall,_⟩ := exists_compact_connected_spanning_lift f
    s.pl_sphere.isPolyhedron.isCompact.isClosed s.separates f₀ f₁
  refine ⟨f '' M, hM.image f.continuous, hMc.image f f.continuous.continuousOn,
    ?_, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hsub hz
  · rintro _ ⟨⟨q,t⟩,_,rfl⟩
    apply mem_thickening_iff.mpr
    refine ⟨boundaryEmbedding (p q), ⟨q,rfl⟩, ?_⟩
    change dist (AffineMap.lineMap _ _ (t : ℝ)) _ < η
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    have h := mul_le_mul_of_nonneg_right t.property.2
      (dist_nonneg (x := boundaryEmbedding (p q)) (y := F (p q)))
    rw [one_mul] at h
    exact h.trans_lt ((dist_comm _ _).trans_lt (s.protected_close (p q)))
  · intro q
    obtain ⟨t, ht⟩ := hall q
    exact ⟨t, (q,t), ht, rfl⟩

/-- Literal projected-prefix specialization. The PL sphere at each stage is chosen
before the parameter arc and contains a compact continuum lifting every label of that
arc simultaneously. -/
theorem fixed_word_separated_spheres_span_all_arcs
    (a : E) (ha : a ∈ fixedWordBoundaryᶜ) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (F : ℕ → C(S2,E)),
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, (H n) '' sphere (0 : E) 1 = T n) ∧
      (∀ n q, dist (F n q) (boundaryEmbedding q) < b n) ∧
      ∀ (n : ℕ) (p : C(unitInterval,S2)),
        ∃ K : Set E, IsCompact K ∧ IsConnected K ∧ K ⊆ T n ∧
          K ⊆ thickening (b n) (range (fun q => boundaryEmbedding (p q))) ∧
          ∀ q : unitInterval, ∃ t : unitInterval,
            AffineMap.lineMap (boundaryEmbedding (p q)) (F n (p q)) (t : ℝ) ∈ K := by
  obtain ⟨δ, hδ, _, produce⟩ :=
    BingSeparatedAmbientApproximants.exists_fixed_word_separated_ambient_approximants
      a ha (ε := 1) (by norm_num)
  obtain ⟨ρ,_,F,T,H,_,hρ,hs,hdis,_⟩ := produce b hb
  refine ⟨T,H,F,hdis,fun n => (hs n).sphere_image,
    fun n q => ((hs n).protected_close q).trans_le (hρ n).2, ?_⟩
  intro n p
  obtain ⟨K,hK,hc,hT,hsmall,hall⟩ := terminal_stage_spans_parameter_patch p (hs n)
  exact ⟨K,hK,hc,hT,hsmall.trans (thickening_mono (hρ n).2 _),hall⟩

private theorem sphere_locally_path_connected : LocallyPathConnectedSpace S2 :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2

/-- A connected lift in an ambient sphere has actual joining paths inside every
open work domain containing it. No local connectivity of the lift is needed. -/
theorem joinedIn_sphere_work_domain {T K U : Set E} (H : E ≃ₜ E)
    (hT : H '' sphere (0 : E) 1 = T) (hK : IsPreconnected K) (hKT : K ⊆ T)
    (hU : IsOpen U) (hKU : K ⊆ U) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    JoinedIn (T ∩ U) x y := by
  let _ : LocallyPathConnectedSpace S2 := sphere_locally_path_connected
  let _ : LocallyPathConnectedSpace T := by
    rw [← hT]
    exact (H.image _).isQuotientMap.locallyPathConnectedSpace
  let V : Set T := Subtype.val ⁻¹' U
  let L : Set T := Subtype.val ⁻¹' K
  let X : T := ⟨x, hKT hx⟩
  let Y : T := ⟨y, hKT hy⟩
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  have hL : IsPreconnected L := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected ((Subtype.val : T → E) '' ((Subtype.val : T → E) ⁻¹' K))
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hKT]
  have incl : L ⊆ V := preimage_mono hKU
  have hLX : X ∈ L := hx
  have hLY : Y ∈ L := hy
  have xx := mem_connectedComponentIn (incl hLX)
  have yy := hL.subset_connectedComponentIn hLX incl hLY
  have pc := (hV.connectedComponentIn (x := X)).isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (incl hLX))
  have path := (pc.joinedIn X xx Y yy).mono (connectedComponentIn_subset _ _)
  have lifted := path.map (f := (Subtype.val : T → E)) continuous_subtype_val
  exact lifted.mono (by rintro _ ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩)

/-- For any prescribed old coordinate at each precision, the same column lift and
every joining path in its work domain have a single label controlling both coordinates.
The input chart may change with the stage. It is supplied before selecting the spheres. -/
theorem fixed_word_two_coordinate_paths
    (a : E) (ha : a ∈ fixedWordBoundaryᶜ) (G : ℕ → E ≃ₜ E)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (F : ℕ → C(S2,E)),
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, (H n) '' sphere (0 : E) 1 = T n) ∧
      ∀ (n : ℕ) (p : C(unitInterval,S2)),
        ∃ (K U : Set E), IsCompact K ∧ IsConnected K ∧ IsOpen U ∧ K ⊆ T n ∩ U ∧
          (∀ q : unitInterval, ∃ t : unitInterval,
            AffineMap.lineMap (boundaryEmbedding (p q)) (F n (p q)) (t : ℝ) ∈ K) ∧
          (∀ x ∈ U, ∃ q : unitInterval,
            dist x (boundaryEmbedding (p q)) < b n ∧
            dist ((G n).symm x) ((G n).symm (boundaryEmbedding (p q))) < b n) ∧
          ∀ x ∈ K, ∀ y ∈ K, JoinedIn (T n ∩ U) x y := by
  have hc : IsCompact fixedWordBoundary := by
    rw [fixedWordBoundary_eq_embedding_range]
    exact isCompact_range boundaryEmbedding.continuous
  have modulus (n : ℕ) : ∃ r : ℝ, 0 < r ∧
      ∀ {y x : E}, dist y x < r → y ∈ fixedWordBoundary →
        dist ((G n).symm y) ((G n).symm x) < b n := by
    exact Metric.mem_uniformity_dist.mp (hc.uniformContinuousAt_of_continuousAt
      (G n).symm (fun _ _ => (G n).symm.continuous.continuousAt)
      (Metric.dist_mem_uniformity (hb n)))
  choose r hr hmod using modulus
  let d (n : ℕ) := min (r n) (b n)
  obtain ⟨T,H,F,hd,hH,_,hpatch⟩ := fixed_word_separated_spheres_span_all_arcs
    a ha d (fun n => lt_min (hr n) (hb n))
  refine ⟨T,H,F,hd,hH,?_⟩
  intro n p
  obtain ⟨K,hK,hC,hT,hthin,hall⟩ := hpatch n p
  let U := thickening (d n) (range (fun q => boundaryEmbedding (p q)))
  refine ⟨K,U,hK,hC,isOpen_thickening,subset_inter hT hthin,hall,?_,?_⟩
  · intro x hx
    obtain ⟨_,⟨q,rfl⟩,he⟩ := mem_thickening_iff.mp hx
    have hm : boundaryEmbedding (p q) ∈ fixedWordBoundary := by
      rw [fixedWordBoundary_eq_embedding_range]
      exact mem_range_self _
    refine ⟨q,he.trans_le (min_le_right _ _),?_⟩
    rw [dist_comm]
    apply hmod n _ hm
    exact (dist_comm _ _).trans_lt (he.trans_le (min_le_left _ _))
  · intro x hx y hy
    exact joinedIn_sphere_work_domain (H n) (hH n) hC.isPreconnected hT
      isOpen_thickening hthin hx hy

/-- A connected cylinder lift yields a path in the *parameter-labelled* open
work domain. Both coordinates vary continuously along this path. -/
theorem terminal_stage_synchronous_path
    (p : C(unitInterval,S2)) {a : E} {ε δ η : ℝ} {hle : δ ≤ ε}
    {F : C(S2,E)} {T : Set E} {H : E ≃ₜ E}
    (s : AmbientSphereStage boundaryEmbedding fixedWordBoundary a ε δ η hle F T H) :
    ∃ (l : Path (0 : unitInterval) 1) (u : C(unitInterval,E)),
      (∀ w, u w ∈ T ∧ dist (u w) (boundaryEmbedding (p (l w))) < η) ∧
      (∃ t : unitInterval, u 0 = AffineMap.lineMap (boundaryEmbedding (p 0)) (F (p 0)) (t : ℝ)) ∧
      (∃ t : unitInterval, u 1 = AffineMap.lineMap (boundaryEmbedding (p 1)) (F (p 1)) (t : ℝ)) := by
  let _ : LocallyPathConnectedSpace S2 := sphere_locally_path_connected
  let _ : LocallyPathConnectedSpace T := by
    rw [← s.sphere_image]
    exact (H.image _).isQuotientMap.locallyPathConnectedSpace
  let f : C(unitInterval × unitInterval,E) := {
    toFun z := AffineMap.lineMap (boundaryEmbedding (p z.1)) (F (p z.1)) (z.2 : ℝ)
    continuous_toFun := by simp only [AffineMap.lineMap_apply_module]; fun_prop }
  have f₀ (q : unitInterval) : f (q,0) ∈ fixedWordBoundary := by
    rw [fixedWordBoundary_eq_embedding_range]
    simp [f]
  have f₁ (q : unitInterval) : f (q,1) ∈ range F := by simp [f]
  obtain ⟨M,_,hMc,hm,hall,_⟩ := exists_compact_connected_spanning_lift f
    s.pl_sphere.isPolyhedron.isCompact.isClosed s.separates f₀ f₁
  let _ : ConnectedSpace M := isConnected_iff_connectedSpace.mp hMc
  let g : C(M, unitInterval × T) := {
    toFun z := (z.val.1, ⟨f z.val, hm z.property⟩)
    continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
      ((f.continuous.comp continuous_subtype_val).subtype_mk _) }
  let V : Set (unitInterval × T) := {z | dist (z.2 : E) (boundaryEmbedding (p z.1)) < η}
  have hopen : IsOpen V := isOpen_lt
    ((continuous_subtype_val.comp continuous_snd).dist
      (boundaryEmbedding.continuous.comp (p.continuous.comp continuous_fst))) continuous_const
  have hsub : range g ⊆ V := by
    rintro _ ⟨⟨⟨q,t⟩,_⟩,rfl⟩
    change dist (AffineMap.lineMap (boundaryEmbedding (p q)) (F (p q)) (t : ℝ))
      (boundaryEmbedding (p q)) < η
    rw [dist_lineMap_left, Real.norm_of_nonneg t.property.1]
    have h := mul_le_mul_of_nonneg_right t.property.2
      (dist_nonneg (x := boundaryEmbedding (p q)) (y := F (p q)))
    rw [one_mul] at h
    exact h.trans_lt ((dist_comm _ _).trans_lt (s.protected_close (p q)))
  obtain ⟨t₀,ht₀⟩ := hall 0
  obtain ⟨t₁,ht₁⟩ := hall 1
  let z₀ : M := ⟨(0,t₀),ht₀⟩
  let z₁ : M := ⟨(1,t₁),ht₁⟩
  have hc := (isConnected_range g.continuous).isPreconnected
  have v₀ := hsub (mem_range_self z₀)
  have pc := (hopen.connectedComponentIn (x := g z₀)).isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr v₀)
  have h₁ := hc.subset_connectedComponentIn (mem_range_self z₀) hsub (mem_range_self z₁)
  have j := (pc.joinedIn _ (mem_connectedComponentIn v₀) _ h₁).mono
    (connectedComponentIn_subset _ _)
  let w := j.somePath
  let l : Path (0 : unitInterval) 1 := w.map continuous_fst
  let u : C(unitInterval,E) := ⟨fun t => ((w t).2 : E),
    continuous_subtype_val.comp (continuous_snd.comp w.continuous)⟩
  refine ⟨l,u,fun t => ⟨(w t).2.property, j.somePath_mem t⟩, ⟨t₀,?_⟩, ⟨t₁,?_⟩⟩
  · exact congrArg (fun z : unitInterval × T => (z.2 : E)) w.source
  · exact congrArg (fun z : unitInterval × T => (z.2 : E)) w.target

/-- One sequence of disjoint PL ambient spheres for all the parametrized arcs.
Every actual surface path shadows its original arc pointwise, in both prescribed
coordinates, through a continuous parameter path from 0 to 1. -/
theorem fixed_word_two_coordinate_synchronous_paths
    (a : E) (ha : a ∈ fixedWordBoundaryᶜ) (G : ℕ → E ≃ₜ E)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (F : ℕ → C(S2,E)),
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, (H n) '' sphere (0 : E) 1 = T n) ∧
      ∀ (n : ℕ) (p : C(unitInterval,S2)),
        ∃ (l : Path (0 : unitInterval) 1) (u : C(unitInterval,E)),
          (∀ w, u w ∈ T n ∧ dist (u w) (boundaryEmbedding (p (l w))) < b n ∧
            dist ((G n).symm (u w)) ((G n).symm (boundaryEmbedding (p (l w)))) < b n) ∧
          (∃ t : unitInterval,
            u 0 = AffineMap.lineMap (boundaryEmbedding (p 0)) (F n (p 0)) (t : ℝ)) ∧
          (∃ t : unitInterval,
            u 1 = AffineMap.lineMap (boundaryEmbedding (p 1)) (F n (p 1)) (t : ℝ)) := by
  have hc : IsCompact fixedWordBoundary := by
    rw [fixedWordBoundary_eq_embedding_range]
    exact isCompact_range boundaryEmbedding.continuous
  have modulus (n : ℕ) : ∃ r : ℝ, 0 < r ∧
      ∀ {y x : E}, dist y x < r → y ∈ fixedWordBoundary →
        dist ((G n).symm y) ((G n).symm x) < b n := by
    exact Metric.mem_uniformity_dist.mp (hc.uniformContinuousAt_of_continuousAt
      (G n).symm (fun _ _ => (G n).symm.continuous.continuousAt)
      (Metric.dist_mem_uniformity (hb n)))
  choose r hr hmod using modulus
  obtain ⟨δ, hδ, _, produce⟩ :=
    BingSeparatedAmbientApproximants.exists_fixed_word_separated_ambient_approximants
      a ha (ε := 1) (by norm_num)
  obtain ⟨ρ,_,F,T,H,_,hρ,hs,hdis,_⟩ := produce (fun n => min (r n) (b n))
    (fun n => lt_min (hr n) (hb n))
  refine ⟨T,H,F,hdis,fun n => (hs n).sphere_image,?_⟩
  intro n p
  obtain ⟨l,u,h,hl,hu⟩ := terminal_stage_synchronous_path p (hs n)
  refine ⟨l,u,?_,hl,hu⟩
  intro w
  have hd := (h w).2.trans_le (hρ n).2
  refine ⟨(h w).1,hd.trans_le (min_le_right _ _),?_⟩
  rw [dist_comm]
  apply hmod n ((dist_comm _ _).trans_lt (hd.trans_le (min_le_left _ _)))
  rw [fixedWordBoundary_eq_embedding_range]
  exact mem_range_self _

end RauzyN4.BingUniformDenseGeometry
