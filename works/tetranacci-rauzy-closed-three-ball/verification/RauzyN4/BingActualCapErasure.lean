import RauzyN4.BingInnermostExtraSeam
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import Mathlib.Topology.Order.Compact

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingActualCapErasure
open BingOriginalSphereRetraction BingOriginalGlobalSeam BingOriginalTargetSeam
  BingOriginalFineSideFaces BingR148PullbackFaces BingInnermostExtraSeam

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem constant_strict_sign {U : Set F} (hU : IsConnected U) (g : C(F,ℝ)) (r : ℝ)
    (hskip : ∀ x ∈ U, g x ≠ r) :
    (∀ x ∈ U, g x < r) ∨ (∀ x ∈ U, r < g x) := by
  let L := {x : F | g x < r}
  let R := {x : F | r < g x}
  have hL : IsOpen L := isOpen_lt g.continuous continuous_const
  have hR : IsOpen R := isOpen_lt continuous_const g.continuous
  have hd : Disjoint L R := disjoint_left.mpr fun x hx hy =>
    (show g x < r from hx).not_gt hy
  have hc : U ⊆ L ∪ R := fun x hx => lt_or_gt_of_ne (hskip x hx)
  obtain ⟨x,hx⟩ := hU.1
  rcases hc hx with hx' | hx'
  · exact Or.inl (hU.2.subset_left_of_subset_union hL hR hd hc ⟨x,hx,hx'⟩)
  · exact Or.inr (hU.2.subset_left_of_subset_union hR hL hd.symm
      (hc.trans (union_comm L R).subset) ⟨x,hx,hx'⟩)

private theorem fold_closed_caps {P L U J : Set F} (g : C(F,ℝ)) (r : ℝ)
    {p q : (Fin 3 → ℝ) → F}
    (hp : IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) L)
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) U)
    (hpJ : p '' stdSimplexBoundary 2 = J) (hqJ : q '' stdSimplexBoundary 2 = J)
    (hcover : L ∪ U = P) (hmeet : L ∩ U = J)
    (hJ : IsPLSphere 1 J) (hlevel : J ⊆ {x | g x = r})
    (hlo : ∀ x ∈ P \ U, g x < r) (hhi : ∀ x ∈ P \ L, r < g x) :
    ∃ H : C(P,P), (∀ x : P, g (H x).val ≤ r) ∧
      ∀ x : P, g x.val ≤ r → H x = x := by
  classical
  have hL : IsPLBall 2 L := ⟨p,hp⟩
  have hU : IsPLBall 2 U := ⟨q,hq⟩
  have hLP : L ⊆ P := subset_union_left.trans hcover.subset
  have hid : IsPLHomeomorphOn (id : F → F) (q '' stdSimplexBoundary 2) (p '' stdSimplexBoundary 2) := by
    rw [hpJ,hqJ]
    exact hJ.isPolyhedron.isPLHomeomorphOn_id
  obtain ⟨f,hf,hfix⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hq hp hid
  rw [hqJ] at hfix
  let b (x : F) := if x ∈ L then x else f x
  have hbL (x : F) (hx : x ∈ L) : b x = x := if_pos hx
  have hbU (x : F) (hx : x ∈ U) : b x = f x := by
    by_cases hz : x ∈ L
    · exact (hbL x hz).trans (hfix (hmeet.subset ⟨hz,hx⟩)).symm
    · exact if_neg hz
  have hbP (x : F) (hx : x ∈ P) : b x ∈ L := by
    rcases hcover.symm.subset hx with hx | hx
    · rwa [hbL x hx]
    · rw [hbU x hx]
      exact hf.bijOn.mapsTo hx
  have hb : ContinuousOn b P := by
    rw [← hcover]
    exact (continuous_id.continuousOn.congr hbL).union_of_isClosed
      (hf.isPiecewiseAffineOn.continuousOn.congr hbU) hL.isPolyhedron.isClosed hU.isPolyhedron.isClosed
  let H : C(P,P) := ⟨fun x => ⟨b x.val,hLP (hbP x.val x.property)⟩, hb.domRestrict.subtype_mk _⟩
  refine ⟨H,fun x => ?_,fun x hx => ?_⟩
  · have hmem := hbP x.val x.property
    by_cases h : b x.val ∈ U
    · exact (hlevel (hmeet.subset ⟨hmem,h⟩)).le
    · exact (hlo _ ⟨hLP hmem,h⟩).le
  · apply Subtype.ext
    apply hbL
    by_contra hn
    exact (not_lt_of_ge hx) (hhi x.val ⟨x.property,hn⟩)

/-- Reflect the upper whole PL cap onto the lower one while keeping that
lower cap and the entire separating rim pointwise fixed. -/
theorem fold_below_on_pl_sphere {P : Set F} (hP : IsPLSphere 2 P)
    (g : C(F,ℝ)) (r : ℝ) (hJ : IsPLSphere 1 (P ∩ {x | g x = r}))
    (hbelow : ∃ x ∈ P, g x < r) (habove : ∃ x ∈ P, r < g x) :
    ∃ H : C(P,P), (∀ x : P, g (H x).val ≤ r) ∧
      ∀ x : P, g x.val ≤ r → H x = x := by
  let J := P ∩ {x | g x = r}
  have hJP : J ⊆ P := inter_subset_left
  obtain ⟨L,U,p,q,hp,hq,hpJ,hqJ,hcover,hmeet⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two hP hJ hJP
  have hLP : L ⊆ P := subset_union_left.trans hcover.subset
  have hUP : U ⊆ P := subset_union_right.trans hcover.subset
  have hUL : IsConnected (P \ U) := hP.isConnected_sdiff_of_isPLBall_two ⟨q,hq⟩ hUP
  have hLU : IsConnected (P \ L) := hP.isConnected_sdiff_of_isPLBall_two ⟨p,hp⟩ hLP
  have havoid (D : Set F) (hJD : J ⊆ D) : ∀ x ∈ P \ D, g x ≠ r :=
    fun x hx he => hx.2 (hJD ⟨hx.1,he⟩)
  have cover_of_ne (x : F) (hx : x ∈ P) (hne : g x ≠ r) :
      x ∈ P \ U ∨ x ∈ P \ L := by
    by_cases h : x ∈ L
    · exact Or.inl ⟨hx,fun hu => hne (hmeet.subset ⟨h,hu⟩).2⟩
    · exact Or.inr ⟨hx,h⟩
  have hJa : J ⊆ {x | g x = r} := inter_subset_right
  rcases constant_strict_sign hUL g r (havoid U (hmeet.symm.subset.trans inter_subset_right)) with hlo | hhi
  · rcases constant_strict_sign hLU g r (havoid L (hmeet.symm.subset.trans inter_subset_left)) with hlo' | hhi'
    · obtain ⟨x,hx,hgx⟩ := habove
      exact ((cover_of_ne x hx hgx.ne').elim (fun h => (hlo _ h).not_gt hgx)
        (fun h => (hlo' _ h).not_gt hgx)).elim
    · exact fold_closed_caps g r hp hq hpJ hqJ hcover hmeet hJ hJa hlo hhi'
  · rcases constant_strict_sign hLU g r (havoid L (hmeet.symm.subset.trans inter_subset_left)) with hlo' | hhi'
    · exact fold_closed_caps g r hq hp hqJ hpJ ((union_comm U L).trans hcover)
        ((inter_comm U L).trans hmeet) hJ hJa hlo' hhi
    · obtain ⟨x,hx,hgx⟩ := hbelow
      exact ((cover_of_ne x hx hgx.ne).elim (fun h => (hhi _ h).not_gt hgx)
        (fun h => (hhi' _ h).not_gt hgx)).elim

/-- The actual R148 low cap of any strict interior height is the image of a
continuous self-map of the original sphere that fixes that entire cap. -/
theorem target_fold_below (A : AdjacentFaces) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ F : C(S2,S2), (∀ x, height A (F x) ≤ r) ∧ ∀ x, height A x ≤ r → F x = x := by
  let p := parameter A.R A.subdivision
  let g : C(SourceSpace,ℝ) := ⟨fun x => x 0,continuous_apply 0⟩
  have hS : IsPLSphere 2 A.R.space := by
    rw [space_eq_stdBoundary, ← simplexBoundary_stdVertices_space 2]
    exact isPLSphere_simplexBoundary_std 2
  have hJ : IsPLSphere 1 (A.R.space ∩ {x | g x = r}) := levelModel_isPLSphere A h0 h1
  have hl : g (p.symm (pole A 1)).val < r := by
    change (p.symm (pole A 1)).val 0 < r
    rw [← height_parameter A, p.apply_symm_apply, pole_height_low]
    exact h0
  have hh : r < g (p.symm (pole A 0)).val := by
    change r < (p.symm (pole A 0)).val 0
    rw [← height_parameter A, p.apply_symm_apply, pole_height_high]
    exact h1
  obtain ⟨H,hH,hfix⟩ := fold_below_on_pl_sphere hS g r hJ
    ⟨_,(p.symm (pole A 1)).property,hl⟩ ⟨_,(p.symm (pole A 0)).property,hh⟩
  refine ⟨(p : C(A.R.space,S2)).comp (H.comp (p.symm : C(S2,A.R.space))), ?_,?_⟩
  · intro x
    change height A (p (H (p.symm x))) ≤ r
    rw [height_parameter]
    exact hH _
  · intro x hx
    change p (H (p.symm x)) = x
    rw [hfix _ ?_, p.apply_symm_apply]
    change (p.symm x).val 0 ≤ r
    rw [← height_parameter A,p.apply_symm_apply]
    exact hx

/-- The complementary target fold fixes the entire upper cap. -/
theorem target_fold_above (A : AdjacentFaces) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ F : C(S2,S2), (∀ x, r ≤ height A (F x)) ∧ ∀ x, r ≤ height A x → F x = x := by
  let p := parameter A.R A.subdivision
  let g : C(SourceSpace,ℝ) := ⟨fun x => -x 0,(continuous_apply 0).neg⟩
  have hS : IsPLSphere 2 A.R.space := by
    rw [space_eq_stdBoundary, ← simplexBoundary_stdVertices_space 2]
    exact isPLSphere_simplexBoundary_std 2
  have he : A.R.space ∩ {x | g x = -r} = levelModel A r := by
    ext x
    change (x ∈ A.R.space ∧ -x 0 = -r) ↔ x ∈ A.R.space ∧ x 0 = r
    simp
  have hJ : IsPLSphere 1 (A.R.space ∩ {x | g x = -r}) := he.symm ▸ levelModel_isPLSphere A h0 h1
  have hl : g (p.symm (pole A 0)).val < -r := by
    change -(p.symm (pole A 0)).val 0 < -r
    rw [← height_parameter A,p.apply_symm_apply,pole_height_high]
    linarith
  have hh : -r < g (p.symm (pole A 1)).val := by
    change -r < -(p.symm (pole A 1)).val 0
    rw [← height_parameter A,p.apply_symm_apply,pole_height_low]
    linarith
  obtain ⟨H,hH,hfix⟩ := fold_below_on_pl_sphere hS g (-r) hJ
    ⟨_,(p.symm (pole A 0)).property,hl⟩ ⟨_,(p.symm (pole A 1)).property,hh⟩
  refine ⟨(p : C(A.R.space,S2)).comp (H.comp (p.symm : C(S2,A.R.space))), ?_,?_⟩
  · intro x
    change r ≤ height A (p (H (p.symm x)))
    rw [height_parameter]
    have hh : -(H (p.symm x)).val 0 ≤ -r := hH _
    linarith
  · intro x hx
    change p (H (p.symm x)) = x
    rw [hfix _ ?_, p.apply_symm_apply]
    change -(p.symm x).val 0 ≤ -r
    rw [← height_parameter A,p.apply_symm_apply]
    linarith

theorem choose_below_cut {X : Type*} [TopologicalSpace X] {B : Set X}
    (hB : IsCompact B) (f : C(X,ℝ)) {t : ℝ} (h0 : 0 < t)
    (hs : ∀ x ∈ B, f x < t) : ∃ c, 0 < c ∧ c < t ∧ ∀ x ∈ B, f x ≤ c := by
  rcases B.eq_empty_or_nonempty with he | hn
  · exact ⟨t/2,half_pos h0,half_lt_self h0,fun x hx => (he ▸ hx).elim⟩
  · obtain ⟨x,hx,hm⟩ := hB.exists_isMaxOn hn f.continuous.continuousOn
    have hxlt := hs x hx
    let b := max 0 (f x)
    have hb : b < t := max_lt h0 hxlt
    refine ⟨(b+t)/2,by linarith [le_max_left 0 (f x)],by linarith,fun y hy => ?_⟩
    have hfy : f y ≤ f x := hm hy
    linarith [le_max_right 0 (f x)]

theorem choose_above_cut {X : Type*} [TopologicalSpace X] {B : Set X}
    (hB : IsCompact B) (f : C(X,ℝ)) {t : ℝ} (h1 : t < 1)
    (hs : ∀ x ∈ B, t < f x) : ∃ c, t < c ∧ c < 1 ∧ ∀ x ∈ B, c ≤ f x := by
  rcases B.eq_empty_or_nonempty with he | hn
  · exact ⟨(t+1)/2,by linarith,by linarith,fun x hx => (he ▸ hx).elim⟩
  · obtain ⟨x,hx,hm⟩ := hB.exists_isMinOn hn f.continuous.continuousOn
    have hxlt := hs x hx
    let b := min 1 (f x)
    have hb : t < b := lt_min h1 hxlt
    refine ⟨(t+b)/2,by linarith,by linarith [min_le_left 1 (f x)],fun y hy => ?_⟩
    have hfy : f x ≤ f y := hm hy
    linarith [min_le_right 1 (f x)]

/-- Paste a continuous patch on a closed work area. The patch fixes the rim
and its editable interior is open in the source. -/
theorem paste_on_closed_disk_patch {X : Type*} [TopologicalSpace X] (q : C(X,S2))
    {D R : Set X} (hD : IsClosed D) (hO : IsOpen (D \ R))
    (g : C(D,S2)) (hR : ∀ x : D, x.val ∈ R → g x = q x.val) :
    ∃ q' : C(X,S2), (∀ x : D, q' x.val = g x) ∧ EqOn q' q (D \ R)ᶜ := by
  classical
  let G (x : X) := if hx : x ∈ D then g ⟨x,hx⟩ else q x
  have hd : ∀ x : D, G x.val = g x := fun x => dif_pos x.property
  have ho : EqOn G q (D \ R)ᶜ := by
    intro x hx
    by_cases hm : x ∈ D
    · exact (dif_pos hm).trans (hR ⟨x,hm⟩ (by by_contra hn; exact hx ⟨hm,hn⟩))
    · exact dif_neg hm
  have hcover : D ∪ (D \ R)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ D
    · exact Or.inl hx
    · exact Or.inr fun hy => hx hy.1
  have hGD : ContinuousOn G D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : D.domRestrict G = g := funext hd
    rw [heq]
    exact g.continuous
  have hG : Continuous G := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact hGD.union_of_isClosed (q.continuous.continuousOn.congr ho) hD hO.isClosed_compl
  exact ⟨⟨G,hG⟩,hd,ho⟩

/-- Paste a genuine cap fold on the closed work area. -/
theorem paste_on_closed_disk {X : Type*} [TopologicalSpace X] (q : C(X,S2))
    {D R : Set X} (hD : IsClosed D) (hO : IsOpen (D \ R))
    (F : C(S2,S2)) (hR : ∀ x ∈ R, F (q x) = q x) :
    ∃ q' : C(X,S2), EqOn q' (F.comp q) D ∧ EqOn q' q (D \ R)ᶜ := by
  let g : C(D,S2) := ⟨fun x => F (q x.val), F.continuous.comp
    (q.continuous.comp continuous_subtype_val)⟩
  obtain ⟨q',hd,ho⟩ := paste_on_closed_disk_patch q hD hO g (fun x hx => hR x.val hx)
  exact ⟨q',fun x hx => hd ⟨x,hx⟩,ho⟩

section Actual

variable {a : E} {ε κ : ℝ} {w : GlobalSeam a ε κ} {I : Innermost w}

/-- The working disk and the full protected PL outer annulus belong to the
original physical sphere. Only the map on that sphere has been changed. -/
structure Erasure (V : Work w I) where
  q : C(w.s.P.space,S2)
  outerAnnulus : Set E
  outerChart : E × ℝ → E
  outerPoly : IsPolyhedron outerAnnulus
  outerOn : outerAnnulus ⊆ w.s.P.space
  outerNhd : outerAnnulus ∈ 𝓝ˢ[w.s.P.space] (V.param '' stdSimplexBoundary 2)
  outerPL : IsPLHomeomorphOn outerChart ((V.param '' stdSimplexBoundary 2) ×ˢ Icc (-1:ℝ) 1) outerAnnulus
  outerCenter : ∀ z ∈ V.param '' stdSimplexBoundary 2, outerChart (z,0) = z
  outerAvoids : Disjoint outerAnnulus I.disk
  fixed_outer_annulus : EqOn q w.D.q ((Subtype.val : w.s.P.space → E) ⁻¹' outerAnnulus)
  fixed_outside : EqOn q w.D.q ((Subtype.val : w.s.P.space → E) ⁻¹'
    (V.support \ (V.param '' stdSimplexBoundary 2)))ᶜ
  fixed_seam_neighborhood : ∃ r > (0:ℝ),
    EqOn q w.D.q ((Subtype.val : w.s.P.space → E) ⁻¹' cthickening r w.J)
  new_sign : (∀ x : w.s.P.space, x.val ∈ V.support → height w.A (q x) < w.T.t) ∨
    (∀ x : w.s.P.space, x.val ∈ V.support → w.T.t < height w.A (q x))
  complete : (Subtype.val : w.s.P.space → E) '' {x | height w.A (q x) = w.T.t} =
    ⋃₀ (w.family \ {I.K})
  count : (w.family \ {I.K}).encard + 1 = w.family.encard

/-- Exact level and circle count for a replacement that preserves the
protected outer annulus and is strictly on one side throughout the work disk. -/
theorem assemble_erasure (V : Work w I) {B : Set E} {b : E × ℝ → E}
    (hBp : IsPolyhedron B) (hBS : B ⊆ w.s.P.space)
    (hBnh : B ∈ 𝓝ˢ[w.s.P.space] (V.param '' stdSimplexBoundary 2))
    (hBpl : IsPLHomeomorphOn b ((V.param '' stdSimplexBoundary 2) ×ˢ Icc (-1:ℝ) 1) B)
    (hBcenter : ∀ z ∈ V.param '' stdSimplexBoundary 2, b (z,0) = z) (hBD : Disjoint B I.disk)
    (q' : C(w.s.P.space,S2))
    (hfixB : EqOn q' w.D.q ((Subtype.val : w.s.P.space → E) ⁻¹' B))
    (hOut : EqOn q' w.D.q ((Subtype.val : w.s.P.space → E) ⁻¹'
      (V.support \ (V.param '' stdSimplexBoundary 2)))ᶜ)
    (hsign : (∀ x : w.s.P.space, x.val ∈ V.support → height w.A (q' x) < w.T.t) ∨
      (∀ x : w.s.P.space, x.val ∈ V.support → w.T.t < height w.A (q' x))) :
    ∃ Z : Erasure V, Z.q = q' := by
  let v : w.s.P.space → E := Subtype.val
  obtain ⟨r,hr,hRV⟩ := V.protected
  have hfixJ : EqOn q' w.D.q (v ⁻¹' cthickening r w.J) := by
    intro x hx
    exact hOut (fun hm => hRV hx hm.1)
  refine ⟨⟨q',B,b,hBp,hBS,hBnh,hBpl,hBcenter,hBD,hfixB,hOut,⟨r,hr,hfixJ⟩,hsign,?_,
    encard_sdiff_singleton_add_one I.K_mem⟩,rfl⟩
  apply Subset.antisymm
  · rintro z ⟨x,hx,rfl⟩
    change height w.A (q' x) = w.T.t at hx
    have hout : x.val ∉ V.support := fun hv =>
      hsign.elim (fun h => (h x hv).ne hx) (fun h => (h x hv).ne' hx)
    have hold : height w.A (w.D.q x) = w.T.t :=
      (congrArg (height w.A) (hOut (fun hm => hout hm.1))).symm.trans hx
    obtain ⟨J,hJ,hxJ⟩ := w.complete.subset ⟨x.property,(height_q w.D x).symm.trans hold⟩
    have hne : J ≠ I.K := by
      intro he
      exact hout (V.level_exact.symm.subset (he ▸ hxJ)).1
    exact mem_sUnion_of_mem hxJ ⟨hJ,fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
  · intro z hz
    obtain ⟨J,hJ,hzJ⟩ := mem_sUnion.mp hz
    have hne : J ≠ I.K := fun he => hJ.2 (Set.mem_singleton_iff.mpr he)
    have hold := w.complete.symm.subset (mem_sUnion_of_mem hzJ hJ.1)
    let x : w.s.P.space := ⟨z,hold.1⟩
    have hout : x.val ∉ V.support := fun h => disjoint_left.mp (V.avoids J hJ.1 hne) h hzJ
    refine ⟨x,?_ ,rfl⟩
    change height w.A (q' x) = w.T.t
    rw [hOut (fun hm => hout hm.1),height_q w.D x]
    exact hold.2

/-- Erase the specified extra circle by an actual continuous replacement on
the fixed source sphere. A strict threshold is chosen from the complete
outer annulus, and the actual target cap below or above it is folded onto
itself. The complete earlier level remains unchanged outside the work disk. -/
theorem exists_erasure (V : Work w I) : Nonempty (Erasure V) := by
  obtain ⟨B,b,hBp,hBS,hBnh,hBpl,hBcenter,hBD,_,hs⟩ := V.outer_bicollar
  let v : w.s.P.space → E := Subtype.val
  let R := V.param '' stdSimplexBoundary 2
  let D := v ⁻¹' V.support
  let O := v ⁻¹' (V.support \ R)
  have hRB : R ⊆ B := by
    intro z hz
    have hbz := hBpl.bijOn.mapsTo (show (z,(0:ℝ)) ∈ R ×ˢ Icc (-1:ℝ) 1 from ⟨hz,by norm_num⟩)
    rwa [hBcenter z hz] at hbz
  let : CompactSpace w.s.P.space := isCompact_iff_compactSpace.mp w.s.pl_sphere.isPolyhedron.isCompact
  have hcompact : IsCompact (v ⁻¹' B) :=
    (hBp.isClosed.preimage continuous_subtype_val).isCompact
  let f := (height w.A).comp w.D.q
  have h0 : 0 < w.T.t := by linarith [w.T.lower,w.T.l_lt]
  have h1 : w.T.t < 1 := by linarith [w.T.t_lt,w.T.upper]
  have Fold : ∃ F : C(S2,S2), (∀ x : w.s.P.space, x.val ∈ B → F (w.D.q x)=w.D.q x) ∧
      ((∀ y, height w.A (F y) < w.T.t) ∨ (∀ y, w.T.t < height w.A (F y))) := by
    rcases hs with hs | hs
    · obtain ⟨c,hc₀,hc,hB⟩ := choose_below_cut hcompact f h0 hs
      obtain ⟨F,hF,hfix⟩ := target_fold_below w.A hc₀ (hc.trans h1)
      exact ⟨F,fun x hx => hfix _ (hB x hx),Or.inl fun y => (hF y).trans_lt hc⟩
    · obtain ⟨c,hc,hc₁,hB⟩ := choose_above_cut hcompact f h1 hs
      obtain ⟨F,hF,hfix⟩ := target_fold_above w.A (h0.trans hc) hc₁
      exact ⟨F,fun x hx => hfix _ (hB x hx),Or.inr fun y => hc.trans_le (hF y)⟩
  obtain ⟨F,hFfix,hFsign⟩ := Fold
  have hDc : IsClosed D :=
    ((show IsPLBall 2 V.support from ⟨V.param,V.param_disk⟩).isPolyhedron.isClosed).preimage continuous_subtype_val
  have hO : IsOpen (D \ (v ⁻¹' R)) := V.relativeOpen
  obtain ⟨q',hIn,hOut⟩ := paste_on_closed_disk w.D.q hDc hO F (fun x hx => hFfix x (hRB hx))
  have hOut' : EqOn q' w.D.q Oᶜ := hOut
  have hfixB : EqOn q' w.D.q (v ⁻¹' B) := by
    intro x hx
    by_cases hxD : x.val ∈ V.support
    · exact (hIn hxD).trans (hFfix x hx)
    · exact hOut' (fun hx' => hxD hx'.1)
  have hsign : (∀ x : w.s.P.space, x.val ∈ V.support → height w.A (q' x) < w.T.t) ∨
    (∀ x : w.s.P.space, x.val ∈ V.support → w.T.t < height w.A (q' x)) :=
    hFsign.imp (fun h x hx => by rw [hIn hx]; exact h (w.D.q x))
      (fun h x hx => by rw [hIn hx]; exact h (w.D.q x))
  obtain ⟨Z,_⟩ := assemble_erasure V hBp hBS hBnh hBpl hBcenter hBD q' hfixB hOut' hsign
  exact ⟨Z⟩

end Actual

end RauzyN4.BingActualCapErasure
