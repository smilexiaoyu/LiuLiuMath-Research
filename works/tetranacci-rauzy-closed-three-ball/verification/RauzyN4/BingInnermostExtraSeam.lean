import RauzyN4.BingOriginalGlobalSeam
import DifferentialGeometry.Topology.PiecewiseLinear.Section34InnermostDisk
import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingInnermostExtraSeam
open BingOriginalSphereRetraction BingOriginalGlobalSeam BingOriginalTargetSeam
set_option autoImplicit false
set_option Elab.async false

variable {a : E} {ε κ : ℝ}

structure Innermost (w : GlobalSeam a ε κ) where
  K : Set E
  disk : Set E
  chart : (Fin 3 → ℝ) → E
  K_mem : K ∈ w.family
  K_ne : K ≠ w.J
  disk_on : disk ⊆ w.s.P.space
  disk_chart : IsPLHomeomorphOn chart (stdSimplex ℝ (Fin 3)) disk
  rim : chart '' stdSimplexBoundary 2 = K
  avoids : ∀ H ∈ w.family, H ≠ K → Disjoint disk H
  clean : disk ∩ {z | scalar w.D z = w.T.t} = K

private theorem rim_subset {D : Set E} {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D) : q '' stdSimplexBoundary 2 ⊆ D := by
  rw [← hq.image_eq]
  exact image_mono fun z hz => hz.1

/-- Protect the chosen winding circle before the finite innermost selection:
all candidates lie inside the disk of an extra circle chosen on the side away from J. -/
theorem exists_innermost (w : GlobalSeam a ε κ) (hne : w.family ≠ {w.J}) :
    Nonempty (Innermost w) := by
  classical
  have members (H : Set E) (hH : H ∈ w.family) : H ⊆ w.s.P.space :=
    (subset_sUnion_of_mem hH).trans (w.complete.symm.subset.trans inter_subset_left)
  obtain ⟨K,hK,hKJ⟩ : ∃ K ∈ w.family, K ≠ w.J := by
    by_contra! h
    exact hne (Subset.antisymm (fun K hK => mem_singleton_iff.mpr (h K hK)) (singleton_subset_iff.mpr w.member))
  obtain ⟨D₀,q₀,hq₀,hD₀,hJD₀,hb₀⟩ := w.s.pl_sphere.exists_isPLBall_with_boundary_disjoint_of_isPreconnected
    (w.circles _ w.member).isConnected.isPreconnected (members _ w.member)
    (w.circles _ hK) (members _ hK) (w.disjoint w.member hK hKJ.symm)
  let : Finite w.family := w.finite.to_subtype
  obtain ⟨i,D,q,hq,hD,hb,hclean⟩ := w.s.pl_sphere.exists_innermost_disk_subset hD₀
    (fun i : w.family => w.circles i.val i.property) (fun i => members i.val i.property)
    (fun i j hij => w.disjoint i.property j.property (fun he => hij (Subtype.ext he)))
    ⟨⟨K,hK⟩,D₀,q₀,hq₀,Subset.rfl,hb₀⟩
  have hKD : i.val ⊆ D := hb ▸ rim_subset hq
  have hneJ : i.val ≠ w.J := by
    intro he
    obtain ⟨z,hz⟩ := (w.circles i.val i.property).nonempty
    exact disjoint_left.mp hJD₀ (he ▸ hz) (hD (hKD hz))
  have ha (H : Set E) (hH : H ∈ w.family) (hh : H ≠ i.val) : Disjoint D H :=
    hclean ⟨H,hH⟩ (fun he => hh (congrArg Subtype.val he))
  refine ⟨⟨i.val,D,q,i.property,hneJ,hD.trans hD₀,hq,hb,ha,?_⟩⟩
  apply Subset.antisymm
  · rintro z ⟨hz,hlev⟩
    obtain ⟨H,hH,hzH⟩ := w.complete.subset ⟨hD₀ (hD hz),hlev⟩
    by_contra hn
    exact disjoint_left.mp (ha H hH (fun he => hn (he ▸ hzH))) hz hzH
  · intro z hz
    exact ⟨hKD hz,(w.complete.symm.subset (mem_sUnion_of_mem hz i.property)).2⟩

structure Work (w : GlobalSeam a ε κ) (I : Innermost w) where
  support : Set E
  param : (Fin 3 → ℝ) → E
  param_disk : IsPLHomeomorphOn param (stdSimplex ℝ (Fin 3)) support
  on_sphere : support ⊆ w.s.P.space
  inner : I.disk ⊆ support \ (param '' stdSimplexBoundary 2)
  germ : ∀ x ∈ I.disk, ∀ᶠ y in 𝓝 x, y ∈ support ↔ y ∈ w.s.P.space
  avoids : ∀ H ∈ w.family, H ≠ I.K → Disjoint support H
  level_exact : support ∩ {z | scalar w.D z = w.T.t} = I.K
  rim_sign : (∀ z : w.s.P.space, z.val ∈ param '' stdSimplexBoundary 2 → height w.A (w.D.q z) < w.T.t) ∨
    (∀ z : w.s.P.space, z.val ∈ param '' stdSimplexBoundary 2 → w.T.t < height w.A (w.D.q z))

/-- An outer half of a sufficiently small bicollar attaches directly to the original
closed disk. The given disk determines which half of the bicollar to use. -/
private theorem enlarge_by_outer_half {S D O : Set E} (hS : IsPLSphere 2 S)
    {k : (Fin 3 → ℝ) → E} (hk : IsPLHomeomorphOn k (stdSimplex ℝ (Fin 3)) D)
    (hDS : D ⊆ S) (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ M : Set E, ∃ p : (Fin 3 → ℝ) → E, IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) M ∧
      M ⊆ S ∩ O ∧ D ⊆ M \ p '' stdSimplexBoundary 2 ∧
      ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ S := by
  let J := k '' stdSimplexBoundary 2
  let Q := closure (S \ D)
  have hJ : IsPLSphere 1 J := hk.isPLSphere_image_stdSimplexBoundary
  have hJD : J ⊆ D := rim_subset hk
  have hD : IsPLBall 2 D := ⟨k,hk⟩
  have meet : D ∩ Q = J := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hk hDS
  obtain ⟨B,b,_,hBS,hBO,hN,hb,hfix⟩ := hS.exists_bicollar_of_isPLSphere_one hJ (hJD.trans hDS)
    (mem_nhdsSetWithin.mpr ⟨O,hO,hJD.trans hDO,inter_subset_left⟩)
  obtain ⟨U,hU,hJU,hUB⟩ := mem_nhdsSetWithin.mp hN
  obtain ⟨z,hz⟩ := hJ.nonempty
  obtain ⟨y,hyU,hyS,hyD⟩ := mem_closure_iff.mp (meet.symm.subset hz).2 U hU (hJU hz)
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,he⟩ := hb.bijOn.surjOn (hUB ⟨hyU,hyS⟩)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hyD (((hfix v hv).symm.trans he) ▸ hJD hv)
  have build (f : E × ℝ → E)
      (hf : IsPLHomeomorphOn f (J ×ˢ Icc (0:ℝ) 1) (f '' (J ×ˢ Icc (0:ℝ) 1)))
      (hfixf : ∀ x ∈ J, f (x,0) = x) (hB : f '' (J ×ˢ Icc (0:ℝ) 1) ⊆ B)
      (hey : y ∈ f '' (J ×ˢ Ioc (0:ℝ) 1)) :
      ∃ M : Set E, ∃ p : (Fin 3 → ℝ) → E, IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) M ∧
        M ⊆ S ∩ O ∧ D ⊆ M \ p '' stdSimplexBoundary 2 ∧
        ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ S := by
    let P := f '' (J ×ˢ Ioc (0:ℝ) 1)
    let F := f '' (J ×ˢ Icc (0:ℝ) 1)
    have hsub : J ×ˢ Ioc (0:ℝ) 1 ⊆ J ×ˢ Icc (0:ℝ) 1 :=
      fun u hu => ⟨hu.1,hu.2.1.le,hu.2.2⟩
    have hPC : IsPreconnected P := (hJ.isConnected.isPreconnected.prod isPreconnected_Ioc).image
      f (hf.isPiecewiseAffineOn.continuousOn.mono hsub)
    have hPS : P ⊆ S := (image_mono hsub).trans (hB.trans hBS)
    have hPJ : Disjoint P J := by
      apply disjoint_left.mpr
      rintro _ ⟨⟨v,t⟩,hu,rfl⟩ hfj
      have hp := hf.bijOn.injOn (hsub hu) (show (f (v,t),(0:ℝ)) ∈ J ×ˢ Icc 0 1 from ⟨hfj,by norm_num⟩)
        (hfixf _ hfj).symm
      exact hu.2.1.ne' (congrArg Prod.snd hp)
    have hPQ : P ⊆ Q := by
      apply (isPreconnected_iff_subset_of_disjoint_closed.mp hPC D Q hD.isPolyhedron.isClosed isClosed_closure
        (fun x hx => by by_cases h : x ∈ D; exact Or.inl h; exact Or.inr (subset_closure ⟨hPS hx,h⟩))
        (by rw [meet]; exact hPJ.inter_eq)).resolve_left
      exact fun h => hyD (h hey)
    have meetF : F ∩ D = J := by
      apply Subset.antisymm
      · rintro _ ⟨⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩,hx⟩
        rcases eq_or_lt_of_le ht.1 with heq|htu
        · change 0 = t at heq
          subst t
          rwa [hfixf u hu]
        · exact meet.subset ⟨hx,hPQ ⟨(u,t),⟨hu,htu,ht.2⟩,rfl⟩⟩
      · exact fun x hx => ⟨⟨(x,0),⟨hx,by norm_num⟩,hfixf x hx⟩,hJD hx⟩
    obtain ⟨p,hp,_,hd⟩ := hk.exists_isPLHomeomorphOn_union_collar zero_lt_one hf hfixf meetF
    have hMS : D ∪ F ⊆ S := union_subset hDS (hB.trans hBS)
    refine ⟨D ∪ F,p,hp,subset_inter hMS (union_subset hDO (hB.trans hBO)),
      fun x hx => ⟨Or.inl hx,disjoint_left.mp hd hx⟩,?_⟩
    intro x hx
    have hnot : x ∉ closure (S \ (D ∪ F)) := fun hc => disjoint_left.mp hd hx
      ((hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hp hMS).subset ⟨Or.inl hx,hc⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
    exact ⟨fun hm => hMS hm,fun hs => by by_contra hn; exact hz (subset_closure ⟨hs,hn⟩)⟩
  rcases ne_iff_lt_or_gt.mp ht0 with htneg|htpos
  · let f := b ∘ Prod.map (id : E → E) (fun n : ℝ => -n)
    have href : IsPLHomeomorphOn (fun n : ℝ => -n) (Icc (0:ℝ) 1) (Icc (-1:ℝ) 0) := by
      apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
        (isPiecewiseAffineOn_of_affine_of_isHPolytope (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap isHPolytope_Icc)
      refine ⟨?_,fun _ _ _ _ h => neg_injective h,?_⟩
      · intro n h
        change -1 ≤ -n ∧ -n ≤ 0
        exact ⟨by linarith [h.2],by linarith [h.1]⟩
      · exact fun n h => ⟨-n,⟨by linarith [h.2],by linarith [h.1]⟩,neg_neg n⟩
    have hsub : J ×ˢ Icc (-1:ℝ) 0 ⊆ J ×ˢ Icc (-1:ℝ) 1 := prod_mono_right (Icc_subset_Icc le_rfl zero_le_one)
    have hf : IsPLHomeomorphOn f (J ×ˢ Icc (0:ℝ) 1) (b '' (J ×ˢ Icc (-1:ℝ) 0)) :=
      (hJ.isPolyhedron.isPLHomeomorphOn_id.prodMap href).trans (hb.restrict
        (hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
    exact build f (hf.image_eq.symm ▸ hf) (fun x hx => by simpa [f] using hfix x hx)
      (hf.image_eq.subset.trans ((image_mono hsub).trans hb.image_eq.subset))
      ⟨(v,-t),⟨hv,by linarith,by linarith [ht.1]⟩,by simpa [f] using he⟩
  · have hsub : J ×ˢ Icc (0:ℝ) 1 ⊆ J ×ˢ Icc (-1:ℝ) 1 := prod_mono_right (Icc_subset_Icc (by norm_num) le_rfl)
    exact build b (hb.restrict (hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub) hfix
      ((image_mono hsub).trans hb.image_eq.subset) ⟨(v,t),⟨hv,htpos,ht.2⟩,he⟩

/-- The larger working disk lies in any prescribed open set containing the whole
innermost disk. Its outer rim is strictly on one side and every other level circle is avoided. -/
theorem Innermost.exists_work {w : GlobalSeam a ε κ} (I : Innermost w)
    (Ω : Set E) (hΩ : IsOpen Ω) (hDΩ : I.disk ⊆ Ω) : ∃ V : Work w I, V.support ⊆ Ω := by
  classical
  let others := {j : w.family // j.val ≠ I.K}
  let : Finite w.family := w.finite.to_subtype
  let F := ⋃ j : others, (j.val.val : Set E)
  have hF : IsClosed F := isClosed_iUnion_of_finite (fun j : others => (w.circles _ j.val.property).isPolyhedron.isClosed)
  have havoid : I.disk ⊆ Fᶜ := by
    intro z hz hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    exact disjoint_left.mp (I.avoids _ j.val.property j.property) hz hj
  obtain ⟨M,p,hp,hMS,hDM,hgerm⟩ := enlarge_by_outer_half w.s.pl_sphere I.disk_chart
    I.disk_on (hΩ.inter hF.isOpen_compl) (subset_inter hDΩ havoid)
  have hMS' : M ⊆ w.s.P.space := hMS.trans inter_subset_left
  have hMF : M ⊆ Fᶜ := (hMS.trans inter_subset_right).trans inter_subset_right
  have ha (H : Set E) (hH : H ∈ w.family) (hne : H ≠ I.K) : Disjoint M H :=
    disjoint_left.mpr fun z hz hK => hMF hz (mem_iUnion.mpr ⟨⟨⟨H,hH⟩,hne⟩,hK⟩)
  have hKD : I.K ⊆ I.disk := I.rim ▸ rim_subset I.disk_chart
  have hlevel : M ∩ {z | scalar w.D z = w.T.t} = I.K := by
    apply Subset.antisymm
    · rintro z ⟨hz,hlev⟩
      obtain ⟨H,hH,hzH⟩ := w.complete.subset ⟨hMS' hz,hlev⟩
      by_contra hn
      exact disjoint_left.mp (ha H hH (fun he => hn (he ▸ hzH))) hz hzH
    · intro z hz
      exact ⟨(hDM (hKD hz)).1,(I.clean.symm.subset hz).2⟩
  have hbd : IsConnected ((Subtype.val : w.s.P.space → E) ⁻¹' (p '' stdSimplexBoundary 2)) := by
    apply hp.isPLSphere_image_stdSimplexBoundary.isConnected.preimage_of_isClosedMap Subtype.val_injective
      w.s.pl_sphere.isPolyhedron.isClosed.isClosedEmbedding_subtypeVal.isClosedMap
    simpa using (rim_subset hp).trans hMS'
  have hsg := BingWholeSurfaceLevel.component_sign w.D heightCoordinate w.T.t hbd.isPreconnected (by
    intro z hz he
    have zk := hlevel.subset ⟨rim_subset hp hz,he⟩
    exact (hDM (hKD zk)).2 hz)
  refine ⟨⟨M,p,hp,hMS',hDM,hgerm,ha,hlevel,?_⟩,(hMS.trans inter_subset_right).trans inter_subset_left⟩
  rcases hsg with hn|hp'
  · exact Or.inl fun z hz => (height_q w.D z).trans_lt (hn hz)
  · exact Or.inr fun z hz => (hp' hz).trans_eq (height_q w.D z).symm

/-- One uniformly thick closed neighborhood of the original selected seam is
protected from the entire work disk. -/
theorem Work.protected {w : GlobalSeam a ε κ} {I : Innermost w} (V : Work w I) :
    ∃ r > (0:ℝ), cthickening r w.J ⊆ V.supportᶜ := by
  have hD : IsPLBall 2 V.support := ⟨V.param,V.param_disk⟩
  exact (w.circles _ w.member).isPolyhedron.isCompact.exists_cthickening_subset_open
    hD.isPolyhedron.isClosed.isOpen_compl (fun z hz hs => disjoint_left.mp (V.avoids _ w.member I.K_ne.symm) hs hz)

/-- The parameter interior is open in the original sphere, so support changes
which fix the complete outer rim can be glued to the original map on its complement. -/
theorem Work.relativeOpen {w : GlobalSeam a ε κ} {I : Innermost w} (V : Work w I) :
    IsOpen ((Subtype.val : w.s.P.space → E) ⁻¹' (V.support \ (V.param '' stdSimplexBoundary 2))) := by
  have meet := w.s.pl_sphere.inter_closure_sdiff_eq_image_stdSimplexBoundary V.param_disk V.on_sphere
  have heq : ((Subtype.val : w.s.P.space → E) ⁻¹' (V.support \ (V.param '' stdSimplexBoundary 2))) =
      (Subtype.val : w.s.P.space → E) ⁻¹' (closure (w.s.P.space \ V.support))ᶜ := by
    ext z
    constructor
    · intro hz hc
      exact hz.2 (meet.subset ⟨hz.1,hc⟩)
    · intro hz
      exact ⟨by by_contra ho; exact hz (subset_closure ⟨z.property,ho⟩),
        fun hr => hz (meet.symm.subset hr).2⟩
  rw [heq]
  exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val

/-- A full PL annular neighborhood of the working rim avoids the innermost core
and every level circle. Its two halves carry the same strict sign as the rim. -/
theorem Work.outer_bicollar {w : GlobalSeam a ε κ} {I : Innermost w} (V : Work w I) :
    let C := V.param '' stdSimplexBoundary 2
    ∃ (B : Set E) (b : E × ℝ → E), IsPolyhedron B ∧ B ⊆ w.s.P.space ∧
      B ∈ 𝓝ˢ[w.s.P.space] C ∧ IsPLHomeomorphOn b (C ×ˢ Icc (-1:ℝ) 1) B ∧
      (∀ z ∈ C, b (z,0) = z) ∧ Disjoint B I.disk ∧ Disjoint B (⋃₀ w.family) ∧
      ((∀ z : w.s.P.space, z.val ∈ B → height w.A (w.D.q z) < w.T.t) ∨
       (∀ z : w.s.P.space, z.val ∈ B → w.T.t < height w.A (w.D.q z))) := by
  dsimp only
  let C := V.param '' stdSimplexBoundary 2
  let f := (height w.A).comp w.D.q
  let v : w.s.P.space → E := Subtype.val
  have hCS : C ⊆ w.s.P.space := (rim_subset V.param_disk).trans V.on_sphere
  have pick {T : Set w.s.P.space} (ht : IsOpen T) (hCT : v ⁻¹' C ⊆ T) :
      ∃ U : Set E, IsOpen U ∧ C ⊆ U ∧ v ⁻¹' U ⊆ T := by
    obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp ht
    exact ⟨U,hU,fun z hz => hpre.symm.subset (hCT (show (⟨z,hCS hz⟩ : w.s.P.space) ∈ v ⁻¹' C from hz)),hpre.subset⟩
  have hregion : ∃ U : Set E, IsOpen U ∧ C ⊆ U ∧
      ((v ⁻¹' U ⊆ {z | f z < w.T.t}) ∨ (v ⁻¹' U ⊆ {z | w.T.t < f z})) := by
    rcases V.rim_sign with hn|hp
    · obtain ⟨U,ho,hs,hl⟩ := pick (isOpen_lt f.continuous (continuous_const (y := w.T.t))) hn
      exact ⟨U,ho,hs,Or.inl hl⟩
    · obtain ⟨U,ho,hs,hl⟩ := pick (isOpen_lt (continuous_const (y := w.T.t)) f.continuous) hp
      exact ⟨U,ho,hs,Or.inr hl⟩
  obtain ⟨U,hU,hCU,sign⟩ := hregion
  have hD : IsPLBall 2 I.disk := ⟨I.chart,I.disk_chart⟩
  have hCO : C ⊆ U ∩ I.diskᶜ := fun z hz => ⟨hCU hz,fun h => (V.inner h).2 hz⟩
  have hO := hU.inter hD.isPolyhedron.isClosed.isOpen_compl
  obtain ⟨B,b,hpoly,hBS,hBO,hn,hb,hfix⟩ := w.s.pl_sphere.exists_bicollar_of_isPLSphere_one
    V.param_disk.isPLSphere_image_stdSimplexBoundary hCS
    (mem_nhdsSetWithin.mpr ⟨U ∩ I.diskᶜ,hO,hCO,inter_subset_left⟩)
  have hs : (v ⁻¹' B ⊆ {z | f z < w.T.t}) ∨ (v ⁻¹' B ⊆ {z | w.T.t < f z}) :=
    sign.imp (fun h => (preimage_mono (hBO.trans inter_subset_left)).trans h)
      (fun h => (preimage_mono (hBO.trans inter_subset_left)).trans h)
  refine ⟨B,b,hpoly,hBS,hn,hb,hfix,disjoint_left.mpr (fun z hz => (hBO hz).2),?_,hs⟩
  apply disjoint_left.mpr
  intro z hz hlev
  let z' : w.s.P.space := ⟨z,hBS hz⟩
  have he : f z' = w.T.t := (height_q w.D z').trans (w.complete.symm.subset hlev).2
  exact hs.elim (fun h => (ne_of_lt (show f z' < w.T.t from h hz)) he)
    (fun h => (ne_of_gt (show w.T.t < f z' from h hz)) he)

/-- Passing from the innermost disk to a protected working disk can cost arbitrarily
little in physical diameter, with no additional condition on the initial level family. -/
theorem Innermost.exists_work_diameter {w : GlobalSeam a ε κ} (I : Innermost w) (τ : ℝ) (hτ : 0 < τ) :
    ∃ V : Work w I, diam V.support < diam I.disk + τ := by
  have hp : 0 < τ/4 := by positivity
  obtain ⟨V,hV⟩ := I.exists_work (thickening (τ/4) I.disk) isOpen_thickening (self_subset_thickening hp _)
  have hD : IsPLBall 2 I.disk := ⟨I.chart,I.disk_chart⟩
  refine ⟨V,(diam_mono hV hD.isPolyhedron.isCompact.isBounded.thickening).trans_lt ?_⟩
  linarith [diam_thickening_le I.disk hp.le]

end RauzyN4.BingInnermostExtraSeam
