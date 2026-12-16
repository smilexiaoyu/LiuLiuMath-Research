import RauzyN4.BingDiskCoincidence
import RauzyN4.BingUniformDenseGeometry
import DifferentialGeometry.Topology.LocalDegree.SphereDegree

/-! A degree-one sphere label with a fold that remains visible on all
radially separated, embedded approximating spheres. -/
noncomputable section
open Set Metric Topology DifferentialGeometry.Topology
namespace RauzyN4.BingFoldedSeparator
open BingSphereLabelBarrier (E S2)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private def vec (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]
def height (p : S2) : ℝ := (p : E) 2
private theorem height_cont : Continuous height :=
  (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
private theorem sqnorm (x : E) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
private theorem sphere_eq (p : S2) :
    (p : E) 0 ^ 2 + (p : E) 1 ^ 2 + height p ^ 2 = 1 := by
  unfold height
  rw [← sqnorm (p:E),mem_sphere_zero_iff_norm.mp p.property]
  norm_num
private def cubic (z : ℝ) : ℝ := z * (25*z^2-9)
private def level (t z : ℝ) := z + t * (cubic z-z)
private def raw (t : ℝ) (p : S2) : E :=
  vec ((p:E) 0) ((p:E) 1) (level t (height p))
private theorem raw_cont : Continuous (fun s : unitInterval × S2 => raw s.1 s.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hc (j : Fin 3) : Continuous (fun s : unitInterval × S2 => (s.2 : E) j) :=
    ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).comp continuous_snd
  fin_cases i
  · exact hc 0
  · exact hc 1
  · change Continuous (fun s : unitInterval × S2 => level (s.1 : ℝ) (height s.2))
    have hz := height_cont.comp (continuous_snd : Continuous (Prod.snd : unitInterval × S2 → S2))
    exact hz.add ((continuous_subtype_val.comp continuous_fst).mul
      ((hz.mul ((continuous_const.mul (hz.pow 2)).sub continuous_const)).sub hz))
private theorem raw_ne (t : unitInterval) (p : S2) : raw t p ≠ 0 := by
  intro he
  have h0 : (p:E) 0 = 0 := congrArg (fun v : E => v 0) he
  have h1 : (p:E) 1 = 0 := congrArg (fun v : E => v 1) he
  have h2 : level t (height p) = 0 := congrArg (fun v : E => v 2) he
  have hu := sphere_eq p
  rw [h0,h1] at hu
  have hs : height p ^ 2 = 1 := by linarith
  have hn : height p ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have eq : height p * (1 + 15*(t:ℝ)) = 0 := by
    unfold level cubic at h2
    rw [hs] at h2
    linarith only [h2]
  exact (ne_of_gt (by linarith [t.property.1] : 0 < 1+15*(t:ℝ))) ((mul_eq_zero.mp eq).resolve_left hn)

private def deformation : C(unitInterval × S2,S2) where
  toFun s := ⟨NormedSpace.normalize (raw s.1 s.2),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (raw_ne s.1 s.2))⟩
  continuous_toFun := (((continuous_norm.comp raw_cont).inv₀
    (fun s => norm_ne_zero_iff.mpr (raw_ne s.1 s.2))).smul raw_cont).subtype_mk _
def fold : C(S2,S2) := deformation.curry 1

theorem fold_homotopic_id : (ContinuousMap.id S2).Homotopic fold := by
  refine ⟨{ toContinuousMap := deformation, map_zero_left := ?_, map_one_left := fun _ => rfl }⟩
  intro p
  apply Subtype.ext
  have e : raw 0 p = (p:E) := by
    apply PiLp.ext
    intro j
    fin_cases j
    · rfl
    · rfl
    · change level 0 (height p) = height p
      simp [level]
  change NormedSpace.normalize (raw 0 p) = (p:E)
  rw [e,NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp p.property)]

theorem fold_degree : DifferentialGeometry.LocalDegree.euclideanSphereDegree (d := 2) fold = 1 := by
  obtain ⟨H⟩ := fold_homotopic_id
  exact (DifferentialGeometry.LocalDegree.euclideanSphereDegree_eq_of_homotopy
    (d := 2) H).symm.trans DifferentialGeometry.LocalDegree.euclideanSphereDegree_id

theorem fold_surjective : Function.Surjective fold := by
  intro q
  let D := ({q} : Set S2)
  letI : Unique D := inferInstanceAs (Unique ↥({q} : Set S2))
  let u : D := ⟨q,rfl⟩
  exact BingDiskCoincidence.meets_contractible_test fold (ContinuousMap.id S2)
    fold_homotopic_id D (ContinuousMap.const _ u)

private def meridian (x z : ℝ) (h : x^2+z^2=1) : S2 :=
  ⟨vec x 0 z,mem_sphere_zero_iff_norm.mpr (by
    have hd := sqnorm (vec x 0 z)
    change ‖vec x 0 z‖ ^ 2 = x^2 + 0^2 + z^2 at hd
    nlinarith [norm_nonneg (vec x 0 z)])⟩
def equator : S2 := meridian 1 0 (by norm_num)
def lower : S2 := meridian (4/5) (-(3/5)) (by norm_num)
def upper : S2 := meridian (4/5) (3/5) (by norm_num)

private theorem fold_meridian (x z : ℝ) (h : x^2+z^2=1) (hx : 0<x) (hz : cubic z=0) :
    fold (meridian x z h) = equator := by
  have he : raw 1 (meridian x z h) = x • (equator : E) := by
    apply PiLp.ext
    intro j
    fin_cases j
    · change x = x*1; ring
    · change 0 = x*0; ring
    · change level 1 z = x*0
      simp [level,hz]
  apply Subtype.ext
  change NormedSpace.normalize (raw 1 (meridian x z h)) = (equator : E)
  rw [he,NormedSpace.normalize_smul_of_pos hx,
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp equator.property)]

theorem three_hits : fold lower = equator ∧ fold equator = equator ∧ fold upper = equator := by
  exact ⟨fold_meridian _ _ _ (by norm_num) (by norm_num [cubic]),
    fold_meridian _ _ _ (by norm_num) (by norm_num [cubic]),
    fold_meridian _ _ _ (by norm_num) (by norm_num [cubic])⟩

private theorem misses_cut {p : S2} (hp : height p = -(1/3)) : fold p ≠ equator := by
  intro he
  have h := congrArg (fun q : S2 => (q : E) 2) he
  change ‖raw 1 p‖⁻¹ * level 1 (height p) = 0 at h
  rw [hp] at h
  have hn : ‖raw 1 p‖ ≠ 0 := norm_ne_zero_iff.mpr (raw_ne 1 p)
  exact (mul_ne_zero (inv_ne_zero hn) (by norm_num [level,cubic])) h

theorem uniform_gap : ∃ ε : ℝ, 0 < ε ∧ ∀ h : S2 ≃ₜ S2,
    ∃ p : S2, ε ≤ dist (h p) (fold p) := by
  letI : LocallyPathConnectedSpace S2 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
  let K := {p : S2 | height p = -(1/3)}
  have hk : IsClosed K := isClosed_eq height_cont continuous_const
  have him : IsClosed (fold '' K) := (hk.isCompact.image fold.continuous).isClosed
  have hq : equator ∈ (fold '' K)ᶜ := by
    rintro ⟨p,hp,he⟩
    exact misses_cut hp he
  obtain ⟨d,hd,avoid⟩ := Metric.isOpen_iff.mp him.isOpen_compl equator hq
  obtain ⟨V,⟨ho,hv,hc⟩,hV⟩ := (LocallyConnectedSpace.open_connected_basis equator).mem_iff.mp
    (ball_mem_nhds equator (show 0 < d/3 by positivity))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho equator hv
  let ε := min (d/3) r
  refine ⟨ε,lt_min (by positivity) hr,?_⟩
  intro h
  by_contra! close
  let C := h.symm '' V
  have conn : IsConnected C := hc.image _ h.symm.continuous.continuousOn
  have mem {p : S2} (e : fold p = equator) : p ∈ C := by
    refine ⟨h p,hball ?_,h.symm_apply_apply _⟩
    exact (e ▸ close p).trans_le (min_le_right _ _)
  have interval : -(1/3:ℝ) ∈ Icc (height lower) (height equator) := by
    change -(1/3:ℝ) ∈ Icc (-(3/5:ℝ)) 0
    constructor <;> norm_num
  obtain ⟨p,hp,ht⟩ := conn.isPreconnected.intermediate_value
    (mem three_hits.1) (mem three_hits.2.1) height_cont.continuousOn interval
  obtain ⟨v,hvV,rfl⟩ := hp
  have hvd : dist v equator < d/3 := hV hvV
  have hnear := close (h.symm v)
  rw [h.apply_symm_apply] at hnear
  have hd' : dist (fold (h.symm v)) equator < d := by
    have ht' := dist_triangle (fold (h.symm v)) v equator
    rw [dist_comm (fold (h.symm v)) v] at ht'
    have hε : ε ≤ d/3 := min_le_left _ _
    linarith
  exact (avoid hd') ⟨h.symm v,ht,rfl⟩

theorem heights_distinct : height lower < height equator ∧ height equator < height upper := by
  change -(3/5:ℝ) < 0 ∧ (0:ℝ) < 3/5
  norm_num

theorem equator_fiber : fold ⁻¹' {equator} = {lower,equator,upper} := by
  ext p
  constructor
  · intro h
    have he : raw 1 p = ‖raw 1 p‖ • (equator : E) := calc
      raw 1 p = ‖raw 1 p‖ • (fold p:E) := (NormedSpace.norm_smul_normalize _).symm
      _ = _ := by rw [show fold p = equator from h]
    have hx := congrArg (fun v : E => v 0) he
    change (p:E) 0 = ‖raw 1 p‖ * 1 at hx
    have hxp : 0 < (p:E) 0 := by rw [hx,mul_one]; exact norm_pos_iff.mpr (raw_ne 1 p)
    have hy := congrArg (fun v : E => v 1) he
    change (p:E) 1 = ‖raw 1 p‖ * 0 at hy
    rw [mul_zero] at hy
    have hz := congrArg (fun v : E => v 2) he
    change level 1 (height p) = ‖raw 1 p‖ * 0 at hz
    have hf : height p * (25 * height p ^ 2 - 9) = 0 := by
      simpa [level,cubic] using hz
    have hu := sphere_eq p
    rw [hy] at hu
    have mer (m z : ℝ) (hm : (p:E) 0 = m) (hz : height p = z) (hs : m^2+z^2=1) :
        p = meridian m z hs := by
      apply Subtype.ext
      apply PiLp.ext
      intro j
      fin_cases j
      · exact hm
      · exact hy
      · exact hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rcases mul_eq_zero.mp hf with hz0|hquad
    · right; left
      exact mer 1 0 (by rw [hz0] at hu; nlinarith) hz0 _
    · have ht : (height p + 3/5) * (height p - 3/5) = 0 := by nlinarith only [hquad]
      rcases mul_eq_zero.mp ht with hl|hr
      · left
        have e : height p = -(3/5) := by linarith
        exact mer _ _ (by rw [e] at hu; nlinarith) e _
      · right; right
        have e : height p = 3/5 := by linarith
        exact mer _ _ (by rw [e] at hu; nlinarith) e _
  · simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_insert_iff]
    rintro (rfl|rfl|rfl)
    · exact three_hits.1
    · exact three_hits.2.1
    · exact three_hits.2.2

private theorem height_bounds (p : S2) : -1 ≤ height p ∧ height p ≤ 1 := by
  have h := sphere_eq p
  constructor <;> nlinarith [sq_nonneg ((p:E) 0),sq_nonneg ((p:E) 1)]

def radius (δ : ℝ) (p : S2) : ℝ := 1 + δ*(2 + height p)
private theorem radius_bounds {δ : ℝ} (hd : 0 < δ) (p : S2) :
    1 + δ ≤ radius δ p ∧ radius δ p ≤ 1+3*δ := by
  obtain ⟨hl,hu⟩ := height_bounds p
  unfold radius
  constructor <;> nlinarith [mul_nonneg hd.le (show 0 ≤ height p + 1 by linarith),
    mul_nonneg hd.le (show 0 ≤ 1 - height p by linarith)]

def stageMap (δ : ℝ) : C(S2,E) where
  toFun p := radius δ p • (fold p : E)
  continuous_toFun := (continuous_const.add (continuous_const.mul
    (continuous_const.add height_cont))).smul (continuous_subtype_val.comp fold.continuous)
def stage (δ : ℝ) : Set E := range (stageMap δ)

private theorem radius_pos {δ : ℝ} (hd : 0 < δ) (p : S2) : 0 < radius δ p := by
  have h := (radius_bounds hd p).1
  linarith
theorem stage_norm {δ : ℝ} (hd : 0 < δ) (p : S2) : ‖stageMap δ p‖ = radius δ p := by
  change ‖radius δ p • (fold p : E)‖ = _
  rw [norm_smul,Real.norm_of_nonneg (radius_pos hd p).le,mem_sphere_zero_iff_norm.mp (fold p).property,mul_one]
private theorem raw_sq (p : S2) :
    ‖raw 1 p‖^2 = 1 - height p^2 + level 1 (height p)^2 := by
  rw [sqnorm]
  change (p:E) 0 ^ 2 + (p:E) 1 ^ 2 + level 1 (height p)^2 = _
  linarith [sphere_eq p]

theorem stage_injective {δ : ℝ} (hd : 0 < δ) : Function.Injective (stageMap δ) := by
  intro p q he
  have hr := congrArg norm he
  rw [stage_norm hd,stage_norm hd] at hr
  have hh : height p = height q := by
    have hm : δ*(2+height p) = δ*(2+height q) := add_left_cancel hr
    have h := (mul_left_cancel₀ hd.ne' hm)
    linarith
  have hf : (fold p:E) = (fold q:E) := by
    have h := congrArg (fun z : E => (radius δ p)⁻¹ • z) he
    change (radius δ p)⁻¹ • (radius δ p • (fold p:E)) =
      (radius δ p)⁻¹ • (radius δ q • (fold q:E)) at h
    simpa only [← hr,smul_smul,inv_mul_cancel₀ (radius_pos hd p).ne',one_smul] using h
  have hnorm : ‖raw 1 p‖ = ‖raw 1 q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [raw_sq,raw_sq,hh]
  have hraw : raw 1 p = raw 1 q := calc
    raw 1 p = ‖raw 1 p‖ • (fold p:E) := (NormedSpace.norm_smul_normalize _).symm
    _ = ‖raw 1 q‖ • (fold q:E) := by rw [hnorm,hf]
    _ = raw 1 q := NormedSpace.norm_smul_normalize _
  apply Subtype.ext
  apply PiLp.ext
  intro j
  fin_cases j
  · have he0 := congrArg (fun v : E => v 0) hraw
    exact he0
  · have he1 := congrArg (fun v : E => v 1) hraw
    exact he1
  · exact hh

def stageChart {δ : ℝ} (hd : 0 < δ) : S2 ≃ₜ ↥(stage δ) :=
  ((stageMap δ).continuous.isClosedEmbedding (stage_injective hd)).isEmbedding.toHomeomorph

theorem same_radial_label {δ : ℝ} (hd : 0 < δ) (p : S2) :
    NormedSpace.normalize (stageMap δ p) = (fold p : E) := by
  change NormedSpace.normalize (radius δ p • (fold p:E)) = _
  rw [NormedSpace.normalize_smul_of_pos (radius_pos hd p),
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (fold p).property)]

theorem stage_label_close {δ : ℝ} (hd : 0 < δ) (p : S2) :
    dist (stageMap δ p) (fold p : E) ≤ 3*δ := by
  have hb := radius_bounds hd p
  change dist (radius δ p • (fold p:E)) (fold p:E) ≤ _
  rw [dist_eq_norm,show radius δ p • (fold p:E) - (fold p:E) = (radius δ p-1) • (fold p:E) by
    rw [sub_smul,one_smul], norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ radius δ p-1),
    mem_sphere_zero_iff_norm.mp (fold p).property,mul_one]
  linarith

theorem whole_label_window {δ : ℝ} (hd : 0 < δ) (S : Set S2) :
    hausdorffDist (stageMap δ '' (fold ⁻¹' S)) (Subtype.val '' S) ≤ 3*δ := by
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,⟨fold p,hp,rfl⟩,stage_label_close hd p⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨p,rfl⟩ := fold_surjective q
    exact ⟨_,⟨p,hq,rfl⟩,(dist_comm _ _).trans_le (stage_label_close hd p)⟩

theorem stage_shell {δ : ℝ} (hd : 0 < δ) {x : E} (hx : x ∈ stage δ) :
    1+δ ≤ ‖x‖ ∧ ‖x‖ ≤ 1+3*δ := by
  obtain ⟨p,rfl⟩ := hx
  rw [stage_norm hd]
  exact radius_bounds hd p

theorem stages_disjoint {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) (hsep : 3*δ < η) :
    Disjoint (stage δ) (stage η) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  linarith [(stage_shell hd hx).2,(stage_shell he hy).1]

theorem sequence_disjoint : Pairwise (fun n m : ℕ =>
    Disjoint (stage ((1/4:ℝ)^n)) (stage ((1/4:ℝ)^m))) := by
  have ordered {i j : ℕ} (hij : i < j) :
      Disjoint (stage ((1/4:ℝ)^j)) (stage ((1/4:ℝ)^i)) := by
    apply stages_disjoint (by positivity) (by positivity)
    have hh := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/4:ℝ))
      (by norm_num : (1/4:ℝ) ≤ 1) (show i+1 ≤ j from hij)
    rw [pow_succ] at hh
    have hp : 0 < (1/4:ℝ)^i := by positivity
    linarith
  intro i j h
  rcases lt_or_gt_of_ne h with l|g
  · exact (ordered l).symm
  · exact ordered g

private def direction {X : Type*} [TopologicalSpace X] (f : C(X,E))
    (h : ∀ x, f x ≠ 0) : C(X,S2) where
  toFun x := ⟨NormedSpace.normalize (f x),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (h x))⟩
  continuous_toFun := (((continuous_norm.comp f.continuous).inv₀
    (fun x => norm_ne_zero_iff.mpr (h x))).smul f.continuous).subtype_mk _

private theorem sphere_homotopy (f g : C(S2,S2)) (v : C(unitInterval × S2,E))
    (hn : ∀ s, v s ≠ 0)
    (h0 : ∀ p, NormedSpace.normalize (v (0,p)) = (f p:E))
    (h1 : ∀ p, NormedSpace.normalize (v (1,p)) = (g p:E)) : f.Homotopic g :=
  ⟨{ toContinuousMap := direction v hn, map_zero_left := fun p => Subtype.ext (h0 p),
     map_one_left := fun p => Subtype.ext (h1 p) }⟩

/-- Each embedded sphere separates the entire original unit ball from every
point beyond the radial shell. -/
theorem stage_separates {δ : ℝ} (hd : 0 < δ) :
    Separates (stage δ) (closedBall (0:E) 1) (closedBall (0:E) (1+3*δ))ᶜ := by
  have inner : closedBall (0:E) 1 ⊆ (stage δ)ᶜ := by
    intro x hx hxt
    have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    linarith [(stage_shell hd hxt).1]
  have outer : (closedBall (0:E) (1+3*δ))ᶜ ⊆ (stage δ)ᶜ := by
    intro x hx ht
    exact hx (mem_closedBall_zero_iff.mpr (stage_shell hd ht).2)
  apply separates_of_not_joinedIn (isCompact_range (stageMap δ).continuous).isClosed inner outer
  intro x hx y hy route
  have first := (isPathConnected_closedBall (x := (0:E)) (r := (1:ℝ)) (by norm_num)).joinedIn
    0 (mem_closedBall_self (by norm_num)) x hx
  obtain ⟨walk,hw⟩ := (first.mono inner).trans route
  have far : 1+3*δ < ‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
  let D : C(S2,E) := ⟨fun p => stageMap δ p - y,(stageMap δ).continuous.sub continuous_const⟩
  have Dne (p : S2) : D p ≠ 0 := fun h => outer hy ⟨p,sub_eq_zero.mp h⟩
  let f := direction D Dne
  let v : C(unitInterval × S2,E) :=
    ⟨fun s => stageMap δ s.2 - walk s.1,((stageMap δ).continuous.comp continuous_snd).sub
      (walk.continuous.comp continuous_fst)⟩
  have H0 : fold.Homotopic f := by
    apply sphere_homotopy fold f v
    · exact fun s e => hw s.1 ⟨s.2,sub_eq_zero.mp e⟩
    · intro p
      change NormedSpace.normalize (stageMap δ p - walk 0) = _
      rw [walk.source,sub_zero]
      exact same_radial_label hd p
    · intro p
      change NormedSpace.normalize (stageMap δ p - walk 1) = NormedSpace.normalize (stageMap δ p - y)
      rw [walk.target]
  let w : C(unitInterval × S2,E) :=
    ⟨fun s => (1-(s.1:ℝ)) • stageMap δ s.2 - y,by fun_prop⟩
  have yn : y ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖y‖)
  let c : S2 := ⟨NormedSpace.normalize (-y),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (neg_ne_zero.mpr yn))⟩
  have H1 : f.Homotopic (ContinuousMap.const S2 c) := by
    apply sphere_homotopy f (ContinuousMap.const S2 c) w
    · intro s h
      have e : (1-(s.1:ℝ)) • stageMap δ s.2 = y := sub_eq_zero.mp h
      have hn := congrArg norm e
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s.1.property.2)] at hn
      have hb := (stage_shell hd (mem_range_self (f := stageMap δ) s.2)).2
      nlinarith [mul_nonneg s.1.property.1 (norm_nonneg (stageMap δ s.2))]
    · intro p
      change NormedSpace.normalize ((1-(0:ℝ)) • stageMap δ p-y) = NormedSpace.normalize (stageMap δ p-y)
      rw [sub_zero,one_smul]
    · intro p
      change NormedSpace.normalize ((1-(1:ℝ)) • stageMap δ p-y) = NormedSpace.normalize (-y)
      rw [sub_self,zero_smul,zero_sub]
  obtain ⟨H⟩ := H0.trans H1
  have e := DifferentialGeometry.LocalDegree.euclideanSphereDegree_eq_of_homotopy (d := 2) H
  rw [fold_degree,DifferentialGeometry.LocalDegree.euclideanSphereDegree_const] at e
  norm_num at e

theorem every_parametrization_has_gap : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → 3*δ < ε →
    ∀ h : S2 ≃ₜ ↥(stage δ), ∃ q : S2, ε ≤ dist (h q : E) (q:E) := by
  obtain ⟨d,hd,gap⟩ := uniform_gap
  refine ⟨d/2,by positivity,?_⟩
  intro δ hδ hthin h
  obtain ⟨p,hp⟩ := gap ((stageChart hδ).trans h.symm)
  let q := h.symm (stageChart hδ p)
  refine ⟨q,?_⟩
  have he : (h q : E) = stageMap δ p := congrArg Subtype.val (h.apply_symm_apply _)
  change d ≤ dist (q:E) (fold p:E) at hp
  rw [he,dist_comm _ (q:E)]
  linarith [dist_triangle (q:E) (stageMap δ p) (fold p:E),stage_label_close hδ p]

/-- No prefix covering the parameter sphere can also provide all the
forward windows at its covering radius on this fixed folded sphere. -/
theorem covering_windows_fail : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → 3*δ < ε →
    ∀ (h : S2 ≃ₜ ↥(stage δ)) (P : Set S2) (r : ℝ), r ≤ ε/2 →
    (∀ p : S2, ∃ u ∈ P, dist p u ≤ r) →
    ∃ u ∈ P, ∃ p ∈ closedBall u r, ε/2 ≤ dist (h p : E) (u:E) := by
  obtain ⟨ε,hε,gap⟩ := every_parametrization_has_gap
  refine ⟨ε,hε,?_⟩
  intro δ hδ hs h P r hr hc
  obtain ⟨p,hp⟩ := gap δ hδ hs h
  obtain ⟨u,hu,hd⟩ := hc p
  refine ⟨u,hu,p,hd,?_⟩
  change dist (p:E) (u:E) ≤ r at hd
  have ht := dist_triangle (h p : E) (u:E) (p:E)
  rw [dist_comm (u:E) (p:E)] at ht
  linarith

end RauzyN4.BingFoldedSeparator
