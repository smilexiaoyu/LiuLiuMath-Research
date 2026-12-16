import RauzyN4.BingOriginalTargetSeam
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingRegularSeamBand

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def ratio (k a b : ℝ) := (k-a)/(k-b)

def denomOn (u : Finset V) (x : V) (h : V → ℝ) (a b : ℝ) :=
  ∑ v ∈ u, weights u x v * ratio (h v) a b

/-- Projective change of barycentric weights from level a to level b. -/
def move (K : Geometry.SimplicialComplex ℝ V) (h : V → ℝ) (x : V) (a b : ℝ) : V :=
  (simplicialMap K (fun v => ratio (h v) a b) x)⁻¹ •
    simplicialMap K (fun v => ratio (h v) a b • v) x

theorem move_eq_on_face (K : Geometry.SimplicialComplex ℝ V) (h : V → ℝ) {u : Finset V}
    (hu : u ∈ K.faces) {x : V} (hx : x ∈ convexHull ℝ (u : Set V)) (a b : ℝ) :
    move K h x a b = ∑ v ∈ u, ((weights u x v * ratio (h v) a b)/denomOn u x h a b) • v := by
  rw [move,simplicialMap_eq_of_mem K _ hu hx,simplicialMap_eq_of_mem K _ hu hx,Finset.smul_sum]
  simp only [smul_smul,smul_eq_mul,denomOn,div_eq_inv_mul]

private theorem vertex_mem (K : Geometry.SimplicialComplex ℝ V) {u : Finset V} (hu : u ∈ K.faces)
    {v : V} (hv : v ∈ u) : v ∈ K.vertices :=
  K.down_closed hu (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)

theorem ratio_pos {k a b l u : ℝ} (hk : k ∉ Icc l u) (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    0 < ratio k a b := by
  by_cases kl : k < l
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (kl.trans_le ha.1)) (sub_neg.mpr (kl.trans_le hb.1))
  · have ku : u < k := lt_of_not_ge (fun h => hk ⟨le_of_not_gt kl,h⟩)
    exact div_pos (sub_pos.mpr (ha.2.trans_lt ku)) (sub_pos.mpr (hb.2.trans_lt ku))

private theorem onBand_ne {k a l u : ℝ} (hk : k ∉ Icc l u) (ha : a ∈ Icc l u) : k - a ≠ 0 :=
  sub_ne_zero.mpr (fun he => hk (he.symm ▸ ha))

variable {K : Geometry.SimplicialComplex ℝ V} {h : V → ℝ} {l u : ℝ}
variable (reg : ∀ v ∈ K.vertices, h v ∉ Icc l u)

include reg in
theorem denomOn_pos {f : Finset V} (hf : f ∈ K.faces) {x : V}
    (hx : x ∈ convexHull ℝ (f : Set V)) {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    0 < denomOn f x h a b := by
  have hp : 0 < ∑ v ∈ f, weights f x v := by rw [sum_weights hx]; norm_num
  have hex : ∃ w ∈ f, 0 < weights f x w := by
    by_contra hn
    push Not at hn
    exact hp.not_ge (Finset.sum_nonpos hn)
  obtain ⟨v,hv,hvpos⟩ := hex
  have hr (w : V) (hw : w ∈ f) := ratio_pos (reg w (vertex_mem K hf hw)) ha hb
  exact Finset.sum_pos' (fun w hw => mul_nonneg (weights_nonneg hx hw) (hr w hw).le)
    ⟨v,hv,mul_pos hvpos (hr v hv)⟩

include reg in
theorem moved_weights {f : Finset V} (hf : f ∈ K.faces) {x : V}
    (hx : x ∈ convexHull ℝ (f : Set V)) {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    move K h x a b ∈ convexHull ℝ (f : Set V) ∧
    ∀ v ∈ f, weights f (move K h x a b) v =
      (weights f x v * ratio (h v) a b)/denomOn f x h a b := by
  let w (v : V) := (weights f x v * ratio (h v) a b)/denomOn f x h a b
  have hd := denomOn_pos reg hf hx ha hb
  have hs : ∑ v ∈ f, w v = 1 := by
    simp only [w,← Finset.sum_div]
    exact div_self hd.ne'
  have hm : move K h x a b ∈ convexHull ℝ (f : Set V) := by
    refine mem_convexHull_iff_exists_weights.mpr ⟨w,fun v hv => ?_,hs,(move_eq_on_face K h hf hx a b).symm⟩
    exact div_nonneg (mul_nonneg (weights_nonneg hx hv) (ratio_pos (reg _ (vertex_mem K hf hv)) ha hb).le) hd.le
  exact ⟨hm,weights_eq (K.indep hf) hm hs (move_eq_on_face K h hf hx a b).symm⟩

include reg in
theorem move_height {x : V} (hx : x ∈ K.space) {a b : ℝ} (ha : a ∈ Icc l u)
    (hb : b ∈ Icc l u) (he : simplicialMap K h x = a) :
    move K h x a b ∈ K.space ∧ simplicialMap K h (move K h x a b) = b := by
  obtain ⟨f,hf,hx⟩ := K.mem_space_iff.mp hx
  obtain ⟨hm,hw⟩ := moved_weights reg hf hx ha hb
  refine ⟨K.convexHull_subset_space hf hm,?_⟩
  rw [simplicialMap_eq_of_mem K h hf hx] at he
  rw [simplicialMap_eq_of_mem K h hf hm]
  simp only [smul_eq_mul] at he ⊢
  have eq0 : ∑ v ∈ f, weights f x v * (h v - a) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sum_weights hx,one_mul,he,sub_self]
  have hterm (v : V) (hv : v ∈ f) : weights f (move K h x a b) v * (h v-b) =
      weights f x v * (h v - a)/denomOn f x h a b := by
    rw [hw v hv,ratio]
    field_simp [onBand_ne (reg v (vertex_mem K hf hv)) hb,(denomOn_pos reg hf hx ha hb).ne']
  have hh := Finset.sum_congr rfl hterm
  rw [← Finset.sum_div,eq0,zero_div] at hh
  simpa only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sum_weights hm,one_mul,sub_eq_zero] using hh

include reg in
theorem move_self {x : V} (hx : x ∈ K.space) {a : ℝ} (ha : a ∈ Icc l u) : move K h x a a = x := by
  obtain ⟨f,hf,hx⟩ := K.mem_space_iff.mp hx
  have hr (v : V) (hv : v ∈ f) : ratio (h v) a a = 1 := div_self (onBand_ne (reg _ (vertex_mem K hf hv)) ha)
  have hd : denomOn f x h a a = 1 := (Finset.sum_congr rfl (fun v hv => by rw [hr v hv,mul_one])).trans (sum_weights hx)
  rw [move_eq_on_face K h hf hx]
  exact (Finset.sum_congr rfl (fun v hv => by rw [hr v hv,mul_one,hd,div_one])).trans (sum_weights_smul hx)

include reg in
theorem move_reverse {x : V} (hx : x ∈ K.space) {a b : ℝ} (ha : a ∈ Icc l u)
    (hb : b ∈ Icc l u) : move K h (move K h x a b) b a = x := by
  obtain ⟨f,hf,hx⟩ := K.mem_space_iff.mp hx
  obtain ⟨hm,hw⟩ := moved_weights reg hf hx ha hb
  let d := denomOn f x h a b
  have hd : d ≠ 0 := (denomOn_pos reg hf hx ha hb).ne'
  have hcancel (v : V) (hv : v ∈ f) : weights f (move K h x a b) v * ratio (h v) b a = weights f x v / d := by
    rw [hw v hv]
    change (weights f x v * ((h v-a)/(h v-b))/d)*((h v-b)/(h v-a)) = weights f x v/d
    field_simp [onBand_ne (reg _ (vertex_mem K hf hv)) ha,onBand_ne (reg _ (vertex_mem K hf hv)) hb,hd]
  have hd' : denomOn f (move K h x a b) h b a = 1/d := by
    unfold denomOn
    rw [Finset.sum_congr rfl hcancel,← Finset.sum_div,sum_weights hx]
  calc
    _ = ∑ v ∈ f, ((weights f (move K h x a b) v * ratio (h v) b a)/denomOn f (move K h x a b) h b a) • v := move_eq_on_face K h hf hm b a
    _ = ∑ v ∈ f, weights f x v • v := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [hcancel v hv,hd']
      congr 1
      field_simp
    _ = x := sum_weights_smul hx

section Continuous
variable [FiniteDimensional ℝ V] [Finite K.faces]

open Classical in
private def hat (K : Geometry.SimplicialComplex ℝ V) (v x : V) : ℝ :=
  simplicialMap K (fun w => if v = w then (1 : ℝ) else 0) x

private theorem joint_interpolation {X : Type*} [TopologicalSpace X] (y : X → K.space)
    (hy : Continuous y) (c : V → X → W) (hc : ∀ v ∈ K.vertices, Continuous (c v)) :
    Continuous (fun z => simplicialMap K (fun v => c v z) (y z).val) := by
  classical
  let vs := (SimplicialComplex.finite_vertices K).toFinset
  have hf (v : V) : Continuous (fun z => hat K v (y z).val) :=
    (isPiecewiseAffineOn_simplicialMap K (fun w => if v = w then (1 : ℝ) else 0)).continuousOn.domRestrict.comp hy
  have he (z : X) : simplicialMap K (fun v => c v z) (y z).val = ∑ v ∈ vs, hat K v (y z).val • c v z := by
    obtain ⟨f,hf,hx⟩ := K.mem_space_iff.mp (y z).property
    have hfv : f ⊆ vs := fun v hv => by
      simpa only [vs,Set.Finite.mem_toFinset] using vertex_mem K hf hv
    have hhat (v : V) : hat K v (y z).val = if v ∈ f then weights f (y z).val v else 0 := by
      rw [hat,simplicialMap_eq_of_mem K _ hf hx]
      simp [smul_eq_mul,mul_ite]
    rw [simplicialMap_eq_of_mem K _ hf hx,← Finset.sum_subset hfv]
    · exact Finset.sum_congr rfl (fun v hv => by rw [hhat v,if_pos hv])
    · intro v _ hv
      rw [hhat v,if_neg hv,zero_smul]
  simp_rw [he]
  exact continuous_finsetSum _ (fun v hv => (hf v).smul (hc v (by simpa only [vs,Set.Finite.mem_toFinset] using hv)))

include reg in
theorem continuous_move {X : Type*} [TopologicalSpace X] (y : X → K.space) (hy : Continuous y)
    (a b : X → Icc l u) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => move K h (y z).val (a z).val (b z).val) := by
  have hr (v : V) (hv : v ∈ K.vertices) : Continuous (fun z => ratio (h v) (a z).val (b z).val) :=
    (continuous_const.sub (continuous_subtype_val.comp ha)).div
      (continuous_const.sub (continuous_subtype_val.comp hb)) (fun z => onBand_ne (reg v hv) (b z).property)
  have hc := joint_interpolation y hy _ hr
  have hv := joint_interpolation y hy (fun v z => ratio (h v) (a z).val (b z).val • v)
    (fun v hv => (hr v hv).smul continuous_const)
  apply (hc.inv₀ ?_).smul hv
  intro z
  obtain ⟨f,hf,hx⟩ := K.mem_space_iff.mp (y z).property
  rw [simplicialMap_eq_of_mem K _ hf hx]
  exact (denomOn_pos reg hf hx (a z).property (b z).property).ne'

end Continuous

abbrev fiber (K : Geometry.SimplicialComplex ℝ V) (h : V → ℝ) (t : ℝ) : Set V :=
  K.space ∩ {x | simplicialMap K h x = t}

abbrev strip (K : Geometry.SimplicialComplex ℝ V) (h : V → ℝ) (l u : ℝ) : Set V :=
  K.space ∩ {x | simplicialMap K h x ∈ Icc l u}

/-- Trivialize the entire slab of the fixed simplicial height; the real coordinate is the
original height and the central section is fixed pointwise. -/
def bandHomeomorph [FiniteDimensional ℝ V] [Finite K.faces] {t : ℝ} (ht : t ∈ Icc l u) :
    strip K h l u ≃ₜ (fiber K h t × Icc l u) where
  toFun x := (⟨move K h x.val (simplicialMap K h x.val) t,
      move_height reg x.property.1 x.property.2 ht rfl⟩, ⟨_,x.property.2⟩)
  invFun z := ⟨move K h z.1.val t z.2.val, by
    obtain ⟨hm,hv⟩ := move_height reg z.1.property.1 ht z.2.property z.1.property.2
    refine ⟨hm,?_⟩
    change simplicialMap K h (move K h z.1.val t z.2.val) ∈ Icc l u
    rw [hv]
    exact z.2.property⟩
  left_inv x := Subtype.ext (move_reverse reg x.property.1 x.property.2 ht)
  right_inv z := by
    obtain ⟨hm,hv⟩ := move_height reg z.1.property.1 ht z.2.property z.1.property.2
    apply Prod.ext
    · apply Subtype.ext
      change move K h (move K h z.1.val t z.2.val) (simplicialMap K h (move K h z.1.val t z.2.val)) t = z.1.val
      rw [hv,move_reverse reg z.1.property.1 ht z.2.property]
    · exact Subtype.ext hv
  continuous_toFun := by
    let y (x : strip K h l u) : K.space := ⟨x.val,x.property.1⟩
    have hy : Continuous y := continuous_subtype_val.subtype_mk _
    let a (x : strip K h l u) : Icc l u := ⟨simplicialMap K h x.val,x.property.2⟩
    have ha : Continuous a := ((isPiecewiseAffineOn_simplicialMap K h).continuousOn.domRestrict.comp hy).subtype_mk _
    exact ((continuous_move reg y hy a (fun _ => ⟨t,ht⟩) ha continuous_const).subtype_mk _).prodMk ha
  continuous_invFun := by
    let y (z : fiber K h t × Icc l u) : K.space := ⟨z.1.val,z.1.property.1⟩
    have hy : Continuous y := (continuous_subtype_val.comp continuous_fst).subtype_mk _
    exact (continuous_move reg y hy (fun _ => ⟨t,ht⟩) Prod.snd continuous_const continuous_snd).subtype_mk _

section Actual
open BingOriginalSphereRetraction BingOriginalFineSideFaces BingR148PullbackFaces
open BingActualSphereSimplicialMap BingOriginalTargetSeam
variable {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space,S2)}

abbrev label (D : Approximation s A g) (v : E) := heightCoordinate (D.φ v)

theorem scalar_eq (D : Approximation s A g) (x : E) : scalar D x = simplicialMap D.R (label D) x := by
  simp only [scalar,simplicialMap,label,map_sum,map_smul]

theorem regular (D : Approximation s A g) (T : Seam A) (v : E) (hv : v ∈ D.R.vertices) :
    label D v ∉ Icc T.l T.u := T.avoids _ (D.vertexMap ⟨v,hv⟩).property

abbrev physicalStrip (D : Approximation s A g) (T : Seam A) : Set E :=
  s.P.space ∩ {x | scalar D x ∈ Icc T.l T.u}
abbrev physicalFiber (D : Approximation s A g) (T : Seam A) : Set E :=
  s.P.space ∩ {x | scalar D x = T.t}

/-- The entire physical band for the given q, in the original Euclidean sphere. -/
def physicalBandHomeomorph (D : Approximation s A g) (T : Seam A) :
    physicalStrip D T ≃ₜ (physicalFiber D T × Icc T.l T.u) := by
  let : Finite D.R.faces := D.finiteFaces.to_subtype
  have hS : physicalStrip D T = strip D.R (label D) T.l T.u := by
    simp only [physicalStrip,strip,D.subdivision.space_eq,scalar_eq]
  have hF : fiber D.R (label D) T.t = physicalFiber D T := by
    simp only [physicalFiber,fiber,D.subdivision.space_eq,scalar_eq]
  exact ((Homeomorph.setCongr hS).trans (bandHomeomorph (regular D T) ⟨T.l_lt.le,T.t_lt.le⟩)).trans
    ((Homeomorph.setCongr hF).prodCongr (Homeomorph.refl _))

theorem physical_height (D : Approximation s A g) (T : Seam A) (x : physicalStrip D T) :
    ((physicalBandHomeomorph D T x).2 : ℝ) = scalar D x.val := (scalar_eq D x.val).symm

theorem physical_move (D : Approximation s A g) (T : Seam A) (x : physicalFiber D T) (b : Icc T.l T.u) :
    ((physicalBandHomeomorph D T).symm (x,b)).val = move D.R (label D) x.val T.t b.val := rfl

theorem physical_center (D : Approximation s A g) (T : Seam A) (x : physicalFiber D T) :
    ((physicalBandHomeomorph D T).symm (x,⟨T.t, T.l_lt.le,T.t_lt.le⟩)).val = x.val :=
  move_self (regular D T) (D.subdivision.space_eq.symm ▸ x.property.1) ⟨T.l_lt.le,T.t_lt.le⟩

/-- Connected components of the full physical strip correspond pointwise to components of
its central level. -/
theorem physical_component (D : Approximation s A g) (T : Seam A) (x y : physicalStrip D T) :
    y ∈ connectedComponent x ↔ (physicalBandHomeomorph D T y).1 ∈
      connectedComponent (physicalBandHomeomorph D T x).1 := by
  let F := physicalBandHomeomorph D T
  let : PreconnectedSpace (Icc T.l T.u) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine ⟨fun hy => (continuous_fst.comp F.continuous).mapsTo_connectedComponent x hy,?_⟩
  intro hy
  have hh : F y ∈ connectedComponent (F x) := by
    rw [show F x = ((F x).1,(F x).2) from rfl,connectedComponent_prod,
      PreconnectedSpace.connectedComponent_eq_univ (F x).2]
    exact ⟨hy,mem_univ _⟩
  simpa only [F.symm_apply_apply] using F.symm.continuous.mapsTo_connectedComponent (F x) hh

end Actual
end RauzyN4.BingRegularSeamBand
