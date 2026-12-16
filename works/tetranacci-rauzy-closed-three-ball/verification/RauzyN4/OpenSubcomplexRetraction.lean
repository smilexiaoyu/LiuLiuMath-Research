import RauzyN4.FinitePLNetwork
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
import DifferentialGeometry.Topology.VanKampen.HomotopyRetract

/-! The open positive barycentric-mass neighborhood of a full subcomplex
deformation retracts to that subcomplex.  This supplies the vertex side of
the actual finite network cover, with an internal homotopy and literal
inclusion as the inverse homotopy equivalence. -/
noncomputable section
open Set Topology Classical unitInterval
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OpenSubcomplexRetraction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]

def IsFull : Prop :=
  ∀ s ∈ K.faces, (s.filter (· ∈ L.vertices)).Nonempty →
    s.filter (· ∈ L.vertices) ∈ L.faces

def neighborhood : Set K.space := {x | 0 < subcomplexBarycentricMass K L x.val}

theorem neighborhood_open : IsOpen (neighborhood K L) := by
  have hc : Continuous (fun x : K.space => subcomplexBarycentricMass K L x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_subcomplexBarycentricMass K L)
  exact isOpen_lt continuous_const hc

theorem mass_one (hLK : L.faces ⊆ K.faces) {x : E} (hx : x ∈ L.space) :
    subcomplexBarycentricMass K L x = 1 := by
  obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
  have hfilter : s.filter (· ∈ L.vertices) = s := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  rw [subcomplexBarycentricMass_eq_sum_filter K L (hLK hs) hxs, hfilter, sum_weights hxs]

theorem mass_combo {s : Finset E} (hs : s ∈ K.faces) {x y : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ convexHull ℝ (s : Set E))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    subcomplexBarycentricMass K L (a • x + b • y) =
      a * subcomplexBarycentricMass K L x + b * subcomplexBarycentricMass K L y := by
  have hxy := (convex_convexHull ℝ (s : Set E)) hx hy ha hb hab
  rw [subcomplexBarycentricMass_eq_sum_filter K L hs hxy,
    subcomplexBarycentricMass_eq_sum_filter K L hs hx,
    subcomplexBarycentricMass_eq_sum_filter K L hs hy]
  calc
    ∑ v ∈ s.filter (· ∈ L.vertices), weights s (a • x + b • y) v =
      ∑ v ∈ s.filter (· ∈ L.vertices), (a * weights s x v + b * weights s y v) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact weights_combo (K.indep hs) hx hy ha hb hab v (Finset.mem_filter.mp hv).1
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem projection_mem (hfull : IsFull K L) {x : E} (hx : x ∈ K.space)
    (hm : 0 < subcomplexBarycentricMass K L x) :
    subcomplexBarycentricProjection K L x ∈ L.space := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hne : (s.filter (· ∈ L.vertices)).Nonempty := by
    by_contra hne
    have he := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [subcomplexBarycentricMass_eq_sum_filter K L hs hxs, he, Finset.sum_empty] at hm
    exact lt_irrefl (0 : ℝ) hm
  exact L.convexHull_subset_space (hfull s hs hne)
    (subcomplexBarycentricProjection_mem_convexHull_filter K L hs hxs hm)

theorem homotopy_mem (hLK : L.faces ⊆ K.faces) (hfull : IsFull K L)
    {x : E} (hx : x ∈ K.space) (hm : 0 < subcomplexBarycentricMass K L x) (t : I) :
    subcomplexBarycentricHomotopy K L t x ∈ K.space ∧
      0 < subcomplexBarycentricMass K L (subcomplexBarycentricHomotopy K L t x) := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hpF := subcomplexBarycentricProjection_mem_convexHull_filter K L hs hxs hm
  have hpS : subcomplexBarycentricProjection K L x ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hpF
  have hα : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hβ : 0 ≤ (t : ℝ) := t.property.1
  have hab : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
  have hpL := projection_mem K L hfull hx hm
  have hmass : subcomplexBarycentricMass K L (subcomplexBarycentricHomotopy K L t x) =
      (1 - (t : ℝ)) * subcomplexBarycentricMass K L x + (t : ℝ) := by
    rw [subcomplexBarycentricHomotopy, mass_combo K L hs hxs hpS hα hβ hab,
      mass_one K L hLK hpL, mul_one]
  refine ⟨K.convexHull_subset_space hs ((convex_convexHull ℝ _) hxs hpS hα hβ hab), ?_⟩
  rw [hmass]
  by_cases ht : (t : ℝ) = 0
  · simpa [ht] using hm
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα hm.le) (lt_of_le_of_ne hβ (Ne.symm ht))

def inclusion (hLK : L.faces ⊆ K.faces) : C(L.space, neighborhood K L) where
  toFun x := ⟨⟨x.val, space_mono_of_faces_subset hLK x.property⟩, by
    change 0 < subcomplexBarycentricMass K L x.val
    rw [mass_one K L hLK x.property]
    exact zero_lt_one⟩
  continuous_toFun := by fun_prop

theorem projection_continuous :
    Continuous (fun x : neighborhood K L => subcomplexBarycentricProjection K L x.val.val) := by
  have hm : Continuous (fun x : K.space => subcomplexBarycentricMass K L x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_subcomplexBarycentricMass K L)
  have hv : Continuous (fun x : K.space => subcomplexBarycentricMoment K L x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_subcomplexBarycentricMoment K L)
  exact ((hm.comp continuous_subtype_val).inv₀ (fun x => x.property.ne')).smul
    (hv.comp continuous_subtype_val)

def retraction (hfull : IsFull K L) : C(neighborhood K L, L.space) where
  toFun x := ⟨subcomplexBarycentricProjection K L x.val.val,
    projection_mem K L hfull x.val.property x.property⟩
  continuous_toFun := (projection_continuous K L).subtype_mk _

theorem retract_inclusion (hLK : L.faces ⊆ K.faces) (hfull : IsFull K L) :
    (retraction K L hfull).comp (inclusion K L hLK) = ContinuousMap.id L.space := by
  ext x
  exact subcomplexBarycentricProjection_eq_self hLK x.property

def homotopy (hLK : L.faces ⊆ K.faces) (hfull : IsFull K L) :
    ContinuousMap.Homotopy (ContinuousMap.id (neighborhood K L))
      ((inclusion K L hLK).comp (retraction K L hfull)) where
  toFun z := ⟨⟨subcomplexBarycentricHomotopy K L z.1 z.2.val.val,
    (homotopy_mem K L hLK hfull z.2.val.property z.2.property z.1).1⟩,
    (homotopy_mem K L hLK hfull z.2.val.property z.2.property z.1).2⟩
  continuous_toFun := by
    have ht : Continuous (fun z : I × neighborhood K L => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × neighborhood K L => z.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hp := (projection_continuous K L).comp
      (continuous_snd : Continuous (Prod.snd : I × neighborhood K L → neighborhood K L))
    exact ((((continuous_const.sub ht).smul hx).add (ht.smul hp)).subtype_mk _).subtype_mk _
  map_zero_left := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [subcomplexBarycentricHomotopy]
  map_one_left := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [subcomplexBarycentricHomotopy, inclusion, retraction]

/-- The inverse is the literal inclusion of the full subcomplex. -/
def homotopyEquiv (hLK : L.faces ⊆ K.faces) (hfull : IsFull K L) :
    L.space ≃ₕ neighborhood K L :=
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.homotopyEquiv_of_retraction
    (inclusion K L hLK) (retraction K L hfull) (retract_inclusion K L hLK hfull)
    ⟨(homotopy K L hLK hfull).symm⟩

end RauzyN4.OpenSubcomplexRetraction
