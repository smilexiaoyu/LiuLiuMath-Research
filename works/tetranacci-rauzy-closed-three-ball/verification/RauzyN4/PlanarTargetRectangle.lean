import RauzyN4.PlanarTargetDiskEdit
import RauzyN4.BingMarkedSquareCharts

/-! Both physical child disks and their exact rims are produced from
each of the actual two rectangle edit constructors. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarTargetRectangle
open PlanarMesh PlanarTargetDiskEdit
set_option autoImplicit false

theorem planar_rim {P : Set (ℝ × ℝ)} {r : (Fin 3 → ℝ) → (ℝ × ℝ)}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) P) : r '' stdSimplexBoundary 2=frontier P := by
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have pp : IsPolyhedron P := (show IsPLBall 2 P from ⟨r,hr⟩).isPolyhedron
  have he : IsPLHomeomorphOn e P (e '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn pp
      ((isPiecewiseAffineOn_of_affine e.toLinearEquiv.toAffineEquiv.toAffineMap isOpen_univ).mono_of_isPolyhedron
        pp (subset_univ _)) e.injective.injOn.bijOn_image
  have h := (hr.trans he).image_stdSimplexBoundary_eq_frontier
  rw [image_comp] at h
  have ef : e '' frontier P = frontier (e '' P) := e.toHomeomorph.image_frontier P
  exact (Set.image_injective.mpr e.injective) (h.trans ef.symm)

private theorem interval (a b : ℝ) (h : a<b) :
    IsPLHomeomorphOn (AffineMap.lineMap (k:=ℝ) a b) (Icc 0 1) (Icc a b) := by
  have formula (t : ℝ) : AffineMap.lineMap (k:=ℝ) a b t=t*(b-a)+a := by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub,vadd_eq_add,smul_eq_mul]
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine _ isOpen_univ).mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron (subset_univ _))
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [formula]
    exact ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h.le)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h.le)]⟩
  · intro t _ u _ eq
    rw [formula,formula] at eq
    exact (mul_right_cancel₀ (sub_ne_zero.mpr h.ne')) (add_right_cancel eq)
  · intro y hy
    refine ⟨(y-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr h).le,
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hy.2 a)⟩,?_⟩
    rw [formula,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
    ring

private theorem const_left (a b c : ℝ) :
    IsPLHomeomorphOn (fun y : ℝ => (c,y)) (Icc a b) ({c} ×ˢ Icc a b) := by
  let f : ℝ →ᵃ[ℝ] (ℝ × ℝ) := (AffineMap.const ℝ ℝ c).prod (AffineMap.id ℝ ℝ)
  change IsPLHomeomorphOn f _ _
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine f isOpen_univ).mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron (subset_univ _))
  refine ⟨fun _ hy => ⟨rfl,hy⟩,fun _ _ _ _ eq => congrArg Prod.snd eq,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact ⟨y,hy,Prod.ext (show c=x from hx.symm) rfl⟩

def half (U V : Set (ℝ × ℝ)) : Bool → Set (ℝ × ℝ) | false => U | true => V

private theorem rect_rim (l r b t : ℝ) :
    frontier (Icc l r ×ˢ Icc b t) =
      {z | (l ≤ z.1 ∧ z.1 ≤ r) ∧ (b ≤ z.2 ∧ z.2 ≤ t) ∧
        (z.1=l ∨ z.1=r ∨ z.2=b ∨ z.2=t)} := by
  rw [frontier,(isClosed_Icc.prod isClosed_Icc).closure_eq,interior_prod_eq,interior_Icc,interior_Icc]
  ext ⟨x,y⟩
  simp only [mem_diff,mem_prod,mem_Icc,mem_Ioo,mem_setOf_eq]
  grind

structure PlanarEdit (D U V P : Set (ℝ × ℝ)) where
  curve : ℝ → (ℝ × ℝ)
  chart : IsPLHomeomorphOn curve (Icc 0 1) P
  parent : IsPLBall 2 D
  children : ∀ b, IsPLBall 2 (half U V b)
  boundary : ∀ b, frontier (half U V b) = ((half U V b) ∩ frontier D) ∪ P
  proper : P ∩ frontier D = {curve 0,curve 1}

theorem rectangle_data {D U V P : Set (ℝ × ℝ)} (edit : RectangleEdit D U V P) :
    Nonempty (PlanarEdit D U V P) := by
  cases edit with
  | vertical l a r b t la ar bt =>
    let f (s : ℝ) := (a,AffineMap.lineMap (k:=ℝ) b t s)
    refine ⟨⟨f,(interval b t bt).trans (const_left b t a),
      isPLBall_two_prod (isPLBall_Icc (la.trans ar)) (isPLBall_Icc bt),?_,?_,?_⟩⟩
    · intro c
      cases c
      · exact isPLBall_two_prod (isPLBall_Icc la) (isPLBall_Icc bt)
      · exact isPLBall_two_prod (isPLBall_Icc ar) (isPLBall_Icc bt)
    · intro k
      cases k <;> ext ⟨x,y⟩ <;>
        simp only [half,rect_rim,mem_setOf_eq,mem_union,mem_inter_iff,mem_prod,mem_Icc,mem_singleton_iff] <;> grind
    · ext ⟨x,y⟩
      simp only [f,rect_rim,mem_setOf_eq,mem_inter_iff,mem_prod,mem_Icc,mem_insert_iff,mem_singleton_iff,
        AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,Prod.mk.injEq]
      grind
  | horizontal l r b a t lr ba atp =>
    let f (s : ℝ) := (AffineMap.lineMap (k:=ℝ) l r s,a)
    refine ⟨⟨f,(interval l r lr).trans (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const a),
      isPLBall_two_prod (isPLBall_Icc lr) (isPLBall_Icc (ba.trans atp)),?_,?_,?_⟩⟩
    · intro c
      cases c
      · exact isPLBall_two_prod (isPLBall_Icc lr) (isPLBall_Icc ba)
      · exact isPLBall_two_prod (isPLBall_Icc lr) (isPLBall_Icc atp)
    · intro k
      cases k <;> ext ⟨x,y⟩ <;>
        simp only [half,rect_rim,mem_setOf_eq,mem_union,mem_inter_iff,mem_prod,mem_Icc,mem_singleton_iff] <;> grind
    · ext ⟨x,y⟩
      simp only [f,rect_rim,mem_setOf_eq,mem_inter_iff,mem_prod,mem_Icc,mem_insert_iff,mem_singleton_iff,
        AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,Prod.mk.injEq]
      grind

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Physical editing of a current chart rectangle. The embedding and
old port memberships are the actual target-stage data. No child charts,
rim equations, seam correspondence or next patch are inputs. -/
theorem physical_edit {T : MeshPatch E} (c : T.C) {D U V P : Set (ℝ × ℝ)}
    (e : RectangleEdit D U V P) (q : (ℝ × ℝ) → E) (hq : IsPLHomeomorphOn q D (T.X.disk c))
    (ports : q '' (P ∩ frontier D) ⊆ T.ports) :
    ∃ M : Geometry T c, M.half false=q '' U ∧ M.half true=q '' V ∧ M.a '' Icc 0 1=q '' P := by
  obtain ⟨Y⟩ := rectangle_data e
  obtain ⟨cov,shared⟩ := e.exact_sets
  let H := half U V
  have inc (b : Bool) : H b ⊆ D := by rw [←cov]; cases b <;> first | exact subset_union_left | exact subset_union_right
  have ip : P ⊆ D := shared.symm.subset.trans (inter_subset_left.trans (inc false))
  have bd (C : Set (ℝ × ℝ)) (hC : IsPLBall 2 C) : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have rp : IsPolyhedron P := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn Y.chart).isPolyhedron
  obtain ⟨r,hr⟩ := Y.parent
  have hroot := hr.trans hq
  have rim : T.rim c=q '' frontier D := by
    rw [←planar_rim hr,←image_comp]
    exact (T.X.chart_pl c).image_stdSimplexBoundary_congr hroot
  choose f hf using Y.children
  let a := q ∘ Y.curve
  have im : a '' Icc 0 1=q '' P := by rw [←Y.chart.image_eq,image_comp]
  have ha : IsPLHomeomorphOn a (Icc 0 1) (a '' Icc 0 1) := im.symm ▸ Y.chart.trans (hq.restrict rp ip)
  have endpoints : {a 0,a 1} = q '' (P ∩ frontier D) := by rw [Y.proper,image_pair]; rfl
  let M : Geometry T c := {
    a := a, arc := ha, half := fun b => q '' H b, chart := fun b => q ∘ f b,
    charts := fun b => (hf b).trans (hq.restrict (Y.children b).isPolyhedron (inc b)),
    cover := by change q '' U ∪ q '' V = _; rw [←image_union,cov,hq.image_eq],
    both := by
      change q '' U ∩ q '' V = a '' Icc 0 1
      calc
        q '' U ∩ q '' V = q '' (U ∩ V) :=
          (hq.bijOn.injOn.image_inter
            (show U ⊆ D from inc false) (show V ⊆ D from inc true)).symm
        _ = q '' P := congrArg (fun S : Set (ℝ × ℝ) => q '' S) shared
        _ = a '' Icc 0 1 := im.symm,
    rim := by
      intro b
      rw [image_comp,planar_rim (hf b),Y.boundary,image_union,
        hq.bijOn.injOn.image_inter (inc b) (bd D Y.parent),←rim,im],
    proper := by rw [im,rim,←hq.bijOn.injOn.image_inter ip (bd D Y.parent),←endpoints],
    ends := ⟨ports (endpoints.subset (by simp)),ports (endpoints.subset (by simp))⟩ }
  exact ⟨M,rfl,rfl,im⟩

end RauzyN4.PlanarTargetRectangle
