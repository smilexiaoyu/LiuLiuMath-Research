import RauzyN4.BingPhysicalTransversePair
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingShortAffineSlices

open BingRadialSuccessor (E)
open BingTransversePrismPair (Space level mark)
open BingTransverseFiberBudget (fiber bufferedBox)
open BingPhysicalTransversePair (Sections boxCell)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Base := ℝ × ℝ
abbrev Height := Base →ᵃ[ℝ] ℝ

/-- Solving a transverse affine plane for its vertical coordinate makes the
height an affine function on the *entire* horizontal coordinate plane. -/
def graphHeight (F : Space →ᵃ[ℝ] ℝ) : Height :=
  (-(F.linear (0,1))⁻¹) • (F.comp ((AffineMap.id ℝ Base).prod (AffineMap.const ℝ Base (0 : ℝ))))

theorem plane_iff_graphHeight (F : Space →ᵃ[ℝ] ℝ) (transverse : F.linear (0,1) ≠ 0)
    (p : Space) : F p = 0 ↔ p.2 = graphHeight F p.1 := by
  rcases p with ⟨u,z⟩
  have step : F (u,z) = z * F.linear (0,1) + F (u,0) := by
    have he : z • ((0,1) : Space) +ᵥ ((u,0) : Space) = (u,z) := by
      ext <;> simp [vadd_eq_add]
    rw [← he,F.map_vadd,map_smul]
    rfl
  rw [step]
  change z * F.linear (0,1) + F (u,0) = 0 ↔ z = -(F.linear (0,1))⁻¹ * F (u,0)
  constructor <;> intro h
  · field_simp [transverse]
    linarith
  · rw [h]
    field_simp [transverse]
    ring

/-- Both branches are affine in all three coordinates. -/
def up (a b z : ℝ) : ℝ := max (a + (1/2 : ℝ)*(z-1)) (b + 2*(z-2))

def down (a b w : ℝ) : ℝ := min (1 + 2*(w-a)) (2 + (1/2 : ℝ)*(w-b))

theorem down_up (a b z : ℝ) : down a b (up a b z) = z := by
  simp only [up, down, max_def, min_def]
  split_ifs <;> linarith

theorem up_down (a b w : ℝ) : up a b (down a b w) = w := by
  simp only [up, down, max_def, min_def]
  split_ifs <;> linarith

private def baseCoord : Space →ᵃ[ℝ] Base := (LinearMap.fst ℝ Base ℝ).toAffineMap
private def heightCoord : Space →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ Base ℝ).toAffineMap

private theorem forward_pl (a b : Height) :
    IsPiecewiseAffineOn (fun p : Space => (p.1, up (a p.1) (b p.1) p.2)) univ := by
  let A := a.comp baseCoord + (1/2 : ℝ) • (heightCoord - AffineMap.const ℝ Space (1 : ℝ))
  let B := b.comp baseCoord + (2 : ℝ) • (heightCoord - AffineMap.const ℝ Space (2 : ℝ))
  exact (isPiecewiseAffineOn_of_affine baseCoord isOpen_univ).prod_mk
    ((isPiecewiseAffineOn_of_affine A isOpen_univ).max (isPiecewiseAffineOn_of_affine B isOpen_univ))

private theorem inverse_pl (a b : Height) :
    IsPiecewiseAffineOn (fun p : Space => (p.1, down (a p.1) (b p.1) p.2)) univ := by
  let A := AffineMap.const ℝ Space (1 : ℝ) + (2 : ℝ) • (heightCoord - a.comp baseCoord)
  let B := AffineMap.const ℝ Space (2 : ℝ) + (1/2 : ℝ) • (heightCoord - b.comp baseCoord)
  exact (isPiecewiseAffineOn_of_affine baseCoord isOpen_univ).prod_mk
    ((isPiecewiseAffineOn_of_affine A isOpen_univ).min (isPiecewiseAffineOn_of_affine B isOpen_univ))

/-- The chart keeps the whole transverse coordinate, also on the common vertical face. -/
def straighten (a b : Height) : Space ≃ₜ Space where
  toFun p := (p.1, up (a p.1) (b p.1) p.2)
  invFun p := (p.1, down (a p.1) (b p.1) p.2)
  left_inv _ := Prod.ext rfl (down_up _ _ _)
  right_inv _ := Prod.ext rfl (up_down _ _ _)
  continuous_toFun := continuousOn_univ.mp (forward_pl a b).continuousOn
  continuous_invFun := continuousOn_univ.mp (inverse_pl a b).continuousOn

theorem straighten_pl (a b : Height) : IsPLHomeomorphOn (straighten a b) univ univ := by
  let e := straighten a b
  refine ⟨bijOn_univ.mpr e.bijective,forward_pl a b,(inverse_pl a b).congr fun y _ => ?_⟩
  change Function.invFunOn e univ y = e.symm y
  apply e.injective
  rw [e.apply_symm_apply,Function.invFunOn_eq (show ∃ x ∈ (univ : Set Space), e x = y from
    ⟨e.symm y,mem_univ _,e.apply_symm_apply y⟩)]

def commonBase (a b : Height) : Set Base := {u | a u + 1/2 < b u ∧ b u < a u + 2}

theorem commonBase_open (a b : Height) : IsOpen (commonBase a b) :=
  (isOpen_lt (a.continuous_of_finiteDimensional.add continuous_const)
    b.continuous_of_finiteDimensional).inter
      (isOpen_lt b.continuous_of_finiteDimensional (a.continuous_of_finiteDimensional.add continuous_const))

theorem straighten_one (a b : Height) {u : Base} (hu : u ∈ commonBase a b) :
    straighten a b (u,1) = (u,a u) := by
  have hb := hu.2
  refine Prod.ext (by rfl) ?_
  change max (a u + (1/2 : ℝ)*(1-1)) (b u + 2*(1-2)) = a u
  rw [max_eq_left (by linarith)]
  ring

theorem straighten_two (a b : Height) {u : Base} (hu : u ∈ commonBase a b) :
    straighten a b (u,2) = (u,b u) := by
  have ha := hu.1
  refine Prod.ext (by rfl) ?_
  change max (a u + (1/2 : ℝ)*(2-1)) (b u + 2*(2-2)) = b u
  rw [max_eq_right (by linarith)]
  ring

theorem base_zero {a b : Height} (ha : a 0 = 1) (hb : b 0 = 2) : (0 : Base) ∈ commonBase a b := by
  change a 0 + 1/2 < b 0 ∧ b 0 < a 0 + 2
  rw [ha,hb]
  norm_num

private theorem up_mono (a b : ℝ) : Monotone (up a b) := by
  intro s t h
  exact max_le_max (by linarith) (by linarith)

/-- The centerline is reparametrized strictly monotonically and its image is the same segment. -/
theorem image_fiber {a b : Height} (ha : a 0 = 1) (hb : b 0 = 2) :
    straighten a b '' fiber 1 2 = fiber 1 2 := by
  have low : up (a 0) (b 0) 1 = 1 := by rw [ha,hb]; norm_num [up]
  have high : up (a 0) (b 0) 2 = 2 := by rw [ha,hb]; norm_num [up]
  have hc : Continuous (up (a 0) (b 0)) := by unfold up; fun_prop
  have rangeEq := hc.continuousOn.image_Icc_of_monotoneOn (show (1 : ℝ) ≤ 2 by norm_num)
    ((up_mono (a 0) (b 0)).monotoneOn _)
  rw [low,high] at rangeEq
  ext p
  constructor
  · rintro ⟨⟨u,z⟩,⟨hu,hz⟩,rfl⟩
    obtain rfl : u = 0 := hu
    exact ⟨rfl,rangeEq.subset ⟨z,hz,rfl⟩⟩
  · rcases p with ⟨u,w⟩
    rintro ⟨hu,hw⟩
    obtain rfl : u = 0 := hu
    obtain ⟨z,hz,he⟩ := rangeEq.superset hw
    exact ⟨(0,z),⟨rfl,hz⟩,Prod.ext rfl he⟩

/-- A closed surface that has exactly one point on the segment and a graph germ there
agrees everywhere near the segment with that graph, after normalization. -/
private theorem flat_germ_along_axis (G : Space ≃ₜ E) {S : Set E} (closed : IsClosed S)
    (s : ℝ) (unique : ∀ p ∈ fiber 1 2, G p ∈ S → p = mark s)
    {O : Set Space} (ho : IsOpen O) (hm : mark s ∈ O)
    (flat : ∀ p ∈ O, G p ∈ S ↔ p ∈ level s) :
    ∃ V : Set Space, IsOpen V ∧ fiber 1 2 ⊆ V ∧ ∀ p ∈ V, G p ∈ S ↔ p ∈ level s := by
  let D := (G ⁻¹' S)ᶜ ∩ (level s)ᶜ
  have hl : IsClosed (level s) := isClosed_eq continuous_snd continuous_const
  refine ⟨O ∪ D,ho.union (((closed.preimage G.continuous).isOpen_compl).inter hl.isOpen_compl),?_,?_⟩
  · intro p hp
    by_cases he : p = mark s
    · exact Or.inl (he.symm ▸ hm)
    · apply Or.inr
      exact ⟨fun h => he (unique p hp h),fun h => he (Prod.ext (show p.1 = 0 from hp.1) h)⟩
  · intro p hp
    rcases hp with h | h
    · exact flat p h
    · exact iff_of_false h.1 h.2

/-- A complete affine graph over the closed rectangle on the given side of the seam. -/
def graphDisk (Q : Space ≃ₜ E) (a : Height) (i : Bool) (r : ℝ) : Set E :=
  (fun u => Q (u,a u)) '' BingTransversePrismPair.base i r

private theorem half_graph_eq (Q : Space ≃ₜ E) (e : Space ≃ₜ Space)
    {S : Set E} (a : Height) (i : Bool) {r s : ℝ}
    (hs : s ∈ Icc (1-r) (2+r))
    (lift : ∀ u ∈ BingTransversePrismPair.base i r, e (u,s) = (u,a u))
    (loc : ∀ p ∈ BingTransversePrismPair.cell i r (1-r) (2+r), Q (e p) ∈ S ↔ p.2 = s) :
    S ∩ boxCell (e.trans Q) i r = graphDisk Q a i r := by
  ext x
  constructor
  · rintro ⟨hx,⟨p,hp,rfl⟩⟩
    have hz := (loc p hp).mp hx
    refine ⟨p.1,hp.1,?_⟩
    exact congrArg Q ((lift _ hp.1).symm.trans (congrArg e (Prod.ext rfl hz.symm)))
  · rintro ⟨u,hu,rfl⟩
    have hc : (u,s) ∈ BingTransversePrismPair.cell i r (1-r) (2+r) := ⟨hu,hs⟩
    have hg : Q (e (u,s)) = Q (u,a u) := congrArg Q (lift _ hu)
    refine ⟨?_,⟨(u,s),hc,hg⟩⟩
    change Q (u,a u) ∈ S
    rw [← hg]
    exact (loc _ hc).mpr rfl

/-- Two graph germs at isolated hits of the actual physical segment give a uniform
positive width. Every narrower pair of closed cells is contained in the prescribed
physical neighborhood and has the original proper caps, face maps and inverse. -/
theorem sections_of_segment_graph_germs_exact
    (Q : Space ≃ₜ E) (hQ : IsPLHomeomorphOn Q univ univ)
    (a b : Height) (ha : a 0 = 1) (hb : b 0 = 2)
    {S T U : Set E} (hS : IsClosed S) (hT : IsClosed T)
    (oldHit : ∀ p ∈ fiber 1 2, Q p ∈ S → p = mark 1)
    (newHit : ∀ p ∈ fiber 1 2, Q p ∈ T → p = mark 2)
    {O P : Set Space} (hO : IsOpen O) (hP : IsOpen P)
    (oldMark : mark 1 ∈ O) (newMark : mark 2 ∈ P)
    (oldGraph : ∀ p ∈ O, Q p ∈ S ↔ p.2 = a p.1)
    (newGraph : ∀ p ∈ P, Q p ∈ T ↔ p.2 = b p.1)
    (openU : IsOpen U) (inside : Q '' fiber 1 2 ⊆ U) :
    let G := (straighten a b).trans Q
    G '' fiber 1 2 = Q '' fiber 1 2 ∧
      G (mark 1) = Q (mark 1) ∧ G (mark 2) = Q (mark 2) ∧
      (∃ V : Set Space, IsOpen V ∧ fiber 1 2 ⊆ V ∧
        ∀ p ∈ V, (G p ∈ S ↔ p ∈ level 1) ∧ (G p ∈ T ↔ p ∈ level 2)) ∧
      ∃ w > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) w,
        (∀ i, boxCell G i r ⊆ U) ∧
        (∀ i, S ∩ boxCell G i r = graphDisk Q a i r ∧ T ∩ boxCell G i r = graphDisk Q b i r) ∧
        ∃ f g : E → E, Sections S T (Q (mark 1)) (Q (mark 2)) (fun i => boxCell G i r) f g := by
  let e := straighten a b
  let G := e.trans Q
  have ez₁ : e (mark 1) = mark 1 := (straighten_one a b (base_zero ha hb)).trans (Prod.ext rfl ha)
  have ez₂ : e (mark 2) = mark 2 := (straighten_two a b (base_zero ha hb)).trans (Prod.ext rfl hb)
  have axis : e '' fiber 1 2 = fiber 1 2 := image_fiber ha hb
  have axisQ : G '' fiber 1 2 = Q '' fiber 1 2 := by
    change (Q ∘ e) '' _ = _
    rw [Set.image_comp,axis]
  refine ⟨axisQ,congrArg Q ez₁,congrArg Q ez₂,?_⟩
  have baseOpen : IsOpen ((Prod.fst : Space → Base) ⁻¹' commonBase a b) :=
    (commonBase_open a b).preimage continuous_fst
  obtain ⟨V,hV,axisV,old⟩ := flat_germ_along_axis G hS 1
    (fun p hp hs => e.injective ((oldHit _ (axis.subset (mem_image_of_mem e hp)) hs).trans ez₁.symm))
    ((hO.preimage e.continuous).inter baseOpen)
    (show mark 1 ∈ (e ⁻¹' O) ∩ (Prod.fst ⁻¹' commonBase a b) from
      ⟨show e (mark 1) ∈ O from ez₁.symm ▸ oldMark,base_zero ha hb⟩)
    (by
      intro p hp
      rw [show G p = Q (e p) from rfl,oldGraph _ hp.1]
      have eq := straighten_one a b hp.2
      change (e p).2 = a p.1 ↔ p.2 = 1
      exact ⟨fun h => congrArg Prod.snd (show p = (p.1,1) from e.injective
          ((show e p = (p.1,a p.1) from Prod.ext (by rfl) h).trans eq.symm)),
        fun h => congrArg Prod.snd ((congrArg e (show p = (p.1,1) from Prod.ext rfl h)).trans eq)⟩)
  obtain ⟨V',hV',axisV',new⟩ := flat_germ_along_axis G hT 2
    (fun p hp ht => e.injective ((newHit _ (axis.subset (mem_image_of_mem e hp)) ht).trans ez₂.symm))
    ((hP.preimage e.continuous).inter baseOpen)
    (show mark 2 ∈ (e ⁻¹' P) ∩ (Prod.fst ⁻¹' commonBase a b) from
      ⟨show e (mark 2) ∈ P from ez₂.symm ▸ newMark,base_zero ha hb⟩)
    (by
      intro p hp
      rw [show G p = Q (e p) from rfl,newGraph _ hp.1]
      have eq := straighten_two a b hp.2
      change (e p).2 = b p.1 ↔ p.2 = 2
      exact ⟨fun h => congrArg Prod.snd (show p = (p.1,2) from e.injective
          ((show e p = (p.1,b p.1) from Prod.ext (by rfl) h).trans eq.symm)),
        fun h => congrArg Prod.snd ((congrArg e (show p = (p.1,2) from Prod.ext rfl h)).trans eq)⟩)
  refine ⟨⟨V ∩ V',hV.inter hV',fun p hp => ⟨axisV hp,axisV' hp⟩,
    fun p hp => ⟨old p hp.1,new p hp.2⟩⟩,?_⟩
  let A := V ∩ V' ∩ (G ⁻¹' U) ∩ ((Prod.fst : Space → Base) ⁻¹' commonBase a b)
  have axisA : fiber 1 2 ⊆ A := fun p hp =>
    ⟨⟨⟨axisV hp,axisV' hp⟩,inside (axisQ.subset (mem_image_of_mem G hp))⟩,
      by change p.1 ∈ commonBase a b; rw [show p.1 = 0 from hp.1]; exact base_zero ha hb⟩
  obtain ⟨w,hw,hA⟩ := (BingTransverseFiberBudget.fiber_compact 1 2).exists_thickening_subset_open
    (((hV.inter hV').inter (openU.preimage G.continuous)).inter baseOpen) axisA
  refine ⟨w,hw,?_⟩
  intro r hr
  have boxIn : bufferedBox r 1 2 ⊆ A :=
    (BingTransverseFiberBudget.buffered_box_subset_fiber_thickening (by norm_num : (1 : ℝ) ≤ 2)
      hr.1.le hr.2).trans hA
  refine ⟨?_,?_,?_⟩
  · rintro i _ ⟨p,hp,rfl⟩
    exact (boxIn (BingPhysicalTransversePair.cell_in_box i hr.1.le hp)).1.2
  · intro i
    have rect (p) (hp : p ∈ BingTransversePrismPair.cell i r (1-r) (2+r)) : p ∈ A :=
      boxIn (BingPhysicalTransversePair.cell_in_box i hr.1.le hp)
    have h₁ : (1 : ℝ) ∈ Icc (1-r) (2+r) := ⟨by linarith [hr.1],by linarith [hr.1]⟩
    have h₂ : (2 : ℝ) ∈ Icc (1-r) (2+r) := ⟨by linarith [hr.1],by linarith [hr.1]⟩
    exact ⟨half_graph_eq Q e a i h₁
      (fun u hu => straighten_one _ _ (rect (u,1) ⟨hu,h₁⟩).2)
      (fun p hp => old p (rect p hp).1.1.1), half_graph_eq Q e b i h₂
      (fun u hu => straighten_two _ _ (rect (u,2) ⟨hu,h₂⟩).2)
      (fun p hp => new p (rect p hp).1.1.2)⟩
  · have sections := BingPhysicalTransversePair.transport_sections G ((straighten_pl a b).trans hQ)
        hr.1 (fun p hp => old p (boxIn hp).1.1.1) (fun p hp => new p (boxIn hp).1.1.2)
    have m₁ : G (mark 1) = Q (mark 1) := congrArg Q ez₁
    have m₂ : G (mark 2) = Q (mark 2) := congrArg Q ez₂
    rwa [m₁,m₂] at sections

/-- The original Sections interface for the same chart and all the same widths. -/
theorem sections_of_segment_graph_germs
    (Q : Space ≃ₜ E) (hQ : IsPLHomeomorphOn Q univ univ)
    (a b : Height) (ha : a 0 = 1) (hb : b 0 = 2)
    {S T U : Set E} (hS : IsClosed S) (hT : IsClosed T)
    (oldHit : ∀ p ∈ fiber 1 2, Q p ∈ S → p = mark 1)
    (newHit : ∀ p ∈ fiber 1 2, Q p ∈ T → p = mark 2)
    {O P : Set Space} (hO : IsOpen O) (hP : IsOpen P)
    (oldMark : mark 1 ∈ O) (newMark : mark 2 ∈ P)
    (oldGraph : ∀ p ∈ O, Q p ∈ S ↔ p.2 = a p.1)
    (newGraph : ∀ p ∈ P, Q p ∈ T ↔ p.2 = b p.1)
    (openU : IsOpen U) (inside : Q '' fiber 1 2 ⊆ U) :
    let G := (straighten a b).trans Q
    G '' fiber 1 2 = Q '' fiber 1 2 ∧
      ∃ w > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) w,
        (∀ i, boxCell G i r ⊆ U) ∧
        ∃ f g : E → E, Sections S T (Q (mark 1)) (Q (mark 2)) (fun i => boxCell G i r) f g := by
  obtain ⟨axis,_,_,_,w,hw,width⟩ := sections_of_segment_graph_germs_exact Q hQ a b ha hb hS hT
    oldHit newHit hO hP oldMark newMark oldGraph newGraph openU inside
  exact ⟨axis,w,hw,fun r hr => ⟨(width r hr).1,(width r hr).2.2⟩⟩

theorem affine_chart_pl (Q : Space ≃ᵃ[ℝ] E) :
    IsPLHomeomorphOn (AffineEquiv.toContinuousAffineEquiv Q).toHomeomorph univ univ := by
  refine ⟨bijOn_univ.mpr Q.bijective,isPiecewiseAffineOn_of_affine Q.toAffineMap isOpen_univ,
    (isPiecewiseAffineOn_of_affine Q.symm.toAffineMap isOpen_univ).congr fun y _ => ?_⟩
  apply Q.injective
  change Q (Function.invFunOn Q univ y) = Q (Q.symm y)
  rw [Q.apply_symm_apply,Function.invFunOn_eq (show ∃ x ∈ (univ : Set Space), Q x = y from
    ⟨Q.symm y,mem_univ _,Q.apply_symm_apply y⟩)]

theorem affine_axis (Q : Space ≃ᵃ[ℝ] E) :
    Q '' fiber 1 2 = segment ℝ (Q (mark 1)) (Q (mark 2)) := by
  let L : ℝ →ᵃ[ℝ] Space := (AffineMap.const ℝ ℝ (0 : Base)).prod (AffineMap.id ℝ ℝ)
  have eq : L '' segment ℝ 1 2 = fiber 1 2 := by
    rw [segment_eq_Icc (by norm_num : (1 : ℝ) ≤ 2)]
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨rfl,ht⟩
    · rintro ⟨hu,hz⟩
      exact ⟨p.2,hz,Prod.ext (show (0 : Base) = p.1 from (show p.1 = 0 from hu).symm) rfl⟩
  rw [← eq,← Set.image_comp]
  exact image_segment ℝ (Q.toAffineMap.comp L) 1 2

/-- An endpoint half-space normal whose vertical coefficient is positive supplies the
graph germ needed by the two-slice chart. -/
theorem graph_germ_of_normal (Q : Space ≃ᵃ[ℝ] E) {x y c : E} {s : ℝ}
    (hx : Q (mark 1) = x) (hy : Q (mark 2) = y) (hc : Q (mark s) = c)
    {S : Set E} (endPlane : ∃ r > (0 : ℝ), ∃ n : E, 0 < inner ℝ n (y-x) ∧
      S ∩ ball c r = {z | inner ℝ n (z-c) = 0} ∩ ball c r) :
    ∃ a : Height, a 0 = s ∧ ∃ O : Set Space, IsOpen O ∧ mark s ∈ O ∧
      ∀ p ∈ O, Q p ∈ S ↔ p.2 = a p.1 := by
  obtain ⟨r,hr,n,hn,eq⟩ := endPlane
  let F := (innerSL ℝ n).toLinearMap.toAffineMap.comp Q.toAffineMap -
    AffineMap.const ℝ Space (inner ℝ n c)
  have val (p : Space) : F p = inner ℝ n (Q p - c) := by
    change inner ℝ n (Q p) - inner ℝ n c = inner ℝ n (Q p - c)
    rw [inner_sub_right]
  have vector : (mark 2 -ᵥ mark 1 : Space) = ((0,1) : Space) := by
    ext <;> norm_num [mark,vsub_eq_sub]
  have slope : F.linear (0,1) = inner ℝ n (y-x) := by
    rw [← vector,F.linearMap_vsub,vsub_eq_sub,val,val,hx,hy]
    simp only [inner_sub_right]
    ring
  have htr : F.linear (0,1) ≠ 0 := slope.trans_ne (ne_of_gt hn)
  have hit : F (mark s) = 0 := by rw [val,hc,sub_self,inner_zero_right]
  refine ⟨graphHeight F,((plane_iff_graphHeight F htr _).mp hit).symm,
    Q ⁻¹' ball c r,isOpen_ball.preimage Q.toAffineMap.continuous_of_finiteDimensional,
    show Q (mark s) ∈ ball c r from hc.symm ▸ mem_ball_self hr,?_⟩
  intro p hp
  rw [← plane_iff_graphHeight F htr p,val]
  exact ⟨fun h => (eq.subset ⟨h,hp⟩).1,fun h => (eq.superset ⟨h,hp⟩).1⟩

/-- Direct input from the two physical endpoint normals of a short straight crossing.
The outputs give the full intersections with both solids' frontiers in both cells. -/
theorem sections_of_short_transverse_segment
    (Q : Space ≃ᵃ[ℝ] E) {x y : E} (hx : Q (mark 1) = x) (hy : Q (mark 2) = y)
    {P R U : Set E} (hP : IsClosed P) (nested : P ⊆ interior R)
    (xP : x ∈ frontier P) (yR : y ∈ frontier R)
    (mid : openSegment ℝ x y ⊆ interior R \ P)
    (endP : ∃ r > (0 : ℝ), ∃ n : E, 0 < inner ℝ n (y-x) ∧
      frontier P ∩ ball x r = {z | inner ℝ n (z-x) = 0} ∩ ball x r)
    (endR : ∃ r > (0 : ℝ), ∃ n : E, 0 < inner ℝ n (y-x) ∧
      frontier R ∩ ball y r = {z | inner ℝ n (z-y) = 0} ∩ ball y r)
    (openU : IsOpen U) (inside : segment ℝ x y ⊆ U) :
    ∃ a b : Height,
      let q := (AffineEquiv.toContinuousAffineEquiv Q).toHomeomorph
      let G := (straighten a b).trans q
      G '' fiber 1 2 = segment ℝ x y ∧ G (mark 1) = x ∧ G (mark 2) = y ∧
        (∃ V : Set Space, IsOpen V ∧ fiber 1 2 ⊆ V ∧
          ∀ p ∈ V, (G p ∈ frontier P ↔ p ∈ level 1) ∧ (G p ∈ frontier R ↔ p ∈ level 2)) ∧
        ∃ w > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) w,
          (∀ i, boxCell G i r ⊆ U) ∧
          (∀ i, frontier P ∩ boxCell G i r = graphDisk q a i r ∧
            frontier R ∩ boxCell G i r = graphDisk q b i r) ∧
          ∃ f g : E → E, Sections (frontier P) (frontier R) x y (fun i => boxCell G i r) f g := by
  have ax := affine_axis Q
  rw [hx,hy] at ax
  have inSeg (v : Space) (hv : v ∈ fiber 1 2) : Q v ∈ segment ℝ x y :=
    ax.subset (mem_image_of_mem Q hv)
  have oldHit (v : Space) (hv : v ∈ fiber 1 2) (h : Q v ∈ frontier P) : v = mark 1 := by
    apply Q.injective
    rw [hx]
    by_contra hxv
    have yv : y ≠ Q v := fun eq => yR.2 (eq.symm ▸ nested (hP.frontier_subset h))
    exact (mid (mem_openSegment_of_ne_left_right (Ne.symm hxv) yv (inSeg v hv))).2
      (hP.frontier_subset h)
  have newHit (v : Space) (hv : v ∈ fiber 1 2) (h : Q v ∈ frontier R) : v = mark 2 := by
    apply Q.injective
    rw [hy]
    by_contra hyv
    have xv : x ≠ Q v := fun eq => h.2 (eq ▸ nested (hP.frontier_subset xP))
    exact h.2 ((mid (mem_openSegment_of_ne_left_right xv (Ne.symm hyv) (inSeg v hv))).1)
  obtain ⟨a,ha,O,hO,mO,oGraph⟩ := graph_germ_of_normal Q hx hy hx endP
  obtain ⟨b,hb,M,hM,mM,mGraph⟩ := graph_germ_of_normal Q hx hy hy endR
  let q := (AffineEquiv.toContinuousAffineEquiv Q).toHomeomorph
  obtain ⟨axis,low,high,flat,w,hw,width⟩ := sections_of_segment_graph_germs_exact q (affine_chart_pl Q)
    a b ha hb isClosed_frontier isClosed_frontier oldHit newHit hO hM mO mM oGraph mGraph
    openU (ax.subset.trans inside)
  refine ⟨a,b,axis.trans ax,low.trans hx,high.trans hy,flat,w,hw,?_⟩
  intro r hr
  obtain ⟨hu,disks,f,g,sections⟩ := width r hr
  exact ⟨hu,disks,f,g,(show q (mark 1) = x from hx) ▸ (show q (mark 2) = y from hy) ▸ sections⟩

end RauzyN4.BingShortAffineSlices
