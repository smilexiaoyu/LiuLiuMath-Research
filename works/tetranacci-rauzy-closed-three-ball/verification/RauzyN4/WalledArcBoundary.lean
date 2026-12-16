import RauzyN4.WalledSurfaceCobordism
import RauzyN4.RelativePathEpimorphism

/-!
A proper late arc and the two original wall fibers form one actual
simple PL boundary arc with its complete three-piece parameter fixed.
The early inclusion epimorphism then produces an endpoint-relative
homotopic continuous early path.  The interval gluing proof retains
the full restrictions of the paid PL union construction.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledArcBoundary

open WalledSurfaceCobordism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
local instance : DecidableEq E3 := Classical.decEq _

/-- The actual glued PL map agrees on both entire parameter intervals. -/
theorem exists_concat_with_parameters
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α I A) (hβ : IsPLHomeomorphOn β I B)
    (hβ0 : β 0 = α 1) (hAB : A ∩ B = {α 1}) :
    ∃ l : ℝ → E, IsPLHomeomorphOn l I (A ∪ B) ∧
      (∀ t ∈ I, l (t / 2) = α t) ∧
      ∀ t ∈ I, l ((t + 1) / 2) = β t := by
  have h₁ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * 0 + 0 = 0 by ring)
    (show (2 : ℝ) * (1 / 2) + 0 = 1 by ring)
  have h₂ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * (1 / 2) + -1 = 0 by ring)
    (show (2 : ℝ) * 1 + -1 = 1 by ring)
  have hf₁ := h₁.trans hα
  have hf₂ := h₂.trans hβ
  have hinter : Icc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2) 1 = {1 / 2} := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, _⟩
      exact le_antisymm h1 h2
    · rintro rfl
      norm_num
  obtain ⟨l, hl, hl₁, hl₂⟩ := exists_isPLHomeomorphOn_union isHPolytope_Icc.isPolyhedron
    isHPolytope_Icc.isPolyhedron hf₁ hf₂ (by
      rw [hinter]
      rintro x rfl
      simp only [Function.comp_apply]
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by ring,
        show (2 : ℝ) * (1 / 2) + -1 = 0 by ring, hβ0])
    (by
      rw [hinter, hAB]
      rintro y rfl
      exact ⟨1 / 2, rfl, by simp only [Function.comp_apply]; norm_num⟩)
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hl
  refine ⟨l, hl, ?_, ?_⟩
  · intro t ht
    rw [hl₁ (show t / 2 ∈ Icc (0 : ℝ) (1 / 2) from by
      constructor <;> linarith [ht.1, ht.2])]
    change α (2 * (t / 2) + 0) = α t
    congr 1
    ring
  · intro t ht
    rw [hl₂ (show (t + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 from by
      constructor <;> linarith [ht.1, ht.2])]
    change β (2 * ((t + 1) / 2) + -1) = β t
    congr 1
    ring

def wallFiber (D : WalledSurfaceCobordism.Data) (a : E3) : Set E3 :=
  (fun t : ℝ => D.wall (a, t)) '' I

private theorem const_pair_interval (a : E3) :
    IsPLHomeomorphOn (fun t : ℝ => (a, t)) I (({a} : Set E3) ×ˢ I) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.const ℝ ℝ a)
      isHPolytope_Icc).prod_mk
        isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact ⟨rfl, ht⟩
  · intro s _ t _ h
    exact congrArg Prod.snd h
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨t, ht, Prod.ext hx.symm rfl⟩

theorem wallFiber_parameter (D : WalledSurfaceCobordism.Data)
    {a : E3} (ha : a ∈ (boundaryComplex 2 D.early).space) :
    IsPLHomeomorphOn (fun t : ℝ => D.wall (a, t)) I (wallFiber D a) := by
  have hsub : ({a} : Set E3) ×ˢ I ⊆ (boundaryComplex 2 D.early).space ×ˢ I := by
    rintro p ⟨hp, ht⟩
    exact ⟨(show p.1 = a from hp).symm ▸ ha, ht⟩
  have h := (const_pair_interval a).trans (D.wall_product.restrict
    ((isHPolytope_singleton a).isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have he : D.wall '' (({a} : Set E3) ×ˢ I) = wallFiber D a := by
    rw [← (const_pair_interval a).image_eq, image_image]
    rfl
  exact he ▸ h

theorem wallFiber_subset (D : WalledSurfaceCobordism.Data)
    {a : E3} (ha : a ∈ (boundaryComplex 2 D.early).space) : wallFiber D a ⊆ D.walls := by
  rintro x ⟨t, ht, rfl⟩
  exact D.wall_product.bijOn.mapsTo ⟨ha, ht⟩

theorem wallFibers_disjoint (D : WalledSurfaceCobordism.Data)
    {a b : E3} (ha : a ∈ (boundaryComplex 2 D.early).space)
    (hb : b ∈ (boundaryComplex 2 D.early).space) (hab : a ≠ b) :
    Disjoint (wallFiber D a) (wallFiber D b) := by
  apply disjoint_left.mpr
  rintro x ⟨s, hs, hsx⟩ ⟨t, ht, htx⟩
  exact hab (congrArg Prod.fst
    (D.wall_product.bijOn.injOn ⟨ha, hs⟩ ⟨hb, ht⟩ (hsx.trans htx.symm)))

theorem wallFiber_inter_early (D : WalledSurfaceCobordism.Data)
    {a : E3} (ha : a ∈ (boundaryComplex 2 D.early).space) :
    wallFiber D a ∩ D.early.space = {a} := by
  apply Subset.antisymm
  · rintro x ⟨⟨t, ht, htx⟩, hxE⟩
    have hxW : x ∈ D.walls := wallFiber_subset D ha ⟨t, ht, htx⟩
    have hxB := D.wall_early.subset ⟨hxW, hxE⟩
    have h := D.wall_product.bijOn.injOn ⟨ha, ht⟩ ⟨hxB, by norm_num⟩
      (htx.trans (D.wall_zero x hxB).symm)
    exact (congrArg Prod.fst h).symm
  · intro x hx
    have hxa : x = a := hx
    subst x
    exact ⟨⟨0, by norm_num, D.wall_zero a ha⟩, boundaryComplex_space_subset 2 D.early ha⟩

private theorem wallFiber_inter_arc
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {x y a b : E3}
    (hAL : A ⊆ D.late.space)
    (hAbd : A ∩ (boundaryComplex 2 D.late).space = {x, y})
    (ha : a ∈ (boundaryComplex 2 D.early).space)
    (hb : b ∈ (boundaryComplex 2 D.early).space) (hab : a ≠ b)
    (hax : D.wall (a, 1) = x) (hby : D.wall (b, 1) = y) :
    wallFiber D a ∩ A = {x} := by
  apply Subset.antisymm
  · rintro z ⟨hzF, hzA⟩
    have hzB := D.wall_late.subset ⟨wallFiber_subset D ha hzF, hAL hzA⟩
    rcases hAbd.subset ⟨hzA, hzB⟩ with hzx | hzy
    · exact hzx
    · exfalso
      apply disjoint_left.mp (wallFibers_disjoint D ha hb hab) hzF
      exact ⟨1, by norm_num, hby.trans hzy.symm⟩
  · rintro z rfl
    exact ⟨⟨1, by norm_num, hax⟩, (hAbd.symm.subset (Or.inl rfl)).1⟩

/-- The map and path are both literal; the recorded path evaluates to
that same three-piece PL parameter at every interval point. -/
structure Data (D : WalledSurfaceCobordism.Data) (A : Set E3) (γ : ℝ → E3) where
  a : E3
  b : E3
  a_boundary : a ∈ (boundaryComplex 2 D.early).space
  b_boundary : b ∈ (boundaryComplex 2 D.early).space
  distinct : a ≠ b
  a_top : D.wall (a, 1) = γ 0
  b_top : D.wall (b, 1) = γ 1
  parameter : ℝ → E3
  embedding : IsPLHomeomorphOn parameter I (parameter '' I)
  image : parameter '' I = (wallFiber D a ∪ A) ∪ wallFiber D b
  first_piece : ∀ t ∈ I, parameter (t / 4) = D.wall (a, t)
  middle_piece : ∀ t ∈ I, parameter ((t + 1) / 4) = γ t
  last_piece : ∀ t ∈ I, parameter ((t + 1) / 2) = D.wall (b, 1 - t)
  zero : parameter 0 = a
  one : parameter 1 = b
  boundary : parameter '' I ⊆ (boundaryComplex 3 D.carrier).space
  early_trace : parameter '' I ∩ D.early.space = {a, b}
  carrier_path : Path
    (⟨a, D.early_subset (boundaryComplex_space_subset 2 D.early a_boundary)⟩ : D.carrier.space)
    (⟨b, D.early_subset (boundaryComplex_space_subset 2 D.early b_boundary)⟩ : D.carrier.space)
  path_parameter : ∀ t : unitInterval, (carrier_path t).val = parameter t
  early_path : Path
    (⟨a, boundaryComplex_space_subset 2 D.early a_boundary⟩ : D.early.space)
    (⟨b, boundaryComplex_space_subset 2 D.early b_boundary⟩ : D.early.space)
  relative_homotopy : carrier_path.Homotopic
    (early_path.map (continuous_inclusion D.early_subset))

/-- The specified late proper arc produces an actual simple boundary
arc and an endpoint-relative early representative using the actual
wall and actual early fundamental-group epimorphism. -/
theorem exists_actual_boundary_arc
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (hγ : IsPLHomeomorphOn γ I A) (hAL : A ⊆ D.late.space)
    (hproper : A ∩ (boundaryComplex 2 D.late).space = {γ 0, γ 1}) :
    Nonempty (Data D A γ) := by
  have h0 : (0 : ℝ) ∈ I := by norm_num
  have h1 : (1 : ℝ) ∈ I := by norm_num
  have hγ₀ : γ 0 ∈ (boundaryComplex 2 D.late).space :=
    (hproper.symm.subset (Or.inl rfl)).2
  have hγ₁ : γ 1 ∈ (boundaryComplex 2 D.late).space :=
    (hproper.symm.subset (Or.inr rfl)).2
  obtain ⟨a, ha, hatop⟩ := D.top_wall_parameter.bijOn.surjOn hγ₀
  obtain ⟨b, hb, hbtop⟩ := D.top_wall_parameter.bijOn.surjOn hγ₁
  change D.wall (a, 1) = γ 0 at hatop
  change D.wall (b, 1) = γ 1 at hbtop
  have hab : a ≠ b := by
    intro he
    have hw : D.wall (a, 1) = D.wall (b, 1) :=
      congrArg (fun x => D.wall (x, 1)) he
    have hends : γ 0 = γ 1 := hatop.symm.trans (hw.trans hbtop)
    have h := hγ.bijOn.injOn h0 h1 hends
    norm_num at h
  have haPL := wallFiber_parameter D ha
  have hbPL := wallFiber_parameter D hb
  have hbRev := isPLHomeomorphOn_comp_one_sub hbPL
  have haA := wallFiber_inter_arc D hAL hproper ha hb hab hatop hbtop
  have hbA := wallFiber_inter_arc D hAL
    (hproper.trans (Set.pair_comm _ _)) hb ha hab.symm hbtop hatop
  have habDis := wallFibers_disjoint D ha hb hab
  obtain ⟨l, hl, hlfirst, hllast⟩ := exists_concat_with_parameters haPL hγ hatop.symm
    (by rw [hatop]; exact haA)
  have hlone : l 1 = γ 1 := by
    simpa only [show ((1 : ℝ) + 1) / 2 = 1 from by norm_num] using hllast 1 h1
  have hrevzero : D.wall (b, 1 - (0 : ℝ)) = l 1 := by
    rw [sub_zero, hbtop, hlone]
  have hmeet : (wallFiber D a ∪ A) ∩ wallFiber D b = {l 1} := by
    rw [union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp habDis,
      inter_comm A, hbA, empty_union, hlone]
  obtain ⟨β, hβ, hβfirst, hβlast⟩ := exists_concat_with_parameters hl hbRev hrevzero hmeet
  have hfirst (t : ℝ) (ht : t ∈ I) : β (t / 4) = D.wall (a, t) := by
    have ht' : t / 2 ∈ I := by constructor <;> linarith [ht.1, ht.2]
    calc
      β (t / 4) = β ((t / 2) / 2) := congrArg β (by ring)
      _ = l (t / 2) := hβfirst (t / 2) ht'
      _ = D.wall (a, t) := hlfirst t ht
  have hmiddle (t : ℝ) (ht : t ∈ I) : β ((t + 1) / 4) = γ t := by
    have ht' : (t + 1) / 2 ∈ I := by constructor <;> linarith [ht.1, ht.2]
    calc
      β ((t + 1) / 4) = β (((t + 1) / 2) / 2) := congrArg β (by ring)
      _ = l ((t + 1) / 2) := hβfirst ((t + 1) / 2) ht'
      _ = γ t := hllast t ht
  have hlast (t : ℝ) (ht : t ∈ I) : β ((t + 1) / 2) = D.wall (b, 1 - t) :=
    hβlast t ht
  have hβ0 : β 0 = a := by
    have h := hfirst 0 h0
    simpa only [zero_div, D.wall_zero a ha] using h
  have hβ1 : β 1 = b := by
    have h := hlast 1 h1
    simpa only [show ((1 : ℝ) + 1) / 2 = 1 from by norm_num, sub_self,
      D.wall_zero b hb] using h
  have hβBd : β '' I ⊆ (boundaryComplex 3 D.carrier).space := by
    rw [hβ.image_eq]
    refine union_subset (union_subset ?_ (hAL.trans D.late_boundary)) ?_
    · exact (wallFiber_subset D ha).trans (subset_union_right.trans D.boundary_cover.subset)
    · exact (wallFiber_subset D hb).trans (subset_union_right.trans D.boundary_cover.subset)
  have hAE : A ∩ D.early.space = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (D.disjoint_faces.symm.mono_left hAL)
  have hβE : β '' I ∩ D.early.space = {a, b} := by
    rw [hβ.image_eq, union_inter_distrib_right, union_inter_distrib_right,
      wallFiber_inter_early D ha, wallFiber_inter_early D hb, hAE,
      union_empty, singleton_union]
  let aE : D.early.space := ⟨a, boundaryComplex_space_subset 2 D.early ha⟩
  let bE : D.early.space := ⟨b, boundaryComplex_space_subset 2 D.early hb⟩
  let inc : C(D.early.space, D.carrier.space) := ContinuousMap.inclusion D.early_subset
  let p : Path (inc aE) (inc bE) := {
    toFun := fun t => ⟨β t, boundaryComplex_space_subset 3 D.carrier
      (hβBd ⟨t, t.property, rfl⟩)⟩
    continuous_toFun := hβ.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _
    source' := Subtype.ext hβ0
    target' := Subtype.ext hβ1 }
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : PathConnectedSpace D.early.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace D.early D.early_connected)
  obtain ⟨q, hpq⟩ := RelativePathEpimorphism.exists_path_homotopic_to_map inc aE bE
    (D.early_bijective aE).2 p
  exact ⟨{
    a := a
    b := b
    a_boundary := ha
    b_boundary := hb
    distinct := hab
    a_top := hatop
    b_top := hbtop
    parameter := β
    embedding := hβ.image_eq.symm ▸ hβ
    image := hβ.image_eq
    first_piece := hfirst
    middle_piece := hmiddle
    last_piece := hlast
    zero := hβ0
    one := hβ1
    boundary := hβBd
    early_trace := hβE
    carrier_path := p
    path_parameter := fun _ => rfl
    early_path := q
    relative_homotopy := hpq
  }⟩

end RauzyN4.WalledArcBoundary
