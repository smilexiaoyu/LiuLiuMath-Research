import RauzyN4.WalledDiskBoundaryBicollar
import RauzyN4.PrescribedProperDiskCut

/-!
The marked spanning disk produces an actual centered prism whose four
boundary faces retain the original early arc, late arc and both old
wall fibers.  All normal and horizontal parameters are derived from
this single prism.  The standard square-to-disk map is the actual
inverse of the original disk parameter, not an additional coordinate.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism

namespace RauzyN4.WalledDiskPrism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local instance : DecidableEq E3 := Classical.decEq _

abbrev I : Set ℝ := Icc (0 : ℝ) 1
abbrev J : Set ℝ := Icc (-1 : ℝ) 1
abbrev Square : Set (ℝ × ℝ) := I ×ˢ I
abbrev Disk : Set (Fin 3 → ℝ) := stdSimplex ℝ (Fin 3)
abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
abbrev squareRim : Set (ℝ × ℝ) := I ×ˢ ({0, 1} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ I

theorem squareRim_eq_frontier : squareRim = frontier Square := by
  change _ = frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  rw [frontier_prod_eq, isClosed_Icc.closure_eq,
    frontier_Icc (zero_le_one : (0 : ℝ) ≤ 1)]

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ}

def squareParameter (Q : WalledArcDiskMarking.Data D B) : ℝ × ℝ → (Fin 3 → ℝ) :=
  Function.invFunOn Q.diskParameter Disk ∘ Q.parameter

theorem square_parameter (Q : WalledArcDiskMarking.Data D B) :
    IsPLHomeomorphOn (squareParameter Q) Square Disk := Q.embedding.trans Q.disk_embedding.symm

theorem parameter_square (Q : WalledArcDiskMarking.Data D B)
    {p : ℝ × ℝ} (hp : p ∈ Square) :
    Q.diskParameter (squareParameter Q p) = Q.parameter p :=
  Q.disk_embedding.bijOn.invOn_invFunOn.2 (Q.embedding.bijOn.mapsTo hp)

theorem square_boundary_iff (Q : WalledArcDiskMarking.Data D B)
    {p : ℝ × ℝ} (hp : p ∈ Square) :
    squareParameter Q p ∈ Circle ↔ p ∈ squareRim := by
  have hθ := square_parameter Q
  have hbd := MarkedDiskRectangle.image_boundary_eq_frontier hθ.symm
  rw [← squareRim_eq_frontier] at hbd
  constructor
  · intro hpc
    have hh := hbd.subset (mem_image_of_mem (Function.invFunOn (squareParameter Q) Square) hpc)
    rwa [hθ.bijOn.invOn_invFunOn.1 hp] at hh
  · intro hpr
    obtain ⟨z, hz, hzp⟩ := hbd.symm.subset hpr
    have hzD : z ∈ Disk := hz.1
    have he : squareParameter Q p = z :=
      (congrArg (squareParameter Q) hzp).symm.trans (hθ.bijOn.invOn_invFunOn.2 hzD)
    exact he.symm ▸ hz

structure Data (Q : WalledArcDiskMarking.Data D B) where
  bicollar : WalledDiskBoundaryBicollar.Data Q
  outer : ProperDiskCut.Data D.carrier Q.disk univ Q.diskParameter
  width : ℝ
  width_pos : 0 < width
  width_lt_one : width < 1
  boundary_parameter : ∀ x ∈ Circle, ∀ t ∈ J,
    outer.prismMap (x, t) = bicollar.map (Q.diskParameter x, width * t)

/-- The original disk and the internally constructed marked boundary
bicollar produce the actual finite prism and its complementary cut. -/
theorem exists_actual_prism
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (Q : WalledArcDiskMarking.Data D B)
    (hγ : IsPLHomeomorphOn γ I A) (hAL : A ⊆ D.late.space)
    (hproper : A ∩ (boundaryComplex 2 D.late).space = {γ 0, γ 1}) :
    Nonempty (Data Q) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  obtain ⟨P⟩ := WalledDiskBoundaryBicollar.exists_actual_bicollar D B Q hγ hAL hproper
  have hQproper : Q.disk ∩ (boundaryComplex 3 D.carrier).space = Q.diskParameter '' Circle :=
    Q.proper.trans Q.disk_boundary.symm
  obtain ⟨T, ε, hε, hε1, hw, -, -, -⟩ :=
    PrescribedProperDiskCut.exists_actual_cut_with_prescribed_wall
      D.carrier D.manifold (by simp [E3]) Q.disk_embedding Q.disk_subset hQproper
      isOpen_univ (subset_univ _) P.map P.product P.middle P.in_boundary
  exact ⟨⟨P, T, ε, hε, hε1, hw⟩⟩

namespace Data

variable {Q : WalledArcDiskMarking.Data D B} (P : Data Q)

def normalMap : (Fin 3 → ℝ) × ℝ → E3 :=
  fun p => P.outer.prismMap (p.1, 2 * p.2 - 1)

def transverse (t : ℝ) : ℝ := P.width * (2 * t - 1)

def earlyNormal : ℝ × ℝ → E3 := fun p => P.bicollar.early (p.1, P.transverse p.2)

def lateNormal : ℝ × ℝ → E3 := fun p => P.bicollar.strips.late (p.1, P.transverse p.2)

def earlyRegion : Set E3 := P.earlyNormal '' Square
def lateRegion : Set E3 := P.lateNormal '' Square

def end0 (t : ℝ) : E3 := P.bicollar.strips.end0 (P.transverse t)
def end1 (t : ℝ) : E3 := P.bicollar.strips.end1 (P.transverse t)

theorem normal_time : IsPLHomeomorphOn (fun t : ℝ => 2 * t - 1) I J := by
  have h := isPLHomeomorphOn_mul_add_Icc (m := (2 : ℝ)) (c := -1)
    (a := 0) (b := 1) (a' := -1) (b' := 1) (by norm_num) (by ring) (by ring)
  exact h.congr (fun t _ => by change 2 * t - 1 = 2 * t + -1; ring)

theorem transverse_product : IsPLHomeomorphOn P.transverse I (Icc (-P.width) P.width) := by
  have h := isPLHomeomorphOn_mul_add_Icc (m := 2 * P.width) (c := -P.width)
    (a := 0) (b := 1) (a' := -P.width) (b' := P.width)
    (by nlinarith [P.width_pos]) (by ring) (by ring)
  exact h.congr (fun t _ => by change P.width * (2 * t - 1) = 2 * P.width * t + -P.width; ring)

theorem transverse_mem {t : ℝ} (ht : t ∈ I) : P.transverse t ∈ J := by
  have h := P.transverse_product.bijOn.mapsTo ht
  constructor <;> linarith [h.1, h.2, P.width_lt_one]

theorem normal_product : IsPLHomeomorphOn P.normalMap (Disk ×ˢ I) P.outer.neighborhood.space :=
  ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id.prodMap normal_time).trans
    P.outer.prism_product

theorem normal_middle {x : Fin 3 → ℝ} (hx : x ∈ Disk) :
    P.normalMap (x, 1 / 2) = Q.diskParameter x := by
  change P.outer.prismMap (x, 2 * (1 / 2) - 1) = _
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by ring]
  exact P.outer.prism_middle x hx

theorem normal_subset : P.outer.neighborhood.space ⊆ D.carrier.space :=
  fun x hx => (P.outer.neighborhood_region hx).1

theorem normal_proper {p : (Fin 3 → ℝ) × ℝ} (hp : p ∈ Disk ×ˢ I) :
    P.normalMap p ∈ (boundaryComplex 3 D.carrier).space ↔ p.1 ∈ Circle := by
  have ht := normal_time.bijOn.mapsTo hp.2
  constructor
  · intro hb
    have hw := P.outer.boundary_trace.subset ⟨P.normal_product.bijOn.mapsTo hp, hb⟩
    obtain ⟨q, hq, hqe⟩ := P.outer.wall_eq.subset hw
    have hqP : q ∈ Disk ×ˢ J := ⟨hq.1.1, hq.2⟩
    change P.outer.prismMap q = P.outer.prismMap (p.1, 2 * p.2 - 1) at hqe
    have he : q = (p.1, 2 * p.2 - 1) :=
      P.outer.prism_product.bijOn.injOn hqP ⟨hp.1, ht⟩ hqe
    have hbase := congrArg (fun r : (Fin 3 → ℝ) × ℝ => r.1) he
    change q.1 = p.1 at hbase
    exact hbase ▸ hq.1
  · intro hc
    have hw : P.normalMap p ∈ P.outer.wall :=
      P.outer.wall_eq.symm.subset ⟨(p.1, 2 * p.2 - 1), ⟨hc, ht⟩, rfl⟩
    exact (P.outer.boundary_trace.symm.subset hw).2

private theorem restricted_strip {W : Set E3} {f : ℝ × ℝ → E3}
    (hf : IsPLHomeomorphOn f (I ×ˢ J) W) :
    IsPLHomeomorphOn (fun p : ℝ × ℝ => f (p.1, P.transverse p.2)) Square
      ((fun p : ℝ × ℝ => f (p.1, P.transverse p.2)) '' Square) := by
  have hsub : I ×ˢ Icc (-P.width) P.width ⊆ I ×ˢ J := by
    rintro p ⟨hp, ht⟩
    exact ⟨hp, ⟨by linarith [ht.1, P.width_lt_one], by linarith [ht.2, P.width_lt_one]⟩⟩
  have h := (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.prodMap P.transverse_product).trans
    (hf.restrict (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    h.isPiecewiseAffineOn h.bijOn.injOn.bijOn_image

theorem early_product : IsPLHomeomorphOn P.earlyNormal Square P.earlyRegion :=
  P.restricted_strip P.bicollar.early_product

theorem late_product : IsPLHomeomorphOn P.lateNormal Square P.lateRegion :=
  P.restricted_strip P.bicollar.strips.late_product

theorem early_subset : P.earlyRegion ⊆ D.early.space := by
  rintro x ⟨p, hp, rfl⟩
  exact P.bicollar.strips.early_subset
    (P.bicollar.early_product.bijOn.mapsTo ⟨hp.1, P.transverse_mem hp.2⟩)

theorem late_subset : P.lateRegion ⊆ D.late.space := by
  rintro x ⟨p, hp, rfl⟩
  exact P.bicollar.strips.late_subset
    (P.bicollar.strips.late_product.bijOn.mapsTo ⟨hp.1, P.transverse_mem hp.2⟩)

theorem early_proper {p : ℝ × ℝ} (hp : p ∈ Square) :
    P.earlyNormal p ∈ (boundaryComplex 2 D.early).space ↔ p.1 = 0 ∨ p.1 = 1 :=
  P.bicollar.early_proper (p.1, P.transverse p.2) ⟨hp.1, P.transverse_mem hp.2⟩

theorem late_proper {p : ℝ × ℝ} (hp : p ∈ Square) :
    P.lateNormal p ∈ (boundaryComplex 2 D.late).space ↔ p.1 = 0 ∨ p.1 = 1 :=
  P.bicollar.strips.late_proper (p.1, P.transverse p.2) ⟨hp.1, P.transverse_mem hp.2⟩

theorem early_middle {s : ℝ} (hs : s ∈ I) : P.earlyNormal (s, 1 / 2) = Q.earlyArc s := by
  change P.bicollar.early (s, P.width * (2 * (1 / 2) - 1)) = _
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, mul_zero]
  exact P.bicollar.early_center s hs

theorem late_middle {s : ℝ} (hs : s ∈ I) : P.lateNormal (s, 1 / 2) = γ s := by
  change P.bicollar.strips.late (s, P.width * (2 * (1 / 2) - 1)) = _
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, mul_zero]
  exact P.bicollar.strips.late_center s hs

theorem cube_early {s v : ℝ} (hs : s ∈ I) (hv : v ∈ I) :
    P.normalMap (squareParameter Q (s, 0), v) = P.earlyNormal (s, v) := by
  have hp : (s, (0 : ℝ)) ∈ Square := ⟨hs, by norm_num⟩
  have hc := (square_boundary_iff Q hp).mpr (Or.inl ⟨hs, Or.inl rfl⟩)
  change P.outer.prismMap (squareParameter Q (s, 0), 2 * v - 1) = _
  rw [P.boundary_parameter _ hc _ (normal_time.bijOn.mapsTo hv), parameter_square Q hp, Q.early s hs]
  exact P.bicollar.on_early s hs (P.transverse v) (P.transverse_mem hv)

theorem cube_late {s v : ℝ} (hs : s ∈ I) (hv : v ∈ I) :
    P.normalMap (squareParameter Q (s, 1), v) = P.lateNormal (s, v) := by
  have hp : (s, (1 : ℝ)) ∈ Square := ⟨hs, by norm_num⟩
  have hc := (square_boundary_iff Q hp).mpr (Or.inl ⟨hs, Or.inr rfl⟩)
  change P.outer.prismMap (squareParameter Q (s, 1), 2 * v - 1) = _
  rw [P.boundary_parameter _ hc _ (normal_time.bijOn.mapsTo hv), parameter_square Q hp, Q.late s hs]
  exact P.bicollar.on_late s hs (P.transverse v) (P.transverse_mem hv)

theorem cube_left {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) :
    P.normalMap (squareParameter Q (0, t), v) = D.wall (P.end0 v, t) := by
  have hp : ((0 : ℝ), t) ∈ Square := ⟨by norm_num, ht⟩
  have hc := (square_boundary_iff Q hp).mpr (Or.inr ⟨Or.inl rfl, ht⟩)
  change P.outer.prismMap (squareParameter Q (0, t), 2 * v - 1) = _
  rw [P.boundary_parameter _ hc _ (normal_time.bijOn.mapsTo hv), parameter_square Q hp, Q.left_wall t ht]
  exact P.bicollar.on_left t ht (P.transverse v) (P.transverse_mem hv)

theorem cube_right {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) :
    P.normalMap (squareParameter Q (1, t), v) = D.wall (P.end1 v, t) := by
  have hp : ((1 : ℝ), t) ∈ Square := ⟨by norm_num, ht⟩
  have hc := (square_boundary_iff Q hp).mpr (Or.inr ⟨Or.inr rfl, ht⟩)
  change P.outer.prismMap (squareParameter Q (1, t), 2 * v - 1) = _
  rw [P.boundary_parameter _ hc _ (normal_time.bijOn.mapsTo hv), parameter_square Q hp, Q.right_wall t ht]
  exact P.bicollar.on_right t ht (P.transverse v) (P.transverse_mem hv)

theorem end0_boundary {v : ℝ} (hv : v ∈ I) :
    P.end0 v ∈ (boundaryComplex 2 D.early).space :=
  P.bicollar.strips.end0_boundary (P.transverse_mem hv)

theorem end1_boundary {v : ℝ} (hv : v ∈ I) :
    P.end1 v ∈ (boundaryComplex 2 D.early).space :=
  P.bicollar.strips.end1_boundary (P.transverse_mem hv)

end Data

end RauzyN4.WalledDiskPrism
