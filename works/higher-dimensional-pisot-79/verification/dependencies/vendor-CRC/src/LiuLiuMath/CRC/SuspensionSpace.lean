import LiuLiuMath.CRC.SuspensionH1

/-!
# Suspensions with arbitrary continuous positive real roof

The strip has its subspace topology from the product with the real line.
The only generating identifications glue the upper endpoint to the next base.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open unitInterval

structure Roof (X : Type*) [TopologicalSpace X] where
  height : X → ℝ
  cont : Continuous height
  pos : ∀ x, 0 < height x

variable {X : Type*} [TopologicalSpace X]

def oneRoof (X : Type*) [TopologicalSpace X] : Roof X :=
  ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one⟩

abbrev Strip (r : Roof X) := {p : X × ℝ // p.2 ∈ Set.Icc 0 (r.height p.1)}

def point (r : Roof X) (x : X) (t : I) : Strip r :=
  ⟨(x,t.val * r.height x),mul_nonneg t.property.1 (r.pos x).le,
    mul_le_of_le_one_left (r.pos x).le t.property.2⟩

def fraction {r : Roof X} (p : Strip r) : I :=
  ⟨p.val.2 / r.height p.val.1, div_nonneg p.property.1 (r.pos _).le,
    (div_le_one (r.pos _)).mpr p.property.2⟩

@[simp] theorem fraction_point (r : Roof X) (x : X) (t : I) :
    fraction (point r x t) = t :=
  Subtype.ext (mul_div_cancel_right₀ t.val (r.pos x).ne')

@[simp] theorem point_fraction {r : Roof X} (p : Strip r) :
    point r p.val.1 (fraction p) = p :=
  Subtype.ext (Prod.ext rfl (div_mul_cancel₀ p.val.2 (r.pos p.val.1).ne'))

lemma continuous_point (r : Roof X) :
    Continuous (fun p : X × I => point r p.1 p.2) :=
  (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul
    (r.cont.comp continuous_fst))).subtype_mk _

lemma continuous_fraction (r : Roof X) : Continuous (fraction (r := r)) :=
  ((continuous_snd.comp continuous_subtype_val).div
    (r.cont.comp (continuous_fst.comp continuous_subtype_val))
    (fun p => (r.pos p.val.1).ne')).subtype_mk _

inductive Seam (T : X → X) (r : Roof X) : Strip r → Strip r → Prop
  | glue (x : X) : Seam T r (point r x 1) (point r (T x) 0)

abbrev Space (T : X → X) (r : Roof X) := Quot (Seam T r)

variable (T : X → X) (r : Roof X)

def arc (x : X) (t : I) : Space T r := Quot.mk _ (point r x t)

theorem seam (x : X) : arc T r x 1 = arc T r (T x) 0 := Quot.sound (.glue x)

theorem continuous_arc : Continuous (fun p : X × I => arc T r p.1 p.2) :=
  continuous_quot_mk.comp (continuous_point r)

def descend {Y : Type*} [TopologicalSpace Y] (f : X × I → Y) (hc : Continuous f)
    (hs : ∀ x, f (x,1) = f (T x,0)) : C(Space T r, Y) := by
  let g : Strip r → Y := fun p => f (p.val.1, fraction p)
  have h : ∀ a b, Seam T r a b → g a = g b := by
    rintro _ _ ⟨x⟩
    change f (x, fraction (point r x 1)) = f (T x, fraction (point r (T x) 0))
    rw [fraction_point, fraction_point, hs]
  exact ⟨Quot.lift g h, continuous_quot_lift h (hc.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_fraction r)))⟩

@[simp] theorem descend_arc {Y : Type*} [TopologicalSpace Y] (f : X × I → Y) (hc : Continuous f)
    (hs : ∀ x, f (x,1) = f (T x,0)) (x : X) (t : I) :
    descend T r f hc hs (arc T r x t) = f (x,t) := by
  change f (x, fraction (point r x t)) = _
  rw [fraction_point]

theorem arc_surjective (p : Space T r) : ∃ x t, arc T r x t = p := by
  induction p using Quot.inductionOn with
  | _ p =>
    refine ⟨p.val.1, fraction p, ?_⟩
    unfold arc
    rw [point_fraction]

def rescale (s : Roof X) : C(Space T r, Space T s) :=
  descend T r _ (continuous_arc T s) (seam T s)

@[simp] lemma rescale_arc (s : Roof X) (x : X) (t : I) :
    rescale T r s (arc T r x t) = arc T s x t := descend_arc .. 

/-- Fibrewise change of speed, including the unit roof as a special case. -/
def roofHomeomorph (s : Roof X) : Space T r ≃ₜ Space T s where
  toFun := rescale T r s
  invFun := rescale T s r
  left_inv p := by
    obtain ⟨x,t,rfl⟩ := arc_surjective T r p
    rw [rescale_arc, rescale_arc]
  right_inv p := by
    obtain ⟨x,t,rfl⟩ := arc_surjective T s p
    rw [rescale_arc, rescale_arc]
  continuous_toFun := (rescale T r s).continuous
  continuous_invFun := (rescale T s r).continuous

end LiuLiuMath.CRC.Suspension
