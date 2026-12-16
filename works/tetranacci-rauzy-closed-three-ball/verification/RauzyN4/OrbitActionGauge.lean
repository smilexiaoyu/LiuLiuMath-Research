import RauzyN4.ActionOrbitData
import Mathlib.CategoryTheory.Action
import Mathlib.Tactic.Group

/-! The orbit presentation of an actual action groupoid.  A functor to a
group is uniquely specified by homomorphisms on the representative
stabilizers and freely assigned labels on the star transports. -/
noncomputable section
open CategoryTheory CategoryTheory.ActionCategory
open CategoryTheory.SingleObj
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

universe u

namespace RauzyN4.OrbitActionGauge

section Labels
variable {C : Type u} [Groupoid.{u} C] {Y : Type u} [Group Y]

def label (F : C ⥤ CategoryTheory.SingleObj Y) {a b : C} (p : a ⟶ b) : Y := F.map p

theorem label_id (F : C ⥤ CategoryTheory.SingleObj Y) (a : C) : label F (𝟙 a) = 1 :=
  F.map_id a

theorem label_comp (F : C ⥤ CategoryTheory.SingleObj Y)
    {a b c : C} (p : a ⟶ b) (q : b ⟶ c) :
    label F (p ≫ q) = label F q * label F p := F.map_comp p q

theorem label_inv (F : C ⥤ CategoryTheory.SingleObj Y)
    {a b : C} (p : a ⟶ b) : label F (inv p) = (label F p)⁻¹ :=
  (F.map_inv p).trans (inv_as_inv Y (F.map p))

theorem label_gauge (F : C ⥤ CategoryTheory.SingleObj Y)
    {r a b : C} (ta : r ⟶ a) (tb : r ⟶ b) (p : a ⟶ b) :
    label F p = label F tb * label F (ta ≫ p ≫ inv tb) * (label F ta)⁻¹ := by
  rw [label_comp, label_comp, label_inv]
  group

end Labels

variable {K X : Type u} [Group K] [MulAction K X] {x₀ : X}
variable (d : ActionOrbitData.System K X x₀)

abbrev obj (x : X) : ActionCategory K X := x

def transportHom (i : d.Index) (x : X) (hx : d.index x = i) :
    obj (K := K) (d.rep i) ⟶ obj (K := K) x :=
  ⟨d.transport x, by
    change d.transport x • d.rep i = x
    simpa only [hx] using d.transport_smul x⟩

theorem transportHom_rep (i : d.Index) :
    transportHom d i (d.rep i) (d.index_rep i) = 𝟙 (obj (K := K) (d.rep i)) :=
  Subtype.ext (d.transport_rep i)

def star (x : X) : obj (K := K) (d.rep (d.index x)) ⟶ obj (K := K) x := transportHom d (d.index x) x rfl

theorem index_eq {a b : ActionCategory K X} (p : a ⟶ b) :
    d.index b.back = d.index a.back := by
  have hp : p.val • a.back = b.back := p.property
  rw [← hp]
  exact d.index_smul p.val a.back

def loopAt (i : d.Index) {a b : ActionCategory K X} (p : a ⟶ b)
    (ha : d.index a.back = i) (hb : d.index b.back = i) : End (obj (K := K) (d.rep i)) :=
  transportHom d i a.back ha ≫ p ≫ inv (transportHom d i b.back hb)

theorem loopAt_id (i : d.Index) (a : ActionCategory K X) (ha : d.index a.back = i) :
    loopAt d i (𝟙 a) ha ha = 1 := by
  let t : obj (K := K) (d.rep i) ⟶ a := transportHom d i a.back ha
  change t ≫ 𝟙 a ≫ inv t = (1 : End (obj (K := K) (d.rep i)))
  rw [Category.id_comp, IsIso.hom_inv_id]
  rfl

theorem loopAt_comp (i : d.Index) {a b c : ActionCategory K X}
    (p : a ⟶ b) (q : b ⟶ c)
    (ha : d.index a.back = i) (hb : d.index b.back = i) (hc : d.index c.back = i) :
    loopAt d i (p ≫ q) ha hc = loopAt d i q hb hc * loopAt d i p ha hb := by
  change loopAt d i (p ≫ q) ha hc = loopAt d i p ha hb ≫ loopAt d i q hb hc
  simp only [loopAt, Category.assoc, IsIso.inv_hom_id_assoc]

section Values
variable {Y : Type u} [Group Y]
variable (v : ∀ i : d.Index, End (obj (K := K) (d.rep i)) →* Y) (w : X → Y)

def valueAt (i : d.Index) {a b : ActionCategory K X} (p : a ⟶ b)
    (ha : d.index a.back = i) (hb : d.index b.back = i) : Y :=
  w b.back * v i (loopAt d i p ha hb) * (w a.back)⁻¹

def value {a b : ActionCategory K X} (p : a ⟶ b) : Y :=
  valueAt d v w (d.index a.back) p rfl (index_eq d p)

theorem valueAt_eq (i : d.Index) {a b : ActionCategory K X} (p : a ⟶ b)
    (ha : d.index a.back = i) (hb : d.index b.back = i) :
    valueAt d v w i p ha hb = value d v w p := by
  subst i
  rfl

theorem valueAt_comp (i : d.Index) {a b c : ActionCategory K X}
    (p : a ⟶ b) (q : b ⟶ c)
    (ha : d.index a.back = i) (hb : d.index b.back = i) (hc : d.index c.back = i) :
    valueAt d v w i (p ≫ q) ha hc =
      valueAt d v w i q hb hc * valueAt d v w i p ha hb := by
  have hv : v i (loopAt d i (p ≫ q) ha hc) =
      v i (loopAt d i q hb hc) * v i (loopAt d i p ha hb) :=
    (congrArg (v i) (loopAt_comp d i p q ha hb hc)).trans ((v i).map_mul _ _)
  change w c.back * v i (loopAt d i (p ≫ q) ha hc) * (w a.back)⁻¹ =
    (w c.back * v i (loopAt d i q hb hc) * (w b.back)⁻¹) *
      (w b.back * v i (loopAt d i p ha hb) * (w a.back)⁻¹)
  calc
    _ = w c.back * (v i (loopAt d i q hb hc) * v i (loopAt d i p ha hb)) * (w a.back)⁻¹ :=
      congrArg (fun z : Y => w c.back * z * (w a.back)⁻¹) hv
    _ = _ := by group

def gauge : ActionCategory K X ⥤ CategoryTheory.SingleObj Y where
  obj _ := ()
  map p := value d v w p
  map_id a := by
    change value d v w (𝟙 a) = (1 : Y)
    simp only [value, valueAt, loopAt_id, map_one, mul_one, mul_inv_cancel]
  map_comp p q := by
    change value d v w (p ≫ q) = value d v w q * value d v w p
    have hb := index_eq d p
    have hc := (index_eq d q).trans hb
    calc
      _ = valueAt d v w _ (p ≫ q) rfl hc := (valueAt_eq d v w _ _ _ _).symm
      _ = valueAt d v w _ q hb hc * valueAt d v w _ p rfl hb :=
        valueAt_comp d v w _ p q rfl hb hc
      _ = _ := congrArg₂ (· * ·) (valueAt_eq d v w _ _ _ _) (valueAt_eq d v w _ _ _ _)

theorem label_gaugeAt (i : d.Index) {a b : ActionCategory K X} (p : a ⟶ b)
    (ha : d.index a.back = i) (hb : d.index b.back = i) :
    label (gauge d v w) p = valueAt d v w i p ha hb :=
  (valueAt_eq d v w i p ha hb).symm

theorem gauge_vertex (hw : ∀ i, w (d.rep i) = 1) (i : d.Index)
    (g : End (obj (K := K) (d.rep i))) : label (gauge d v w) g = v i g := by
  rw [label_gaugeAt d v w i g (d.index_rep i) (d.index_rep i)]
  have hl : loopAt d i g (d.index_rep i) (d.index_rep i) = g := by
    change transportHom d i (d.rep i) (d.index_rep i) ≫ g ≫
      inv (transportHom d i (d.rep i) (d.index_rep i)) = g
    simp only [transportHom_rep, IsIso.inv_id, Category.id_comp, Category.comp_id]
  change w (d.rep i) * v i (loopAt d i g (d.index_rep i) (d.index_rep i)) *
    (w (d.rep i))⁻¹ = v i g
  rw [hl, hw i, inv_one, one_mul, mul_one]

theorem gauge_star (hw : ∀ i, w (d.rep i) = 1) (x : X) :
    label (gauge d v w) (star d x) = w x := by
  rw [label_gaugeAt d v w (d.index x) (star d x) (d.index_rep (d.index x)) rfl]
  have hl : loopAt d (d.index x) (star d x) (d.index_rep (d.index x)) rfl = 1 := by
    change transportHom d (d.index x) (d.rep (d.index x)) (d.index_rep (d.index x)) ≫
      star d x ≫ inv (star d x) = (1 : End (obj (K := K) (d.rep (d.index x))))
    simp only [transportHom_rep, Category.id_comp, IsIso.hom_inv_id]
    rfl
  change w x * v (d.index x) (loopAt d (d.index x) (star d x)
    (d.index_rep (d.index x)) rfl) * (w (d.rep (d.index x)))⁻¹ = w x
  rw [hl, map_one, hw, inv_one, mul_one, mul_one]

/-- No other relations are imposed on the transport labels. -/
theorem gauge_unique (hw : ∀ i, w (d.rep i) = 1)
    (F : ActionCategory K X ⥤ CategoryTheory.SingleObj Y)
    (hv : ∀ i (g : End (obj (K := K) (d.rep i))), label F g = v i g)
    (he : ∀ x, label F (star d x) = w x) : F = gauge d v w := by
  have ht (i : d.Index) (x : X) (hx : d.index x = i) :
      label F (transportHom d i x hx) = w x := by
    subst i
    exact he x
  apply Functor.hext
  · intro a
    exact Unit.ext _ _
  · intro a b p
    apply heq_of_eq
    change label F p = label (gauge d v w) p
    rw [label_gaugeAt d v w (d.index a.back) p rfl (index_eq d p)]
    calc
      _ = label F (transportHom d _ b.back (index_eq d p)) *
          label F (loopAt d _ p rfl (index_eq d p)) *
          (label F (transportHom d _ a.back rfl))⁻¹ :=
        label_gauge F _ _ p
      _ = _ := by rw [ht, hv, ht]; rfl

end Values
end RauzyN4.OrbitActionGauge
