import RauzyN4.OriginalOrderedInterfaceHomologyControl
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Actual punctured-interface neighborhood deformation data. The homotopy is
defined on the WHOLE punctured member, fixes its entire punctured interface,
and ends in the interface on an open neighborhood. No deleted-member
acyclicity or Mayer--Vietoris conclusion is inferred. -/
noncomputable section
open Set Topology
open scoped unitInterval
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

section PunctureDeformation
variable {A : Type} [MetricSpace A] (q : A)
variable (r : C(A,A)) (H : (ContinuousMap.id A).Homotopy r)
variable (S : Set ({q}ᶜ : Set A)) (hS : IsClosed S)
variable (hfix : ∀ x ∈ S, ∀ t : I, H (t,x.val) = x.val)

def badParameters : Set (I × A) := H ⁻¹' {q}

lemma badParameters_closed : IsClosed (badParameters q r H) :=
  isClosed_singleton.preimage H.continuous

lemma badParameters_nonempty : (badParameters q r H).Nonempty := by
  refine ⟨(0,q),?_⟩
  exact H.map_zero_left q

def initialSafeTime : C(({q}ᶜ : Set A),ℝ) where
  toFun x := min 1 (Metric.infDist ((0 : I),x.val) (badParameters q r H) / 2)
  continuous_toFun := by fun_prop

lemma initialSafeTime_bounds (x : ({q}ᶜ : Set A)) :
    0 < initialSafeTime q r H x ∧ initialSafeTime q r H x ≤ 1 := by
  have hn : ((0 : I),x.val) ∉ badParameters q r H := by
    intro he
    exact x.property ((H.map_zero_left x.val).symm.trans he)
  have hp := (badParameters_closed q r H).notMem_iff_infDist_pos (x := ((0:I),x.val))
    (badParameters_nonempty q r H)
  have hd := hp.mp hn
  exact ⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩

lemma initialSafeTime_avoids (x : ({q}ᶜ : Set A)) (t : I)
    (ht : (t : ℝ) ≤ initialSafeTime q r H x) : H (t,x.val) ≠ q := by
  have hn : ((0 : I),x.val) ∉ badParameters q r H := by
    intro he
    exact x.property ((H.map_zero_left x.val).symm.trans he)
  have hd := ((badParameters_closed q r H).notMem_iff_infDist_pos
    (badParameters_nonempty q r H)).mp hn
  have hl : initialSafeTime q r H x ≤
      Metric.infDist ((0 : I),x.val) (badParameters q r H) / 2 := min_le_right _ _
  have hdist : dist ((0 : I),x.val) (t,x.val) = (t : ℝ) := by
    simp [dist_prod_same_right,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg t.property.1]
  have hlt : dist ((0 : I),x.val) (t,x.val) <
      Metric.infDist ((0 : I),x.val) (badParameters q r H) := by rw [hdist]; linarith
  exact fun he => (Metric.notMem_of_dist_lt_infDist hlt) he

def whollySafe : Set ({q}ᶜ : Set A) := {x | ∀ t : I, H (t,x.val) ≠ q}

lemma whollySafe_open : IsOpen (whollySafe q r H) := by
  have hc : IsClosed (H ⁻¹' {q}) := isClosed_singleton.preimage H.continuous
  have hp := isClosedMap_snd_of_compactSpace _ hc
  have he : whollySafe q r H = Subtype.val ⁻¹' (Prod.snd '' (H ⁻¹' {q}))ᶜ := by
    ext x
    simp [whollySafe,Set.mem_image,Prod.exists]
  rw [he]
  exact hp.isOpen_compl.preimage continuous_subtype_val

include hfix in
lemma subset_whollySafe : S ⊆ whollySafe q r H := by
  intro x hx t he
  exact x.property ((hfix x hx t).symm.trans he)

include hS hfix in
/-- A global punctured homotopy and an open interface neighborhood. Endpoint
membership is required only in that neighborhood, not on the whole puncture. -/
theorem punctured_interface_deformation
    (hrange : ∀ x ∈ whollySafe q r H, r x.val ∈ Subtype.val '' S) :
    ∃ K : C(I × ({q}ᶜ : Set A),({q}ᶜ : Set A)),
      (∀ x, K (0,x) = x) ∧
      (∀ x ∈ S, ∀ t : I, K (t,x) = x) ∧
      ∃ V : Set ({q}ᶜ : Set A), IsOpen V ∧ S ⊆ V ∧
        ∀ x ∈ V, K (1,x) ∈ S := by
  obtain ⟨f,hfS,hfN,hfb⟩ := exists_continuous_zero_one_of_isClosed hS
    (whollySafe_open q r H).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (subset_whollySafe q r H S hfix))
  let phi : C(({q}ᶜ : Set A),ℝ) :=
    ⟨fun x => min 1 (max 0 (2 - 3*f x)),by fun_prop⟩
  have phib : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1 := by
    intro x
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have phisafe : ∀ x, phi x > 0 → x ∈ whollySafe q r H := by
    intro x hx
    by_contra hn
    have hf := hfN hn
    have he : phi x = 0 := by change min 1 (max 0 (2-3*f x)) = 0; rw [hf]; norm_num
    linarith
  let tau : C(({q}ᶜ : Set A),ℝ) :=
    ⟨fun x => phi x + (1-phi x)*initialSafeTime q r H x,by fun_prop⟩
  have taub : ∀ x, tau x ∈ Icc (0:ℝ) 1 := by
    intro x
    have hb := phib x
    have hs := initialSafeTime_bounds q r H x
    change 0 ≤ phi x + (1-phi x)*initialSafeTime q r H x ∧
      phi x + (1-phi x)*initialSafeTime q r H x ≤ 1
    constructor <;> nlinarith
  let time : C(I × ({q}ᶜ : Set A),I) :=
    ⟨fun tx => ⟨(tx.1:ℝ)*tau tx.2,by
      have hb := taub tx.2
      constructor
      · exact mul_nonneg tx.1.property.1 hb.1
      · exact mul_le_one₀ tx.1.property.2 hb.1 hb.2⟩,by fun_prop⟩
  have avoids : ∀ tx, H (time tx,tx.2.val) ≠ q := by
    intro tx
    by_cases hp : 0 < phi tx.2
    · exact phisafe tx.2 hp (time tx)
    · have he : phi tx.2 = 0 := le_antisymm (not_lt.mp hp) (phib tx.2).1
      apply initialSafeTime_avoids q r H tx.2 (time tx)
      change (tx.1:ℝ)*(phi tx.2+(1-phi tx.2)*initialSafeTime q r H tx.2) ≤ _
      rw [he]; simp only [zero_add,sub_zero,one_mul]
      exact mul_le_of_le_one_left (le_of_lt (initialSafeTime_bounds q r H tx.2).1) tx.1.property.2
  let K : C(I × ({q}ᶜ : Set A),({q}ᶜ : Set A)) :=
    ⟨fun tx => ⟨H (time tx,tx.2.val),avoids tx⟩,by fun_prop⟩
  refine ⟨K,?_,?_,{x | f x < 1/3},?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    have he : time (0,x) = 0 := by apply Subtype.ext; simp [time]
    change H (time (0,x),x.val) = x.val
    rw [he]; exact H.map_zero_left x.val
  · intro x hx t
    apply Subtype.ext
    exact hfix x hx (time (t,x))
  · exact isOpen_lt f.continuous continuous_const
  · intro x hx
    change f x < 1/3
    rw [hfS hx]; norm_num
  · intro x hx
    have hphi : phi x = 1 := by
      change min 1 (max 0 (2-3*f x)) = 1
      rw [min_eq_left]
      · exact le_trans (by linarith [show f x < 1/3 from hx]) (le_max_right _ _)
    have ht : time (1,x) = 1 := by apply Subtype.ext; simp [time,tau,hphi]
    have hs : x ∈ whollySafe q r H := phisafe x (by rw [hphi]; norm_num)
    obtain ⟨y,hy,he⟩ := hrange x hs
    have hk : K (1,x) = y := by
      apply Subtype.ext
      change H (time (1,x),x.val) = y.val
      rw [ht]; exact (H.map_one_left x.val).trans he.symm
    rw [hk]; exact hy
end PunctureDeformation

variable (D : Plan) (hD : D ∈ plans)
variable (a b : Index D) (hab : a ≠ b) (ha : D.adjacent a b)

def Plan.puncturedInterfaceSet : Set ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) :=
  {x | x.val.val ∈ D.interface a b}

theorem Plan.puncturedInterfaceSet_closed : IsClosed (D.puncturedInterfaceSet hD a b) :=
  (D.interface_compact a b).isClosed.preimage (by fun_prop)

include hab ha in
/-- The actual original punctured member admits a continuous deformation,
defined on all its points, fixing its entire punctured interface. On a
genuine open neighborhood of that interface the endpoint lies in it.
The homotopy stays in the punctured member for every time parameter. -/
theorem Plan.puncturedInterfaceDeformation :
    ∃ K : C(I × ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))),
      ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a)))),
      (∀ x, K (0,x) = x) ∧
      (∀ x ∈ D.puncturedInterfaceSet hD a b, ∀ t : I, K (t,x) = x) ∧
      ∃ V : Set ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))),
        IsOpen V ∧ D.puncturedInterfaceSet hD a b ⊆ V ∧
        ∀ x ∈ V, K (1,x) ∈ D.puncturedInterfaceSet hD a b := by
  apply punctured_interface_deformation (D.memberPoint hD a)
    (D.memberToInterface hD a b hab ha) (D.interfaceStrongHomotopy hD a b hab ha)
    (D.puncturedInterfaceSet hD a b) (D.puncturedInterfaceSet_closed hD a b)
  · intro x hx t
    let z : D.interface a b := ⟨x.val.val,hx⟩
    exact D.interfaceStrongHomotopy_fixed hD a b hab ha t z
  · intro x hx
    have hn : D.memberToInterface hD a b hab ha x.val ≠ D.memberPoint hD a := by
      intro he
      exact hx 1 (((D.interfaceStrongHomotopy hD a b hab ha).map_one_left x.val).trans he)
    refine ⟨⟨D.memberToInterface hD a b hab ha x.val,hn⟩,?_,rfl⟩
    exact (D.interfaceRetraction hD a b hab ha x.val.val).property

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
