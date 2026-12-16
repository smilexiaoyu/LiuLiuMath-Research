import RauzyN4.CanonicalRimFoundation
import Mathlib.Topology.Homeomorph.Lemmas

/-! If all raw identifications occur in a closed support K, the complement
of K is an ACTUAL open embedded patch in the original quotient. No Hausdorff
quotient, chart, finite graph, or classification is assumed. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.UnpairedQuotientPatch
open CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (R : Disk → Disk → Prop) (K : Set Disk)
variable (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K)

theorem eqvGen_eq_or_support (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K)
    {x y : Disk} (h : Relation.EqvGen R x y) : x=y ∨ (x∈K ∧ y∈K) := by
  induction h with
  | rel x y h => exact Or.inr (hs x y h)
  | refl x => exact Or.inl rfl
  | symm x y h ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2,h.1⟩
  | trans x y z hxy hyz ihxy ihyz =>
    rcases ihxy with hxy | hxy
    · subst y;exact ihyz
    · rcases ihyz with hyz | hyz
      · subst z;exact Or.inr hxy
      · exact Or.inr ⟨hxy.1,hyz.2⟩

theorem singleton_fiber (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K)
    {x y : Disk} (hx : x∉K) (he : Quot.mk R x=Quot.mk R y) : x=y := by
  rcases eqvGen_eq_or_support R K hs (Quot.eqvGen_exact he) with h | h
  · exact h
  · exact False.elim (hx h.1)

theorem saturated (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K)
    (A : Set Disk) (hA : A ⊆ Kᶜ) :
    (Quot.mk R) ⁻¹' ((Quot.mk R) '' A) = A := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    have hxy := singleton_fiber R K hs (hA hy) he
    exact hxy ▸ hy
  · intro hx;exact ⟨x,hx,rfl⟩

theorem open_image (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K)
    (A : Set Disk) (hA : A ⊆ Kᶜ) (ho : IsOpen A) : IsOpen ((Quot.mk R) '' A) := by
  apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
  rw [saturated R K hs A hA]
  exact ho

def inclusion : C(↥Kᶜ,Quot R) :=
  ⟨fun x => Quot.mk R x.val,continuous_quot_mk.comp continuous_subtype_val⟩

theorem inclusion_injective (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K) :
    Function.Injective (inclusion R K) := by
  intro x y he
  exact Subtype.ext (singleton_fiber R K hs x.property he)

theorem inclusion_open (hc : IsClosed K) (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K) :
    IsOpenMap (inclusion R K) := by
  intro A hA
  have hsub : (Subtype.val : ↥Kᶜ → Disk) '' A ⊆ Kᶜ := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hopen := hc.isOpen_compl.isOpenMap_subtype_val A hA
  have h := open_image R K hs _ hsub hopen
  rw [Set.image_image] at h
  exact h

theorem inclusion_openEmbedding (hc : IsClosed K)
    (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K) : IsOpenEmbedding (inclusion R K) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (inclusion R K).continuous
    (inclusion_injective R K hs) (inclusion_open R K hc hs)

end RauzyN4.UnpairedQuotientPatch
