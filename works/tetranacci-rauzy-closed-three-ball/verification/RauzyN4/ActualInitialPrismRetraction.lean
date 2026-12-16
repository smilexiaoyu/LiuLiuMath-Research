import RauzyN4.InteriorCompressionCertified

/-! A genuine initial subprism attached along its whole original end disk
strongly deformation retracts onto the original closed carrier. The carrier
and every point in it stay fixed throughout; the forward homotopy-equivalence
map is its literal inclusion into the actual union. -/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.InitialPrismRetraction

open ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false

/-- Shrink only the axial coordinate, retaining the actual disk point. -/
def capSlide (s : unitInterval) (p : HandlePrism) : HandlePrism :=
  (⟨(1 - (s : ℝ)) * (p.1 : ℝ), by
      have hs₀ := s.property.1
      have hs₁ := s.property.2
      have ht₀ := p.1.property.1
      have ht₁ := p.1.property.2
      constructor <;> nlinarith⟩, p.2)

theorem continuous_capSlide :
    Continuous (fun z : unitInterval × HandlePrism => capSlide z.1 z.2) := by
  have hs : Continuous (fun z : unitInterval × HandlePrism => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun z : unitInterval × HandlePrism => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  exact (((continuous_const.sub hs).mul ht).subtype_mk _).prodMk
    (continuous_snd.comp continuous_snd)

@[simp] theorem capSlide_zero (p : HandlePrism) : capSlide 0 p = p := by
  apply Prod.ext
  · apply Subtype.ext
    simp [capSlide]
  · rfl

@[simp] theorem capSlide_one (p : HandlePrism) : capSlide 1 p = (0, p.2) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [capSlide]
  · rfl

@[simp] theorem capSlide_bottom (s : unitInterval) (d : CoreBall) :
    capSlide s (0, d) = (0, d) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [capSlide]
  · rfl

theorem capSlide_time_le (s : unitInterval) (p : HandlePrism) :
    ((capSlide s p).1 : ℝ) ≤ (p.1 : ℝ) := by
  have hs := s.property.1
  have ht := p.1.property.1
  change (1 - (s : ℝ)) * (p.1 : ℝ) ≤ (p.1 : ℝ)
  nlinarith

variable {Y : Type*} [TopologicalSpace Y] {V B : Set Y}

def initialPrismPart (e : HandlePrism ≃ₜ B) (a : ℝ) : Set Y :=
  (fun p : HandlePrism => (e p : Y)) '' {p | (p.1 : ℝ) < a}

def initialPrismExtension (V : Set Y) (e : HandlePrism ≃ₜ B) (a : ℝ) : Set Y :=
  V ∪ initialPrismPart e a

theorem initialPrismPart_subset (e : HandlePrism ≃ₜ B) (a : ℝ) :
    initialPrismPart e a ⊆ B := by
  rintro x ⟨p, hp, rfl⟩
  exact (e p).property

theorem mem_initialPrismPart_iff (e : HandlePrism ≃ₜ B) (a : ℝ)
    (p : HandlePrism) :
    (e p : Y) ∈ initialPrismPart e a ↔ (p.1 : ℝ) < a := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hp : q = p := e.injective (Subtype.ext heq)
    change (q.1 : ℝ) < a at hq
    simpa only [hp] using hq
  · intro hp
    exact ⟨p, hp, rfl⟩

theorem mem_initialPrismExtension_iff (e : HandlePrism ≃ₜ B)
    (hcap : ∀ p : HandlePrism, (e p : Y) ∈ V ↔ p.1 = 0)
    (a : ℝ) (ha : 0 < a) (p : HandlePrism) :
    (e p : Y) ∈ initialPrismExtension V e a ↔ (p.1 : ℝ) < a := by
  constructor
  · rintro (hp | hp)
    · have ht := (hcap p).mp hp
      rw [ht]
      exact ha
    · exact (mem_initialPrismPart_iff e a p).mp hp
  · intro hp
    exact Or.inr ((mem_initialPrismPart_iff e a p).mpr hp)

/-- The actual initial-prism extension retracts while fixing the whole V.
The two closed pieces used in the pasting are preimages of V and the original
full prism B; no closedness of the truncated prism in the ambient is assumed. -/
noncomputable def initialPrismStrongDeformationRetract
    (e : HandlePrism ≃ₜ B) (hV : IsClosed V) (hB : IsClosed B)
    (hcap : ∀ p : HandlePrism, (e p : Y) ∈ V ↔ p.1 = 0)
    (a : ℝ) (ha : 0 < a) :
    Homotopy.StrongDeformationRetract
      ({x : initialPrismExtension V e a | (x : Y) ∈ V} :
        Set (initialPrismExtension V e a)) := by
  let S := initialPrismExtension V e a
  let G : C(unitInterval × B, B) :=
    ⟨fun z => e (capSlide z.1 (e.symm z.2)),
      e.continuous.comp (continuous_capSlide.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hG₀ (x : B) : G (0, x) = x := by
    change e (capSlide 0 (e.symm x)) = x
    rw [capSlide_zero, e.apply_symm_apply]
  have hGfix (s : unitInterval) (x : B) (hx : (x : Y) ∈ V) : G (s, x) = x := by
    have hzero : (e.symm x).1 = 0 := (hcap (e.symm x)).mp (by simpa using hx)
    have hp : e.symm x = (0, (e.symm x).2) := Prod.ext hzero rfl
    change e (capSlide s (e.symm x)) = x
    rw [hp, capSlide_bottom]
    exact (congrArg e hp.symm).trans (e.apply_symm_apply x)
  have hGmem (s : unitInterval) (x : B) (hx : (x : Y) ∈ S) :
      (G (s, x) : Y) ∈ S := by
    have ht : ((e.symm x).1 : ℝ) < a :=
      (mem_initialPrismExtension_iff e hcap a ha (e.symm x)).mp (by simpa using hx)
    change (e (capSlide s (e.symm x)) : Y) ∈ initialPrismExtension V e a
    apply (mem_initialPrismExtension_iff e hcap a ha _).mpr
    exact (capSlide_time_le s (e.symm x)).trans_lt ht
  have hG₁ (x : B) : (G (1, x) : Y) ∈ V := by
    change (e (capSlide 1 (e.symm x)) : Y) ∈ V
    apply (hcap _).mpr
    simp only [capSlide_one]
  let A : Bool → Set (unitInterval × S)
    | false => {z | (z.2 : Y) ∈ V}
    | true => {z | (z.2 : Y) ∈ B}
  let φ : ∀ i : Bool, C(A i, S) := fun i => by
    cases i with
    | false => exact ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    | true =>
      exact ⟨fun z => ⟨(G (z.val.1, ⟨z.val.2, z.property⟩) : Y),
          hGmem z.val.1 ⟨z.val.2, z.property⟩ z.val.2.property⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp
          (G.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))) _⟩
  have hφ : ∀ (i j : Bool) (z : unitInterval × S)
      (hi : z ∈ A i) (hj : z ∈ A j), φ i ⟨z, hi⟩ = φ j ⟨z, hj⟩ := by
    intro i j z hi hj
    cases i <;> cases j
    · rfl
    · apply Subtype.ext
      exact (congrArg (fun z : B => (z : Y)) (hGfix z.1 ⟨z.2, hj⟩ hi)).symm
    · apply Subtype.ext
      exact congrArg (fun z : B => (z : Y)) (hGfix z.1 ⟨z.2, hi⟩ hj)
    · rfl
  have hcover : ⋃ i : Bool, A i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    rcases z.2.property with hz | hz
    · exact mem_iUnion.mpr ⟨false, hz⟩
    · exact mem_iUnion.mpr ⟨true, initialPrismPart_subset e a hz⟩
  have hclosed : ∀ i : Bool, IsClosed (A i) := by
    intro i
    cases i
    · exact hV.preimage (continuous_subtype_val.comp continuous_snd)
    · exact hB.preimage (continuous_subtype_val.comp continuous_snd)
  let F : C(unitInterval × S, S) :=
    ContinuousMap.liftClosedCover A φ hφ hcover hclosed (locallyFinite_of_finite _)
  have hFV (s : unitInterval) (x : S) (hx : (x : Y) ∈ V) : F (s, x) = x := by
    exact ContinuousMap.liftClosedCover_coe (φ := φ) (hφ := hφ)
      (hcov := hcover) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := false) ⟨(s, x), hx⟩
  have hFB (s : unitInterval) (x : S) (hx : (x : Y) ∈ B) :
      F (s, x) = ⟨(G (s, ⟨x, hx⟩) : Y), hGmem s ⟨x, hx⟩ x.property⟩ := by
    exact ContinuousMap.liftClosedCover_coe (φ := φ) (hφ := hφ)
      (hcov := hcover) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := true) ⟨(s, x), hx⟩
  have hF₀ (x : S) : F (0, x) = x := by
    rcases x.property with hx | hx
    · exact hFV 0 x hx
    · rw [hFB 0 x (initialPrismPart_subset e a hx)]
      apply Subtype.ext
      exact congrArg (fun z : B => (z : Y))
        (hG₀ ⟨x, initialPrismPart_subset e a hx⟩)
  have hF₁ (x : S) : (F (1, x) : Y) ∈ V := by
    rcases x.property with hx | hx
    · rw [hFV 1 x hx]
      exact hx
    · rw [hFB 1 x (initialPrismPart_subset e a hx)]
      exact hG₁ ⟨x, initialPrismPart_subset e a hx⟩
  exact {
    retraction := ⟨fun x => ⟨F (1, x), hF₁ x⟩,
      (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    homotopy := {
      toHomotopy := {
        toContinuousMap := F
        map_zero_left := hF₀
        map_one_left := fun _ => rfl }
      prop' := fun s x hx => hFV s x hx }
  }

/-- Removing the nested subtype preserves every original ambient point. -/
def initialPrismBaseSubtypeHomeomorph (e : HandlePrism ≃ₜ B) (a : ℝ) :
    {x : initialPrismExtension V e a // (x : Y) ∈ V} ≃ₜ V where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The homotopy equivalence from the original carrier has literal inclusion
as its forward map. -/
noncomputable def initialPrismHomotopyEquiv
    (e : HandlePrism ≃ₜ B) (hV : IsClosed V) (hB : IsClosed B)
    (hcap : ∀ p : HandlePrism, (e p : Y) ∈ V ↔ p.1 = 0)
    (a : ℝ) (ha : 0 < a) : V ≃ₕ initialPrismExtension V e a :=
  ((initialPrismStrongDeformationRetract e hV hB hcap a ha).toHomotopyEquiv.trans
    (initialPrismBaseSubtypeHomeomorph (V := V) e a).toHomotopyEquiv).symm

@[simp] theorem initialPrismHomotopyEquiv_apply
    (e : HandlePrism ≃ₜ B) (hV : IsClosed V) (hB : IsClosed B)
    (hcap : ∀ p : HandlePrism, (e p : Y) ∈ V ↔ p.1 = 0)
    (a : ℝ) (ha : 0 < a) (x : V) :
    (initialPrismHomotopyEquiv e hV hB hcap a ha x : Y) = (x : Y) := rfl

theorem initialPrismHomotopyEquiv_toFun
    (e : HandlePrism ≃ₜ B) (hV : IsClosed V) (hB : IsClosed B)
    (hcap : ∀ p : HandlePrism, (e p : Y) ∈ V ↔ p.1 = 0)
    (a : ℝ) (ha : 0 < a) :
    (initialPrismHomotopyEquiv e hV hB hcap a ha).toFun =
      (ContinuousMap.inclusion (subset_union_left : V ⊆ initialPrismExtension V e a)) := rfl

end RauzyN4.InitialPrismRetraction
