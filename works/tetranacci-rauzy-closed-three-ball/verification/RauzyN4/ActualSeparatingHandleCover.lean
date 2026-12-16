import RauzyN4.ActualInitialPrismRetraction

/-! Actual open cover after restoring a separating one-handle.
The two open windows and their contractible overlap are constructed from the
same ambient sets and the same prism. The source homotopy equivalences have
literal inclusion as their forward maps. -/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.SeparatingHandleCover
open ExteriorHandlePi1 InitialPrismRetraction
set_option autoImplicit false
set_option Elab.async false

universe u
variable {Y : Type u} [TopologicalSpace Y]
variable {L R B N : Set Y}

def prismReflection : HandlePrism ≃ₜ HandlePrism :=
  unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl CoreBall)

def reversedPrism (e : HandlePrism ≃ₜ B) : HandlePrism ≃ₜ B :=
  prismReflection.trans e

theorem reversedPrism_trace_zero (e : HandlePrism ≃ₜ B)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1)
    (p : HandlePrism) : (reversedPrism e p : Y) ∈ R ↔ p.1 = 0 := by
  rw [show (reversedPrism e p : Y) = (e (prismReflection p) : Y) from rfl, hR]
  change unitInterval.symm p.1 = 1 ↔ p.1 = 0
  constructor
  · intro h
    apply Subtype.ext
    have ht := congrArg (fun t : unitInterval => (t : ℝ)) h
    change 1 - (p.1 : ℝ) = 1 at ht
    change (p.1 : ℝ) = 0
    linarith
  · intro h
    apply Subtype.ext
    change 1 - (p.1 : ℝ) = 1
    rw [h]
    norm_num

theorem reversedPrism_trace_one (e : HandlePrism ≃ₜ B)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (p : HandlePrism) : (reversedPrism e p : Y) ∈ L ↔ p.1 = 1 := by
  rw [show (reversedPrism e p : Y) = (e (prismReflection p) : Y) from rfl, hL]
  change unitInterval.symm p.1 = 0 ↔ p.1 = 1
  constructor
  · intro h
    apply Subtype.ext
    have ht := congrArg (fun t : unitInterval => (t : ℝ)) h
    change 1 - (p.1 : ℝ) = 0 at ht
    change (p.1 : ℝ) = 1
    linarith
  · intro h
    apply Subtype.ext
    change 1 - (p.1 : ℝ) = 0
    rw [h]
    norm_num

def window (N S : Set Y) : Set N := {x | (x : Y) ∈ S}

def carrierWindowHomeomorph {S : Set Y} (hSN : S ⊆ N) :
    S ≃ₜ window N S where
  toFun x := ⟨⟨x.val, hSN x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem initialPrismExtension_subset (e : HandlePrism ≃ₜ B)
    (hLN : L ⊆ N) (hBN : B ⊆ N) (a : ℝ) :
    initialPrismExtension L e a ⊆ N :=
  union_subset hLN ((initialPrismPart_subset e a).trans hBN)

theorem mem_reversed_extension_iff (e : HandlePrism ≃ₜ B)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1)
    (a : ℝ) (ha : 0 < a) (p : HandlePrism) :
    (e p : Y) ∈ initialPrismExtension R (reversedPrism e) a ↔
      1 - a < (p.1 : ℝ) := by
  have heq : (e p : Y) = (reversedPrism e (prismReflection.symm p) : Y) := by
    change (e p : Y) = (e (prismReflection (prismReflection.symm p)) : Y)
    rw [prismReflection.apply_symm_apply]
  rw [heq, mem_initialPrismExtension_iff _ (reversedPrism_trace_zero e hR) a ha]
  change 1 - (p.1 : ℝ) < a ↔ 1 - a < (p.1 : ℝ)
  constructor <;> intro h <;> linarith

theorem isOpen_initial_window [T2Space Y] (e : HandlePrism ≃ₜ B)
    (hRclosed : IsClosed R) (hdis : Disjoint L R)
    (hcover : (L ∪ R) ∪ B = N)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1)
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    IsOpen (window N (initialPrismExtension L e a)) := by
  let T : Set Y := (fun p : HandlePrism => (e p : Y)) ''
    {p | a ≤ (p.1 : ℝ)}
  have hT : IsClosed T := by
    exact ((isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_fst)).isCompact.image
        (continuous_subtype_val.comp e.continuous)).isClosed
  have hcompl : (window N (initialPrismExtension L e a))ᶜ =
      window N (R ∪ T) := by
    ext x
    change ((x : Y) ∉ initialPrismExtension L e a) ↔ (x : Y) ∈ R ∪ T
    constructor
    · intro hx
      rcases hcover.symm.subset x.property with (hxL | hxR) | hxB
      · exact False.elim (hx (Or.inl hxL))
      · exact Or.inl hxR
      · let p := e.symm (⟨x, hxB⟩ : B)
        have hp : (e p : Y) = (x : Y) := congrArg Subtype.val (e.apply_symm_apply _)
        refine Or.inr ⟨p, ?_, hp⟩
        change a ≤ (p.1 : ℝ)
        apply le_of_not_gt
        intro hpa
        exact hx (Or.inr ⟨p, hpa, hp⟩)
    · rintro (hxR | hxT) hx
      · rcases hx with hxL | ⟨p, hp, hpx⟩
        · exact disjoint_left.mp hdis hxL hxR
        · have hpx' : (e p : Y) = (x : Y) := hpx
          have ht := (hR p).mp (by rw [hpx']; exact hxR)
          have ht' : (p.1 : ℝ) = 1 := congrArg Subtype.val ht
          change (p.1 : ℝ) < a at hp
          linarith
      · obtain ⟨p, hp, hpx⟩ := hxT
        have hpx' : (e p : Y) = (x : Y) := hpx
        have hpa := (mem_initialPrismExtension_iff e hL a ha p).mp
          (by rw [hpx']; exact hx)
        change a ≤ (p.1 : ℝ) at hp
        linarith
  apply isClosed_compl_iff.mp
  rw [hcompl]
  exact (hRclosed.union hT).preimage continuous_subtype_val

theorem two_windows_cover (e : HandlePrism ≃ₜ B)
    (hcover : (L ∪ R) ∪ B = N)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1) :
    window N (initialPrismExtension L e (2/3)) ∪
      window N (initialPrismExtension R (reversedPrism e) (2/3)) = univ := by
  apply eq_univ_of_forall
  intro x
  rcases hcover.symm.subset x.property with (hxL | hxR) | hxB
  · exact Or.inl (Or.inl hxL)
  · exact Or.inr (Or.inl hxR)
  · let p := e.symm (⟨x, hxB⟩ : B)
    have hp : (e p : Y) = (x : Y) := congrArg Subtype.val (e.apply_symm_apply _)
    by_cases ht : (p.1 : ℝ) < 2/3
    · apply Or.inl
      change (x : Y) ∈ initialPrismExtension L e (2/3)
      rw [← hp]
      exact (mem_initialPrismExtension_iff e hL (2/3) (by norm_num) p).mpr ht
    · apply Or.inr
      change (x : Y) ∈ initialPrismExtension R (reversedPrism e) (2/3)
      rw [← hp]
      exact (mem_reversed_extension_iff e hR (2/3) (by norm_num) p).mpr (by linarith)

theorem two_extensions_inter_subset (e : HandlePrism ≃ₜ B)
    (hdis : Disjoint L R) :
    initialPrismExtension L e (2/3) ∩
      initialPrismExtension R (reversedPrism e) (2/3) ⊆ B := by
  rintro x ⟨hxL | hxB, hxR | hxB'⟩
  · exact False.elim (disjoint_left.mp hdis hxL hxR)
  · exact initialPrismPart_subset _ _ hxB'
  · exact initialPrismPart_subset _ _ hxB
  · exact initialPrismPart_subset _ _ hxB

abbrev MiddlePrism := {p : HandlePrism // (1/3 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 2/3}

def middlePrismProductHomeomorph :
    (Ioo (1/3 : ℝ) (2/3 : ℝ)) × CoreBall ≃ₜ MiddlePrism where
  toFun p := ⟨(⟨p.1.val, by constructor <;> linarith [p.1.property.1, p.1.property.2]⟩,
    p.2), p.1.property⟩
  invFun p := (⟨p.val.1.val, p.property⟩, p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  continuous_invFun :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

theorem contractibleSpace_middlePrism : ContractibleSpace MiddlePrism := by
  letI : ContractibleSpace (Ioo (1/3 : ℝ) (2/3 : ℝ)) :=
    (convex_Ioo (1/3 : ℝ) (2/3 : ℝ)).contractibleSpace ⟨1/2, by norm_num⟩
  letI : ContractibleSpace CoreBall :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩
  exact middlePrismProductHomeomorph.symm.contractibleSpace

def prismOverlapHomeomorph (e : HandlePrism ≃ₜ B)
    (hdis : Disjoint L R)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1) :
    MiddlePrism ≃ₜ
      ↑(initialPrismExtension L e (2/3) ∩
        initialPrismExtension R (reversedPrism e) (2/3)) := by
  let S := initialPrismExtension L e (2/3) ∩
    initialPrismExtension R (reversedPrism e) (2/3)
  have hmem (p : HandlePrism) :
      (e p : Y) ∈ S ↔ (1/3 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 2/3 := by
    change ((e p : Y) ∈ initialPrismExtension L e (2/3) ∧
      (e p : Y) ∈ initialPrismExtension R (reversedPrism e) (2/3)) ↔ _
    rw [mem_initialPrismExtension_iff e hL _ (by norm_num),
      mem_reversed_extension_iff e hR _ (by norm_num)]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hSB : S ⊆ B := two_extensions_inter_subset e hdis
  exact {
    toFun := fun p => ⟨(e p.val : Y), (hmem p.val).mpr p.property⟩
    invFun := fun x => ⟨e.symm ⟨x, hSB x.property⟩,
      (hmem _).mp (by simpa only [e.apply_symm_apply] using x.property)⟩
    left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
    right_inv := by
      intro x
      apply Subtype.ext
      exact congrArg (fun y : B => (y : Y)) (e.apply_symm_apply ⟨x, hSB x.property⟩)
    continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  }

structure ActualSeparatingCover (L R N : Set Y) where
  leftWindow : Set N
  rightWindow : Set N
  leftOpen : IsOpen leftWindow
  rightOpen : IsOpen rightWindow
  cover : leftWindow ∪ rightWindow = univ
  leftEquiv : L ≃ₕ leftWindow
  rightEquiv : R ≃ₕ rightWindow
  leftPoint : ∀ x : L, ((leftEquiv x : N) : Y) = (x : Y)
  rightPoint : ∀ x : R, ((rightEquiv x : N) : Y) = (x : Y)
  contractibleOverlap : ContractibleSpace (↑(leftWindow ∩ rightWindow))

/-- The actual windows, homotopy equivalences and contractible overlap are
outputs constructed from the original separating cap decomposition. -/
noncomputable def actualSeparatingCover [T2Space Y]
    (e : HandlePrism ≃ₜ B) (hLclosed : IsClosed L) (hRclosed : IsClosed R)
    (hBclosed : IsClosed B) (hdis : Disjoint L R)
    (hcover : (L ∪ R) ∪ B = N)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1) :
    ActualSeparatingCover L R N := by
  have hLN : L ⊆ N := (subset_union_left.trans subset_union_left).trans hcover.subset
  have hRN : R ⊆ N := (subset_union_right.trans subset_union_left).trans hcover.subset
  have hBN : B ⊆ N := subset_union_right.trans hcover.subset
  let A := initialPrismExtension L e (2/3)
  let Z := initialPrismExtension R (reversedPrism e) (2/3)
  have hAN : A ⊆ N := initialPrismExtension_subset e hLN hBN _
  have hZN : Z ⊆ N := initialPrismExtension_subset (reversedPrism e) hRN hBN _
  let u : L ≃ₕ window N A :=
    (initialPrismHomotopyEquiv e hLclosed hBclosed hL (2/3) (by norm_num)).trans
      (carrierWindowHomeomorph hAN).toHomotopyEquiv
  let v : R ≃ₕ window N Z :=
    (initialPrismHomotopyEquiv (reversedPrism e) hRclosed hBclosed
      (reversedPrism_trace_zero e hR) (2/3) (by norm_num)).trans
        (carrierWindowHomeomorph hZN).toHomotopyEquiv
  have hrevcover : (R ∪ L) ∪ B = N := by simpa only [union_comm R L] using hcover
  have hright := isOpen_initial_window (reversedPrism e) hLclosed hdis.symm hrevcover
    (reversedPrism_trace_zero e hR) (reversedPrism_trace_one e hL)
    (2/3) (by norm_num) (by norm_num)
  let hOverlap : MiddlePrism ≃ₜ ↑(window N A ∩ window N Z) :=
    (prismOverlapHomeomorph e hdis hL hR).trans
      (carrierWindowHomeomorph (inter_subset_left.trans hAN))
  letI : ContractibleSpace MiddlePrism := contractibleSpace_middlePrism
  exact {
    leftWindow := window N A
    rightWindow := window N Z
    leftOpen := isOpen_initial_window e hRclosed hdis hcover hL hR _ (by norm_num) (by norm_num)
    rightOpen := hright
    cover := two_windows_cover e hcover hL hR
    leftEquiv := u
    rightEquiv := v
    leftPoint := fun _ => rfl
    rightPoint := fun _ => rfl
    contractibleOverlap := hOverlap.symm.contractibleSpace
  }

end RauzyN4.SeparatingHandleCover
