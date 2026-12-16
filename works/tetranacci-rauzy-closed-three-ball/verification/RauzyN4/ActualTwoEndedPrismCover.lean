import RauzyN4.ActualTwoEndedPrismRetraction

/-! The open cover used for a nonseparating restored handle is built from the
actual cut carrier and the actual prism. Its overlap has two explicit short
collars, and the crossing path is the original prism axis. -/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.TwoEndedPrismCover

open ExteriorHandlePi1 TwoEndedPrismRetraction
set_option autoImplicit false
set_option Elab.async false

universe u
variable {Y : Type u} [TopologicalSpace Y] {C B N : Set Y}

def window (N S : Set Y) : Set N := {x | (x : Y) ∈ S}

def carrierWindowHomeomorph {S : Set Y} (hSN : S ⊆ N) :
    S ≃ₜ window N S where
  toFun x := ⟨⟨x.val, hSN x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def prismBand (e : HandlePrism ≃ₜ B) (a b : ℝ) : Set Y :=
  (fun p : HandlePrism => (e p : Y)) '' {p | a < (p.1 : ℝ) ∧ (p.1 : ℝ) < b}

theorem prismBand_subset (e : HandlePrism ≃ₜ B) (a b : ℝ) : prismBand e a b ⊆ B := by
  rintro x ⟨p, hp, rfl⟩
  exact (e p).property

theorem mem_prismBand_iff (e : HandlePrism ≃ₜ B) (a b : ℝ) (p : HandlePrism) :
    (e p : Y) ∈ prismBand e a b ↔ a < (p.1 : ℝ) ∧ (p.1 : ℝ) < b := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    have h : q = p := e.injective (Subtype.ext hqp)
    change a < (q.1 : ℝ) ∧ (q.1 : ℝ) < b at hq
    simpa only [h] using hq
  · intro hp
    exact ⟨p, hp, rfl⟩

abbrev BandPrism (a b : ℝ) := {p : HandlePrism // a < (p.1 : ℝ) ∧ (p.1 : ℝ) < b}

def bandPrismProductHomeomorph (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    (Ioo a b) × CoreBall ≃ₜ BandPrism a b where
  toFun p := ⟨(⟨p.1.val, ⟨ha.trans p.1.property.1.le, p.1.property.2.le.trans hb⟩⟩,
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

def prismBandHomeomorph (e : HandlePrism ≃ₜ B) (a b : ℝ) :
    BandPrism a b ≃ₜ prismBand e a b where
  toFun p := ⟨(e p.val : Y), ⟨p.val, p.property, rfl⟩⟩
  invFun x := ⟨e.symm ⟨x, prismBand_subset e a b x.property⟩,
    (mem_prismBand_iff e a b _).mp (by simpa only [e.apply_symm_apply] using x.property)⟩
  left_inv p := Subtype.ext (e.symm_apply_apply p.val)
  right_inv x := Subtype.ext (congrArg (fun y : B => (y : Y))
    (e.apply_symm_apply ⟨x, prismBand_subset e a b x.property⟩))
  continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

theorem contractibleSpace_prismBand (e : HandlePrism ≃ₜ B) (a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) : ContractibleSpace (prismBand e a b) := by
  letI : ContractibleSpace (Ioo a b) :=
    (convex_Ioo a b).contractibleSpace ⟨(a+b)/2, by constructor <;> linarith⟩
  letI : ContractibleSpace CoreBall :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩
  exact ((bandPrismProductHomeomorph a b ha hb).trans (prismBandHomeomorph e a b)).symm.contractibleSpace

theorem contractibleSpace_bandWindow (e : HandlePrism ≃ₜ B) (hBN : B ⊆ N)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ContractibleSpace (window N (prismBand e a b)) := by
  letI := contractibleSpace_prismBand e a b ha hb hab
  exact (carrierWindowHomeomorph ((prismBand_subset e a b).trans hBN)).symm.contractibleSpace

theorem isOpen_outerWindow [T2Space Y] (e : HandlePrism ≃ₜ B)
    (hcover : C ∪ B = N)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    IsOpen (window N (twoEndedPrismExtension C e)) := by
  let M : Set Y := (fun p : HandlePrism => (e p : Y)) ''
    {p | (1/3 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2/3}
  have hM : IsClosed M := by
    exact (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)).isCompact.image
        (continuous_subtype_val.comp e.continuous)).isClosed
  have hcompl : (window N (twoEndedPrismExtension C e))ᶜ = window N M := by
    ext x
    change ((x : Y) ∉ twoEndedPrismExtension C e) ↔ (x : Y) ∈ M
    constructor
    · intro hx
      rcases hcover.symm.subset x.property with hxC | hxB
      · exact False.elim (hx (Or.inl hxC))
      · let p := e.symm (⟨x, hxB⟩ : B)
        have hp : (e p : Y) = (x : Y) := congrArg (fun y : B => (y : Y)) (e.apply_symm_apply _)
        refine ⟨p, ⟨?_, ?_⟩, hp⟩
        · apply le_of_not_gt
          intro ht
          exact hx (hp ▸ (mem_twoEndedPrismExtension_iff e hends p).mpr (Or.inl ht))
        · apply le_of_not_gt
          intro ht
          exact hx (hp ▸ (mem_twoEndedPrismExtension_iff e hends p).mpr (Or.inr ht))
    · rintro ⟨p, hp, hpx⟩ hx
      have hpx' : (e p : Y) = (x : Y) := hpx
      have hx' : (e p : Y) ∈ twoEndedPrismExtension C e := by
        rw [hpx']
        exact hx
      have ht := (mem_twoEndedPrismExtension_iff e hends p).mp hx'
      change (1/3 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2/3 at hp
      rcases ht with ht | ht <;> linarith [hp.1,hp.2]
  apply isClosed_compl_iff.mp
  rw [hcompl]
  exact hM.preimage continuous_subtype_val

theorem innerWindow_eq_compl (e : HandlePrism ≃ₜ B)
    (hcover : C ∪ B = N)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    window N (prismBand e 0 1) = (window N C)ᶜ := by
  ext x
  change ((x : Y) ∈ prismBand e 0 1) ↔ (x : Y) ∉ C
  constructor
  · rintro ⟨p, hp, hpx⟩ hx
    change (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 at hp
    have hpx' : (e p : Y) = (x : Y) := hpx
    have hx' : (e p : Y) ∈ C := by rw [hpx']; exact hx
    rcases (hends p).mp hx' with ht | ht
    · have ht' : (p.1 : ℝ) = 0 := congrArg Subtype.val ht
      linarith [hp.1]
    · have ht' : (p.1 : ℝ) = 1 := congrArg Subtype.val ht
      linarith [hp.2]
  · intro hx
    rcases hcover.symm.subset x.property with hxC | hxB
    · exact False.elim (hx hxC)
    · let p := e.symm (⟨x, hxB⟩ : B)
      have hp : (e p : Y) = (x : Y) := congrArg (fun y : B => (y : Y)) (e.apply_symm_apply _)
      refine ⟨p, ⟨?_, ?_⟩, hp⟩
      · have hn : (p.1 : ℝ) ≠ 0 := by
          intro ht
          exact hx (hp ▸ (hends p).mpr (Or.inl (Subtype.ext ht)))
        exact lt_of_le_of_ne p.1.property.1 (Ne.symm hn)
      · have hn : (p.1 : ℝ) ≠ 1 := by
          intro ht
          exact hx (hp ▸ (hends p).mpr (Or.inr (Subtype.ext ht)))
        exact lt_of_le_of_ne p.1.property.2 hn

theorem outer_inner_cover (e : HandlePrism ≃ₜ B) (hcover : C ∪ B = N) :
    window N (twoEndedPrismExtension C e) ∪ window N (prismBand e 0 1) = univ := by
  apply eq_univ_of_forall
  intro x
  rcases hcover.symm.subset x.property with hxC | hxB
  · exact Or.inl (Or.inl hxC)
  · let p := e.symm (⟨x, hxB⟩ : B)
    have hp : (e p : Y) = (x : Y) := congrArg (fun y : B => (y : Y)) (e.apply_symm_apply _)
    by_cases hlo : (p.1 : ℝ) < 1/3
    · exact Or.inl (Or.inr ⟨p, Or.inl hlo, hp⟩)
    · by_cases hhi : 2/3 < (p.1 : ℝ)
      · exact Or.inl (Or.inr ⟨p, Or.inr hhi, hp⟩)
      · exact Or.inr ⟨p, ⟨by linarith, by linarith⟩, hp⟩

theorem overlap_eq_two_bands (e : HandlePrism ≃ₜ B)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    window N (twoEndedPrismExtension C e) ∩ window N (prismBand e 0 1) =
      window N (prismBand e 0 (1/3)) ∪ window N (prismBand e (2/3) 1) := by
  ext x
  constructor
  · rintro ⟨hxO, p, hp, hpx⟩
    have hpx' : (e p : Y) = (x : Y) := hpx
    have hx' : (e p : Y) ∈ twoEndedPrismExtension C e := by rw [hpx']; exact hxO
    have ht := (mem_twoEndedPrismExtension_iff e hends p).mp hx'
    change (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 at hp
    rcases ht with ht | ht
    · exact Or.inl ⟨p, ⟨hp.1,ht⟩,hpx⟩
    · exact Or.inr ⟨p, ⟨ht,hp.2⟩,hpx⟩
  · rintro (⟨p,hp,hpx⟩ | ⟨p,hp,hpx⟩)
    · change (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1/3 at hp
      have hpx' : (e p : Y) = (x : Y) := hpx
      refine ⟨?_, ⟨p, ⟨hp.1,by linarith [hp.2]⟩,hpx⟩⟩
      change (x : Y) ∈ twoEndedPrismExtension C e
      rw [← hpx']
      exact (mem_twoEndedPrismExtension_iff e hends p).mpr (Or.inl hp.2)
    · change (2/3 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 at hp
      have hpx' : (e p : Y) = (x : Y) := hpx
      refine ⟨?_, ⟨p, ⟨by linarith [hp.1],hp.2⟩,hpx⟩⟩
      change (x : Y) ∈ twoEndedPrismExtension C e
      rw [← hpx']
      exact (mem_twoEndedPrismExtension_iff e hends p).mpr (Or.inr hp.1)

def zeroDisk : CoreBall := ⟨0, by simp⟩
def lowerAxisTime : unitInterval := ⟨1/6, by constructor <;> norm_num⟩
def upperAxisTime : unitInterval := ⟨5/6, by constructor <;> norm_num⟩

/-- A fixed parametrization of the genuine axis from the lower to upper collar. -/
def axisPrismPath : Path (lowerAxisTime, zeroDisk) (upperAxisTime, zeroDisk) where
  toFun s := (⟨1/6 + (2/3 : ℝ) * (s : ℝ), by
      constructor <;> nlinarith [s.property.1,s.property.2]⟩,zeroDisk)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.add (continuous_const.mul continuous_subtype_val)
    · exact continuous_const
  source' := by
    apply Prod.ext
    · apply Subtype.ext
      norm_num [lowerAxisTime]
    · rfl
  target' := by
    apply Prod.ext
    · apply Subtype.ext
      norm_num [upperAxisTime]
    · rfl

theorem axisPrismPath_interior (s : unitInterval) :
    (0 : ℝ) < ((axisPrismPath s).1 : ℝ) ∧ ((axisPrismPath s).1 : ℝ) < 1 := by
  change 0 < 1/6 + (2/3 : ℝ) * (s : ℝ) ∧ 1/6 + (2/3 : ℝ) * (s : ℝ) < 1
  constructor <;> nlinarith [s.property.1,s.property.2]

structure ActualTwoEndedCover (C N : Set Y) (e : HandlePrism ≃ₜ B) where
  outer : Set N
  inner : Set N
  outerOpen : IsOpen outer
  innerOpen : IsOpen inner
  cover : outer ∪ inner = univ
  outerEquiv : C ≃ₕ outer
  outerPoint : ∀ x : C, ((outerEquiv x : N) : Y) = (x : Y)
  innerContractible : ContractibleSpace inner
  x₀ : N
  x₁ : N
  hx₀ : x₀ ∈ outer ∩ inner
  hx₁ : x₁ ∈ outer ∩ inner
  overlapRepresentative : ∀ z : ↑(outer ∩ inner),
    Joined z ⟨x₀,hx₀⟩ ∨ Joined z ⟨x₁,hx₁⟩
  axis : Path (⟨x₀,hx₀.2⟩ : inner) ⟨x₁,hx₁.2⟩
  axisTrace : ∀ t : unitInterval,
    (((axis t : inner) : N) : Y) = (e (axisPrismPath t) : Y)

/-- Every geometric premise of the two-overlap group theorem is produced from
the same original cut carrier, restoring prism and exact end trace. -/
noncomputable def actualTwoEndedCover [T2Space Y]
    (e : HandlePrism ≃ₜ B) (hC : IsClosed C) (hB : IsClosed B)
    (hcover : C ∪ B = N)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    ActualTwoEndedCover C N e := by
  have hCN : C ⊆ N := subset_union_left.trans hcover.subset
  have hBN : B ⊆ N := subset_union_right.trans hcover.subset
  let O := twoEndedPrismExtension C e
  have hON : O ⊆ N := union_subset hCN ((twoEndedPrismPart_subset e).trans hBN)
  let U := window N O
  let V := window N (prismBand e 0 1)
  let W₀ := window N (prismBand e 0 (1/3))
  let W₁ := window N (prismBand e (2/3) 1)
  have hW : U ∩ V = W₀ ∪ W₁ := overlap_eq_two_bands e hends
  have hW₀ : W₀ ⊆ U ∩ V := subset_union_left.trans hW.symm.subset
  have hW₁ : W₁ ⊆ U ∩ V := subset_union_right.trans hW.symm.subset
  have hPC₀ : IsPathConnected W₀ := by
    letI : ContractibleSpace W₀ := contractibleSpace_bandWindow e hBN 0 (1/3)
      (by norm_num) (by norm_num) (by norm_num)
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hPC₁ : IsPathConnected W₁ := by
    letI : ContractibleSpace W₁ := contractibleSpace_bandWindow e hBN (2/3) 1
      (by norm_num) (by norm_num) (by norm_num)
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  let x₀ : N := ⟨(e (lowerAxisTime,zeroDisk) : Y), hBN (e _).property⟩
  let x₁ : N := ⟨(e (upperAxisTime,zeroDisk) : Y), hBN (e _).property⟩
  have hx₀W : x₀ ∈ W₀ :=
    ⟨(lowerAxisTime,zeroDisk), by constructor <;> norm_num [lowerAxisTime], rfl⟩
  have hx₁W : x₁ ∈ W₁ :=
    ⟨(upperAxisTime,zeroDisk), by constructor <;> norm_num [upperAxisTime], rfl⟩
  have hx₀ : x₀ ∈ U ∩ V := hW₀ hx₀W
  have hx₁ : x₁ ∈ U ∩ V := hW₁ hx₁W
  let β : Path (⟨x₀,hx₀.2⟩ : V) ⟨x₁,hx₁.2⟩ := {
    toFun := fun s => ⟨⟨(e (axisPrismPath s) : Y), hBN (e _).property⟩,
      ⟨axisPrismPath s, axisPrismPath_interior s, rfl⟩⟩
    continuous_toFun :=
      ((continuous_subtype_val.comp (e.continuous.comp axisPrismPath.continuous)).subtype_mk _).subtype_mk _
    source' := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun p : HandlePrism => (e p : Y)) axisPrismPath.source
    target' := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun p : HandlePrism => (e p : Y)) axisPrismPath.target
  }
  let E : C ≃ₕ U := (twoEndedPrismHomotopyEquiv e hC hB hends).trans
    (carrierWindowHomeomorph hON).toHomotopyEquiv
  refine {
    outer := U
    inner := V
    outerOpen := isOpen_outerWindow e hcover hends
    innerOpen := ?_
    cover := outer_inner_cover e hcover
    outerEquiv := E
    outerPoint := fun _ => rfl
    innerContractible := contractibleSpace_bandWindow e hBN 0 1 (by norm_num) (by norm_num) (by norm_num)
    x₀ := x₀
    x₁ := x₁
    hx₀ := hx₀
    hx₁ := hx₁
    overlapRepresentative := ?_
    axis := β
    axisTrace := fun _ => rfl
  }
  · change IsOpen (window N (prismBand e 0 1))
    rw [innerWindow_eq_compl e hcover hends]
    exact (hC.preimage continuous_subtype_val).isOpen_compl
  · intro z
    have hz : (z : N) ∈ W₀ ∪ W₁ := hW.subset z.property
    rcases hz with hz | hz
    · exact Or.inl (((hPC₀.joinedIn z hz x₀ hx₀W).mono hW₀).joined_subtype)
    · exact Or.inr (((hPC₁.joinedIn z hz x₁ hx₁W).mono hW₁).joined_subtype)

end RauzyN4.TwoEndedPrismCover
