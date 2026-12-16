import RauzyN4.OriginalRootSeedFiniteIncidence

/-! Exact finite coordinate equivalences for both sides of the original seed
HitBelow relation, for each actual deleted-point complete hit mask. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 20000000

def codeCells (r : Fin 12) (S : Finset Cell) : ℕ :=
  encode (rootCover r).members ((rootCover r).members.filter (fun c => decide (c ∈ S)))

theorem codeCells_spec (r : Fin 12) (S : Finset Cell)
    (hS : ∀ c ∈ S, c ∈ (rootCover r).members) : maskCells r (codeCells r S) = S := by
  let L := (rootCover r).members
  let A := L.filter (fun c => decide (c ∈ S))
  have h := select_encode_same L A (fun c hc => (List.mem_filter.mp hc).1)
  change A.toFinset = (select L (encode L A)).toFinset at h
  change (select L (encode L A)).toFinset = S
  rw [← h]
  ext c
  simp only [List.mem_toFinset,A,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun hc => hc.2,fun hc => ⟨hS c hc,hc⟩⟩

theorem codeCells_mask_table : ∀ (r : Fin 12) (m : Fin 32),
    m.val < 2^(rootCover r).members.length → codeCells r (maskCells r m.val) = m.val := by
  decide +kernel

theorem codeCells_mask (r : Fin 12) (m : Fin (2^(rootCover r).members.length)) :
    codeCells r (maskCells r m.val) = m.val := by
  have hb : m.val < 32 := lt_of_lt_of_le m.isLt
    (Nat.pow_le_pow_right (by norm_num : 1 ≤ (2:ℕ)) (seed_length_bound r))
  exact codeCells_mask_table r ⟨m.val,hb⟩ m.isLt

def seedLabelCode {r : Fin 12} (B : RootCovers.Label r 0) :
    Fin (2^(rootCover r).members.length) := ⟨codeCells r (labelCells B),encode_bound _ _⟩

theorem seedLabelCode_spec {r : Fin 12} (B : RootCovers.Label r 0) :
    maskCells r (seedLabelCode B).val = labelCells B := by
  apply codeCells_spec
  intro c hc
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hc
  exact d.property

theorem labelCells_injective (r : Fin 12) : Function.Injective (@labelCells r) := by
  intro A B h
  apply Subtype.ext
  change A.val.image Subtype.val = B.val.image Subtype.val at h
  exact Finset.Subset.antisymm
    ((image_subtype_subset_iff A.val B.val).mp (fun c hc => h ▸ hc))
    ((image_subtype_subset_iff B.val A.val).mp (fun c hc => h.symm ▸ hc))

theorem seedLabelCode_injective (r : Fin 12) : Function.Injective (@seedLabelCode r) := by
  intro A B h
  apply labelCells_injective r
  exact (seedLabelCode_spec A).symm.trans
    ((congrArg (fun k => maskCells r k.val) h).trans (seedLabelCode_spec B))

abbrev SurvivingSeedMask (r : Fin 12) (p : ℕ) :=
  {m : Fin (2^(rootCover r).members.length) // survivingHitMask r p m.val = true}
abbrev AvoidingSeedMask (r : Fin 12) (p : ℕ) :=
  {b : Fin (2^(rootCover r).members.length) // avoidingSeedMask r p b.val = true}

def hitCode (r : Fin 12) (x : rootContact r) (p : ℕ)
    (hp : seedHitCells r x = maskCells r p) (C : RealizedHitLabel r x 0) :
    SurvivingSeedMask r p :=
  ⟨seedLabelCode C.val.val,(seed_deleted_hit_classification r x p hp _).mp
    ⟨C,(seedLabelCode_spec C.val.val).symm⟩⟩

def avoidingCode (r : Fin 12) (x : rootContact r) (p : ℕ)
    (hp : seedHitCells r x = maskCells r p) (B : AvoidingLabel r x 0) :
    AvoidingSeedMask r p :=
  ⟨seedLabelCode B.val,(seed_avoiding_label_classification r x p hp _).mp
    ⟨B,(seedLabelCode_spec B.val).symm⟩⟩

def seedHitEquiv (r : Fin 12) (x : rootContact r) (p : ℕ)
    (hp : seedHitCells r x = maskCells r p) :
    RealizedHitLabel r x 0 ≃ SurvivingSeedMask r p :=
  Equiv.ofBijective (hitCode r x p hp) (by
    constructor
    · intro A B h
      apply Subtype.ext
      apply Subtype.ext
      apply seedLabelCode_injective r
      exact congrArg Subtype.val h
    · intro m
      obtain ⟨C,hC⟩ := (seed_deleted_hit_classification r x p hp m.val).mpr m.property
      refine ⟨C,Subtype.ext ?_⟩
      apply Fin.ext
      change codeCells r (labelCells C.val.val) = m.val.val
      rw [show labelCells C.val.val = maskCells r m.val.val from hC]
      exact codeCells_mask r m.val)

def seedAvoidingEquiv (r : Fin 12) (x : rootContact r) (p : ℕ)
    (hp : seedHitCells r x = maskCells r p) :
    AvoidingLabel r x 0 ≃ AvoidingSeedMask r p :=
  Equiv.ofBijective (avoidingCode r x p hp) (by
    constructor
    · intro A B h
      apply Subtype.ext
      apply seedLabelCode_injective r
      exact congrArg Subtype.val h
    · intro b
      obtain ⟨B,hB⟩ := (seed_avoiding_label_classification r x p hp b.val).mpr b.property
      refine ⟨B,Subtype.ext ?_⟩
      apply Fin.ext
      change codeCells r (labelCells B.val) = b.val.val
      rw [hB]
      exact codeCells_mask r b.val)

theorem seed_relation_equivalences_preserve_incidence (r : Fin 12)
    (x : rootContact r) (p : ℕ) (hp : seedHitCells r x = maskCells r p)
    (C : RealizedHitLabel r x 0) (B : AvoidingLabel r x 0) :
    HitBelow C B ↔ seedIncidence r ((seedHitEquiv r x p hp) C).val.val
      ((seedAvoidingEquiv r x p hp) B).val.val = true := by
  exact seed_incidence_exact C B _ _ (seedLabelCode_spec C.val.val).symm
    (seedLabelCode_spec B.val).symm

end RauzyN4.PunctureGeometry.SeedHit
