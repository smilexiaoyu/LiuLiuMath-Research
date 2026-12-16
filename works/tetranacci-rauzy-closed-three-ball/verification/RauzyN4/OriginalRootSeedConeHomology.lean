import RauzyN4.DowkerOneComponentCones
import RauzyN4.OriginalRootSeedConeCertificates

/-! Transfer the checked numerical seed certificates to the SAME actual
HitRelation and fill every integer relation cycle in each non-cyclic regime. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 20000000

variable (r : Fin 12) (x : rootContact r) (p : ℕ)
variable (hp : seedHitCells r x = maskCells r p)

def survivorMask (a : ℕ) (ha : a ∈ survivingCodes r p) : SurvivingSeedMask r p :=
  ⟨⟨a,surviving_code_bound r p a ha⟩,(List.mem_filter.mp ha).2⟩
def avoiderMask (a : ℕ) (ha : a ∈ avoidingCodes r p) : AvoidingSeedMask r p :=
  ⟨⟨a,avoiding_code_bound r p a ha⟩,(List.mem_filter.mp ha).2⟩

def vertexCode (a : HitVertex r x 0) : ℕ :=
  ((seedHitEquiv r x p hp) a.val).val.val

theorem vertexCode_mem (a : HitVertex r x 0) :
    vertexCode r x p hp a ∈ survivingCodes r p := by
  let m := (seedHitEquiv r x p hp) a.val
  have hm := m.property
  have he : m.val.val ∈ exactMasks r := by
    simpa only [survivingHitMask,decide_eq_true_eq] using (And.left
      (show m.val.val ∈ exactMasks r ∧ Disjoint (maskCells r m.val.val) (maskCells r p) by
        simpa only [survivingHitMask,decide_eq_true_eq] using hm))
  exact List.mem_filter.mpr ⟨he,hm⟩

def vertexOfCode (a : ℕ) (ha : a ∈ survivingCodes r p) : HitVertex r x 0 :=
  let C := (seedHitEquiv r x p hp).symm (survivorMask r p a ha)
  ⟨C,C.val,Finset.Subset.rfl⟩

@[simp] theorem vertexCode_ofCode (a : ℕ) (ha : a ∈ survivingCodes r p) :
    vertexCode r x p hp (vertexOfCode r x p hp a ha) = a := by
  change ((seedHitEquiv r x p hp)
    ((seedHitEquiv r x p hp).symm (survivorMask r p a ha))).val.val = a
  rw [Equiv.apply_symm_apply]
  rfl

theorem vertexCode_injective : Function.Injective (vertexCode r x p hp) := by
  intro a b hab
  apply Subtype.ext
  apply (seedHitEquiv r x p hp).injective
  apply Subtype.ext
  exact Fin.ext hab

@[simp] theorem vertexOfCode_code (a : HitVertex r x 0) :
    vertexOfCode r x p hp (vertexCode r x p hp a) (vertexCode_mem r x p hp a) = a := by
  apply vertexCode_injective r x p hp
  exact vertexCode_ofCode r x p hp _ _

theorem avoider_code_mem (B : AvoidingLabel r x 0) :
    ((seedAvoidingEquiv r x p hp) B).val.val ∈ avoidingCodes r p := by
  let m := (seedAvoidingEquiv r x p hp) B
  have hm := m.property
  have he : m.val.val ∈ positiveSeedMasks r :=
    ((show m.val.val ∈ positiveSeedMasks r ∧
      Disjoint (maskCells r m.val.val) (maskCells r p) by
      simpa only [avoidingSeedMask,decide_eq_true_eq] using hm)).1
  exact List.mem_filter.mpr ⟨he,hm⟩

theorem actualCommon_iff_codes (a b : HitVertex r x 0) :
    DowkerOne.Common (HitRelation r x 0) a b ↔
      PairCode r p (vertexCode r x p hp a) (vertexCode r x p hp b) := by
  constructor
  · rintro ⟨B,ha,hb⟩
    exact ⟨_,avoider_code_mem r x p hp B,
      (seed_relation_equivalences_preserve_incidence r x p hp a.val B).mp ha,
      (seed_relation_equivalences_preserve_incidence r x p hp b.val B).mp hb⟩
  · rintro ⟨u,hu,ha,hb⟩
    let B := (seedAvoidingEquiv r x p hp).symm (avoiderMask r p u hu)
    have hc : ((seedAvoidingEquiv r x p hp) B).val.val = u := by
      simp only [B,Equiv.apply_symm_apply]
      rfl
    refine ⟨B,?_,?_⟩
    · apply (seed_relation_equivalences_preserve_incidence r x p hp a.val B).mpr
      simpa only [vertexCode,hc] using ha
    · apply (seed_relation_equivalences_preserve_incidence r x p hp b.val B).mpr
      simpa only [vertexCode,hc] using hb

theorem actualTriple_iff_codes (a b c : HitVertex r x 0) :
    DowkerOne.Triple (HitRelation r x 0) a b c ↔
      TripleCode r p (vertexCode r x p hp a) (vertexCode r x p hp b)
        (vertexCode r x p hp c) := by
  constructor
  · rintro ⟨B,ha,hb,hc⟩
    exact ⟨_,avoider_code_mem r x p hp B,
      (seed_relation_equivalences_preserve_incidence r x p hp a.val B).mp ha,
      (seed_relation_equivalences_preserve_incidence r x p hp b.val B).mp hb,
      (seed_relation_equivalences_preserve_incidence r x p hp c.val B).mp hc⟩
  · rintro ⟨u,hu,ha,hb,hc⟩
    let B := (seedAvoidingEquiv r x p hp).symm (avoiderMask r p u hu)
    have he : ((seedAvoidingEquiv r x p hp) B).val.val = u := by
      simp only [B,Equiv.apply_symm_apply]
      rfl
    refine ⟨B,?_,?_,?_⟩
    · apply (seed_relation_equivalences_preserve_incidence r x p hp a.val B).mpr
      simpa only [vertexCode,he] using ha
    · apply (seed_relation_equivalences_preserve_incidence r x p hp b.val B).mpr
      simpa only [vertexCode,he] using hb
    · apply (seed_relation_equivalences_preserve_incidence r x p hp c.val B).mpr
      simpa only [vertexCode,he] using hc

variable (hex : p ∈ exactMasks r) (hnon : ¬ seedCyclicRegime r p)

def originalComponentCones : DowkerOne.ComponentCones (HitRelation r x 0) where
  center a := vertexOfCode r x p hp (centerCode r p (vertexCode r x p hp a))
    ((seed_cones_checked r p hex hnon _ (vertexCode_mem r x p hp a)).1)
  joined a := by
    apply (actualCommon_iff_codes r x p hp _ _).mpr
    rw [vertexCode_ofCode]
    have hh := (actualCommon_iff_codes r x p hp a a).mp (DowkerOne.common_self _ a)
    obtain ⟨u,hu,hc,ha,_⟩ :=
      (seed_cones_checked r p hex hnon _ (vertexCode_mem r x p hp a)).2
        _ (vertexCode_mem r x p hp a) hh |>.2
    exact ⟨u,hu,hc,ha⟩
  centers_agree e := by
    apply vertexCode_injective r x p hp
    rw [vertexCode_ofCode,vertexCode_ofCode]
    exact (seed_cones_checked r p hex hnon _ (vertexCode_mem r x p hp e.a)).2
      _ (vertexCode_mem r x p hp e.b)
        ((actualCommon_iff_codes r x p hp e.a e.b).mp e.common) |>.1
  triangles e := by
    apply (actualTriple_iff_codes r x p hp _ _ _).mpr
    rw [vertexCode_ofCode]
    exact (seed_cones_checked r p hex hnon _ (vertexCode_mem r x p hp e.a)).2
      _ (vertexCode_mem r x p hp e.b)
        ((actualCommon_iff_codes r x p hp e.a e.b).mp e.common) |>.2

include p hp hex hnon in
theorem original_seed_H1_zero_of_noncyclic : Subsingleton (hitSimplicialH1 r x 0) :=
  (originalComponentCones r x p hp hex hnon).simplicialH1_subsingleton

end RauzyN4.PunctureGeometry.SeedHit
