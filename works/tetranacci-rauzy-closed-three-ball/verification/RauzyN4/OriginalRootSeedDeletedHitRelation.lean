import RauzyN4.OriginalRootSeedHitClassification

/-! Kernel-checked finite deleted-point hit data at the initial original
occurrence stage. No target homology group is supplied as a premise. The
parameter p records the actual deleted point's COMPLETE seed hit mask. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 20000000

def maskCells (r : Fin 12) (m : ℕ) : Finset Cell :=
  (select (rootCover r).members m).toFinset

def labelCells {r : Fin 12} (B : RootCovers.Label r 0) : Finset Cell :=
  B.val.image Subtype.val

theorem image_subtype_subset_iff {r : Fin 12}
    (A B : Finset (RootCovers.Member r 0)) :
    A.image Subtype.val ⊆ B.image Subtype.val ↔ A ⊆ B := by
  constructor
  · intro h c hc
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (h (Finset.mem_image.mpr ⟨c,hc,rfl⟩))
    have hdc : d = c := Subtype.ext he
    rwa [hdc] at hd
  · exact fun h => Finset.image_subset_image h

theorem image_subtype_disjoint_iff {r : Fin 12}
    (A B : Finset (RootCovers.Member r 0)) :
    Disjoint (A.image Subtype.val) (B.image Subtype.val) ↔ Disjoint A B := by
  rw [Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · intro h c ha hb
    exact h (Finset.mem_image.mpr ⟨c,ha,rfl⟩) (Finset.mem_image.mpr ⟨c,hb,rfl⟩)
  · intro h c ha hb
    obtain ⟨aa,haa,hea⟩ := Finset.mem_image.mp ha
    obtain ⟨bb,hbb,heb⟩ := Finset.mem_image.mp hb
    have he' : bb = aa := Subtype.ext (heb.trans hea.symm)
    exact h haa (he' ▸ hbb)

theorem label_avoidance_cells (r : Fin 12) (x : rootContact r)
    (B : RootCovers.Label r 0) :
    x ∉ RootCovers.envelope r 0 B ↔ Disjoint (labelCells B) (seedHitCells r x) :=
  (avoids_envelope_iff_disjoint_hitSet r 0 B x).trans
    (image_subtype_disjoint_iff B.val (rootHitSet r 0 x)).symm

def realizedCells {r : Fin 12} {x : rootContact r}
    (C : RealizedHitLabel r x 0) : Finset Cell := labelCells C.val.val

theorem realizedCells_witness {r : Fin 12} {x : rootContact r}
    (C : RealizedHitLabel r x 0) :
    ∃ y : Puncture r x, realizedCells C = seedHitCells r y.val := by
  obtain ⟨y,hy⟩ := realizedHitLabel_has_witness C
  refine ⟨y,?_⟩
  change C.val.val.val.image Subtype.val = (rootHitSet r 0 y.val).image Subtype.val
  rw [hy]
  rfl

theorem realizedCells_disjoint {r : Fin 12} {x : rootContact r}
    (C : RealizedHitLabel r x 0) : Disjoint (realizedCells C) (seedHitCells r x) :=
  (label_avoidance_cells r x C.val.val).mp C.val.property

theorem exact_disjoint_hit_realized (r : Fin 12) (x y : rootContact r)
    (hd : Disjoint (seedHitCells r y) (seedHitCells r x)) :
    ∃ C : RealizedHitLabel r x 0, realizedCells C = seedHitCells r y := by
  have hxy : y ≠ x := by
    intro h; subst y
    obtain ⟨c,hc⟩ := seedHitCells_nonempty r x
    exact Finset.disjoint_left.mp hd hc hc
  have hav : x ∉ RootCovers.envelope r 0 (exactHitLabel r 0 y) :=
    (label_avoidance_cells r x (exactHitLabel r 0 y)).mpr hd
  let B : AvoidingLabel r x 0 := ⟨exactHitLabel r 0 y,hav⟩
  exact ⟨⟨B,⟨⟨y,hxy⟩,rfl⟩⟩,rfl⟩

/-- Executable finite deleted-mask test; no continuum witness appears in it. -/
def survivingHitMask (r : Fin 12) (p m : ℕ) : Bool :=
  decide (m ∈ exactMasks r ∧ Disjoint (maskCells r m) (maskCells r p))

theorem seed_deleted_hit_classification (r : Fin 12) (x : rootContact r)
    (p : ℕ) (hp : seedHitCells r x = maskCells r p)
    (m : Fin (2^(rootCover r).members.length)) :
    (∃ C : RealizedHitLabel r x 0, realizedCells C = maskCells r m.val) ↔
      survivingHitMask r p m.val = true := by
  rw [survivingHitMask,decide_eq_true_eq]
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨y,hy⟩ := realizedCells_witness C
    have hm : (seedStratum r m.val).Nonempty := ⟨y.val,hy.symm.trans hC⟩
    refine ⟨(seed_exact_hit_classification r m).mp hm,?_⟩
    simpa only [hC,hp] using realizedCells_disjoint C
  · rintro ⟨hm,hd⟩
    obtain ⟨y,hy⟩ := (seed_exact_hit_classification r m).mpr hm
    have hy' : seedHitCells r y = maskCells r m.val := hy
    have hdis : Disjoint (seedHitCells r y) (seedHitCells r x) := by rwa [hy',hp]
    obtain ⟨C,hC⟩ := exact_disjoint_hit_realized r x y hdis
    exact ⟨C,hC.trans hy'⟩

def seedIncidence (r : Fin 12) (m b : ℕ) : Bool :=
  decide (maskCells r m ⊆ maskCells r b)

theorem seed_incidence_exact {r : Fin 12} {x : rootContact r}
    (C : RealizedHitLabel r x 0) (B : AvoidingLabel r x 0)
    (m b : ℕ) (hC : realizedCells C = maskCells r m)
    (hB : labelCells B.val = maskCells r b) :
    HitBelow C B ↔ seedIncidence r m b = true := by
  rw [seedIncidence,decide_eq_true_eq,← hC,← hB]
  exact (image_subtype_subset_iff C.val.val.val B.val.val).symm

end RauzyN4.PunctureGeometry.SeedHit
