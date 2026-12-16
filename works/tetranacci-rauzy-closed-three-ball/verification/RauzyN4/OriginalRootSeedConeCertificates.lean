import RauzyN4.OriginalRootSeedExactHitAtlas

/-! Kernel-checked component-cone certificates of actual seed deletion masks.
This is not an all-scale stabilization or punctured-root H1 assertion. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def survivingCodes (r : Fin 12) (p : ℕ) : List ℕ :=
  (exactMasks r).filter (fun a => survivingHitMask r p a)
def avoidingCodes (r : Fin 12) (p : ℕ) : List ℕ :=
  (positiveSeedMasks r).filter (fun a => avoidingSeedMask r p a)
def PairCode (r : Fin 12) (p a b : ℕ) : Prop :=
  ∃ u ∈ avoidingCodes r p, seedIncidence r a u = true ∧ seedIncidence r b u = true
def TripleCode (r : Fin 12) (p a b c : ℕ) : Prop :=
  ∃ u ∈ avoidingCodes r p, seedIncidence r a u = true ∧
    seedIncidence r b u = true ∧ seedIncidence r c u = true

def seedCyclicRegime (r : Fin 12) (p : ℕ) : Prop := (r = 5 ∨ r = 6) ∧ p = 2
instance (r : Fin 12) (p : ℕ) : Decidable (seedCyclicRegime r p) := by
  unfold seedCyclicRegime
  infer_instance

def centerRows : Fin 12 → List (ℕ × List (ℕ × ℕ)) := ![[(1,[(2,2),(4,2),(6,2)]),(2,[(1,1),(4,1),(5,1)]),(4,[(1,1),(2,1)]),(5,[(2,2)]),(6,[(1,1)]),(7,[])],[(1,[(2,2)]),(2,[(1,1)]),(3,[])],[(1,[])],[(1,[(2,2),(4,2),(6,2),(8,2),(10,2),(12,2),(14,2)]),(2,[(1,1),(4,4),(8,4),(12,4)]),(3,[(4,4),(8,4),(12,4)]),(4,[(1,2),(2,2),(3,2),(8,2),(10,2)]),(6,[(1,1),(8,8)]),(8,[(1,2),(2,2),(3,2),(4,2),(6,2)]),(10,[(1,1),(4,4)]),(12,[(1,1),(2,1),(3,1)]),(14,[(1,1)])],[(1,[(2,2),(4,2),(6,2)]),(2,[(1,1),(4,4)]),(3,[(4,4)]),(4,[(1,1),(2,1),(3,1)]),(6,[(1,1)])],[(1,[(2,2),(4,2),(8,2),(10,2),(12,2),(16,2),(18,2),(24,2),(26,2)]),(2,[(1,1),(4,4),(8,8),(12,12),(16,16),(24,24)]),(3,[(4,8),(8,8),(12,8),(16,8),(24,8)]),(4,[(1,2),(2,2),(3,2),(8,2),(10,2),(16,2),(18,2),(19,2),(24,2),(26,2)]),(8,[(1,1),(2,1),(3,1),(4,1),(16,1),(18,1),(19,1)]),(10,[(1,1),(4,1),(16,1)]),(12,[(1,1),(2,1),(3,1),(16,1),(18,1),(19,1)]),(15,[(16,16)]),(16,[(1,1),(2,1),(3,1),(4,1),(8,1),(10,1),(12,1),(15,1)]),(18,[(1,1),(4,1),(8,1),(12,1)]),(19,[(4,4),(8,4),(12,4)]),(24,[(1,1),(2,1),(3,1),(4,1)]),(26,[(1,1),(4,1)])],[(1,[(2,2),(4,2),(8,2),(10,2),(12,2),(16,2),(18,2),(24,2),(26,2)]),(2,[(1,1),(4,4),(8,8),(12,12),(16,16),(24,24)]),(3,[(4,8),(8,8),(12,8),(16,8),(24,8)]),(4,[(1,2),(2,2),(3,2),(8,2),(10,2),(16,2),(18,2),(19,2),(24,2),(26,2)]),(8,[(1,1),(2,1),(3,1),(4,1),(16,1),(18,1),(19,1)]),(10,[(1,1),(4,1),(16,1)]),(12,[(1,1),(2,1),(3,1),(16,1),(18,1),(19,1)]),(15,[(16,16)]),(16,[(1,1),(2,1),(3,1),(4,1),(8,1),(10,1),(12,1),(15,1)]),(18,[(1,1),(4,1),(8,1),(12,1)]),(19,[(4,4),(8,4),(12,4)]),(24,[(1,1),(2,1),(3,1),(4,1)]),(26,[(1,1),(4,1)])],[(1,[(2,2),(4,2),(6,2)]),(2,[(1,1),(4,4)]),(3,[(4,4)]),(4,[(1,1),(2,1),(3,1)]),(6,[(1,1)])],[(1,[(2,2),(4,2),(6,2),(8,2),(10,2),(12,2),(14,2)]),(2,[(1,1),(4,4),(8,4),(12,4)]),(3,[(4,4),(8,4),(12,4)]),(4,[(1,2),(2,2),(3,2),(8,2),(10,2)]),(6,[(1,1),(8,8)]),(8,[(1,2),(2,2),(3,2),(4,2),(6,2)]),(10,[(1,1),(4,4)]),(12,[(1,1),(2,1),(3,1)]),(14,[(1,1)])],[(1,[])],[(1,[(2,2)]),(2,[(1,1)]),(3,[])],[(1,[(2,2),(4,2),(6,2)]),(2,[(1,1),(4,1),(5,1)]),(4,[(1,1),(2,1)]),(5,[(2,2)]),(6,[(1,1)]),(7,[])]]

def centerCode (r : Fin 12) (p a : ℕ) : ℕ :=
  (((centerRows r).lookup p).getD []).lookup a |>.getD a

def ConeRow (r : Fin 12) (p : ℕ) : Prop :=
  ∀ a ∈ survivingCodes r p,
    centerCode r p a ∈ survivingCodes r p ∧
    ∀ b ∈ survivingCodes r p, PairCode r p a b →
      centerCode r p a = centerCode r p b ∧
      TripleCode r p (centerCode r p a) a b

instance (r : Fin 12) (p a b : ℕ) : Decidable (PairCode r p a b) := by
  unfold PairCode
  infer_instance
instance (r : Fin 12) (p a b c : ℕ) : Decidable (TripleCode r p a b c) := by
  unfold TripleCode
  infer_instance
instance (r : Fin 12) (p : ℕ) : Decidable (ConeRow r p) := by
  unfold ConeRow
  infer_instance

theorem seed_cones_checked : ∀ (r : Fin 12) (p : ℕ),
    p ∈ exactMasks r → ¬ seedCyclicRegime r p → ConeRow r p := by decide +kernel

theorem seed_mask_bounds_checked : ∀ r : Fin 12,
    (∀ m ∈ exactMasks r, m < 2^(rootCover r).members.length) ∧
    (∀ m ∈ positiveSeedMasks r, m < 2^(rootCover r).members.length) := by decide +kernel

theorem surviving_code_bound (r : Fin 12) (p a : ℕ)
    (ha : a ∈ survivingCodes r p) : a < 2^(rootCover r).members.length :=
  (seed_mask_bounds_checked r).1 a (List.mem_filter.mp ha).1

theorem avoiding_code_bound (r : Fin 12) (p a : ℕ)
    (ha : a ∈ avoidingCodes r p) : a < 2^(rootCover r).members.length :=
  (seed_mask_bounds_checked r).2 a (List.mem_filter.mp ha).1

end RauzyN4.PunctureGeometry.SeedHit
