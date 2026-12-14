import LiuLiuMath.CRC.Crossings
import Mathlib.LinearAlgebra.FreeModule.PID
/-!
# Divisibility from a packet of substituted words

The theorem uses only geometric data, a rank bound for the integer incidence
map, and common crossings of finite patches. It does not assume existence of
any chain module or an integer population factorization.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
variable {L T A : Type*} [AddCommGroup L] [AddAction L T] {c : ℕ}
  (S : Tiles L T A)

def Fits (P : Patch L A c) (r : ℝ) : Prop :=
  S.Meet (S.expand P) (S.ρ*r) P r ∧
  ∀ i, S.Meet (S.expand P) (S.ρ*r)
    (S.expand (slide (S.ℓ i) P)) (S.ρ * (S.D.len (S.ℓ i) + r))

theorem of_relations [Finite A]
    (rank : Module.finrank ℤ (incidence S.σ).range ≤ Module.finrank ℤ L)
    (x : Chain L T) (hc : 0 < c) (weight : aug L x.1 = c) (tail : S.D.Ends x.2 1)
    (hs : S.F x - x ∈ S.E) (hcut : ∀ i, S.F (x - X (S.ℓ i) • x) ∈ S.E)
    (d b : ℕ) (cover : ∀ v, ∃ w, S.B w = (d ^ b) • v) :
    ∃ k : ℕ, c ∣ d ^ k := by
  let : LinearOrder L := LinearOrder.lift' S.D.len S.D.faithful
  let : IsOrderedAddMonoid L :=
    Function.Injective.isOrderedAddMonoid S.D.len (map_add _) (fun {_ _} => Iff.rfl)
  let : Module.Finite ℤ L :=
    Module.Finite.of_surjective (lengthMap S.ℓ) (length_onto S.ℓ S.gen)
  obtain ⟨C,hC⟩ := counts_of_rank S.ℓ S.gen S.B S.inj S.σ S.lengths rank
  let G : Frame L T A := {
    axis := S.D
    B := S.B
    down := S.down
    cov := S.cov
    ℓ := S.ℓ
    gen := S.gen
    label := S.label
    bounded := fun i => ⟨⟨0, fun t ht => S.support i t (Or.inl ht)⟩,
      ⟨_, fun t ht => S.support i t (Or.inr ht)⟩⟩
    σ := S.σ
    lengths := S.lengths
    refineTile := S.refineTile
    C := C
    counts := hC
    raw := x
    c := c
    pos := hc
    weight := weight
    full := tail
    step := hs
    cut := hcut }
  exact G.divisibility d b cover

theorem packet_dvd [Finite A]
    (rank : Module.finrank ℤ (incidence S.σ).range ≤ Module.finrank ℤ L)
    (P : Patch L A c) (r : ℝ) (hc : 0 < c) (h : S.Fits P r) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  have hs : S.F (S.ray P r) - S.ray P r ∈ S.E := by
    rw [S.expand_ray]
    exact S.meeting h.1
  have hcut (i : A) : S.F (S.ray P r - X (S.ℓ i) • S.ray P r) ∈ S.E := by
    rw [map_sub, S.shift_ray, S.expand_ray, S.expand_ray]
    exact S.meeting (h.2 i)
  exact S.of_relations rank _ hc (S.weight P r) (S.full P r) hs hcut
    (absNorm S.ρ) 1 (fun v => by
    rw [pow_one]
    exact norm_coverage S.D.len S.D.faithful S.B S.ρ S.scale v)

theorem packet_one [Finite A]
    (rank : Module.finrank ℤ (incidence S.σ).range ≤ Module.finrank ℤ L)
    (P : Patch L A c) (r : ℝ) (hc : 0 < c) (h : S.Fits P r)
    (unit : absNorm S.ρ = 1) : c = 1 := by
  obtain ⟨k,hk⟩ := S.packet_dvd rank P r hc h
  rw [unit,one_pow] at hk
  exact Nat.eq_one_of_dvd_one hk

end LiuLiuMath.CRC.Tiles
