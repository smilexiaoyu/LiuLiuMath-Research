import LiuLiuMath.CRC.Blocks

/-!
# Two independent choices of level

First stabilize a ray and only then translate it by fixed length generators.
The second level also absorbs any transient rank of the incidence matrix.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
open Filter
variable {L T A : Type*} [AddCommGroup L] [AddAction L T] {c : ℕ}
  (S : Tiles L T A)

def level (n : ℕ) (P : Patch L A c) := S.expand^[n] P
def height (n : ℕ) (r : ℝ) := S.ρ ^ n * r

def Common (P : Patch L A c) (r : ℝ) (Q : Patch L A c) (s : ℝ) : Prop :=
  ∃ n, S.Meet (S.level n P) (S.height n r) (S.level n Q) (S.height n s)

lemma iterate_ray (n : ℕ) (P : Patch L A c) (r : ℝ) :
    itHom S.F n (S.ray P r) = S.ray (S.level n P) (S.height n r) := by
  induction n with
  | zero =>
    rw [height,pow_zero,one_mul]
    rfl
  | succ n ih =>
    rw [S.next,ih,S.expand_ray]
    simp only [level,height,Function.iterate_succ_apply',pow_succ',mul_assoc]

lemma common_diff {P Q : Patch L A c} {r s : ℝ} (h : S.Common P r Q s) :
    ∀ᶠ n in atTop, itHom S.F n (S.ray P r - S.ray Q s) ∈ S.E := by
  obtain ⟨k,hk⟩ := h
  filter_upwards [eventually_ge_atTop k] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [map_sub,S.iterate_ray,S.iterate_ray]
    exact S.meeting hk
  | succ n _ ih =>
    rw [S.next]
    exact S.persists _ ih

lemma fix_ray {P : Patch L A c} {r : ℝ}
    (h : S.Common (S.expand P) (S.ρ * r) P r) :
    ∃ j, S.F (S.ray (S.level j P) (S.height j r)) -
      S.ray (S.level j P) (S.height j r) ∈ S.E := by
  obtain ⟨j,hj⟩ := (S.common_diff h).exists
  rw [map_sub,← S.expand_ray] at hj
  refine ⟨j,?_⟩
  rw [← S.iterate_ray,← S.next]
  exact hj

lemma compare_shifts {P : Patch L A c} {r : ℝ}
    (h : ∀ i, S.Common P r (slide (S.ℓ i) P) (S.D.len (S.ℓ i) + r))
    [Finite A] :
    ∀ᶠ n in atTop, ∀ i, itHom S.F n (S.ray P r - X (S.ℓ i) • S.ray P r) ∈ S.E := by
  apply eventually_all.mpr
  intro i
  simp only [S.shift_ray]
  exact S.common_diff (h i)

/-- Only eventual rank and eventual meetings are required, and the norm
is that of the given scaling, before passing to a simultaneous block. -/
theorem eventual_dvd [Finite A]
    (rank : ∃ b, Module.finrank ℤ (incidence (blockWord S.σ b)).range ≤ Module.finrank ℤ L)
    (P : Patch L A c) (r : ℝ) (hc : 0 < c)
    (step : S.Common (S.expand P) (S.ρ * r) P r)
    (shifts : ∀ j i, S.Common (S.level j P) (S.height j r)
      (slide (S.ℓ i) (S.level j P)) (S.D.len (S.ℓ i) + S.height j r)) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  obtain ⟨b,hb⟩ := rank
  obtain ⟨j,hj⟩ := S.fix_ray step
  obtain ⟨n,hn,hcut⟩ := ((eventually_ge_atTop b).and (S.compare_shifts (shifts j))).exists
  let x := S.ray (S.level j P) (S.height j r)
  have hs : (S.block n).F x - x ∈ (S.block n).E := by
    change inflate (itHom S.B n) (S.down^[n]) x - x ∈ S.E
    rw [S.inflate_iter]
    exact S.steady x hj _
  have htr (i : A) : (S.block n).F (x - X ((S.block n).ℓ i) • x) ∈ (S.block n).E := by
    change inflate (itHom S.B n) (S.down^[n]) (x - X (S.ℓ i) • x) ∈ S.E
    rw [S.inflate_iter]
    exact hcut i
  exact (S.block n).of_relations ((rank_mono S.σ hn).trans hb) x hc
    (S.weight _ _) (S.full _ _) hs htr (absNorm S.ρ) n
    (cover_iterate S.B (absNorm S.ρ)
      (norm_coverage S.D.len S.D.faithful S.B S.ρ S.scale) n)

end LiuLiuMath.CRC.Tiles
