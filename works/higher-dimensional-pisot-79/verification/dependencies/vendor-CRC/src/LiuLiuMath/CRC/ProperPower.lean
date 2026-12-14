import LiuLiuMath.CRC.FibrePower
import LiuLiuMath.CRC.Growth

/-!
# A power-of-norm theorem for proper substituted packets

The dimension condition refers to letter weights modulo local potential
differences. The fibre belongs to a specified compact phase factor.
The existence of the packet and the local comparison hypotheses are
explicit. This theorem does not construct these from a raw substitution.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Tiles
variable {L T A G Y : Type*} [AddCommGroup L] [AddAction L T] (S : Tiles L T A)

theorem length_commutes (x : A →₀ ℤ) :
    lengthMap S.ℓ (incidence S.σ x) = S.B (lengthMap S.ℓ x) := by
  have e : (lengthMap S.ℓ).comp (incidence S.σ) =
      S.B.toIntLinearMap.comp (lengthMap S.ℓ) := by
    apply Finsupp.lhom_ext
    intro i n
    change lengthMap S.ℓ (incidence S.σ (Finsupp.single i n)) =
      S.B (lengthMap S.ℓ (Finsupp.single i n))
    have h : lengthMap S.ℓ (Finsupp.single i n) = n • S.ℓ i := by
      simp [lengthMap,Finsupp.lift_apply]
    rw [incidence_single,h,map_zsmul,length_pop,S.lengths,map_zsmul]
  exact LinearMap.congr_fun e x

variable [Finite A]

theorem rank_of_letter_classes (hρ : 1 < S.ρ) (hd : absNorm S.ρ ≠ 0)
    (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    (dim : Module.finrank ℚ (LetterClasses S.σ) ≤ Module.finrank ℤ L) :
    ∃ b, Module.finrank ℤ (incidence (blockWord S.σ b)).range ≤ Module.finrank ℤ L := by
  let : LinearOrder L := LinearOrder.lift' S.D.len S.D.faithful
  let : IsOrderedAddMonoid L :=
    Function.Injective.isOrderedAddMonoid S.D.len (map_add _) (fun {_ _} => Iff.rfl)
  have onto := length_onto S.ℓ S.gen
  let : Module.Finite ℤ L := Module.Finite.of_surjective _ onto
  let e : (A → ℚ) ≃ₗ[ℚ] Weight A := Finsupp.basisSingleOne.constr ℚ
  let : Module.Finite ℚ (Weight A) := Module.Finite.equiv e
  have grow := S.growing hρ
  have van := vanishing_on_blocks proper grow (interior_of_primitive prim grow)
  let M := fun n => incidence (blockWord S.σ n)
  have commute (n : ℕ) (x : A →₀ ℤ) :
      lengthMap S.ℓ (M n x) = itHom S.B n (lengthMap S.ℓ x) :=
    (S.block n).length_commutes x
  have cover (n : ℕ) (v : L) : ∃ (k : ℕ) (x : A →₀ ℤ),
      k ≠ 0 ∧ lengthMap S.ℓ (M n x) = k • v := by
    obtain ⟨w,hw⟩ := cover_iterate S.B (absNorm S.ρ)
      (norm_coverage S.D.len S.D.faithful S.B S.ρ S.scale) n v
    obtain ⟨x,hx⟩ := onto w
    exact ⟨_,x,pow_ne_zero n hd,by rw [commute,hx]; exact hw⟩
  exact stable_rank_from_classes _ onto M cover (fun n x hx => by rw [commute,hx,map_zero])
    (boundaries S.σ).mkQ van dim

variable [MetricSpace G] [CompactSpace G] [TopologicalSpace Y] [CompactSpace Y]
  [FirstCountableTopology Y]

/-- Conditional divisibility with both the finite fibre cardinality and
the absolute constant coefficient computed in the conclusion. -/
theorem proper_fibre_power (D : Phase G) (g : Y → G) (hg : Continuous g)
    (a : G) [Nonempty {y // g y = a}] [Finite {y // g y = a}]
    (hρ : 1 < S.ρ) (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    (dim : Module.finrank ℚ (LetterClasses S.σ) ≤ Module.finrank ℤ L)
    (P : Patch L A (Nat.card {y // g y = a})) (r : ℝ)
    (step : S.Compare D g (S.expand P) (S.ρ * r) P r)
    (shifts : ∀ j i, S.Compare D g (S.level j P) (S.height j r)
      (slide (S.ℓ i) (S.level j P)) (S.D.len (S.ℓ i) + S.height j r)) :
    ∃ k : ℕ, Nat.card {y // g y = a} ∣ absNorm S.ρ ^ k := by
  by_cases hd : absNorm S.ρ = 0
  · exact ⟨1,by rw [hd,pow_one]; exact dvd_zero _⟩
  exact S.fibre_power D g hg a hρ (S.rank_of_letter_classes hρ hd prim proper dim)
    P r step shifts

end LiuLiuMath.CRC.Tiles
