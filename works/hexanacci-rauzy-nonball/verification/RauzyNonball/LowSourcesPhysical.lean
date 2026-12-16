import RauzyNonball.LowSourcesPath
import RauzyNonball.ResidualBounds

noncomputable section
namespace RauzyNonball.LowSources
open Sources

def codePoint (p : ℕ) (D : ℤ) (seed : Row) (hlen : seed.length = p+1) : Plane (p+1) :=
  (D : ℝ)⁻¹ • project (p+1) (realVec (vectorOf seed hlen))

theorem denominator_smul_codePoint (p : ℕ) (D : ℤ) (hD : D ≠ 0)
    (seed : Row) (hlen : seed.length = p+1) :
    (D : ℝ) • codePoint p D seed hlen = project (p+1) (realVec (vectorOf seed hlen)) := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  simp [codePoint, smul_smul, hd]

def numeratorOrbit {p : ℕ} (D : ℤ) (w : ℕ → Bool) (v₀ : Fin (p+1) → ℤ) :
    ℕ → Fin (p+1) → ℤ
  | 0 => v₀
  | t+1 => carryStep (numeratorOrbit D w v₀ t) (-(if w t then D else 0))

/-- No graph hypothesis is used in this equivalence. -/
theorem boundedCode_iff_actual_address {p : ℕ} (hp : 1 ≤ p)
    (D : ℤ) (hD : D ≠ 0) (seed : Row) (hlen : seed.length = p+1) (w : ℕ → Bool) :
    (∃ v : ℕ → Fin (p+1) → ℤ, List.ofFn (v 0) = seed ∧
      (∀ t, v (t+1) = carryStep (v t) (-(if w t then D else 0))) ∧
      ∃ C : ℤ, 0 ≤ C ∧ ∀ t i, |v t i| ≤ C) ↔
    address (p+1) w = codePoint p D seed hlen := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  constructor
  · rintro ⟨v, hv, step, C, hC, bound⟩
    have hseed : v 0 = vectorOf seed hlen := by
      apply List.ofFn_injective
      rw [hv, ofFn_vectorOf]
    have he := address_of_bounded_inverse_orbit (Nat.succ_pos p) D w v step C hC bound
    rw [hseed] at he
    calc
      address (p+1) w = (D : ℝ)⁻¹ • ((D : ℝ) • address (p+1) w) := by
        simp [smul_smul, hd]
      _ = codePoint p D seed hlen := by rw [← he]; rfl
  · intro ha
    let v := numeratorOrbit D w (vectorOf seed hlen)
    have step : ∀ t, v (t+1) = carryStep (v t) (-(if w t then D else 0)) :=
      fun _ => rfl
    have init : project (p+1) (realVec (v 0)) = (D : ℝ) • address (p+1) w := by
      rw [ha]
      exact (denominator_smul_codePoint p D hD seed hlen).symm
    obtain ⟨C, hC, bound⟩ := integer_inverse_orbit_bounded hp D w v step init
    exact ⟨v, ofFn_vectorOf seed hlen, step, C, hC, bound⟩

theorem hasPrefix_ofFn_iff {h : ℕ} (a : Fin h → Bool) (w : ℕ → Bool) :
    HasPrefix (List.ofFn a) w ↔ prefixOf w h = List.ofFn a := by
  constructor
  · intro hw
    apply congrArg List.ofFn
    funext i
    simpa using hw ⟨i.val, by simpa using i.isLt⟩
  · intro hw i
    have hf : (fun j : Fin h => w j.val) = a := List.ofFn_injective hw
    have hi : i.val < h := by simpa using i.isLt
    simpa using congrFun hf ⟨i.val, hi⟩


#print axioms boundedCode_iff_actual_address
#print axioms hasPrefix_ofFn_iff
end RauzyNonball.LowSources
